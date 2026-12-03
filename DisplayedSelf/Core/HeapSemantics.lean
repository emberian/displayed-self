/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Safety

/-!
# Usage-Aware Graded Heap Semantics & Single-Pointer Safety (`DisplayedSelf.Core.HeapSemantics`)

Standard small-step substitution (`Step`) contracts β/ι-redexes by eager syntactic substitution and
is therefore resource-agnostic at runtime: it establishes syntactic usage preservation, not that an
operational store respects `0`-erasure fault-freedom and `1`-linear single-pointer consumption.

Following Choudhury, Eades, Eisenberg, and Weirich (POPL 2021, *A Graded Dependent Type System with
a Usage-Aware Semantics*, §4) and Abel and Danielsson (2026, *On Recursion in Graded Modal Type
Theory*), this module mechanizes a usage-aware graded heap machine for unified `λ_GDS`:

1. **De Bruijn Graded Runtime Store (`HeapCell`, `Heap`, `consumeAt`)**:
   Heap cells record `(val, grade)` ordered innermost-first so de Bruijn index `i` addresses
   cell `i` directly while `cellAtAddr H addr` (`addr = H.length - 1 - i`) tracks stable physical
   heap addresses across allocations. Dereferencing a `0`-graded cell faults (`consumeAt p .zero =
   none`), dereferencing a `1`-graded cell at linear demand consumes it in place (`.one ↦ .zero`),
   and `ω`-graded cells (including `fixComp` closures) share freely (`.omega ↦ .omega`).
2. **Substitution Simulation & Adequacy (`heap_simulates_step`, `heap_adequacy`)**:
   Every heap transition `HeapStep ⟨H, t⟩ ⟨H', t'⟩` on a well-typed configuration simulates in core
   `Steps` under `substHeap` (including erased `eqElim` contractions via closed equality canonicity).
3. **Heap Type & Resource Preservation (`heap_preservation`)**:
   Every `HeapStep` preserves closed dependent typing (`HasQType [] [] (substHeap H t) A`) and
   exact per-cell grade accounting (`WellTypedHeap H γ`).
4. **Zero-Grade Dereference Freedom, Progress, & Type Safety (`heap_no_zero_deref`, `heap_progress`, `heap_type_safety`)**:
   Every well-typed configuration either is already a value (`IsValue`) or takes a non-faulting
   `HeapStep`; no well-typed configuration ever places a `0`-graded or already-consumed `1`-graded
   cell in runtime dereference position.
5. **Zero-Grade Heap Non-Interference (`zero_heap_noninterference`)**:
   Modifying `val` inside any `0`-graded cell of `H` yields identical single-step and multi-step
   heap traces, identical erased configurations, and identical substituted runtime erasures.
6. **Single-Pointer Linear Safety (`single_pointer_consumption`)**:
   Once a `1`-graded cell is dereferenced, its grade transitions strictly `.one ↦ .zero`, remains
   `.zero` across every subsequent `HeapTrace`, and is never dereferenced again.
-/

namespace DisplayedSelf.Core.HeapSemantics

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.FunctorialBox (dupBox boxNatLit linear_dup_box boxNatLit_typed)
open DisplayedSelf.Core.Safety (IsValue CanonicalForm closed_canonical_values closed_value_type_whnf)

/-! ## 1. Graded Runtime Heap, Physical Addresses, & Grade Consumption -/

/-- A runtime heap cell storing its delayed term `val` (scoped over the older heap tail below this
cell) and remaining runtime usage budget `grade ∈ {0, 1, ω}` (Choudhury et al. POPL 2021, §4). -/
structure HeapCell where
  val   : Term
  grade : Grade
  deriving DecidableEq, Repr, Inhabited

/-- Graded runtime heap ordered innermost-first (`0` = newest cell, aligning directly with `Usage`). -/
abbrev Heap := List HeapCell

/-- Runtime machine configuration `⟨heap, term⟩`. -/
structure HeapConfig where
  heap : Heap
  term : Term
  deriving DecidableEq, Repr, Inhabited

/-- Extracts the vector of remaining cell grades in `H`. -/
def heapGrades (H : Heap) : Usage :=
  H.map (·.grade)

@[simp] theorem heapGrades_length (H : Heap) : (heapGrades H).length = H.length :=
  List.length_map _

/-- Single-use runtime consumption on heap cell grades (Choudhury et al. POPL 2021, §4):
* `.zero  ↦ none` (runtime fault on erased or already-consumed linear cell),
* `.one   ↦ some .zero` (linear cell transitions `1 ↦ 0` upon single-pointer consumption),
* `.omega ↦ some .omega` (unrestricted cell remains shareable). -/
def consumeGrade : Grade → Option Grade
  | .zero  => none
  | .one   => some .zero
  | .omega => some .omega

/-- Grade consumption parameterized by ambient evaluation demand `p` (Choudhury et al. POPL 2021,
Fig. 5): top-level demand `p = .one` coincides definitionally with `consumeGrade`, while an
`ω`-scaled evaluation frame requires an `ω`-graded cell. -/
def consumeAt : Grade → Grade → Option Grade
  | .zero,  _      => none
  | .one,   g      => consumeGrade g
  | .omega, .omega => some .omega
  | .omega, _      => none

@[simp] theorem consumeAt_one (g : Grade) : consumeAt .one g = consumeGrade g := rfl

theorem consumeAt_ne_zero_of_some {p g g' : Grade} (h : consumeAt p g = some g') :
    p ≠ .zero ∧ g ≠ .zero := by
  cases p <;> cases g <;> simp [consumeAt, consumeGrade] at h ⊢

theorem consumeGrade_eq_some_iff (g g' : Grade) :
    consumeGrade g = some g' ↔ (g = .one ∧ g' = .zero) ∨ (g = .omega ∧ g' = .omega) := by
  cases g <;> cases g' <;> simp [consumeGrade]

/-- Exact semiring conservation law for `consumeAt`: whenever `p ≠ .zero` and `p + q_rem ⊑ g`,
consumption succeeds (`consumeAt p g = some g'`), leaves `q_rem ⊑ g'`, and satisfies
`g' · u + p · u = g · u` for every downstream demand `u`. -/
theorem consumeAt_conservation {p q_rem g : Grade}
    (hp : p ≠ .zero) (hsub : Grade.SubGrade (Grade.add p q_rem) g) :
    ∃ g' : Grade,
      consumeAt p g = some g' ∧
      Grade.SubGrade q_rem g' ∧
      (∀ u : Grade, Grade.add (Grade.mul g' u) (Grade.mul p u) = Grade.mul g u) := by
  cases p with
  | zero => exact absurd rfl hp
  | one =>
    cases g with
    | zero =>
      cases q_rem <;> cases hsub
    | one =>
      cases q_rem with
      | zero =>
        refine ⟨.zero, rfl, Grade.SubGrade.zero_refl, ?_⟩
        intro u; cases u <;> rfl
      | one => cases hsub
      | omega => cases hsub
    | omega =>
      refine ⟨.omega, rfl, Grade.subGrade_omega q_rem, ?_⟩
      intro u; cases u <;> rfl
  | omega =>
    cases g with
    | zero => cases q_rem <;> cases hsub
    | one => cases q_rem <;> cases hsub
    | omega =>
      refine ⟨.omega, rfl, Grade.subGrade_omega q_rem, ?_⟩
      intro u; cases u <;> rfl

/-- Updates the grade of de Bruijn cell `i` in `H` in place, preserving its `val`. -/
def updateCellGrade : Heap → Nat → Grade → Heap
  | [], _ , _          => []
  | c :: cs, 0, g'     => { c with grade := g' } :: cs
  | c :: cs, i + 1, g' => c :: updateCellGrade cs i g'

@[simp] theorem updateCellGrade_length (H : Heap) (i : Nat) (g' : Grade) :
    (updateCellGrade H i g').length = H.length := by
  induction H generalizing i with
  | nil => rfl
  | cons _ cs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [updateCellGrade, ih]

theorem lookupCtx_updateCellGrade_self {H : Heap} {i : Nat} {c : HeapCell} (g' : Grade)
    (hlk : lookupCtx H i = some c) :
    lookupCtx (updateCellGrade H i g') i = some { c with grade := g' } := by
  induction H generalizing i with
  | nil => cases hlk
  | cons c₀ cs ih =>
    cases i with
    | zero =>
      simp only [lookupCtx, Option.some.injEq] at hlk
      subst hlk; rfl
    | succ i => exact ih hlk

theorem lookupCtx_updateCellGrade_ne (H : Heap) {i j : Nat} (g' : Grade) (hne : j ≠ i) :
    lookupCtx (updateCellGrade H i g') j = lookupCtx H j := by
  induction H generalizing i j with
  | nil => rfl
  | cons c₀ cs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ _ => rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j => exact ih (fun h => hne (congrArg Nat.succ h))

/-- Stable physical heap address lookup (`addr = 0` is the oldest cell at the bottom of `H`;
`addr = H.length - 1` is the newest cell at de Bruijn index `0`). Pushing new cells onto the
front of `H` leaves `cellAtAddr H addr` invariant for all `addr < H.length`. -/
def cellAtAddr (H : Heap) (addr : Nat) : Option HeapCell :=
  if addr < H.length then lookupCtx H (H.length - 1 - addr) else none

theorem cellAtAddr_of_lookupCtx {H : Heap} {i : Nat} {c : HeapCell}
    (hlk : lookupCtx H i = some c) :
    cellAtAddr H (H.length - 1 - i) = some c := by
  have hi : i < H.length := lookupCtx_some_lt hlk
  have hlt : H.length - 1 - i < H.length := by omega
  have hidx : H.length - 1 - (H.length - 1 - i) = i := by omega
  simp [cellAtAddr, hlt, hidx, hlk]

theorem cellAtAddr_cons_lt (c : HeapCell) (H : Heap) {addr : Nat} (h : addr < H.length) :
    cellAtAddr (c :: H) addr = cellAtAddr H addr := by
  have hlt' : addr < (c :: H).length := by simp; omega
  have hidx : (c :: H).length - 1 - addr = (H.length - 1 - addr) + 1 := by simp; omega
  simp only [cellAtAddr, h, hlt', ite_true, hidx, lookupCtx]

theorem cellAtAddr_some_lt {H : Heap} {addr : Nat} {c : HeapCell}
    (h : cellAtAddr H addr = some c) : addr < H.length := by
  unfold cellAtAddr at h
  split at h
  · assumption
  · cases h

theorem cellAtAddr_updateCellGrade_self {H : Heap} {i : Nat} {c : HeapCell} (g' : Grade)
    (hlk : lookupCtx H i = some c) :
    cellAtAddr (updateCellGrade H i g') (H.length - 1 - i) = some { c with grade := g' } := by
  have hi : i < H.length := lookupCtx_some_lt hlk
  have hlt : H.length - 1 - i < H.length := by omega
  have hidx : H.length - 1 - (H.length - 1 - i) = i := by omega
  simp [cellAtAddr, hlt, hidx, lookupCtx_updateCellGrade_self g' hlk]

theorem cellAtAddr_updateCellGrade_ne (H : Heap) (i : Nat) (g' : Grade) {addr : Nat}
    (hi : i < H.length) (hne : addr ≠ H.length - 1 - i) :
    cellAtAddr (updateCellGrade H i g') addr = cellAtAddr H addr := by
  by_cases hlt : addr < H.length
  · have hne_idx : H.length - 1 - addr ≠ i := by omega
    simp [cellAtAddr, hlt, lookupCtx_updateCellGrade_ne H g' hne_idx]
  · simp [cellAtAddr, hlt]

/-! ## 2. Evaluation Contexts & Usage-Aware Heap Operational Semantics -/

/-- Single-hole runtime evaluation frames of `λ_GDS`. Crucially, every hole sits at `Mode.one`
with non-zero multiplicity `holeGrade ∈ {1, ω}` and zero binders above the hole; compile-time
`0`-mode positions (such as the equality proof `p` in `eqElim` or the `0`-argument of `app .zero`)
are never entered at runtime. -/
inductive EvalFrame where
  | appFun (q : Grade) (a : Term)
  | letPairScrut (q r : Grade) (C body : Term)
  | absurdScrut (A : Term)
  | unitElimScrut (C body : Term)
  | caseSumScrut (r : Grade) (C A B leftBody rightBody : Term)
  | indBoxScrut (P : PPolyDesc) (Pa M step : Term)
  | outNuScrut (P : PPolyDesc) (Pa : Term)
  | indIBoxScrut (I : PPolyDesc) (D : IPolyDesc) (Pa M step idx : Term)
  | isectBaseCong
  | isectFiberCong
  | retCong
  | bindLeft (q : Grade) (k : Term)
  deriving DecidableEq, Repr, Inhabited

namespace EvalFrame

/-- Plugs a subterm `u` into evaluation frame `F`. -/
def plug : EvalFrame → Term → Term
  | .appFun q a,                u => .app q u a
  | .letPairScrut q r C body,   u => .letPair q r C u body
  | .absurdScrut A,             u => .absurd A u
  | .unitElimScrut C body,      u => .unitElim C u body
  | .caseSumScrut r C A B l b,  u => .caseSum r C A B u l b
  | .indBoxScrut P Pa M step,   u => .indBox P Pa M step u
  | .outNuScrut P Pa,           u => .outNu P Pa u
  | .indIBoxScrut I D Pa M step idx, u => .indIBox I D Pa M step idx u
  | .isectBaseCong,             u => .isectBase u
  | .isectFiberCong,            u => .isectFiber u
  | .retCong,                   u => .ret u
  | .bindLeft q k,              u => .bindComp q u k

/-- Multiplicity demand placed on the hole of `F`. -/
def holeGrade : EvalFrame → Grade
  | .letPairScrut _ r _ _    => r
  | .caseSumScrut r _ _ _ _ _ => r
  | .bindLeft q _            => q
  | _                        => .one

/-- Shifts free heap variables in the side subterms of `F` up by `k` when `k` new cells are
allocated onto the front of the heap. -/
def shift (k : Nat) : EvalFrame → EvalFrame
  | .appFun q a => .appFun q (rename (· + k) a)
  | .letPairScrut q r C body =>
      .letPairScrut q r (rename (liftRen (· + k)) C) (rename (liftRen (liftRen (· + k))) body)
  | .absurdScrut A => .absurdScrut (rename (· + k) A)
  | .unitElimScrut C body => .unitElimScrut (rename (liftRen (· + k)) C) (rename (· + k) body)
  | .caseSumScrut r C A B l b =>
      .caseSumScrut r (rename (liftRen (· + k)) C) (rename (· + k) A) (rename (· + k) B)
        (rename (liftRen (· + k)) l) (rename (liftRen (· + k)) b)
  | .indBoxScrut P Pa M step =>
      .indBoxScrut P (rename (· + k) Pa) (rename (liftRen (· + k)) M) (rename (· + k) step)
  | .outNuScrut P Pa => .outNuScrut P (rename (· + k) Pa)
  | .indIBoxScrut I D Pa M step idx =>
      .indIBoxScrut I D (rename (· + k) Pa) (rename (liftRen (liftRen (· + k))) M)
        (rename (· + k) step) (rename (· + k) idx)
  | .isectBaseCong => .isectBaseCong
  | .isectFiberCong => .isectFiberCong
  | .retCong => .retCong
  | .bindLeft q k_body => .bindLeft q (rename (liftRen (· + k)) k_body)

@[simp] theorem holeGrade_shift (k : Nat) (F : EvalFrame) :
    (F.shift k).holeGrade = F.holeGrade := by
  cases F <;> rfl

@[simp] theorem shift_zero (F : EvalFrame) : F.shift 0 = F := by
  cases F <;> simp [shift, rename_id]

end EvalFrame

/-- Multi-frame runtime evaluation context (outermost frame first). -/
abbrev EvalCtx := List EvalFrame

namespace EvalCtx

/-- Plugs `u` into nested evaluation context `K`. -/
def plug : EvalCtx → Term → Term
  | [],      u => u
  | F :: Fs, u => F.plug (plug Fs u)

/-- Shifts all frames in `K` by `k` newly allocated cells. -/
def shift (k : Nat) (K : EvalCtx) : EvalCtx :=
  K.map (EvalFrame.shift k)

/-- Product of hole multiplicities along `K`. -/
def holeGrade : EvalCtx → Grade
  | []      => .one
  | F :: Fs => Grade.mul F.holeGrade (holeGrade Fs)

end EvalCtx

/-- Observable memory action emitted by a single `HeapStepAt`. -/
inductive HeapEvent where
  /-- Dereferenced physical heap address `addr = H.length - 1 - i`. -/
  | deref (addr : Nat)
  /-- Pushed `count` (`1` or `2`) new cell(s) onto the heap via a β/ι/unfold redex. -/
  | alloc (count : Nat)
  /-- Unboxed compile-time/projection contraction (`eqElim`, `unitElim`, `indBoxBeta`, `isect`). -/
  | silent
  deriving DecidableEq, Repr, Inhabited

/-- Head operational transitions on the graded heap at ambient evaluation demand `p`:
* `deref` consumes `p` at cell `i` (`consumeAt p c.grade = some g'`) and substitutes the stored
  term shifted to top-level scope (`rename (· + (i + 1)) c.val`), faulting when `c.grade = .zero`.
* Binding redexes (`appBeta`, `letPairBeta`, `caseSumInl`, `caseSumInr`, `bindRet`, `fixUnfold`)
  allocate bound arguments directly onto `H` scaled by ambient demand `p` instead of substituting.
* `eqElimBeta`, `unitElimBeta`, `indBoxBeta`, `isectBaseBeta`, `isectFiberBeta` contract in place. -/
inductive HeadHeapStep (p : Grade) : Heap → Term → HeapEvent → Heap → Term → Prop where
  | deref {H : Heap} {i : Nat} {c : HeapCell} {g' : Grade} :
      lookupCtx H i = some c →
      consumeAt p c.grade = some g' →
      HeadHeapStep p H (.var i) (.deref (H.length - 1 - i))
        (updateCellGrade H i g') (rename (· + (i + 1)) c.val)
  | appBeta {H : Heap} {q : Grade} {A body a : Term} :
      HeadHeapStep p H (.app q (.lam q A body) a) (.alloc 1)
        ({ val := a, grade := Grade.mul p q } :: H) body
  | letPairBeta {H : Heap} {q r : Grade} {C A B a b body : Term} :
      HeadHeapStep p H (.letPair q r C (.pair q A B a b) body) (.alloc 2)
        ({ val := rename (· + 1) b, grade := Grade.mul p r } ::
         { val := a, grade := Grade.mul (Grade.mul p r) q } :: H) body
  | eqElimBeta {H : Heap} {A C r x y pf : Term} :
      HeadHeapStep p H (.eqElim A C r x y pf) .silent H r
  | unitElimBeta {H : Heap} {C body : Term} :
      HeadHeapStep p H (.unitElim C .star body) .silent H body
  | caseSumInl {H : Heap} {r : Grade} {C A B A₀ B₀ a l b : Term} :
      HeadHeapStep p H (.caseSum r C A B (.inl A₀ B₀ a) l b) (.alloc 1)
        ({ val := a, grade := Grade.mul p r } :: H) l
  | caseSumInr {H : Heap} {r : Grade} {C A B A₀ B₀ a l b : Term} :
      HeadHeapStep p H (.caseSum r C A B (.inr A₀ B₀ a) l b) (.alloc 1)
        ({ val := a, grade := Grade.mul p r } :: H) b
  | indBoxBeta {H : Heap} {P : PPolyDesc} {Pa Pb M step v : Term} :
      HeadHeapStep p H (.indBox P Pa M step (.roll P Pb v)) .silent H
        (.app .one (.app .zero step v)
          (liftAllPoly P Pa (.box P Pa) M
            (.lam .one (.box P Pa)
              (.indBox P (rename (· + 1) Pa) (rename (liftRen (· + 1)) M) (rename (· + 1) step)
                (.var 0))) v))
  | outNuBeta {H : Heap} {P : PPolyDesc} {Pa Pb S coalg seed : Term} :
      HeadHeapStep p H (.outNu P Pa (.unfoldNu P Pb S coalg seed)) .silent H
        (mapPoly P Pa S (.nuBox P Pa)
          (.lam .one S (.unfoldNu P (rename (· + 1) Pa) (rename (· + 1) S) (rename (· + 1) coalg)
            (.var 0)))
          (.app .one coalg seed))
  | indIBoxBeta {H : Heap} {I : PPolyDesc} {D : IPolyDesc} {Pa Pb M step idx idx' v : Term} :
      HeadHeapStep p H (.indIBox I D Pa M step idx (.iroll I D Pb idx' v)) .silent H
        (.app .one (.app .zero (.app .zero step idx') v)
          (liftAllIPoly I D D Pa [idx'] M
            (.lam .zero (.box I .unitTy)
              (.lam .one (.ibox I D (rename (· + 1) Pa) (.var 0))
                (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M)
                  (rename (· + 2) step) (.var 1) (.var 0)))) v))
  | isectBaseBeta {H : Heap} {A B w u : Term} :
      HeadHeapStep p H (.isectBase (.isectIntro A B w u)) .silent H w
  | isectFiberBeta {H : Heap} {A B w u : Term} :
      HeadHeapStep p H (.isectFiber (.isectIntro A B w u)) .silent H u
  | bindRet {H : Heap} {q : Grade} {v k : Term} :
      HeadHeapStep p H (.bindComp q (.ret v) k) (.alloc 1)
        ({ val := v, grade := Grade.mul p q } :: H) k
  | fixUnfold {H : Heap} {A body : Term} :
      HeadHeapStep p H (.fixComp A body) (.alloc 1)
        ({ val := .fixComp A body, grade := .omega } :: H) body

/-- Small-step heap transition at evaluation demand `p`, closing `HeadHeapStep` under all runtime
evaluation frames `EvalFrame` while shifting outer frames by `H'.length - H.length`. -/
inductive HeapStepAt : Grade → HeapConfig → HeapEvent → HeapConfig → Prop where
  | head {p : Grade} {H H' : Heap} {t t' : Term} {ev : HeapEvent} :
      HeadHeapStep p H t ev H' t' →
      HeapStepAt p ⟨H, t⟩ ev ⟨H', t'⟩
  | cong {p : Grade} (F : EvalFrame) {H H' : Heap} {t t' : Term} {ev : HeapEvent} :
      HeapStepAt (Grade.mul p F.holeGrade) ⟨H, t⟩ ev ⟨H', t'⟩ →
      HeapStepAt p ⟨H, F.plug t⟩ ev ⟨H', (F.shift (H'.length - H.length)).plug t'⟩

/-- Top-level event-labeled heap transition (`p = .one`). -/
abbrev HeapStepEv (cfg : HeapConfig) (ev : HeapEvent) (cfg' : HeapConfig) : Prop :=
  HeapStepAt .one cfg ev cfg'

/-- Top-level unlabeled single-step heap transition. -/
def HeapStep (cfg cfg' : HeapConfig) : Prop :=
  ∃ ev : HeapEvent, HeapStepEv cfg ev cfg'

/-- Reflexive-transitive closure of `HeapStep`. -/
inductive HeapSteps : HeapConfig → HeapConfig → Prop where
  | refl (cfg : HeapConfig) : HeapSteps cfg cfg
  | step {cfg₁ cfg₂ cfg₃ : HeapConfig} :
      HeapStep cfg₁ cfg₂ → HeapSteps cfg₂ cfg₃ → HeapSteps cfg₁ cfg₃

/-- Event-recording multi-step heap execution trace. -/
inductive HeapTrace : HeapConfig → List HeapEvent → HeapConfig → Prop where
  | nil (cfg : HeapConfig) : HeapTrace cfg [] cfg
  | cons {cfg₁ cfg₂ cfg₃ : HeapConfig} {ev : HeapEvent} {evs : List HeapEvent} :
      HeapStepEv cfg₁ ev cfg₂ → HeapTrace cfg₂ evs cfg₃ → HeapTrace cfg₁ (ev :: evs) cfg₃

theorem HeapSteps.single {cfg₁ cfg₂ : HeapConfig} (h : HeapStep cfg₁ cfg₂) :
    HeapSteps cfg₁ cfg₂ :=
  HeapSteps.step h (HeapSteps.refl cfg₂)

theorem HeapSteps.trans {cfg₁ cfg₂ cfg₃ : HeapConfig}
    (h₁ : HeapSteps cfg₁ cfg₂) (h₂ : HeapSteps cfg₂ cfg₃) : HeapSteps cfg₁ cfg₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact HeapSteps.step hs (ih h₂)

theorem HeapTrace.toSteps {cfg₁ cfg₂ : HeapConfig} {evs : List HeapEvent}
    (htr : HeapTrace cfg₁ evs cfg₂) : HeapSteps cfg₁ cfg₂ := by
  induction htr with
  | nil _ => exact HeapSteps.refl _
  | cons hs _ ih => exact HeapSteps.step ⟨_, hs⟩ ih

theorem heapSteps_iff_exists_trace {cfg₁ cfg₂ : HeapConfig} :
    HeapSteps cfg₁ cfg₂ ↔ ∃ evs : List HeapEvent, HeapTrace cfg₁ evs cfg₂ := by
  constructor
  · intro hs
    induction hs with
    | refl c => exact ⟨[], HeapTrace.nil c⟩
    | step h₁ _ ih =>
      obtain ⟨ev, hev⟩ := h₁
      obtain ⟨evs, htr⟩ := ih
      exact ⟨ev :: evs, HeapTrace.cons hev htr⟩
  · rintro ⟨evs, htr⟩
    exact htr.toSteps

theorem headHeapStep_length_le {p : Grade} {H H' : Heap} {t t' : Term} {ev : HeapEvent}
    (h : HeadHeapStep p H t ev H' t') : H.length ≤ H'.length := by
  cases h <;> simp <;> omega

theorem heapStepAt_length_le {p : Grade} {cfg cfg' : HeapConfig} {ev : HeapEvent}
    (h : HeapStepAt p cfg ev cfg') : cfg.heap.length ≤ cfg'.heap.length := by
  induction h with
  | head hh => exact headHeapStep_length_le hh
  | cong _ _ ih => exact ih

theorem heapStepAt_evalCtx_plug {p : Grade} (K : EvalCtx) {H H' : Heap} {u u' : Term}
    {ev : HeapEvent} (h : HeapStepAt (Grade.mul p K.holeGrade) ⟨H, u⟩ ev ⟨H', u'⟩) :
    HeapStepAt p ⟨H, K.plug u⟩ ev ⟨H', (K.shift (H'.length - H.length)).plug u'⟩ := by
  induction K generalizing p with
  | nil =>
    simpa [EvalCtx.holeGrade, EvalCtx.plug, EvalCtx.shift] using h
  | cons F Fs ih =>
    simp only [EvalCtx.holeGrade, EvalCtx.plug, EvalCtx.shift, List.map_cons] at h ⊢
    rw [← Grade.mul_assoc] at h
    exact HeapStepAt.cong F (ih h)

/-! ## 3. Heap Substitution (`substHeap`) & Operational Adequacy (`heap_adequacy`) -/

/-- Parallel substitution induced by unfolding all cells of `H` from newest (`0`) to oldest. -/
def heapSub : Heap → Nat → Term
  | [],      i     => .var i
  | c :: cs, 0     => psubst (heapSub cs) c.val
  | _ :: cs, i + 1 => heapSub cs i

/-- Substitutes all bindings of `H` into `t` (`psubst (heapSub H) t`). -/
def substHeap (H : Heap) (t : Term) : Term :=
  psubst (heapSub H) t

@[simp] theorem substHeap_nil (t : Term) : substHeap [] t = t :=
  psubst_varSub t

theorem substHeap_cons (c : HeapCell) (H : Heap) (t : Term) :
    substHeap (c :: H) t = substHeap H (subst0 c.val t) := by
  simp only [substHeap, subst0]
  rw [psubst_psubst]
  exact psubst_ext t (fun | 0 => rfl | _ + 1 => rfl)

theorem heapSub_updateCellGrade (H : Heap) (i : Nat) (g' : Grade) :
    heapSub (updateCellGrade H i g') = heapSub H := by
  induction H generalizing i with
  | nil => rfl
  | cons c cs ih =>
    funext j
    cases i with
    | zero =>
      cases j <;> rfl
    | succ i =>
      cases j with
      | zero => simp [updateCellGrade, heapSub, ih i]
      | succ j => simp [updateCellGrade, heapSub, ih i]

@[simp] theorem substHeap_updateCellGrade (H : Heap) (i : Nat) (g' : Grade) (t : Term) :
    substHeap (updateCellGrade H i g') t = substHeap H t := by
  simp [substHeap, heapSub_updateCellGrade]

theorem substHeap_deref_eq {H : Heap} {i : Nat} {c : HeapCell}
    (hlk : lookupCtx H i = some c) :
    substHeap H (rename (· + (i + 1)) c.val) = substHeap H (.var i) := by
  induction H generalizing i with
  | nil => cases hlk
  | cons c₀ cs ih =>
    cases i with
    | zero =>
      simp only [lookupCtx, Option.some.injEq] at hlk
      subst hlk
      simp only [substHeap, psubst, heapSub]
      rw [psubst_rename]
      rfl
    | succ i =>
      simp only [lookupCtx] at hlk
      have hrec := ih hlk
      simp only [substHeap, psubst, heapSub] at hrec ⊢
      rw [psubst_rename] at hrec ⊢
      exact hrec

private theorem subst0_subst0_rename1_eq_subst2 (a b body : Term) :
    subst0 a (subst0 (rename (· + 1) b) body) = subst2 a b body := by
  subst_comm i
  cases i with
  | zero => exact subst0_rename_one a b
  | succ i => cases i <;> rfl

theorem headHeapStep_heapSub_shift {p : Grade} {H H' : Heap} {t t' : Term} {ev : HeapEvent}
    (h : HeadHeapStep p H t ev H' t') :
    ∀ j : Nat, heapSub H' (j + (H'.length - H.length)) = heapSub H j := by
  intro j
  cases h with
  | deref _ _ =>
    simp [updateCellGrade_length, heapSub_updateCellGrade]
  | appBeta | caseSumInl | caseSumInr | bindRet | fixUnfold =>
    simp [heapSub]
  | letPairBeta =>
    have hdiff : ∀ n : Nat, n + 2 - n = 2 := fun _ => by omega
    simp [hdiff, heapSub]
  | eqElimBeta | unitElimBeta | indBoxBeta | outNuBeta | indIBoxBeta | isectBaseBeta
  | isectFiberBeta =>
    simp

theorem heapStepAt_heapSub_shift {p : Grade} {cfg cfg' : HeapConfig} {ev : HeapEvent}
    (h : HeapStepAt p cfg ev cfg') :
    ∀ j : Nat, heapSub cfg'.heap (j + (cfg'.heap.length - cfg.heap.length)) =
      heapSub cfg.heap j := by
  induction h with
  | head hh => exact headHeapStep_heapSub_shift hh
  | cong _ _ ih => exact ih

private theorem psubst_shift0_eq {σ σ' : Nat → Term} {k : Nat}
    (hσ : ∀ j, σ' (j + k) = σ j) (s : Term) :
    psubst σ' (rename (· + k) s) = psubst σ s := by
  rw [psubst_rename]
  exact psubst_ext s hσ

private theorem psubst_shift1_eq {σ σ' : Nat → Term} {k : Nat}
    (hσ : ∀ j, σ' (j + k) = σ j) (s : Term) :
    psubst (liftSub σ') (rename (liftRen (· + k)) s) = psubst (liftSub σ) s := by
  rw [psubst_rename]
  exact psubst_ext s (fun | 0 => rfl | j + 1 => congrArg (rename (· + 1)) (hσ j))

private theorem psubst_shift2_eq {σ σ' : Nat → Term} {k : Nat}
    (hσ : ∀ j, σ' (j + k) = σ j) (s : Term) :
    psubst (liftSub (liftSub σ')) (rename (liftRen (liftRen (· + k))) s) =
      psubst (liftSub (liftSub σ)) s := by
  rw [psubst_rename]
  apply psubst_ext
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ j => exact congrArg (rename (· + 1)) (congrArg (rename (· + 1)) (hσ j))

private theorem steps_lift {f : Term → Term} (hf : ∀ {a b}, Step a b → Step (f a) (f b))
    {a b : Term} (h : Steps a b) : Steps (f a) (f b) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (hf hs) ih

/-- Expected type-head constructor of the scrutinee/hole of each runtime `EvalFrame`. -/
private def EvalFrame.scrutHead : EvalFrame → Option TypeHeadTag
  | .appFun q _           => some (.pi q)
  | .letPairScrut q _ _ _ => some (.sigma q)
  | .absurdScrut _        => some .empty
  | .unitElimScrut _ _    => some .unitTy
  | .caseSumScrut ..      => some .sumTy
  | .indBoxScrut P _ _ _  => some (.box P)
  | .outNuScrut P _       => some (.nuBox P)
  | .indIBoxScrut I D _ _ _ _ => some (.ibox I D)
  | .isectBaseCong        => some .isect
  | .isectFiberCong       => some .isect
  | .retCong              => none
  | .bindLeft _ _         => some .comp

private theorem evalFrame_closed_hole_typed (F : EvalFrame) {H : Heap} {u A : Term} {γ : Usage}
    (ht : HasQType [] γ (substHeap H (F.plug u)) A) :
    ∃ B : Term, HasQType [] [] (substHeap H u) B ∧
      ∀ h : TypeHeadTag, F.scrutHead = some h → typeHead? B = some h := by
  dsimp only [HasQType] at ht
  generalize hσ : Mode.one = σ at ht
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize htm : substHeap H (F.plug u) = tm at ht
  induction ht with
  | subUsage _ _ ih | subType _ _ _ ih _ =>
    exact ih hσ hΓ htm
  | app hu _ _ _ | letPair _ _ _ _ hu _ _ _ _ _ _ | absurd _ hu _ _ | unitElim _ hu _ _ _ _
  | caseSum _ _ _ _ hu _ _ _ _ _ _ _ _ | indBox _ _ _ _ hu _ _ _ _ | outNu _ hu _ _
  | indIBox _ _ _ _ _ _ hu _ _ _ _ _ | isectBase hu _
  | isectFiber hu _ | ret _ hu _ _ | bindComp _ _ _ hu _ _ _ _ _ =>
    subst hσ; subst hΓ
    cases F <;> simp only [EvalFrame.plug, substHeap, psubst] at htm <;> try cases htm
    rw [List.eq_nil_of_length_eq_zero (hasQTypeM_length hu)] at hu
    exact ⟨_, hu, fun _ hh => by cases hh <;> rfl⟩
  | _ =>
    cases F <;> simp only [EvalFrame.plug, substHeap, psubst] at htm <;> cases htm

private theorem eqElim_closed_proof_typed {A₀ C r x y pf T : Term} {γ : Usage}
    (ht : HasQType [] γ (.eqElim A₀ C r x y pf) T) :
    ∃ A₁ x₁ y₁, HasZeroType [] pf (.eqTy A₁ x₁ y₁) := by
  dsimp only [HasQType] at ht
  generalize hσ : Mode.one = σ at ht
  generalize hΓ : ([] : Ctx) = Γ at ht
  generalize htm : Term.eqElim A₀ C r x y pf = tm at ht
  induction ht with
  | subUsage _ _ ih | subType _ _ _ ih _ => exact ih hσ hΓ htm
  | eqElim _ _ _ _ _ hp =>
    subst hΓ; cases htm; exact ⟨_, _, _, hp⟩
  | _ => cases htm

theorem headHeapStep_simulates_steps {p : Grade} {H H' : Heap} {t t' A : Term} {ev : HeapEvent}
    (ht : HasQType [] [] (substHeap H t) A)
    (h : HeadHeapStep p H t ev H' t') :
    Steps (substHeap H t) (substHeap H' t') := by
  cases h with
  | deref hlk _ =>
    rw [substHeap_updateCellGrade, substHeap_deref_eq hlk]
    exact Steps.refl _
  | appBeta =>
    rw [substHeap_cons]
    simp only [substHeap, psubst]
    rw [psubst_subst0_comm]
    exact Steps.single Step.appBeta
  | @letPairBeta q r C A B a b _ =>
    rw [substHeap_cons, substHeap_cons, subst0_subst0_rename1_eq_subst2]
    have hcomm : psubst (heapSub H) (subst2 a b t') =
        subst2 (psubst (heapSub H) a) (psubst (heapSub H) b)
          (psubst (liftSub (liftSub (heapSub H))) t') := by
      subst_comm i
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ j =>
          dsimp only [consSub, varSub, liftSub]
          rw [psubst_rename, psubst_rename]
          exact (psubst_varSub (heapSub H j)).symm
    simp only [substHeap, psubst]
    rw [hcomm]
    exact Steps.single Step.letPairBeta
  | eqElimBeta =>
    simp only [substHeap, psubst] at ht ⊢
    obtain ⟨_, _, _, hp⟩ := eqElim_closed_proof_typed ht
    obtain ⟨_, hsteps, _, ⟨_, rfl⟩⟩ := closed_value_type_whnf hp rfl trivial
    exact Steps.trans (pureSteps_to_steps (pureSteps_eqElimScrut hsteps))
      (Steps.single Step.eqElimBeta)
  | unitElimBeta =>
    simp only [substHeap, psubst]
    exact Steps.single Step.unitElimBeta
  | caseSumInl =>
    rw [substHeap_cons]
    simp only [substHeap, psubst]
    rw [psubst_subst0_comm]
    exact Steps.single Step.caseSumInl
  | caseSumInr =>
    rw [substHeap_cons]
    simp only [substHeap, psubst]
    rw [psubst_subst0_comm]
    exact Steps.single Step.caseSumInr
  | indBoxBeta => exact Steps.single (Step.psubst Step.indBoxBeta (heapSub H))
  | outNuBeta => exact Steps.single (Step.psubst Step.outNuBeta (heapSub H))
  | indIBoxBeta => exact Steps.single (Step.psubst Step.indIBoxBeta (heapSub H))
  | isectBaseBeta =>
    simp only [substHeap, psubst]
    exact Steps.single Step.isectBaseBeta
  | isectFiberBeta =>
    simp only [substHeap, psubst]
    exact Steps.single Step.isectFiberBeta
  | bindRet =>
    rw [substHeap_cons]
    simp only [substHeap, psubst]
    rw [psubst_subst0_comm]
    exact Steps.single Step.bindRet
  | fixUnfold =>
    rw [substHeap_cons]
    simp only [substHeap]
    rw [psubst_subst0_comm]
    exact Steps.single Step.fixUnfold

theorem heapStepAt_simulates_steps {p : Grade} {cfg cfg' : HeapConfig} {A : Term} {ev : HeapEvent}
    (ht : HasQType [] [] (substHeap cfg.heap cfg.term) A)
    (h : HeapStepAt p cfg ev cfg') :
    Steps (substHeap cfg.heap cfg.term) (substHeap cfg'.heap cfg'.term) := by
  induction h generalizing A with
  | head hh => exact headHeapStep_simulates_steps ht hh
  | @cong _ F H H' u u' _ hinner ih =>
    have hσ := heapStepAt_heapSub_shift hinner
    obtain ⟨_, hu_t, _⟩ := evalFrame_closed_hole_typed F ht
    have ih' := ih hu_t
    cases F with
    | appFun q a =>
      simp only [EvalFrame.shift, EvalFrame.plug, substHeap, psubst]
      rw [psubst_shift0_eq hσ a]
      exact Steps.appFun ih'
    | letPairScrut q r C body =>
      simp only [EvalFrame.shift, EvalFrame.plug, substHeap, psubst]
      rw [psubst_shift1_eq hσ C, psubst_shift2_eq hσ body]
      exact Steps.letPairScrut ih'
    | absurdScrut A =>
      simp only [EvalFrame.shift, EvalFrame.plug, substHeap, psubst]
      rw [psubst_shift0_eq hσ A]
      exact steps_lift Step.absurdScrut ih'
    | unitElimScrut C body =>
      simp only [EvalFrame.shift, EvalFrame.plug, substHeap, psubst]
      rw [psubst_shift1_eq hσ C, psubst_shift0_eq hσ body]
      exact Steps.unitElimScrut ih'
    | caseSumScrut r C A B l b =>
      simp only [EvalFrame.shift, EvalFrame.plug, substHeap, psubst]
      rw [psubst_shift1_eq hσ C, psubst_shift0_eq hσ A, psubst_shift0_eq hσ B,
        psubst_shift1_eq hσ l, psubst_shift1_eq hσ b]
      exact Steps.caseSumScrut ih'
    | indBoxScrut P Pa M step =>
      simp only [EvalFrame.shift, EvalFrame.plug, substHeap, psubst]
      rw [psubst_shift0_eq hσ Pa, psubst_shift1_eq hσ M, psubst_shift0_eq hσ step]
      exact Steps.indBoxScrut ih'
    | outNuScrut P Pa =>
      simp only [EvalFrame.shift, EvalFrame.plug, substHeap, psubst]
      rw [psubst_shift0_eq hσ Pa]
      exact Steps.outNuScrut ih'
    | indIBoxScrut I D Pa M step idx =>
      simp only [EvalFrame.shift, EvalFrame.plug, substHeap, psubst]
      rw [psubst_shift0_eq hσ Pa, psubst_shift2_eq hσ M, psubst_shift0_eq hσ step,
        psubst_shift0_eq hσ idx]
      exact Steps.indIBoxScrut ih'
    | isectBaseCong => exact steps_lift Step.isectBaseCong ih'
    | isectFiberCong => exact steps_lift Step.isectFiberCong ih'
    | retCong => exact Steps.retCong ih'
    | bindLeft q k_body =>
      simp only [EvalFrame.shift, EvalFrame.plug, substHeap, psubst]
      rw [psubst_shift1_eq hσ k_body]
      exact Steps.bindLeft ih'

/-- **Single-Step Heap Simulation (`heap_simulates_step`)**:
Every `HeapStep ⟨H, t⟩ ⟨H', t'⟩` on a well-typed configuration simulates via core `λ_GDS`
small-step reductions (`Steps`) under `substHeap` (0 steps on `deref`, 1 step on runtime β/ι
redexes, and pure proof normalization + `eqElimBeta` on erased `eqElim`). -/
theorem heap_simulates_step {cfg cfg' : HeapConfig} {A : Term}
    (ht : HasQType [] [] (substHeap cfg.heap cfg.term) A)
    (h : HeapStep cfg cfg') :
    Steps (substHeap cfg.heap cfg.term) (substHeap cfg'.heap cfg'.term) := by
  obtain ⟨_, hev⟩ := h
  exact heapStepAt_simulates_steps ht hev

/-- **Multi-Step Heap Adequacy (`heap_adequacy`)**:
Multi-step heap evaluation on a well-typed configuration computes the exact same core `λ_GDS`
results under `substHeap` (`Steps (substHeap H t) (substHeap H' t')`). -/
theorem heap_adequacy {cfg cfg' : HeapConfig} {A : Term}
    (ht : HasQType [] [] (substHeap cfg.heap cfg.term) A)
    (h : HeapSteps cfg cfg') :
    Steps (substHeap cfg.heap cfg.term) (substHeap cfg'.heap cfg'.term) := by
  induction h with
  | refl _ => exact Steps.refl _
  | step hs _ ih =>
    have hsim := heap_simulates_step ht hs
    exact Steps.trans hsim (ih (subject_reduction_and_linear_conservation ht hsim))

/-- **Runtime Erasure Adequacy (`heap_erasure_adequacy`)**:
For any runtime-typed closed result `[] ; [] ⊢^1 substHeap H t : A`, multi-step heap evaluation
simulates directly on untyped erased `RTerm`s via `RSteps`. -/
theorem heap_erasure_adequacy {cfg cfg' : HeapConfig} {A : Term}
    (ht : HasQType [] [] (substHeap cfg.heap cfg.term) A)
    (hsteps : HeapSteps cfg cfg') :
    RFullConv (erase (substHeap cfg.heap cfg.term)) (erase (substHeap cfg'.heap cfg'.term)) :=
  erase_simulation ht (heap_adequacy ht hsteps)

/-! ## 4. Runtime Graded Usage (`HasUsage`), `WellTypedHeap`, `heap_preservation`, & `heap_no_zero_deref` -/

/-- Exact `Mode.one` runtime variable-usage judgment `HasUsage n γ t` over scope depth `n`.
Compile-time `0`-graded subterms (types, motives, equality proofs, `app .zero` arguments, and
`pair .zero` first components) contribute `zeroVec n` to runtime demand. -/
inductive HasUsage : Nat → Usage → Term → Prop where
  | var {n i : Nat} :
      i < n →
      HasUsage n (unitVec n i .one) (.var i)
  | zeroForm {n : Nat} {t : Term} :
      (match t with
       | .univ _ | .pi _ _ _ | .sigma _ _ _ | .eqTy _ _ _ | .refl _
       | .empty | .unitTy | .star | .sumTy _ _ | .box _ _ | .nuBox _ _ | .ibox _ _ _ _
       | .isect _ _ | .comp _ => True
       | _ => False) →
      HasUsage n (zeroVec n) t
  | lam {n : Nat} {γ : Usage} {q : Grade} {A body : Term} :
      HasUsage (n + 1) (q :: γ) body →
      HasUsage n γ (.lam q A body)
  | appZero {n : Nat} {γ : Usage} {f a : Term} :
      HasUsage n γ f →
      HasUsage n γ (.app .zero f a)
  | appPos {n : Nat} {γ₁ γ₂ : Usage} {q : Grade} {f a : Term} :
      q ≠ .zero →
      HasUsage n γ₁ f →
      HasUsage n γ₂ a →
      HasUsage n (addVec γ₁ (scaleVec q γ₂)) (.app q f a)
  | pairZero {n : Nat} {γ : Usage} {A B a b : Term} :
      HasUsage n γ b →
      HasUsage n γ (.pair .zero A B a b)
  | pairPos {n : Nat} {γ₁ γ₂ : Usage} {q : Grade} {A B a b : Term} :
      q ≠ .zero →
      HasUsage n γ₁ a →
      HasUsage n γ₂ b →
      HasUsage n (addVec (scaleVec q γ₁) γ₂) (.pair q A B a b)
  | letPair {n : Nat} {γ_s γ_b : Usage} {q r : Grade} {C scrut body : Term} :
      r ≠ .zero →
      HasUsage n γ_s scrut →
      HasUsage (n + 2) (r :: Grade.mul r q :: γ_b) body →
      HasUsage n (addVec (scaleVec r γ_s) γ_b) (.letPair q r C scrut body)
  | eqElim {n : Nat} {γ : Usage} {A C reflCase x y p : Term} :
      HasUsage n γ reflCase →
      HasUsage n γ (.eqElim A C reflCase x y p)
  | absurd {n : Nat} {γ : Usage} {A e : Term} :
      HasUsage n γ e →
      HasUsage n γ (.absurd A e)
  | unitElim {n : Nat} {γ_u γ_b : Usage} {C u body : Term} :
      HasUsage n γ_u u →
      HasUsage n γ_b body →
      HasUsage n (addVec γ_u γ_b) (.unitElim C u body)
  | inl {n : Nat} {γ : Usage} {A B a : Term} :
      HasUsage n γ a →
      HasUsage n γ (.inl A B a)
  | inr {n : Nat} {γ : Usage} {A B b : Term} :
      HasUsage n γ b →
      HasUsage n γ (.inr A B b)
  | caseSum {n : Nat} {γ_s γ_br : Usage} {r : Grade} {C A B scrut leftBody rightBody : Term} :
      r ≠ .zero →
      HasUsage n γ_s scrut →
      HasUsage (n + 1) (r :: γ_br) leftBody →
      HasUsage (n + 1) (r :: γ_br) rightBody →
      HasUsage n (addVec (scaleVec r γ_s) γ_br) (.caseSum r C A B scrut leftBody rightBody)
  | roll {n : Nat} {γ : Usage} {P : PPolyDesc} {Pa arg : Term} :
      HasUsage n γ arg →
      HasUsage n γ (.roll P Pa arg)
  | indBox {n : Nat} {γ_s γ_n : Usage} {P : PPolyDesc} {Pa M step scrut : Term} :
      γ_s.length = n →
      HasUsage n (scaleVec .omega γ_s) step →
      HasUsage n γ_n scrut →
      HasUsage n (addVec (scaleVec .omega γ_s) γ_n) (.indBox P Pa M step scrut)
  | unfoldNu {n : Nat} {γ_c γ_s : Usage} {P : PPolyDesc} {Pa S coalg seed : Term} :
      γ_c.length = n →
      HasUsage n (scaleVec .omega γ_c) coalg →
      HasUsage n γ_s seed →
      HasUsage n (addVec (scaleVec .omega γ_c) γ_s) (.unfoldNu P Pa S coalg seed)
  | outNu {n : Nat} {γ : Usage} {P : PPolyDesc} {Pa t : Term} :
      HasUsage n γ t →
      HasUsage n γ (.outNu P Pa t)
  | iroll {n : Nat} {γ : Usage} {I : PPolyDesc} {D : IPolyDesc} {Pa idx arg : Term} :
      HasUsage n γ arg →
      HasUsage n γ (.iroll I D Pa idx arg)
  | indIBox {n : Nat} {γ_s γ_n : Usage} {I : PPolyDesc} {D : IPolyDesc}
      {Pa M step idx scrut : Term} :
      γ_s.length = n →
      HasUsage n (scaleVec .omega γ_s) step →
      HasUsage n γ_n scrut →
      HasUsage n (addVec (scaleVec .omega γ_s) γ_n) (.indIBox I D Pa M step idx scrut)
  | isectIntro {n : Nat} {γ : Usage} {A B w p : Term} :
      HasUsage n γ w →
      HasUsage n γ p →
      HasUsage n γ (.isectIntro A B w p)
  | isectBase {n : Nat} {γ : Usage} {m : Term} :
      HasUsage n γ m →
      HasUsage n γ (.isectBase m)
  | isectFiber {n : Nat} {γ : Usage} {m : Term} :
      HasUsage n γ m →
      HasUsage n γ (.isectFiber m)
  | ret {n : Nat} {γ : Usage} {e : Term} :
      HasUsage n γ e →
      HasUsage n γ (.ret e)
  | bindComp {n : Nat} {γ_m γ_k : Usage} {q : Grade} {m k : Term} :
      q ≠ .zero →
      HasUsage n γ_m m →
      HasUsage (n + 1) (q :: γ_k) k →
      HasUsage n (addVec (scaleVec q γ_m) γ_k) (.bindComp q m k)
  | fixComp {n : Nat} {γ : Usage} {A body : Term} :
      γ.length = n →
      HasUsage (n + 1) (.omega :: scaleVec .omega γ) body →
      HasUsage n (scaleVec .omega γ) (.fixComp A body)
  | subUsage {n : Nat} {γ' γ : Usage} {t : Term} :
      HasUsage n γ' t →
      SubUsage γ' γ →
      HasUsage n γ t

theorem hasUsage_length {n : Nat} {γ : Usage} {t : Term} (h : HasUsage n γ t) : γ.length = n := by
  induction h with
  | var _ => exact unitVec_length _ _ _
  | zeroForm _ => exact zeroVec_length _
  | lam _ ih => simp only [List.length_cons, Nat.succ.injEq] at ih; exact ih
  | appZero _ ih => exact ih
  | appPos _ _ _ ihf iha => exact (addVec_length (by simp [ihf, iha])).trans ihf
  | pairZero _ ih => exact ih
  | pairPos _ _ _ iha ihb => exact (addVec_length (by simp [iha, ihb])).trans (by simp [iha])
  | letPair _ _ _ ihs ihb =>
      simp only [List.length_cons, Nat.succ.injEq] at ihb
      exact (addVec_length (by simp [ihs, ihb])).trans (by simp [ihs])
  | eqElim _ ih | absurd _ ih | inl _ ih | inr _ ih | roll _ ih | outNu _ ih | iroll _ ih
  | isectBase _ ih | isectFiber _ ih | ret _ ih => exact ih
  | unitElim _ _ ihu ihb => exact (addVec_length (ihu.trans ihb.symm)).trans ihu
  | caseSum _ _ _ _ ihs ihl _ =>
      simp only [List.length_cons, Nat.succ.injEq] at ihl
      exact (addVec_length (by simp [ihs, ihl])).trans (by simp [ihs])
  | indBox hlen_s _ _ _ ihn | unfoldNu hlen_s _ _ _ ihn | indIBox hlen_s _ _ _ ihn =>
      exact (addVec_length (by simp [hlen_s, ihn])).trans (by simp [hlen_s])
  | isectIntro _ _ ihw _ => exact ihw
  | bindComp _ _ _ ihm ihk =>
      simp only [List.length_cons, Nat.succ.injEq] at ihk
      exact (addVec_length (by simp [ihm, ihk])).trans (by simp [ihm])
  | fixComp hlen _ _ => exact (scaleVec_length _ _).trans hlen
  | subUsage _ hsub ih => exact (subUsage_length hsub).symm.trans ih

/-- Every runtime QTT typing judgment `Γ ; γ ⊢^1 t : A` yields `HasUsage Γ.length γ t`. -/
theorem hasQType_to_usage {Γ : Ctx} {γ : Usage} {t A : Term}
    (ht : HasQType Γ γ t A) : HasUsage Γ.length γ t := by
  dsimp only [HasQType] at ht
  generalize hm : Mode.one = m at ht
  induction ht with
  | var hlk _ _ => subst hm; exact HasUsage.var (lookupCtx_some_lt hlk)
  | univ _ | pi _ _ | sigma _ _ | eqTy _ _ _ | refl _ _ | emptyTy | unitTy | star
  | sumTy _ _ | box _ _ | nuBox _ _ | ibox _ _ _ _ _ | isect _ _ | compTy _ =>
    exact HasUsage.zeroForm trivial
  | lam _ _ _ _ _ ihb =>
      subst hm
      have ihb' := ihb rfl
      simp only [Mode.toGrade, Grade.one_mul] at ihb'
      exact HasUsage.lam ihb'
  | @app _ Δ γ₁ γ₂ q _ _ _ _ hf ha ihf iha =>
      subst hm
      cases q with
      | zero =>
        have hlen₁ := hasQTypeM_length hf
        have hlen₂ := hasQTypeM_length ha
        have hvec : addVec γ₁ (scaleVec (Grade.mul Mode.one.toGrade .zero) γ₂) = γ₁ := by
          simp only [Mode.toGrade, Grade.mul, scaleVec_zero]
          rw [hlen₂, ← hlen₁]; exact addVec_zero
        rw [hvec]; exact HasUsage.appZero (ihf rfl)
      | one =>
        simp only [Mode.toGrade, Grade.one_mul]
        exact HasUsage.appPos (by decide) (ihf rfl) (iha rfl)
      | omega =>
        simp only [Mode.toGrade, Grade.one_mul]
        exact HasUsage.appPos (by decide) (ihf rfl) (iha rfl)
  | @pair _ Δ γ₁ γ₂ q _ _ _ _ _ _ _ _ ha hb _ _ iha ihb =>
      subst hm
      cases q with
      | zero =>
        have hlen₁ := hasQTypeM_length ha
        have hlen₂ := hasQTypeM_length hb
        have hvec : addVec (scaleVec (Grade.mul Mode.one.toGrade .zero) γ₁) γ₂ = γ₂ := by
          simp only [Mode.toGrade, Grade.mul, scaleVec_zero]
          rw [hlen₁, ← hlen₂]; exact zero_addVec
        rw [hvec]; exact HasUsage.pairZero (ihb rfl)
      | one =>
        simp only [Mode.toGrade, Grade.one_mul]
        exact HasUsage.pairPos (by decide) (iha rfl) (ihb rfl)
      | omega =>
        simp only [Mode.toGrade, Grade.one_mul]
        exact HasUsage.pairPos (by decide) (iha rfl) (ihb rfl)
  | letPair hr _ _ _ _ _ _ _ _ ihs ihb =>
      subst hm
      have ihb' := ihb rfl
      simp only [Mode.toGrade, Grade.one_mul] at ihb' ⊢
      exact HasUsage.letPair hr (ihs rfl) ihb'
  | eqElim _ _ _ _ _ _ _ _ ihr _ _ _ => subst hm; exact HasUsage.eqElim (ihr rfl)
  | absurd _ _ _ ihe => subst hm; exact HasUsage.absurd (ihe rfl)
  | unitElim _ _ _ _ ihu ihb => subst hm; exact HasUsage.unitElim (ihu rfl) (ihb rfl)
  | inl _ _ _ _ _ iha => subst hm; exact HasUsage.inl (iha rfl)
  | inr _ _ _ _ _ ihb => subst hm; exact HasUsage.inr (ihb rfl)
  | caseSum hr _ _ _ _ _ _ _ _ _ ihs ihl ihr =>
      subst hm
      have ihl' := ihl rfl
      have ihr' := ihr rfl
      simp only [Mode.toGrade, Grade.one_mul] at ihl' ihr' ⊢
      exact HasUsage.caseSum hr (ihs rfl) ihl' ihr'
  | roll _ _ _ iha => subst hm; exact HasUsage.roll (iha rfl)
  | outNu _ _ _ iht => subst hm; exact HasUsage.outNu (iht rfl)
  | iroll _ _ _ _ _ _ iha => subst hm; exact HasUsage.iroll (iha rfl)
  | unfoldNu hlen _ _ _ _ _ _ ihc ihs =>
      subst hm
      have ihc' := ihc rfl
      simp only [Mode.toGrade, Grade.one_mul] at ihc' ⊢
      exact HasUsage.unfoldNu hlen ihc' (ihs rfl)
  | indIBox hlen_s _ _ _ _ _ _ _ _ ihst _ ihs =>
      subst hm
      have ihst' := ihst rfl
      simp only [Mode.toGrade, Grade.one_mul] at ihst' ⊢
      exact HasUsage.indIBox hlen_s ihst' (ihs rfl)
  | indBox hlen_s _ _ _ _ _ _ ihst ihs =>
      subst hm
      have ihst' := ihst rfl
      simp only [Mode.toGrade, Grade.one_mul] at ihst' ⊢
      exact HasUsage.indBox hlen_s ihst' (ihs rfl)
  | isectIntro _ _ _ _ _ _ _ ihw ihp => subst hm; exact HasUsage.isectIntro (ihw rfl) (ihp rfl)
  | isectBase _ ihm => subst hm; exact HasUsage.isectBase (ihm rfl)
  | isectFiber _ ihm => subst hm; exact HasUsage.isectFiber (ihm rfl)
  | ret _ _ _ ihe => subst hm; exact HasUsage.ret (ihe rfl)
  | bindComp hq _ _ _ _ _ _ ihm ihk =>
      subst hm
      have ihk' := ihk rfl
      simp only [Mode.toGrade, Grade.one_mul] at ihk' ⊢
      exact HasUsage.bindComp hq (ihm rfl) ihk'
  | fixComp hlen _ _ _ ihb =>
      subst hm
      have ihb' := ihb rfl
      simp only [Mode.toGrade, Grade.one_mul] at ihb' ⊢
      exact HasUsage.fixComp hlen ihb'
  | subUsage _ hsub ih => exact HasUsage.subUsage (ih rfl) hsub
  | subType _ _ _ iht _ => exact iht hm

/-! ### Binder-Lifted Weakening on `HasUsage` -/

private theorem liftRenN_apply_lt (d : Nat) (ξ : Nat → Nat) {i : Nat} (hi : i < d) :
    liftRenN d ξ i = i := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (ih (Nat.lt_of_succ_lt_succ hi))

private theorem liftRenN_apply_ge (d : Nat) (ξ : Nat → Nat) {i : Nat} (hi : d ≤ i) :
    liftRenN d ξ i = ξ (i - d) + d := by
  induction d generalizing i with
  | zero => simp [liftRenN]
  | succ d ih =>
    cases i with
    | zero => omega
    | succ i =>
      have hge : d ≤ i := Nat.le_of_succ_le_succ hi
      have hsub : i + 1 - (d + 1) = i - d := by omega
      simp only [liftRenN, liftRen, ih hge, hsub]
      omega

private theorem addVec_comm_any (α β : Usage) : addVec α β = addVec β α := by
  induction α generalizing β with
  | nil => cases β <;> rfl
  | cons a as ih =>
    cases β with
    | nil => rfl
    | cons b bs => simp [addVec, Grade.add_comm, ih]

private theorem addVec_assoc_any (α β γ : Usage) :
    addVec (addVec α β) γ = addVec α (addVec β γ) := by
  induction α generalizing β γ with
  | nil => cases β <;> cases γ <;> rfl
  | cons a as ih =>
    cases β with
    | nil => cases γ <;> rfl
    | cons b bs =>
      cases γ with
      | nil => rfl
      | cons c cs => simp [addVec, Grade.add_assoc, ih]

private theorem scaleVec_addVec_any (q : Grade) (α β : Usage) :
    scaleVec q (addVec α β) = addVec (scaleVec q α) (scaleVec q β) := by
  induction α generalizing β with
  | nil =>
    cases β with
    | nil => rfl
    | cons b bs => simp [scaleVec, addVec]
  | cons a as ih =>
    cases β with
    | nil => simp [scaleVec, addVec]
    | cons b bs => simp [scaleVec, addVec, Grade.left_distrib, ih]

private theorem addVec_len_eq {n : Nat} {α β : Usage}
    (h₁ : α.length = n) (h₂ : β.length = n) :
    (addVec α β).length = n :=
  (addVec_length (h₁.trans h₂.symm)).trans h₁

private theorem addVec_insert_zeroVec (k : Nat) {α₁ α₂ β₁ β₂ : Usage}
    (h₁ : α₁.length = β₁.length) :
    addVec α₁ β₁ ++ zeroVec k ++ addVec α₂ β₂ =
      addVec (α₁ ++ zeroVec k ++ α₂) (β₁ ++ zeroVec k ++ β₂) := by
  have h1k : (α₁ ++ zeroVec k).length = (β₁ ++ zeroVec k).length := by simp [h₁]
  rw [addVec_append h1k, addVec_append h₁, addVec_zeroVec]

private theorem split_scale_addVec {d n k : Nat} {r : Grade} {α β γ₁ γ₂ : Usage}
    (hα : α.length = d + n) (hβ : β.length = d + n)
    (hγ : addVec (scaleVec r α) β = γ₁ ++ γ₂) (hlen₁ : γ₁.length = d) :
    ∃ α₁ α₂ β₁ β₂ : Usage,
      α = α₁ ++ α₂ ∧ β = β₁ ++ β₂ ∧
      α₁.length = d ∧ β₁.length = d ∧ α₂.length = n ∧ β₂.length = n ∧
      γ₁ ++ zeroVec k ++ γ₂ =
        addVec (scaleVec r (α₁ ++ zeroVec k ++ α₂)) (β₁ ++ zeroVec k ++ β₂) := by
  obtain ⟨α₁, α₂, rfl, hα₁, hα₂⟩ := splitUsageAt hα
  obtain ⟨β₁, β₂, rfl, hβ₁, hβ₂⟩ := splitUsageAt hβ
  have happ : addVec (scaleVec r (α₁ ++ α₂)) (β₁ ++ β₂) =
      addVec (scaleVec r α₁) β₁ ++ addVec (scaleVec r α₂) β₂ := by
    rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
  obtain ⟨rfl, rfl⟩ := append_inj_exact
    ((addVec_length (by simp [hα₁, hβ₁])).trans ((scaleVec_length _ _).trans (hα₁.trans hlen₁.symm)))
    (happ.symm.trans hγ)
  refine ⟨α₁, α₂, β₁, β₂, rfl, rfl, hα₁, hβ₁, hα₂, hβ₂, ?_⟩
  rw [scaleVec_append, scaleVec_append, scaleVec_zeroVec]
  exact addVec_insert_zeroVec k (by simp [hα₁, hβ₁])

private theorem hasUsage_length_tail {n : Nat} {g : Grade} {γ : Usage} {t : Term}
    (h : HasUsage (n + 1) (g :: γ) t) : γ.length = n := by
  have := hasUsage_length h; simp only [List.length_cons, Nat.succ.injEq] at this; exact this

/-- Unified weakening for `HasUsage`: inserting `k` zero-usage heap slots at binder depth `d`
weakens `γ₁ ++ γ₂` to `γ₁ ++ zeroVec k ++ γ₂` under `rename (liftRenN d (· + k))`. -/
theorem hasUsage_liftRen_add {m : Nat} {γ : Usage} {t : Term}
    (ht : HasUsage m γ t) :
    ∀ (d n : Nat) (γ₁ γ₂ : Usage) (k : Nat),
      m = d + n →
      γ = γ₁ ++ γ₂ →
      γ₁.length = d →
      HasUsage (d + (k + n)) (γ₁ ++ zeroVec k ++ γ₂)
        (rename (liftRenN d (· + k)) t) := by
  induction ht with
  | @var _ idx hlt =>
    intro d n γ₁ γ₂ k hm hγ hlen₁; subst hm
    by_cases hi : idx < d
    · obtain ⟨rfl, rfl⟩ := append_inj_exact ((unitVec_length _ _ _).trans hlen₁.symm)
        ((unitVec_append_lt hi .one).symm.trans hγ)
      simp only [rename, liftRenN_apply_lt d _ hi]
      rw [List.append_assoc, ← zeroVec_append, ← unitVec_append_lt hi .one]
      exact HasUsage.var (by omega)
    · have hge : d ≤ idx := Nat.le_of_not_lt hi
      obtain ⟨rfl, rfl⟩ := append_inj_exact ((zeroVec_length _).trans hlen₁.symm)
        ((unitVec_append_ge hge .one).symm.trans hγ)
      simp only [rename, liftRenN_apply_ge d _ hge]
      have hidx : idx - d + k + d = idx + k := by omega
      have huv : zeroVec d ++ zeroVec k ++ unitVec n (idx - d) .one =
          unitVec (d + (k + n)) (idx + k) .one := by
        rw [← zeroVec_append, unitVec_append_ge (by omega : d ≤ idx + k),
          show idx + k - d = k + (idx - d) by omega,
          unitVec_append_ge (Nat.le_add_right k (idx - d)), Nat.add_sub_cancel_left,
          zeroVec_append, List.append_assoc]
      rw [hidx, huv]; exact HasUsage.var (by omega)
  | @zeroForm _ tm hzf =>
    intro d n γ₁ γ₂ k hm hγ hlen₁; subst hm
    obtain ⟨rfl, rfl⟩ := append_inj_exact ((zeroVec_length _).trans hlen₁.symm)
      ((zeroVec_append d n).symm.trans hγ)
    rw [show zeroVec d ++ zeroVec k ++ zeroVec n = zeroVec (d + (k + n)) by simp [zeroVec_append]]
    cases tm <;> first | exact HasUsage.zeroForm trivial | cases hzf
  | @lam _ _ q _ _ _ ihb =>
    intro d n γ₁ γ₂ k hm hγ hlen₁; subst hm; subst hγ
    have hb' := ihb (d + 1) n (q :: γ₁) γ₂ k (by omega) rfl (by simp [hlen₁])
    rw [show (d + 1) + (k + n) = (d + (k + n)) + 1 by omega] at hb'
    exact HasUsage.lam hb'
  | @appPos _ _ _ q _ _ hq hf ha ihf iha =>
    intro d n γ₁ γ₂ k hm hγ hlen₁; subst hm
    have hγ' : addVec (scaleVec q _) _ = γ₁ ++ γ₂ := (addVec_comm_any _ _).trans hγ
    obtain ⟨β₁, β₂, α₁, α₂, rfl, rfl, hβ₁, hα₁, _, _, hvec⟩ :=
      split_scale_addVec (k := k) (hasUsage_length ha) (hasUsage_length hf) hγ' hlen₁
    rw [hvec, addVec_comm_any]
    exact HasUsage.appPos hq (ihf d n α₁ α₂ k rfl rfl hα₁) (iha d n β₁ β₂ k rfl rfl hβ₁)
  | @pairPos _ _ _ q _ _ _ _ hq ha hb iha ihb =>
    intro d n γ₁ γ₂ k hm hγ hlen₁; subst hm
    obtain ⟨α₁, α₂, β₁, β₂, rfl, rfl, hα₁, hβ₁, _, _, hvec⟩ :=
      split_scale_addVec (k := k) (hasUsage_length ha) (hasUsage_length hb) hγ hlen₁
    rw [hvec]
    exact HasUsage.pairPos hq (iha d n α₁ α₂ k rfl rfl hα₁) (ihb d n β₁ β₂ k rfl rfl hβ₁)
  | @letPair _ _ γ_b q r _ _ _ hr hs hbody ihs ihb =>
    intro d n γ₁ γ₂ k hm hγ hlen₁; subst hm
    have hblen' : γ_b.length = d + n := by
      have := hasUsage_length hbody; simp only [List.length_cons, Nat.succ.injEq] at this; exact this
    obtain ⟨α₁, α₂, β₁, β₂, rfl, rfl, hα₁, hβ₁, _, _, hvec⟩ :=
      split_scale_addVec (k := k) (hasUsage_length hs) hblen' hγ hlen₁
    have hb' := ihb (d + 2) n (r :: Grade.mul r q :: β₁) β₂ k (by omega) rfl (by simp [hβ₁])
    rw [show (d + 2) + (k + n) = (d + (k + n)) + 2 by omega] at hb'
    rw [hvec]
    exact HasUsage.letPair hr (ihs d n α₁ α₂ k rfl rfl hα₁) hb'
  | @unitElim _ γ_u γ_b _ _ _ hu hb ihu ihb =>
    intro d n γ₁ γ₂ k hm hγ hlen₁; subst hm
    have hγ' : addVec (scaleVec .one γ_u) γ_b = γ₁ ++ γ₂ := by simpa [scaleVec_one] using hγ
    obtain ⟨α₁, α₂, β₁, β₂, rfl, rfl, hα₁, hβ₁, _, _, hvec⟩ :=
      split_scale_addVec (k := k) (hasUsage_length hu) (hasUsage_length hb) hγ' hlen₁
    rw [hvec, scaleVec_one]
    exact HasUsage.unitElim (ihu d n α₁ α₂ k rfl rfl hα₁) (ihb d n β₁ β₂ k rfl rfl hβ₁)
  | @caseSum _ _ _ r _ _ _ _ _ _ hr hs hl _ ihs ihl ihr =>
    intro d n γ₁ γ₂ k hm hγ hlen₁; subst hm
    obtain ⟨α₁, α₂, β₁, β₂, rfl, rfl, hα₁, hβ₁, _, _, hvec⟩ :=
      split_scale_addVec (k := k) (hasUsage_length hs) (hasUsage_length_tail hl) hγ hlen₁
    have hl' := ihl (d + 1) n (r :: β₁) β₂ k (by omega) rfl (by simp [hβ₁])
    have hr' := ihr (d + 1) n (r :: β₁) β₂ k (by omega) rfl (by simp [hβ₁])
    rw [show (d + 1) + (k + n) = (d + (k + n)) + 1 by omega] at hl' hr'
    rw [hvec]
    exact HasUsage.caseSum hr (ihs d n α₁ α₂ k rfl rfl hα₁) hl' hr'
  | @indBox _ _ _ _ _ _ _ _ hlen_s _ hs ihst ihs =>
    intro d n γ₁ γ₂ k hm hγ hlen₁; subst hm
    obtain ⟨σ₁, σ₂, ν₁, ν₂, rfl, rfl, hσ₁, hν₁, hσ₂, _, hvec⟩ :=
      split_scale_addVec (k := k) hlen_s (hasUsage_length hs) hγ hlen₁
    have hst' := ihst d n (scaleVec .omega σ₁) (scaleVec .omega σ₂) k rfl
      (scaleVec_append .omega σ₁ σ₂) (by simp [hσ₁])
    rw [show scaleVec .omega σ₁ ++ zeroVec k ++ scaleVec .omega σ₂ =
        scaleVec .omega (σ₁ ++ zeroVec k ++ σ₂) by
      rw [scaleVec_append, scaleVec_append, scaleVec_zeroVec]] at hst'
    rw [hvec]
    exact HasUsage.indBox (by simp [hσ₁, hσ₂]) hst' (ihs d n ν₁ ν₂ k rfl rfl hν₁)
  | @unfoldNu _ _ _ _ _ _ _ _ hlen_s _ hs ihst ihs =>
    intro d n γ₁ γ₂ k hm hγ hlen₁; subst hm
    obtain ⟨σ₁, σ₂, ν₁, ν₂, rfl, rfl, hσ₁, hν₁, hσ₂, _, hvec⟩ :=
      split_scale_addVec (k := k) hlen_s (hasUsage_length hs) hγ hlen₁
    have hst' := ihst d n (scaleVec .omega σ₁) (scaleVec .omega σ₂) k rfl
      (scaleVec_append .omega σ₁ σ₂) (by simp [hσ₁])
    rw [show scaleVec .omega σ₁ ++ zeroVec k ++ scaleVec .omega σ₂ =
        scaleVec .omega (σ₁ ++ zeroVec k ++ σ₂) by
      rw [scaleVec_append, scaleVec_append, scaleVec_zeroVec]] at hst'
    rw [hvec]
    exact HasUsage.unfoldNu (by simp [hσ₁, hσ₂]) hst' (ihs d n ν₁ ν₂ k rfl rfl hν₁)
  | @indIBox _ _ _ _ _ _ _ _ _ _ hlen_s _ hs ihst ihs =>
    intro d n γ₁ γ₂ k hm hγ hlen₁; subst hm
    obtain ⟨σ₁, σ₂, ν₁, ν₂, rfl, rfl, hσ₁, hν₁, hσ₂, _, hvec⟩ :=
      split_scale_addVec (k := k) hlen_s (hasUsage_length hs) hγ hlen₁
    have hst' := ihst d n (scaleVec .omega σ₁) (scaleVec .omega σ₂) k rfl
      (scaleVec_append .omega σ₁ σ₂) (by simp [hσ₁])
    rw [show scaleVec .omega σ₁ ++ zeroVec k ++ scaleVec .omega σ₂ =
        scaleVec .omega (σ₁ ++ zeroVec k ++ σ₂) by
      rw [scaleVec_append, scaleVec_append, scaleVec_zeroVec]] at hst'
    rw [hvec]
    exact HasUsage.indIBox (by simp [hσ₁, hσ₂]) hst' (ihs d n ν₁ ν₂ k rfl rfl hν₁)
  | @bindComp _ _ _ q _ _ hq hm_u hk_u ihm ihk =>
    intro d n γ₁ γ₂ k hm hγ hlen₁; subst hm
    obtain ⟨α₁, α₂, β₁, β₂, rfl, rfl, hα₁, hβ₁, _, _, hvec⟩ :=
      split_scale_addVec (k := k) (hasUsage_length hm_u) (hasUsage_length_tail hk_u) hγ hlen₁
    have hk' := ihk (d + 1) n (q :: β₁) β₂ k (by omega) rfl (by simp [hβ₁])
    rw [show (d + 1) + (k + n) = (d + (k + n)) + 1 by omega] at hk'
    rw [hvec]
    exact HasUsage.bindComp hq (ihm d n α₁ α₂ k rfl rfl hα₁) hk'
  | @fixComp _ γ₀ _ _ hlen _ ihb =>
    intro d n γ₁ γ₂ k hm hγ hlen₁; subst hm
    obtain ⟨δ₁, δ₂, rfl, hδ₁, hδ₂⟩ := splitUsageAt hlen
    obtain ⟨rfl, rfl⟩ := append_inj_exact
      ((scaleVec_length .omega δ₁).trans (hδ₁.trans hlen₁.symm))
      ((scaleVec_append .omega δ₁ δ₂).symm.trans hγ)
    have hb' := ihb (d + 1) n (.omega :: scaleVec .omega δ₁) (scaleVec .omega δ₂) k (by omega)
      (congrArg (.omega :: ·) (scaleVec_append .omega δ₁ δ₂)) (by simp [hδ₁])
    rw [show (d + 1) + (k + n) = (d + (k + n)) + 1 by omega] at hb'
    simp only [List.cons_append] at hb'
    have hout : scaleVec .omega δ₁ ++ zeroVec k ++ scaleVec .omega δ₂ =
        scaleVec .omega (δ₁ ++ zeroVec k ++ δ₂) := by
      rw [scaleVec_append, scaleVec_append, scaleVec_zeroVec]
    rw [hout] at hb' ⊢
    exact HasUsage.fixComp (by simp [hδ₁, hδ₂]) hb'
  | subUsage _ hsub ih =>
    intro d n γ₁ γ₂ k hm hγ hlen₁; subst hγ
    obtain ⟨β₁, β₂, rfl, hsub₁, hsub₂⟩ := subUsage_split hsub
    exact HasUsage.subUsage
      (ih d n β₁ β₂ k hm rfl ((subUsage_length hsub₁).trans hlen₁))
      (subUsage_append (subUsage_append hsub₁ (subUsage_refl (zeroVec k))) hsub₂)
  | isectIntro _ _ ihw ihp =>
    intro d n γ₁ γ₂ k hm hγ hlen₁
    exact HasUsage.isectIntro (ihw d n γ₁ γ₂ k hm hγ hlen₁) (ihp d n γ₁ γ₂ k hm hγ hlen₁)
  | appZero _ ih | pairZero _ ih | eqElim _ ih | absurd _ ih | inl _ ih | inr _ ih
  | roll _ ih | outNu _ ih | iroll _ ih | isectBase _ ih | isectFiber _ ih | ret _ ih =>
    intro d n γ₁ γ₂ k hm hγ hlen₁
    constructor!; exact ih d n γ₁ γ₂ k hm hγ hlen₁

theorem hasUsage_weaken_prefix {n : Nat} {γ : Usage} {t : Term}
    (k : Nat) (ht : HasUsage n γ t) :
    HasUsage (k + n) (zeroVec k ++ γ) (rename (· + k) t) := by
  simpa [Nat.zero_add, liftRenN] using
    hasUsage_liftRen_add ht 0 n [] γ k (Nat.zero_add n).symm rfl rfl

theorem hasUsage_weaken_lift1 {n : Nat} {q : Grade} {γ : Usage} {t : Term}
    (k : Nat) (ht : HasUsage (n + 1) (q :: γ) t) :
    HasUsage ((k + n) + 1) (q :: (zeroVec k ++ γ)) (rename (liftRen (· + k)) t) := by
  have h := hasUsage_liftRen_add ht 1 n [q] γ k (by omega) rfl rfl
  have hadd : 1 + (k + n) = (k + n) + 1 := by omega
  rw [hadd] at h; exact h

theorem hasUsage_weaken_lift2 {n : Nat} {q₀ q₁ : Grade} {γ : Usage} {t : Term}
    (k : Nat) (ht : HasUsage (n + 2) (q₀ :: q₁ :: γ) t) :
    HasUsage ((k + n) + 2) (q₀ :: q₁ :: (zeroVec k ++ γ))
      (rename (liftRen (liftRen (· + k))) t) := by
  have h := hasUsage_liftRen_add ht 2 n [q₀, q₁] γ k (by omega) rfl rfl
  have hadd : 2 + (k + n) = (k + n) + 2 := by omega
  rw [hadd] at h; exact h

theorem liftAllPoly_usage (Q : PPolyDesc) (Pa X M : Term) {n : Nat} {γ_f γ_v : Usage} {f v : Term}
    (hlen_f : γ_f.length = n)
    (hf : HasUsage n (scaleVec .omega γ_f) f)
    (hv : HasUsage n γ_v v) :
    HasUsage n (addVec (scaleVec .omega γ_f) γ_v) (liftAllPoly Q Pa X M f v) := by
  induction Q generalizing n γ_f γ_v Pa X M f v with
  | void =>
    dsimp only [liftAllPoly]
    have hz : SubUsage (zeroVec γ_v.length) (scaleVec .omega γ_f) := by
      rw [hasUsage_length hv, ← hlen_f]; exact zeroVec_subUsage_omega_scale γ_f
    exact HasUsage.subUsage hv (subUsage_addVec_of_zero_sub hz)
  | param =>
    dsimp only [liftAllPoly]
    have hz : SubUsage (zeroVec γ_v.length) (scaleVec .omega γ_f) := by
      rw [hasUsage_length hv, ← hlen_f]; exact zeroVec_subUsage_omega_scale γ_f
    exact HasUsage.subUsage (HasUsage.isectIntro hv (HasUsage.pairZero hv))
      (subUsage_addVec_of_zero_sub hz)
  | unit =>
    dsimp only [liftAllPoly]
    have hz : SubUsage (zeroVec γ_v.length) (scaleVec .omega γ_f) := by
      rw [hasUsage_length hv, ← hlen_f]; exact zeroVec_subUsage_omega_scale γ_f
    apply HasUsage.subUsage _ (subUsage_addVec_of_zero_sub hz)
    have hadd0 : γ_v = addVec γ_v (zeroVec n) := by
      rw [← hasUsage_length hv]; exact addVec_zero.symm
    rw [hadd0]
    exact HasUsage.unitElim hv (HasUsage.pairZero (HasUsage.zeroForm trivial))
  | recVar =>
    dsimp only [liftAllPoly]
    have ha := HasUsage.appPos (by decide : Grade.one ≠ .zero) hf hv
    simpa [scaleVec_one] using ha
  | sum Q₁ Q₂ ih₁ ih₂ =>
    dsimp only [liftAllPoly]
    have hf1 : HasUsage (n + 1) (scaleVec .omega (.zero :: γ_f)) (rename (· + 1) f) := by
      have hw := hasUsage_weaken_prefix 1 hf
      have hadd : 1 + n = n + 1 := by omega
      rw [hadd] at hw
      simpa [zeroVec, scaleVec] using hw
    have hv0 : HasUsage (n + 1) (.one :: zeroVec n) (.var 0) := by
      simpa [unitVec] using HasUsage.var (n := n + 1) (i := 0) (by omega)
    have hvec1 : addVec (scaleVec .omega (.zero :: γ_f)) (.one :: zeroVec n) =
        .one :: scaleVec .omega γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 1; rw [← hlen_f, ← scaleVec_length .omega γ_f]; exact addVec_zero
    have hl1 := ih₁ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (by simp [hlen_f]) hf1 hv0
    have hr1 := ih₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (by simp [hlen_f]) hf1 hv0
    rw [hvec1] at hl1 hr1
    rw [addVec_comm (by simp [hasUsage_length hv, hlen_f]), ← scaleVec_one γ_v]
    exact HasUsage.caseSum (by decide : Grade.one ≠ .zero) hv
      (HasUsage.inl (HasUsage.pairZero (HasUsage.pairZero hl1)))
      (HasUsage.inr (HasUsage.pairZero (HasUsage.pairZero hr1)))
  | prod Q₁ Q₂ ih₁ ih₂ =>
    dsimp only [liftAllPoly]
    have hf2 : HasUsage (n + 2) (scaleVec .omega (.zero :: .zero :: γ_f)) (rename (· + 2) f) := by
      have hw := hasUsage_weaken_prefix 2 hf
      have hadd : 2 + n = n + 2 := by omega
      rw [hadd] at hw
      simpa [zeroVec, scaleVec] using hw
    have hv1 : HasUsage (n + 2) (.zero :: .one :: zeroVec n) (.var 1) := by
      simpa [unitVec] using HasUsage.var (n := n + 2) (i := 1) (by omega)
    have hv0 : HasUsage (n + 2) (.one :: .zero :: zeroVec n) (.var 0) := by
      simpa [unitVec, zeroVec] using HasUsage.var (n := n + 2) (i := 0) (by omega)
    have hl1 := ih₁ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (by simp [hlen_f]) hf2 hv1
    have hl2 := ih₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (by simp [hlen_f]) hf2 hv0
    have hm1 : addVec (scaleVec .omega (.zero :: .zero :: γ_f)) (.zero :: .one :: zeroVec n) =
        .zero :: .one :: scaleVec .omega γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 2; rw [← hlen_f, ← scaleVec_length .omega γ_f]; exact addVec_zero
    have hm2 : addVec (scaleVec .omega (.zero :: .zero :: γ_f)) (.one :: .zero :: zeroVec n) =
        .one :: .zero :: scaleVec .omega γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 2; rw [← hlen_f, ← scaleVec_length .omega γ_f]; exact addVec_zero
    rw [hm1] at hl1; rw [hm2] at hl2
    rw [addVec_comm (by simp [hasUsage_length hv, hlen_f]), ← scaleVec_one γ_v]
    refine HasUsage.letPair (by decide : Grade.one ≠ .zero) hv ?_
    apply HasUsage.pairZero
    apply HasUsage.pairZero
    apply HasUsage.pairZero
    have hpvec : Grade.one :: Grade.mul .one .one :: scaleVec .omega γ_f =
        addVec (scaleVec .one (.zero :: .one :: scaleVec .omega γ_f))
          (.one :: .zero :: scaleVec .omega γ_f) := by
      simp [scaleVec, addVec, omega_addVec_idem]
    rw [hpvec]
    exact HasUsage.pairPos (by decide : Grade.one ≠ .zero) hl1 hl2

theorem mapPoly_usage (Q : PPolyDesc) (Pa X Y : Term) {n : Nat} {γ_f γ_v : Usage} {f v : Term}
    (hlen_f : γ_f.length = n)
    (hf : HasUsage n (scaleVec .omega γ_f) f)
    (hv : HasUsage n γ_v v) :
    HasUsage n (addVec (scaleVec .omega γ_f) γ_v) (mapPoly Q Pa X Y f v) := by
  induction Q generalizing n γ_f γ_v Pa X Y f v with
  | void =>
    dsimp only [mapPoly]
    have hz : SubUsage (zeroVec γ_v.length) (scaleVec .omega γ_f) := by
      rw [hasUsage_length hv, ← hlen_f]; exact zeroVec_subUsage_omega_scale γ_f
    exact HasUsage.subUsage hv (subUsage_addVec_of_zero_sub hz)
  | unit | param =>
    dsimp only [mapPoly]
    have hz : SubUsage (zeroVec γ_v.length) (scaleVec .omega γ_f) := by
      rw [hasUsage_length hv, ← hlen_f]; exact zeroVec_subUsage_omega_scale γ_f
    exact HasUsage.subUsage hv (subUsage_addVec_of_zero_sub hz)
  | recVar =>
    dsimp only [mapPoly]
    have ha := HasUsage.appPos (by decide : Grade.one ≠ .zero) hf hv
    simpa [scaleVec_one] using ha
  | sum Q₁ Q₂ ih₁ ih₂ =>
    dsimp only [mapPoly]
    have hf1 : HasUsage (n + 1) (scaleVec .omega (.zero :: γ_f)) (rename (· + 1) f) := by
      have hw := hasUsage_weaken_prefix 1 hf
      have hadd : 1 + n = n + 1 := by omega
      rw [hadd] at hw
      simpa [zeroVec, scaleVec] using hw
    have hv0 : HasUsage (n + 1) (.one :: zeroVec n) (.var 0) := by
      simpa [unitVec] using HasUsage.var (n := n + 1) (i := 0) (by omega)
    have hvec1 : addVec (scaleVec .omega (.zero :: γ_f)) (.one :: zeroVec n) =
        .one :: scaleVec .omega γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 1; rw [← hlen_f, ← scaleVec_length .omega γ_f]; exact addVec_zero
    have hl1 := ih₁ (rename (· + 1) Pa) (rename (· + 1) X) (rename (· + 1) Y) (by simp [hlen_f]) hf1 hv0
    have hr1 := ih₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (· + 1) Y) (by simp [hlen_f]) hf1 hv0
    rw [hvec1] at hl1 hr1
    rw [addVec_comm (by simp [hasUsage_length hv, hlen_f]), ← scaleVec_one γ_v]
    exact HasUsage.caseSum (by decide : Grade.one ≠ .zero) hv
      (HasUsage.inl hl1)
      (HasUsage.inr hr1)
  | prod Q₁ Q₂ ih₁ ih₂ =>
    dsimp only [mapPoly]
    have hf2 : HasUsage (n + 2) (scaleVec .omega (.zero :: .zero :: γ_f)) (rename (· + 2) f) := by
      have hw := hasUsage_weaken_prefix 2 hf
      have hadd : 2 + n = n + 2 := by omega
      rw [hadd] at hw
      simpa [zeroVec, scaleVec] using hw
    have hv1 : HasUsage (n + 2) (.zero :: .one :: zeroVec n) (.var 1) := by
      simpa [unitVec] using HasUsage.var (n := n + 2) (i := 1) (by omega)
    have hv0 : HasUsage (n + 2) (.one :: .zero :: zeroVec n) (.var 0) := by
      simpa [unitVec, zeroVec] using HasUsage.var (n := n + 2) (i := 0) (by omega)
    have hl1 := ih₁ (rename (· + 2) Pa) (rename (· + 2) X) (rename (· + 2) Y) (by simp [hlen_f]) hf2 hv1
    have hl2 := ih₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (· + 2) Y) (by simp [hlen_f]) hf2 hv0
    have hm1 : addVec (scaleVec .omega (.zero :: .zero :: γ_f)) (.zero :: .one :: zeroVec n) =
        .zero :: .one :: scaleVec .omega γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 2; rw [← hlen_f, ← scaleVec_length .omega γ_f]; exact addVec_zero
    have hm2 : addVec (scaleVec .omega (.zero :: .zero :: γ_f)) (.one :: .zero :: zeroVec n) =
        .one :: .zero :: scaleVec .omega γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 2; rw [← hlen_f, ← scaleVec_length .omega γ_f]; exact addVec_zero
    rw [hm1] at hl1; rw [hm2] at hl2
    rw [addVec_comm (by simp [hasUsage_length hv, hlen_f]), ← scaleVec_one γ_v]
    refine HasUsage.letPair (by decide : Grade.one ≠ .zero) hv ?_
    have hpvec : Grade.one :: Grade.mul .one .one :: scaleVec .omega γ_f =
        addVec (scaleVec .one (.zero :: .one :: scaleVec .omega γ_f))
          (.one :: .zero :: scaleVec .omega γ_f) := by
      simp [scaleVec, addVec, omega_addVec_idem]
    rw [hpvec]
    exact HasUsage.pairPos (by decide : Grade.one ≠ .zero) hl1 hl2


theorem liftAllIPoly_usage (I : PPolyDesc) (D_root D : IPolyDesc) (Pa : Term) (env : List Term) (M : Term)
    {n : Nat} {γ_f γ_v : Usage} {f v : Term}
    (hlen_f : γ_f.length = n)
    (hf : HasUsage n (scaleVec .omega γ_f) f)
    (hv : HasUsage n γ_v v) :
    HasUsage n (addVec (scaleVec .omega γ_f) γ_v) (liftAllIPoly I D_root D Pa env M f v) := by
  induction D generalizing n γ_f γ_v Pa env M f v with
  | void =>
    dsimp only [liftAllIPoly]
    have hz : SubUsage (zeroVec γ_v.length) (scaleVec .omega γ_f) := by
      rw [hasUsage_length hv, ← hlen_f]; exact zeroVec_subUsage_omega_scale γ_f
    exact HasUsage.subUsage hv (subUsage_addVec_of_zero_sub hz)
  | constBox Q | param =>
    dsimp only [liftAllIPoly]
    have hz : SubUsage (zeroVec γ_v.length) (scaleVec .omega γ_f) := by
      rw [hasUsage_length hv, ← hlen_f]; exact zeroVec_subUsage_omega_scale γ_f
    exact HasUsage.subUsage (HasUsage.isectIntro hv (HasUsage.pairZero hv))
      (subUsage_addVec_of_zero_sub hz)
  | unit =>
    dsimp only [liftAllIPoly]
    have hz : SubUsage (zeroVec γ_v.length) (scaleVec .omega γ_f) := by
      rw [hasUsage_length hv, ← hlen_f]; exact zeroVec_subUsage_omega_scale γ_f
    apply HasUsage.subUsage _ (subUsage_addVec_of_zero_sub hz)
    have hadd0 : γ_v = addVec γ_v (zeroVec n) := by
      rw [← hasUsage_length hv]; exact addVec_zero.symm
    rw [hadd0]
    exact HasUsage.unitElim hv (HasUsage.pairZero (HasUsage.zeroForm trivial))
  | recVar idx =>
    dsimp only [liftAllIPoly]
    have ha := HasUsage.appPos (by decide : Grade.one ≠ .zero) (HasUsage.appZero (a := evalPolyValExpr env I idx) hf) hv
    simpa [scaleVec_one] using ha
  | existsIdx P_k D ih =>
    dsimp only [liftAllIPoly]
    have hf2 : HasUsage (n + 2) (scaleVec .omega (.zero :: .zero :: γ_f)) (rename (· + 2) f) := by
      have hw := hasUsage_weaken_prefix 2 hf
      have hadd : 2 + n = n + 2 := by omega
      rw [hadd] at hw
      simpa [zeroVec, scaleVec] using hw
    have hv0 : HasUsage (n + 2) (.one :: .zero :: zeroVec n) (.var 0) := by
      simpa [unitVec, zeroVec] using HasUsage.var (n := n + 2) (i := 0) (by omega)
    have hm2 : addVec (scaleVec .omega (.zero :: .zero :: γ_f)) (.one :: .zero :: zeroVec n) =
        .one :: .zero :: scaleVec .omega γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 2; rw [← hlen_f, ← scaleVec_length .omega γ_f]; exact addVec_zero
    rw [addVec_comm (by simp [hasUsage_length hv, hlen_f]), ← scaleVec_one γ_v]
    refine HasUsage.letPair (by decide : Grade.one ≠ .zero) hv ?_
    apply HasUsage.pairZero
    apply HasUsage.pairZero
    apply HasUsage.pairZero
    have hl := ih (rename (· + 2) Pa) (.var 1 :: shiftEnv 2 env) (rename (liftRen (liftRen (· + 2))) M) (by simp [hlen_f]) hf2 hv0
    rw [hm2] at hl
    exact hl
  | guardEq lhs rhs D ih =>
    dsimp only [liftAllIPoly]
    have hf2 : HasUsage (n + 2) (scaleVec .omega (.zero :: .zero :: γ_f)) (rename (· + 2) f) := by
      have hw := hasUsage_weaken_prefix 2 hf
      have hadd : 2 + n = n + 2 := by omega
      rw [hadd] at hw
      simpa [zeroVec, scaleVec] using hw
    have hv0 : HasUsage (n + 2) (.one :: .zero :: zeroVec n) (.var 0) := by
      simpa [unitVec, zeroVec] using HasUsage.var (n := n + 2) (i := 0) (by omega)
    have hm2 : addVec (scaleVec .omega (.zero :: .zero :: γ_f)) (.one :: .zero :: zeroVec n) =
        .one :: .zero :: scaleVec .omega γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 2; rw [← hlen_f, ← scaleVec_length .omega γ_f]; exact addVec_zero
    rw [addVec_comm (by simp [hasUsage_length hv, hlen_f]), ← scaleVec_one γ_v]
    refine HasUsage.letPair (by decide : Grade.one ≠ .zero) hv ?_
    apply HasUsage.pairZero
    apply HasUsage.pairZero
    apply HasUsage.pairZero
    have hl := ih (rename (· + 2) Pa) (shiftEnv 2 env) (rename (liftRen (liftRen (· + 2))) M) (by simp [hlen_f]) hf2 hv0
    rw [hm2] at hl
    exact hl
  | sum D₁ D₂ ih₁ ih₂ =>
    dsimp only [liftAllIPoly]
    have hf1 : HasUsage (n + 1) (scaleVec .omega (.zero :: γ_f)) (rename (· + 1) f) := by
      have hw := hasUsage_weaken_prefix 1 hf
      have hadd : 1 + n = n + 1 := by omega
      rw [hadd] at hw
      simpa [zeroVec, scaleVec] using hw
    have hv0 : HasUsage (n + 1) (.one :: zeroVec n) (.var 0) := by
      simpa [unitVec] using HasUsage.var (n := n + 1) (i := 0) (by omega)
    have hvec1 : addVec (scaleVec .omega (.zero :: γ_f)) (.one :: zeroVec n) =
        .one :: scaleVec .omega γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 1; rw [← hlen_f, ← scaleVec_length .omega γ_f]; exact addVec_zero
    have hl1 := ih₁ (rename (· + 1) Pa) (shiftEnv 1 env) (rename (liftRen (liftRen (· + 1))) M) (by simp [hlen_f]) hf1 hv0
    have hr1 := ih₂ (rename (· + 1) Pa) (shiftEnv 1 env) (rename (liftRen (liftRen (· + 1))) M) (by simp [hlen_f]) hf1 hv0
    rw [hvec1] at hl1 hr1
    rw [addVec_comm (by simp [hasUsage_length hv, hlen_f]), ← scaleVec_one γ_v]
    exact HasUsage.caseSum (by decide : Grade.one ≠ .zero) hv
      (HasUsage.inl (HasUsage.pairZero (HasUsage.pairZero hl1)))
      (HasUsage.inr (HasUsage.pairZero (HasUsage.pairZero hr1)))
  | prod D₁ D₂ ih₁ ih₂ =>
    dsimp only [liftAllIPoly]
    have hf2 : HasUsage (n + 2) (scaleVec .omega (.zero :: .zero :: γ_f)) (rename (· + 2) f) := by
      have hw := hasUsage_weaken_prefix 2 hf
      have hadd : 2 + n = n + 2 := by omega
      rw [hadd] at hw
      simpa [zeroVec, scaleVec] using hw
    have hv1 : HasUsage (n + 2) (.zero :: .one :: zeroVec n) (.var 1) := by
      simpa [unitVec] using HasUsage.var (n := n + 2) (i := 1) (by omega)
    have hv0 : HasUsage (n + 2) (.one :: .zero :: zeroVec n) (.var 0) := by
      simpa [unitVec, zeroVec] using HasUsage.var (n := n + 2) (i := 0) (by omega)
    have hl1 := ih₁ (rename (· + 2) Pa) (shiftEnv 2 env) (rename (liftRen (liftRen (· + 2))) M) (by simp [hlen_f]) hf2 hv1
    have hl2 := ih₂ (rename (· + 2) Pa) (shiftEnv 2 env) (rename (liftRen (liftRen (· + 2))) M) (by simp [hlen_f]) hf2 hv0
    have hm1 : addVec (scaleVec .omega (.zero :: .zero :: γ_f)) (.zero :: .one :: zeroVec n) =
        .zero :: .one :: scaleVec .omega γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 2; rw [← hlen_f, ← scaleVec_length .omega γ_f]; exact addVec_zero
    have hm2 : addVec (scaleVec .omega (.zero :: .zero :: γ_f)) (.one :: .zero :: zeroVec n) =
        .one :: .zero :: scaleVec .omega γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 2; rw [← hlen_f, ← scaleVec_length .omega γ_f]; exact addVec_zero
    rw [hm1] at hl1; rw [hm2] at hl2
    rw [addVec_comm (by simp [hasUsage_length hv, hlen_f]), ← scaleVec_one γ_v]
    refine HasUsage.letPair (by decide : Grade.one ≠ .zero) hv ?_
    apply HasUsage.pairZero
    apply HasUsage.pairZero
    apply HasUsage.pairZero
    have hpvec : Grade.one :: Grade.mul .one .one :: scaleVec .omega γ_f =
        addVec (scaleVec .one (.zero :: .one :: scaleVec .omega γ_f))
          (.one :: .zero :: scaleVec .omega γ_f) := by
      simp [scaleVec, addVec, omega_addVec_idem]
    rw [hpvec]
    exact HasUsage.pairPos (by decide : Grade.one ≠ .zero) hl1 hl2


/-! ### Syntax-Directed Inversion Lemmas for `HasUsage` -/

/-- Syntax-directed root usage specification shared across all `*_usage_inv` lemmas,
factoring the `HasUsage.subUsage` stripping induction once in `hasUsage_root_inv`. -/
private def HasUsageRoot (n : Nat) (γ : Usage) : Term → Prop
  | .var i => i < n ∧ γ = unitVec n i .one
  | .lam q _ body => HasUsage (n + 1) (q :: γ) body
  | .app .zero f _ => HasUsage n γ f
  | .app q f a => q ≠ .zero ∧ ∃ γ₁ γ₂, γ = addVec γ₁ (scaleVec q γ₂) ∧
      HasUsage n γ₁ f ∧ HasUsage n γ₂ a
  | .pair .zero _ _ _ b => HasUsage n γ b
  | .pair q _ _ a b => q ≠ .zero ∧ ∃ γ₁ γ₂, γ = addVec (scaleVec q γ₁) γ₂ ∧
      HasUsage n γ₁ a ∧ HasUsage n γ₂ b
  | .letPair q r _ s body => r ≠ .zero ∧ ∃ γ_s γ_b, γ = addVec (scaleVec r γ_s) γ_b ∧
      HasUsage n γ_s s ∧ HasUsage (n + 2) (r :: Grade.mul r q :: γ_b) body
  | .eqElim _ _ r _ _ _ => HasUsage n γ r
  | .absurd _ e => HasUsage n γ e
  | .unitElim _ u body => ∃ γ_u γ_b, γ = addVec γ_u γ_b ∧ HasUsage n γ_u u ∧ HasUsage n γ_b body
  | .inl _ _ a => HasUsage n γ a
  | .inr _ _ b => HasUsage n γ b
  | .caseSum r _ _ _ s l b => r ≠ .zero ∧ ∃ γ_s γ_br, γ = addVec (scaleVec r γ_s) γ_br ∧
      HasUsage n γ_s s ∧ HasUsage (n + 1) (r :: γ_br) l ∧ HasUsage (n + 1) (r :: γ_br) b
  | .roll _ _ a => HasUsage n γ a
  | .indBox _ _ _ step s => ∃ γ_s γ_n, γ_s.length = n ∧ γ = addVec (scaleVec .omega γ_s) γ_n ∧
      HasUsage n (scaleVec .omega γ_s) step ∧ HasUsage n γ_n s
  | .unfoldNu _ _ _ c s => ∃ γ_c γ_s, γ_c.length = n ∧ γ = addVec (scaleVec .omega γ_c) γ_s ∧
      HasUsage n (scaleVec .omega γ_c) c ∧ HasUsage n γ_s s
  | .outNu _ _ t => HasUsage n γ t
  | .iroll _ _ _ _ a => HasUsage n γ a
  | .indIBox _ _ _ _ step _ s => ∃ γ_s γ_n, γ_s.length = n ∧ γ = addVec (scaleVec .omega γ_s) γ_n ∧
      HasUsage n (scaleVec .omega γ_s) step ∧ HasUsage n γ_n s
  | .isectIntro _ _ w p => HasUsage n γ w ∧ HasUsage n γ p
  | .isectBase m => HasUsage n γ m
  | .isectFiber m => HasUsage n γ m
  | .ret e => HasUsage n γ e
  | .bindComp q m k => q ≠ .zero ∧ ∃ γ_m γ_k, γ = addVec (scaleVec q γ_m) γ_k ∧
      HasUsage n γ_m m ∧ HasUsage (n + 1) (q :: γ_k) k
  | .fixComp _ body => ∃ γ₀, γ₀.length = n ∧ γ = scaleVec .omega γ₀ ∧
      HasUsage (n + 1) (.omega :: scaleVec .omega γ₀) body
  | _ => γ = zeroVec n

private theorem hasUsage_root_inv {n : Nat} {γ : Usage} {t : Term} (h : HasUsage n γ t) :
    ∃ γ' : Usage, SubUsage γ' γ ∧ HasUsageRoot n γ' t := by
  induction h with
  | subUsage _ hsub ih =>
    obtain ⟨γ', hs, hr⟩ := ih
    exact ⟨γ', subUsage_trans hs hsub, hr⟩
  | @zeroForm _ tm hzf =>
    cases tm <;> first | exact ⟨_, subUsage_refl _, rfl⟩ | cases hzf
  | @appPos _ _ _ q _ _ hq hf ha =>
    cases q <;> first | exact absurd rfl hq | exact ⟨_, subUsage_refl _, hq, _, _, rfl, hf, ha⟩
  | @pairPos _ _ _ q _ _ _ _ hq ha hb =>
    cases q <;> first | exact absurd rfl hq | exact ⟨_, subUsage_refl _, hq, _, _, rfl, ha, hb⟩
  | @var _ _ hlt => exact ⟨_, subUsage_refl _, hlt, rfl⟩
  | @letPair _ _ _ _ _ _ _ _ hr hs hb => exact ⟨_, subUsage_refl _, hr, _, _, rfl, hs, hb⟩
  | @unitElim _ _ _ _ _ _ hu hb => exact ⟨_, subUsage_refl _, _, _, rfl, hu, hb⟩
  | @caseSum _ _ _ _ _ _ _ _ _ _ hr hs hl hb => exact ⟨_, subUsage_refl _, hr, _, _, rfl, hs, hl, hb⟩
  | @indBox _ _ _ _ _ _ _ _ hlen hst hs => exact ⟨_, subUsage_refl _, _, _, hlen, rfl, hst, hs⟩
  | @unfoldNu _ _ _ _ _ _ _ _ hlen hst hs => exact ⟨_, subUsage_refl _, _, _, hlen, rfl, hst, hs⟩
  | @indIBox _ _ _ _ _ _ _ _ _ _ hlen hst hs => exact ⟨_, subUsage_refl _, _, _, hlen, rfl, hst, hs⟩
  | @isectIntro _ _ _ _ _ _ hw hp => exact ⟨_, subUsage_refl _, hw, hp⟩
  | @bindComp _ _ _ _ _ _ hq hm hk => exact ⟨_, subUsage_refl _, hq, _, _, rfl, hm, hk⟩
  | @fixComp _ _ _ _ hlen hb => exact ⟨_, subUsage_refl _, _, hlen, rfl, hb⟩
  | _ => exact ⟨_, subUsage_refl _, ‹_›⟩

theorem var_usage_inv {n i : Nat} {γ : Usage} (h : HasUsage n γ (.var i)) :
    i < n ∧ SubUsage (unitVec n i .one) γ := by
  obtain ⟨_, hs, hlt, rfl⟩ := hasUsage_root_inv h; exact ⟨hlt, hs⟩

theorem lam_usage_inv {n : Nat} {γ : Usage} {q : Grade} {A body : Term}
    (h : HasUsage n γ (.lam q A body)) :
    ∃ γ' : Usage, SubUsage γ' γ ∧ HasUsage (n + 1) (q :: γ') body :=
  hasUsage_root_inv h

theorem app_usage_inv {n : Nat} {γ : Usage} {q : Grade} {f a : Term}
    (h : HasUsage n γ (.app q f a)) :
    (q = .zero ∧ ∃ γ₁, SubUsage γ₁ γ ∧ HasUsage n γ₁ f) ∨
    (q ≠ .zero ∧ ∃ γ₁ γ₂, SubUsage (addVec γ₁ (scaleVec q γ₂)) γ ∧
      HasUsage n γ₁ f ∧ HasUsage n γ₂ a) := by
  obtain ⟨γ', hs, hr⟩ := hasUsage_root_inv h
  cases q with
  | zero => exact .inl ⟨rfl, γ', hs, hr⟩
  | one | omega => obtain ⟨hq, γ₁, γ₂, rfl, hf, ha⟩ := hr; exact .inr ⟨hq, γ₁, γ₂, hs, hf, ha⟩

theorem pair_usage_inv {n : Nat} {γ : Usage} {q : Grade} {A B a b : Term}
    (h : HasUsage n γ (.pair q A B a b)) :
    (q = .zero ∧ ∃ γ₂, SubUsage γ₂ γ ∧ HasUsage n γ₂ b) ∨
    (q ≠ .zero ∧ ∃ γ₁ γ₂, SubUsage (addVec (scaleVec q γ₁) γ₂) γ ∧
      HasUsage n γ₁ a ∧ HasUsage n γ₂ b) := by
  obtain ⟨γ', hs, hr⟩ := hasUsage_root_inv h
  cases q with
  | zero => exact .inl ⟨rfl, γ', hs, hr⟩
  | one | omega => obtain ⟨hq, γ₁, γ₂, rfl, ha, hb⟩ := hr; exact .inr ⟨hq, γ₁, γ₂, hs, ha, hb⟩

theorem letPair_usage_inv {n : Nat} {γ : Usage} {q r : Grade} {C s body : Term}
    (h : HasUsage n γ (.letPair q r C s body)) :
    r ≠ .zero ∧ ∃ γ_s γ_b,
      SubUsage (addVec (scaleVec r γ_s) γ_b) γ ∧
      HasUsage n γ_s s ∧
      HasUsage (n + 2) (r :: Grade.mul r q :: γ_b) body := by
  obtain ⟨_, hs, hr, γ_s, γ_b, rfl, h1, h2⟩ := hasUsage_root_inv h; exact ⟨hr, γ_s, γ_b, hs, h1, h2⟩

theorem eqElim_usage_inv {n : Nat} {γ : Usage} {A C r x y p : Term}
    (h : HasUsage n γ (.eqElim A C r x y p)) : HasUsage n γ r := by
  obtain ⟨_, hs, hr⟩ := hasUsage_root_inv h; exact .subUsage hr hs

theorem absurd_usage_inv {n : Nat} {γ : Usage} {A e : Term}
    (h : HasUsage n γ (.absurd A e)) : HasUsage n γ e := by
  obtain ⟨_, hs, he⟩ := hasUsage_root_inv h; exact .subUsage he hs

theorem star_usage_inv {n : Nat} {γ : Usage} (h : HasUsage n γ .star) :
    SubUsage (zeroVec n) γ := by
  obtain ⟨_, hs, rfl⟩ := hasUsage_root_inv h; exact hs

theorem unitElim_usage_inv {n : Nat} {γ : Usage} {C u body : Term}
    (h : HasUsage n γ (.unitElim C u body)) :
    ∃ γ_u γ_b, SubUsage (addVec γ_u γ_b) γ ∧ HasUsage n γ_u u ∧ HasUsage n γ_b body := by
  obtain ⟨_, hs, γ_u, γ_b, rfl, hu, hb⟩ := hasUsage_root_inv h; exact ⟨γ_u, γ_b, hs, hu, hb⟩

theorem inl_usage_inv {n : Nat} {γ : Usage} {A B a : Term}
    (h : HasUsage n γ (.inl A B a)) : HasUsage n γ a := by
  obtain ⟨_, hs, ha⟩ := hasUsage_root_inv h; exact .subUsage ha hs

theorem inr_usage_inv {n : Nat} {γ : Usage} {A B b : Term}
    (h : HasUsage n γ (.inr A B b)) : HasUsage n γ b := by
  obtain ⟨_, hs, hb⟩ := hasUsage_root_inv h; exact .subUsage hb hs

theorem caseSum_usage_inv {n : Nat} {γ : Usage} {r : Grade} {C A B s l b : Term}
    (h : HasUsage n γ (.caseSum r C A B s l b)) :
    r ≠ .zero ∧ ∃ γ_s γ_br,
      SubUsage (addVec (scaleVec r γ_s) γ_br) γ ∧
      HasUsage n γ_s s ∧
      HasUsage (n + 1) (r :: γ_br) l ∧
      HasUsage (n + 1) (r :: γ_br) b := by
  obtain ⟨_, hs, hr, γ_s, γ_br, rfl, h1, h2, h3⟩ := hasUsage_root_inv h
  exact ⟨hr, γ_s, γ_br, hs, h1, h2, h3⟩

theorem roll_usage_inv {n : Nat} {γ : Usage} {P : PPolyDesc} {Pa v : Term}
    (h : HasUsage n γ (.roll P Pa v)) : HasUsage n γ v := by
  obtain ⟨_, hs, hv⟩ := hasUsage_root_inv h; exact .subUsage hv hs

theorem outNu_usage_inv {n : Nat} {γ : Usage} {P : PPolyDesc} {Pa t : Term}
    (h : HasUsage n γ (.outNu P Pa t)) : HasUsage n γ t := by
  obtain ⟨_, hs, ht⟩ := hasUsage_root_inv h; exact .subUsage ht hs

theorem iroll_usage_inv {n : Nat} {γ : Usage} {I : PPolyDesc} {D : IPolyDesc} {Pa idx v : Term}
    (h : HasUsage n γ (.iroll I D Pa idx v)) : HasUsage n γ v := by
  obtain ⟨_, hs, hv⟩ := hasUsage_root_inv h; exact .subUsage hv hs

theorem unfoldNu_usage_inv {n : Nat} {γ : Usage} {P : PPolyDesc} {Pa S coalg seed : Term}
    (h : HasUsage n γ (.unfoldNu P Pa S coalg seed)) :
    ∃ γ_c γ_s,
      γ_c.length = n ∧
      SubUsage (addVec (scaleVec .omega γ_c) γ_s) γ ∧
      HasUsage n (scaleVec .omega γ_c) coalg ∧
      HasUsage n γ_s seed := by
  obtain ⟨_, hs, γ_c, γ_s, hl, rfl, h1, h2⟩ := hasUsage_root_inv h
  exact ⟨γ_c, γ_s, hl, hs, h1, h2⟩

theorem indIBox_usage_inv {n : Nat} {γ : Usage} {I : PPolyDesc} {D : IPolyDesc}
    {Pa M step idx scrut : Term}
    (h : HasUsage n γ (.indIBox I D Pa M step idx scrut)) :
    ∃ γ_s γ_n,
      γ_s.length = n ∧
      SubUsage (addVec (scaleVec .omega γ_s) γ_n) γ ∧
      HasUsage n (scaleVec .omega γ_s) step ∧
      HasUsage n γ_n scrut := by
  obtain ⟨_, hs, γ_s, γ_n, hl, rfl, h1, h2⟩ := hasUsage_root_inv h
  exact ⟨γ_s, γ_n, hl, hs, h1, h2⟩

theorem indBox_usage_inv {n : Nat} {γ : Usage} {P : PPolyDesc} {Pa M step scrut : Term}
    (h : HasUsage n γ (.indBox P Pa M step scrut)) :
    ∃ γ_s γ_n,
      γ_s.length = n ∧
      SubUsage (addVec (scaleVec .omega γ_s) γ_n) γ ∧
      HasUsage n (scaleVec .omega γ_s) step ∧
      HasUsage n γ_n scrut := by
  obtain ⟨_, hs, γ_s, γ_n, hl, rfl, h1, h2⟩ := hasUsage_root_inv h
  exact ⟨γ_s, γ_n, hl, hs, h1, h2⟩

theorem isectIntro_usage_inv {n : Nat} {γ : Usage} {A B w p : Term}
    (h : HasUsage n γ (.isectIntro A B w p)) :
    HasUsage n γ w ∧ HasUsage n γ p := by
  obtain ⟨_, hs, hw, hp⟩ := hasUsage_root_inv h; exact ⟨.subUsage hw hs, .subUsage hp hs⟩

theorem isectBase_usage_inv {n : Nat} {γ : Usage} {m : Term}
    (h : HasUsage n γ (.isectBase m)) : HasUsage n γ m := by
  obtain ⟨_, hs, hm⟩ := hasUsage_root_inv h; exact .subUsage hm hs

theorem isectFiber_usage_inv {n : Nat} {γ : Usage} {m : Term}
    (h : HasUsage n γ (.isectFiber m)) : HasUsage n γ m := by
  obtain ⟨_, hs, hm⟩ := hasUsage_root_inv h; exact .subUsage hm hs

theorem ret_usage_inv {n : Nat} {γ : Usage} {e : Term}
    (h : HasUsage n γ (.ret e)) : HasUsage n γ e := by
  obtain ⟨_, hs, he⟩ := hasUsage_root_inv h; exact .subUsage he hs

theorem bindComp_usage_inv {n : Nat} {γ : Usage} {q : Grade} {m k : Term}
    (h : HasUsage n γ (.bindComp q m k)) :
    q ≠ .zero ∧ ∃ γ_m γ_k,
      SubUsage (addVec (scaleVec q γ_m) γ_k) γ ∧
      HasUsage n γ_m m ∧
      HasUsage (n + 1) (q :: γ_k) k := by
  obtain ⟨_, hs, hq, γ_m, γ_k, rfl, h1, h2⟩ := hasUsage_root_inv h; exact ⟨hq, γ_m, γ_k, hs, h1, h2⟩

theorem fixComp_usage_inv {n : Nat} {γ : Usage} {A body : Term}
    (h : HasUsage n γ (.fixComp A body)) :
    ∃ γ₀, γ₀.length = n ∧ SubUsage (scaleVec .omega γ₀) γ ∧
      HasUsage (n + 1) (.omega :: scaleVec .omega γ₀) body := by
  obtain ⟨_, hs, γ₀, hl, rfl, hb⟩ := hasUsage_root_inv h; exact ⟨γ₀, hl, hs, hb⟩

/-! ### `WellTypedHeap` & `HeapConfigTyped` -/

/-- Graded heap resource invariant `WellTypedHeap H γ`:
Given external runtime demand `γ` (`γ.length = H.length`) from above `H`:
* `nil`: empty heap satisfies `[]`.
* `cons_zero`: a `0`-graded cell requires external demand `q ⊑ .zero` (hence `q = .zero`) and
  contributes zero downstream demand to the older tail `H`.
* `cons_pos`: a cell with `c.grade ≠ .zero` (`1` or `ω`) covers external demand `q ⊑ c.grade`,
  has a runtime-valid body `HasUsage H.length γ_c c.val`, and passes `c.grade • γ_c + γ` down to `H`. -/
inductive WellTypedHeap : Heap → Usage → Prop where
  | nil : WellTypedHeap [] []
  | cons_zero {c : HeapCell} {H : Heap} {q : Grade} {γ : Usage} :
      c.grade = .zero →
      Grade.SubGrade q .zero →
      WellTypedHeap H γ →
      WellTypedHeap (c :: H) (q :: γ)
  | cons_pos {c : HeapCell} {H : Heap} {q : Grade} {γ_c γ : Usage} :
      γ.length = H.length →
      c.grade ≠ .zero →
      Grade.SubGrade q c.grade →
      HasUsage H.length γ_c c.val →
      WellTypedHeap H (addVec (scaleVec c.grade γ_c) γ) →
      WellTypedHeap (c :: H) (q :: γ)

theorem wellTypedHeap_length {H : Heap} {γ : Usage} (h : WellTypedHeap H γ) :
    γ.length = H.length := by
  induction h with
  | nil => rfl
  | cons_zero _ _ _ ih => simp [ih]
  | cons_pos hlen _ _ _ _ _ => simp [hlen]

theorem wellTypedHeap_subUsage {H : Heap} {γ₁ γ₂ : Usage}
    (hsub : SubUsage γ₁ γ₂) (hheap : WellTypedHeap H γ₂) :
    WellTypedHeap H γ₁ := by
  induction hheap generalizing γ₁ with
  | nil =>
    cases hsub
    exact WellTypedHeap.nil
  | cons_zero hcz hq _ ih =>
    cases hsub with
    | cons hq₁ hrest =>
      exact WellTypedHeap.cons_zero hcz (Grade.subGrade_trans hq₁ hq) (ih hrest)
  | cons_pos hlen hcnz hq hval _ ih =>
    cases hsub with
    | cons hq₁ hrest =>
      exact WellTypedHeap.cons_pos ((subUsage_length hrest).trans hlen) hcnz
        (Grade.subGrade_trans hq₁ hq) hval
        (ih (addVec_mono (subUsage_refl _) hrest))

/-- Allocating a cell `c` with `c.grade = g` onto `H` preserves `WellTypedHeap` whether `g = .zero`
or `g ≠ .zero`. -/
theorem wellTypedHeap_alloc {c : HeapCell} {H : Heap} {q : Grade} {γ_c γ : Usage}
    (hlen : γ.length = H.length)
    (hlen_c : γ_c.length = H.length)
    (hq : Grade.SubGrade q c.grade)
    (hval : c.grade ≠ .zero → HasUsage H.length γ_c c.val)
    (hheap : WellTypedHeap H (addVec (scaleVec c.grade γ_c) γ)) :
    WellTypedHeap (c :: H) (q :: γ) := by
  by_cases hcz : c.grade = .zero
  · have hvec : addVec (scaleVec c.grade γ_c) γ = γ := by
      rw [hcz, scaleVec_zero, hlen_c, ← hlen]
      exact zero_addVec
    rw [hvec] at hheap
    rw [hcz] at hq
    exact WellTypedHeap.cons_zero hcz hq hheap
  · exact WellTypedHeap.cons_pos hlen hcz hq (hval hcz) hheap

/-- Dereferencing cell `i` at non-zero demand `p` inside `WellTypedHeap H (addVec (unitVec |H| i p) δ)`
is guaranteed non-faulting (`∃ g', consumeAt p c.grade = some g'`) and preserves `WellTypedHeap`
after replacing cell `i`'s demand with `p • γ_c` and updating cell `i`'s grade to `g'`. -/
theorem wellTypedHeap_consumeAt {H : Heap} {i : Nat} {p : Grade} {δ : Usage} {c : HeapCell}
    (hp : p ≠ .zero)
    (hlk : lookupCtx H i = some c)
    (hδ : δ.length = H.length)
    (hheap : WellTypedHeap H (addVec (unitVec H.length i p) δ)) :
    ∃ g' : Grade,
      consumeAt p c.grade = some g' ∧
      (∀ g₂ : Grade, consumeAt p c.grade = some g₂ →
        ∃ γ_c : Usage,
          γ_c.length = H.length - (i + 1) ∧
          HasUsage H.length (zeroVec (i + 1) ++ γ_c) (rename (· + (i + 1)) c.val) ∧
          WellTypedHeap (updateCellGrade H i g₂)
            (addVec (scaleVec p (zeroVec (i + 1) ++ γ_c)) δ)) := by
  induction H generalizing i δ with
  | nil => cases hlk
  | cons c₀ cs ih =>
    cases δ with
    | nil => cases hδ
    | cons d₀ ds =>
      simp only [List.length_cons, Nat.succ.injEq] at hδ
      cases i with
      | zero =>
        simp only [lookupCtx, Option.some.injEq] at hlk
        subst hlk
        simp only [List.length_cons] at hheap
        have huv : addVec (unitVec (cs.length + 1) 0 p) (d₀ :: ds) =
            Grade.add p d₀ :: ds := by
          simp [unitVec, addVec, ← hδ, zero_addVec]
        rw [huv] at hheap
        cases hheap with
        | cons_zero _ hq _ =>
          exact absurd (Grade.add_eq_zero_iff.mp (Grade.subGrade_zero_inv hq)).1 hp
        | @cons_pos _ _ _ γ_c _ _ hcnz hq hval htail =>
          obtain ⟨g', hcons, hsub_rem, hlaw⟩ := consumeAt_conservation hp hq
          refine ⟨g', hcons, fun g₂ hg₂ => ?_⟩
          have heq_g : g₂ = g' := Option.some.inj (hg₂.symm.trans hcons)
          subst heq_g
          have hlen_c := hasUsage_length hval
          have hw := hasUsage_weaken_prefix 1 hval
          have hadd1 : 1 + cs.length = (c₀ :: cs).length := by simp; omega
          rw [hadd1] at hw
          refine ⟨γ_c, by simp [hlen_c], hw, ?_⟩
          have hout : addVec (scaleVec p (zeroVec 1 ++ γ_c)) (d₀ :: ds) =
              d₀ :: addVec (scaleVec p γ_c) ds := by
            simp [zeroVec, scaleVec, addVec]
          rw [hout]
          dsimp only [updateCellGrade]
          apply wellTypedHeap_alloc (c := { c₀ with grade := g₂ })
            (addVec_len_eq (by simp [hlen_c]) hδ) hlen_c hsub_rem (fun _ => hval)
          have hrearr : addVec (scaleVec g₂ γ_c) (addVec (scaleVec p γ_c) ds) =
              addVec (scaleVec c₀.grade γ_c) ds := by
            rw [← addVec_assoc_any]
            congr 1
            clear hval htail hlen_c hw hout
            induction γ_c with
            | nil => rfl
            | cons u us ihu => simp [scaleVec, addVec, hlaw u, ihu]
          rw [hrearr]
          exact htail
      | succ j =>
        simp only [lookupCtx] at hlk
        simp only [List.length_cons] at hheap
        have huv : addVec (unitVec (cs.length + 1) (j + 1) p) (d₀ :: ds) =
            d₀ :: addVec (unitVec cs.length j p) ds := by
          simp [unitVec, addVec]
        rw [huv] at hheap
        cases hheap with
        | cons_zero hcz hq htail =>
          obtain ⟨g', hcons, hstep⟩ := ih hlk hδ htail
          refine ⟨g', hcons, fun g₂ hg₂ => ?_⟩
          obtain ⟨γ_c, hlen_c, hw, htail'⟩ := hstep g₂ hg₂
          have hw' := hasUsage_weaken_prefix 1 hw
          rw [rename_rename] at hw'
          have hren : rename (fun m => m + (j + 1) + 1) c.val = rename (· + (j + 2)) c.val :=
            rename_ext c.val (fun m => by omega)
          have hadd1 : 1 + cs.length = (c₀ :: cs).length := by simp; omega
          have hz : zeroVec 1 ++ (zeroVec (j + 1) ++ γ_c) = zeroVec (j + 2) ++ γ_c := by
            simp [zeroVec]
          rw [hren, hadd1, hz] at hw'
          have hout : addVec (scaleVec p (zeroVec (j + 2) ++ γ_c)) (d₀ :: ds) =
              d₀ :: addVec (scaleVec p (zeroVec (j + 1) ++ γ_c)) ds := by
            simp [zeroVec, scaleVec, addVec]
          refine ⟨γ_c, by simp [hlen_c], hw', ?_⟩
          rw [hout]
          exact WellTypedHeap.cons_zero hcz hq htail'
        | @cons_pos _ _ _ γ₀ _ _ hcnz hq hval₀ htail =>
          have hlen₀ := hasUsage_length hval₀
          have hpush : addVec (scaleVec c₀.grade γ₀) (addVec (unitVec cs.length j p) ds) =
              addVec (unitVec cs.length j p) (addVec (scaleVec c₀.grade γ₀) ds) := by
            rw [← addVec_assoc_any,
              addVec_comm_any (scaleVec c₀.grade γ₀) (unitVec cs.length j p),
              addVec_assoc_any]
          rw [hpush] at htail
          obtain ⟨g', hcons, hstep⟩ := ih hlk (addVec_len_eq (by simp [hlen₀]) hδ) htail
          refine ⟨g', hcons, fun g₂ hg₂ => ?_⟩
          obtain ⟨γ_c, hlen_c, hw, htail'⟩ := hstep g₂ hg₂
          have hw' := hasUsage_weaken_prefix 1 hw
          rw [rename_rename] at hw'
          have hren : rename (fun m => m + (j + 1) + 1) c.val = rename (· + (j + 2)) c.val :=
            rename_ext c.val (fun m => by omega)
          have hadd1 : 1 + cs.length = (c₀ :: cs).length := by simp; omega
          have hz : zeroVec 1 ++ (zeroVec (j + 1) ++ γ_c) = zeroVec (j + 2) ++ γ_c := by
            simp [zeroVec]
          rw [hren, hadd1, hz] at hw'
          have hj_lt : j < cs.length := lookupCtx_some_lt hlk
          have hlen_zc : (zeroVec (j + 1) ++ γ_c).length = cs.length := by
            simp [hlen_c]; omega
          have hout : addVec (scaleVec p (zeroVec (j + 2) ++ γ_c)) (d₀ :: ds) =
              d₀ :: addVec (scaleVec p (zeroVec (j + 1) ++ γ_c)) ds := by
            simp [zeroVec, scaleVec, addVec]
          have hpull : addVec (scaleVec c₀.grade γ₀)
              (addVec (scaleVec p (zeroVec (j + 1) ++ γ_c)) ds) =
              addVec (scaleVec p (zeroVec (j + 1) ++ γ_c))
                (addVec (scaleVec c₀.grade γ₀) ds) := by
            rw [← addVec_assoc_any,
              addVec_comm_any (scaleVec c₀.grade γ₀) (scaleVec p (zeroVec (j + 1) ++ γ_c)),
              addVec_assoc_any]
          refine ⟨γ_c, by simp [hlen_c], hw', ?_⟩
          rw [hout]
          exact WellTypedHeap.cons_pos
            ((addVec_len_eq (by simp [hlen_zc]) hδ).trans (updateCellGrade_length cs j g₂).symm)
            hcnz hq (by simpa [updateCellGrade_length] using hval₀) (hpull ▸ htail')

/-! ### Evaluation Frame Usage Decomposition & Shifting -/

/-- Runtime usage of the non-hole side subterms inside an `EvalFrame`. -/
inductive FrameSideUsage : Nat → Usage → EvalFrame → Prop where
  | appFunZero {n : Nat} {a : Term} :
      FrameSideUsage n (zeroVec n) (.appFun .zero a)
  | appFunPos {n : Nat} {q : Grade} {γ_a : Usage} {a : Term} :
      q ≠ .zero →
      HasUsage n γ_a a →
      FrameSideUsage n (scaleVec q γ_a) (.appFun q a)
  | letPairScrut {n : Nat} {q r : Grade} {γ_b : Usage} {C body : Term} :
      r ≠ .zero →
      HasUsage (n + 2) (r :: Grade.mul r q :: γ_b) body →
      FrameSideUsage n γ_b (.letPairScrut q r C body)
  | absurdScrut {n : Nat} {A : Term} :
      FrameSideUsage n (zeroVec n) (.absurdScrut A)
  | unitElimScrut {n : Nat} {γ_b : Usage} {C body : Term} :
      HasUsage n γ_b body →
      FrameSideUsage n γ_b (.unitElimScrut C body)
  | caseSumScrut {n : Nat} {r : Grade} {γ_br : Usage} {C A B l b : Term} :
      r ≠ .zero →
      HasUsage (n + 1) (r :: γ_br) l →
      HasUsage (n + 1) (r :: γ_br) b →
      FrameSideUsage n γ_br (.caseSumScrut r C A B l b)
  | indBoxScrut {n : Nat} {γ_s : Usage} {P : PPolyDesc} {Pa M step : Term} :
      γ_s.length = n →
      HasUsage n (scaleVec .omega γ_s) step →
      FrameSideUsage n (scaleVec .omega γ_s) (.indBoxScrut P Pa M step)
  | outNuScrut {n : Nat} {P : PPolyDesc} {Pa : Term} :
      FrameSideUsage n (zeroVec n) (.outNuScrut P Pa)
  | indIBoxScrut {n : Nat} {γ_s : Usage} {I : PPolyDesc} {D : IPolyDesc} {Pa M step idx : Term} :
      γ_s.length = n →
      HasUsage n (scaleVec .omega γ_s) step →
      FrameSideUsage n (scaleVec .omega γ_s) (.indIBoxScrut I D Pa M step idx)
  | isectBaseCong {n : Nat} :
      FrameSideUsage n (zeroVec n) .isectBaseCong
  | isectFiberCong {n : Nat} :
      FrameSideUsage n (zeroVec n) .isectFiberCong
  | retCong {n : Nat} :
      FrameSideUsage n (zeroVec n) .retCong
  | bindLeft {n : Nat} {q : Grade} {γ_k : Usage} {k : Term} :
      q ≠ .zero →
      HasUsage (n + 1) (q :: γ_k) k →
      FrameSideUsage n γ_k (.bindLeft q k)

theorem frameSideUsage_length {n : Nat} {γ_F : Usage} {F : EvalFrame}
    (h : FrameSideUsage n γ_F F) : γ_F.length = n := by
  cases h with
  | appFunZero | absurdScrut | isectBaseCong | isectFiberCong | retCong | outNuScrut =>
    exact zeroVec_length n
  | appFunPos _ ha => simp [hasUsage_length ha]
  | letPairScrut _ hb =>
      have := hasUsage_length hb; simp only [List.length_cons, Nat.succ.injEq] at this; exact this
  | unitElimScrut hb => exact hasUsage_length hb
  | caseSumScrut _ hl _ =>
      have := hasUsage_length hl; simp only [List.length_cons, Nat.succ.injEq] at this; exact this
  | indBoxScrut hlen_s _ | indIBoxScrut hlen_s _ => simp [hlen_s]
  | bindLeft _ hk =>
      have := hasUsage_length hk; simp only [List.length_cons, Nat.succ.injEq] at this; exact this

private theorem addVec_scaleOne_zero {n : Nat} {γ : Usage} (h : γ.length = n) :
    addVec (scaleVec .one γ) (zeroVec n) = γ := by
  rw [scaleVec_one, ← h]; exact addVec_zero

theorem evalFrame_usage_inv {n : Nat} {γ : Usage} (F : EvalFrame) {u : Term}
    (h : HasUsage n γ (F.plug u)) :
    F.holeGrade ≠ .zero ∧ ∃ γ_u γ_F : Usage,
      HasUsage n γ_u u ∧
      FrameSideUsage n γ_F F ∧
      SubUsage (addVec (scaleVec F.holeGrade γ_u) γ_F) γ := by
  cases F <;> dsimp only [EvalFrame.holeGrade, EvalFrame.plug] at h ⊢
  case appFun q a =>
    rcases app_usage_inv h with ⟨rfl, γ₁, hs, hf⟩ | ⟨hq, γ₁, γ₂, hs, hf, ha⟩
    · exact ⟨by decide, γ₁, zeroVec n, hf, .appFunZero,
        by rwa [addVec_scaleOne_zero (hasUsage_length hf)]⟩
    · exact ⟨by decide, γ₁, scaleVec q γ₂, hf, .appFunPos hq ha, by simpa [scaleVec_one] using hs⟩
  case letPairScrut q r C body =>
    obtain ⟨hr, γ_s, γ_b, hs, hu, hb⟩ := letPair_usage_inv h
    exact ⟨hr, γ_s, γ_b, hu, .letPairScrut hr hb, hs⟩
  case absurdScrut A =>
    have he := absurd_usage_inv h
    exact ⟨by decide, γ, zeroVec n, he, .absurdScrut,
      by rw [addVec_scaleOne_zero (hasUsage_length he)]; exact subUsage_refl γ⟩
  case unitElimScrut C body =>
    obtain ⟨γ_u, γ_b, hs, hu, hb⟩ := unitElim_usage_inv h
    exact ⟨by decide, γ_u, γ_b, hu, .unitElimScrut hb, by simpa [scaleVec_one] using hs⟩
  case caseSumScrut r C A B l b =>
    obtain ⟨hr, γ_s, γ_br, hs, hu, hl, hb⟩ := caseSum_usage_inv h
    exact ⟨hr, γ_s, γ_br, hu, .caseSumScrut hr hl hb, hs⟩
  case indBoxScrut P Pa M step =>
    obtain ⟨γ_s, γ_n, hlen_s, hs, hst, hu⟩ := indBox_usage_inv h
    refine ⟨by decide, γ_n, scaleVec .omega γ_s, hu, .indBoxScrut hlen_s hst, ?_⟩
    rw [scaleVec_one, addVec_comm (by simp [hasUsage_length hu, hlen_s])]
    exact hs
  case outNuScrut P Pa =>
    have ht := outNu_usage_inv h
    exact ⟨by decide, γ, zeroVec n, ht, .outNuScrut,
      by rw [addVec_scaleOne_zero (hasUsage_length ht)]; exact subUsage_refl γ⟩
  case indIBoxScrut I D Pa M step idx =>
    obtain ⟨γ_s, γ_n, hlen_s, hs, hst, hu⟩ := indIBox_usage_inv h
    refine ⟨by decide, γ_n, scaleVec .omega γ_s, hu, .indIBoxScrut hlen_s hst, ?_⟩
    rw [scaleVec_one, addVec_comm (by simp [hasUsage_length hu, hlen_s])]
    exact hs
  case isectBaseCong =>
    have hm := isectBase_usage_inv h
    exact ⟨by decide, γ, zeroVec n, hm, .isectBaseCong,
      by rw [addVec_scaleOne_zero (hasUsage_length hm)]; exact subUsage_refl γ⟩
  case isectFiberCong =>
    have hm := isectFiber_usage_inv h
    exact ⟨by decide, γ, zeroVec n, hm, .isectFiberCong,
      by rw [addVec_scaleOne_zero (hasUsage_length hm)]; exact subUsage_refl γ⟩
  case retCong =>
    have he := ret_usage_inv h
    exact ⟨by decide, γ, zeroVec n, he, .retCong,
      by rw [addVec_scaleOne_zero (hasUsage_length he)]; exact subUsage_refl γ⟩
  case bindLeft q k =>
    obtain ⟨hq, γ_m, γ_k, hs, hm, hk⟩ := bindComp_usage_inv h
    exact ⟨hq, γ_m, γ_k, hm, .bindLeft hq hk, hs⟩

theorem frameSideUsage_shift (k : Nat) {n : Nat} {γ_F : Usage} {F : EvalFrame}
    (h : FrameSideUsage n γ_F F) :
    FrameSideUsage (k + n) (zeroVec k ++ γ_F) (F.shift k) := by
  cases h with
  | appFunZero | absurdScrut | isectBaseCong | isectFiberCong | retCong | outNuScrut =>
    rw [← zeroVec_append]; constructor
  | @appFunPos q γ_a _ hq ha =>
    rw [show zeroVec k ++ scaleVec q γ_a = scaleVec q (zeroVec k ++ γ_a) by
      rw [scaleVec_append, scaleVec_zeroVec]]
    exact .appFunPos hq (hasUsage_weaken_prefix k ha)
  | letPairScrut hr hb => exact .letPairScrut hr (hasUsage_weaken_lift2 k hb)
  | unitElimScrut hb => exact .unitElimScrut (hasUsage_weaken_prefix k hb)
  | caseSumScrut hr hl hb =>
    exact .caseSumScrut hr (hasUsage_weaken_lift1 k hl) (hasUsage_weaken_lift1 k hb)
  | @indBoxScrut γ_s _ _ _ _ hlen_s hst =>
    have hsc : zeroVec k ++ scaleVec .omega γ_s = scaleVec .omega (zeroVec k ++ γ_s) := by
      rw [scaleVec_append, scaleVec_zeroVec]
    rw [hsc]
    exact .indBoxScrut (by simp [hlen_s]) (hsc ▸ hasUsage_weaken_prefix k hst)
  | @indIBoxScrut γ_s _ _ _ _ _ _ hlen_s hst =>
    have hsc : zeroVec k ++ scaleVec .omega γ_s = scaleVec .omega (zeroVec k ++ γ_s) := by
      rw [scaleVec_append, scaleVec_zeroVec]
    rw [hsc]
    exact .indIBoxScrut (by simp [hlen_s]) (hsc ▸ hasUsage_weaken_prefix k hst)
  | bindLeft hq hk => exact .bindLeft hq (hasUsage_weaken_lift1 k hk)

theorem evalFrame_plug_usage {n : Nat} {γ_u γ_F : Usage} {F : EvalFrame} {u : Term}
    (hu : HasUsage n γ_u u) (hF : FrameSideUsage n γ_F F) :
    HasUsage n (addVec (scaleVec F.holeGrade γ_u) γ_F) (F.plug u) := by
  cases hF with
  | appFunZero | absurdScrut | isectBaseCong | isectFiberCong | retCong | outNuScrut =>
    dsimp only [EvalFrame.holeGrade, EvalFrame.plug]
    rw [addVec_scaleOne_zero (hasUsage_length hu)]; constructor!; exact hu
  | appFunPos hq ha =>
    dsimp only [EvalFrame.holeGrade, EvalFrame.plug]; rw [scaleVec_one]; exact .appPos hq hu ha
  | letPairScrut hr hb => exact .letPair hr hu hb
  | unitElimScrut hb =>
    dsimp only [EvalFrame.holeGrade, EvalFrame.plug]; rw [scaleVec_one]; exact .unitElim hu hb
  | caseSumScrut hr hl hb => exact .caseSum hr hu hl hb
  | @indBoxScrut γ_s _ _ _ _ hlen_s hst =>
    dsimp only [EvalFrame.holeGrade, EvalFrame.plug]
    rw [scaleVec_one, addVec_comm (by simp [hasUsage_length hu, hlen_s])]
    exact .indBox hlen_s hst hu
  | @indIBoxScrut γ_s _ _ _ _ _ _ hlen_s hst =>
    dsimp only [EvalFrame.holeGrade, EvalFrame.plug]
    rw [scaleVec_one, addVec_comm (by simp [hasUsage_length hu, hlen_s])]
    exact .indIBox hlen_s hst hu
  | bindLeft hq hk => exact .bindComp hq hu hk

/-! ### Step-Preservation of `HasUsage` + `WellTypedHeap` -/

private theorem mul_ne_zero {a b : Grade} (ha : a ≠ .zero) (hb : b ≠ .zero) :
    Grade.mul a b ≠ .zero := by
  cases a <;> cases b <;> first | exact absurd rfl ha | exact absurd rfl hb | decide

private theorem scaleVec_unitVec (p : Grade) (n i : Nat) :
    scaleVec p (unitVec n i .one) = unitVec n i p := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => simp [unitVec, scaleVec]
    | succ i => simp [unitVec, scaleVec, ih]

theorem headHeapStep_usage_preservation {p : Grade} {H H' : Heap} {u u' : Term}
    {ev : HeapEvent} {γ_u γ_ctx : Usage}
    (hp : p ≠ .zero)
    (hstep : HeadHeapStep p H u ev H' u')
    (hu : HasUsage H.length γ_u u)
    (hctx : γ_ctx.length = H.length)
    (hheap : WellTypedHeap H (addVec (scaleVec p γ_u) γ_ctx)) :
    ∃ γ_u' : Usage,
      HasUsage H'.length γ_u' u' ∧
      WellTypedHeap H' (addVec (scaleVec p γ_u') (zeroVec (H'.length - H.length) ++ γ_ctx)) := by
  have hdiff1 : (H.length + 1) - H.length = 1 := by omega
  cases hstep with
  | @deref i c g' hlk hcons =>
    obtain ⟨_, hsub_u⟩ := var_usage_inv hu
    have hmono : SubUsage (addVec (unitVec H.length i p) γ_ctx) (addVec (scaleVec p γ_u) γ_ctx) := by
      rw [← scaleVec_unitVec p H.length i]
      exact addVec_mono (scaleVec_mono (Grade.subGrade_refl p) hsub_u) (subUsage_refl γ_ctx)
    have hheap' := wellTypedHeap_subUsage hmono hheap
    obtain ⟨_, _, hupd⟩ := wellTypedHeap_consumeAt hp hlk hctx hheap'
    obtain ⟨γ_c, _, hw, hheap_out⟩ := hupd g' hcons
    refine ⟨zeroVec (i + 1) ++ γ_c, ?_, ?_⟩
    · simpa [updateCellGrade_length] using hw
    · simpa [updateCellGrade_length, Nat.sub_self, zeroVec] using hheap_out
  | @appBeta q A body a =>
    rcases app_usage_inv hu with ⟨rfl, γ₁, hs, hf⟩ | ⟨hq, γ₁, γ₂, hs, hf, ha⟩
    · obtain ⟨γ₁', hs₁, hbody⟩ := lam_usage_inv hf
      have hlen₁' : γ₁'.length = H.length := by
        have := hasUsage_length hbody; simp only [List.length_cons, Nat.succ.injEq] at this; exact this
      refine ⟨.zero :: γ₁', hbody, ?_⟩
      simp only [List.length_cons, hdiff1]
      have hout : addVec (scaleVec p (.zero :: γ₁')) (zeroVec 1 ++ γ_ctx) =
          .zero :: addVec (scaleVec p γ₁') γ_ctx := by
        simp [zeroVec, scaleVec, addVec]
      rw [hout]
      have hsub_all : SubUsage (addVec (scaleVec p γ₁') γ_ctx) (addVec (scaleVec p γ_u) γ_ctx) :=
        addVec_mono (scaleVec_mono (Grade.subGrade_refl p) (subUsage_trans hs₁ hs)) (subUsage_refl _)
      exact WellTypedHeap.cons_zero (Grade.mul_zero p) Grade.SubGrade.zero_refl
        (wellTypedHeap_subUsage hsub_all hheap)
    · obtain ⟨γ₁', hs₁, hbody⟩ := lam_usage_inv hf
      have hlen₁' : γ₁'.length = H.length := by
        have := hasUsage_length hbody; simp only [List.length_cons, Nat.succ.injEq] at this; exact this
      have hlen₂ := hasUsage_length ha
      refine ⟨q :: γ₁', hbody, ?_⟩
      simp only [List.length_cons, hdiff1]
      have hout : addVec (scaleVec p (q :: γ₁')) (zeroVec 1 ++ γ_ctx) =
          Grade.mul p q :: addVec (scaleVec p γ₁') γ_ctx := by
        simp [zeroVec, scaleVec, addVec]
      rw [hout]
      apply wellTypedHeap_alloc (addVec_len_eq (by simp [hlen₁']) hctx) hlen₂
        (Grade.subGrade_refl _) (fun _ => ha)
      have hrearr : addVec (scaleVec (Grade.mul p q) γ₂) (addVec (scaleVec p γ₁') γ_ctx) =
          addVec (scaleVec p (addVec γ₁' (scaleVec q γ₂))) γ_ctx := by
        rw [← addVec_assoc_any,
          addVec_comm_any (scaleVec (Grade.mul p q) γ₂) (scaleVec p γ₁'),
          ← scaleVec_mul p q γ₂,
          ← scaleVec_addVec_any]
      rw [hrearr]
      have hsub_in : SubUsage (addVec γ₁' (scaleVec q γ₂)) γ_u :=
        subUsage_trans (addVec_mono hs₁ (subUsage_refl _)) hs
      exact wellTypedHeap_subUsage
        (addVec_mono (scaleVec_mono (Grade.subGrade_refl p) hsub_in) (subUsage_refl _)) hheap
  | @letPairBeta q r C A B a b _ =>
    obtain ⟨hr, γ_s, γ_b, hs_let, hpair, hbody⟩ := letPair_usage_inv hu
    have hlen_b : γ_b.length = H.length := by
      have := hasUsage_length hbody
      simp only [List.length_cons, Nat.succ.injEq] at this; exact this
    have hdiff2 : (H.length + 2) - H.length = 2 := by omega
    have hlen_pb : (addVec (scaleVec p γ_b) γ_ctx).length = H.length :=
      addVec_len_eq (by simp [hlen_b]) hctx
    rcases pair_usage_inv hpair with ⟨rfl, γ₂, hs_p, hb⟩ | ⟨hq, γ₁, γ₂, hs_p, ha, hb⟩
    · have hlen₂ := hasUsage_length hb
      have hb_wk : HasUsage (H.length + 1) (.zero :: γ₂) (rename (· + 1) b) := by
        have hw := hasUsage_weaken_prefix 1 hb
        have hadd : 1 + H.length = H.length + 1 := by omega
        rw [hadd] at hw; exact hw
      refine ⟨r :: Grade.mul r .zero :: γ_b, hbody, ?_⟩
      simp only [List.length_cons]
      rw [hdiff2]
      have hout : addVec (scaleVec p (r :: Grade.mul r .zero :: γ_b)) (zeroVec 2 ++ γ_ctx) =
          Grade.mul p r :: .zero :: addVec (scaleVec p γ_b) γ_ctx := by
        simp [zeroVec, scaleVec, addVec]
      rw [hout]
      apply WellTypedHeap.cons_pos
        (by simp [hlen_pb])
        (mul_ne_zero hp hr) (Grade.subGrade_refl _) (by simpa using hb_wk)
      have hmid : addVec (scaleVec (Grade.mul p r) (.zero :: γ₂))
          (.zero :: addVec (scaleVec p γ_b) γ_ctx) =
          .zero :: addVec (scaleVec (Grade.mul p r) γ₂) (addVec (scaleVec p γ_b) γ_ctx) := by
        simp [scaleVec, addVec]
      rw [hmid]
      apply WellTypedHeap.cons_zero (Grade.mul_zero _) Grade.SubGrade.zero_refl
      have hrearr : addVec (scaleVec (Grade.mul p r) γ₂) (addVec (scaleVec p γ_b) γ_ctx) =
          addVec (scaleVec p (addVec (scaleVec r γ₂) γ_b)) γ_ctx := by
        rw [← addVec_assoc_any,
          ← scaleVec_mul p r γ₂,
          ← scaleVec_addVec_any]
      rw [hrearr]
      have hsub_in : SubUsage (addVec (scaleVec r γ₂) γ_b) γ_u :=
        subUsage_trans (addVec_mono (scaleVec_mono (Grade.subGrade_refl r) hs_p) (subUsage_refl _)) hs_let
      exact wellTypedHeap_subUsage
        (addVec_mono (scaleVec_mono (Grade.subGrade_refl p) hsub_in) (subUsage_refl _)) hheap
    · have hlen₁ := hasUsage_length ha
      have hlen₂ := hasUsage_length hb
      have hb_wk : HasUsage (H.length + 1) (.zero :: γ₂) (rename (· + 1) b) := by
        have hw := hasUsage_weaken_prefix 1 hb
        have hadd : 1 + H.length = H.length + 1 := by omega
        rw [hadd] at hw; exact hw
      refine ⟨r :: Grade.mul r q :: γ_b, hbody, ?_⟩
      simp only [List.length_cons]
      rw [hdiff2]
      have hout : addVec (scaleVec p (r :: Grade.mul r q :: γ_b)) (zeroVec 2 ++ γ_ctx) =
          Grade.mul p r :: Grade.mul (Grade.mul p r) q :: addVec (scaleVec p γ_b) γ_ctx := by
        simp [zeroVec, scaleVec, addVec, Grade.mul_assoc]
      rw [hout]
      apply WellTypedHeap.cons_pos
        (by simp [hlen_pb])
        (mul_ne_zero hp hr) (Grade.subGrade_refl _) (by simpa using hb_wk)
      have hmid : addVec (scaleVec (Grade.mul p r) (.zero :: γ₂))
          (Grade.mul (Grade.mul p r) q :: addVec (scaleVec p γ_b) γ_ctx) =
          Grade.mul (Grade.mul p r) q ::
            addVec (scaleVec (Grade.mul p r) γ₂) (addVec (scaleVec p γ_b) γ_ctx) := by
        simp [scaleVec, addVec]
      rw [hmid]
      apply WellTypedHeap.cons_pos
        (addVec_len_eq (by simp [hlen₂]) hlen_pb)
        (mul_ne_zero (mul_ne_zero hp hr) hq) (Grade.subGrade_refl _) ha
      have hrearr : addVec (scaleVec (Grade.mul (Grade.mul p r) q) γ₁)
          (addVec (scaleVec (Grade.mul p r) γ₂) (addVec (scaleVec p γ_b) γ_ctx)) =
          addVec (scaleVec p (addVec (scaleVec r (addVec (scaleVec q γ₁) γ₂)) γ_b)) γ_ctx := by
        rw [← addVec_assoc_any,
          ← scaleVec_mul (Grade.mul p r) q γ₁,
          ← scaleVec_addVec_any,
          ← scaleVec_mul p r (addVec (scaleVec q γ₁) γ₂),
          ← addVec_assoc_any,
          ← scaleVec_addVec_any]
      rw [hrearr]
      have hsub_in : SubUsage (addVec (scaleVec r (addVec (scaleVec q γ₁) γ₂)) γ_b) γ_u :=
        subUsage_trans (addVec_mono (scaleVec_mono (Grade.subGrade_refl r) hs_p) (subUsage_refl _)) hs_let
      exact wellTypedHeap_subUsage
        (addVec_mono (scaleVec_mono (Grade.subGrade_refl p) hsub_in) (subUsage_refl _)) hheap
  | eqElimBeta =>
    exact ⟨γ_u, eqElim_usage_inv hu, by simpa [Nat.sub_self, zeroVec] using hheap⟩
  | unitElimBeta =>
    obtain ⟨γ_st, γ_b, hs, hst, hb⟩ := unitElim_usage_inv hu
    have hst0 := star_usage_inv hst
    rw [← hasUsage_length hb] at hst0
    have hsub_b : SubUsage γ_b γ_u := subUsage_trans (subUsage_addVec_of_zero_sub hst0) hs
    refine ⟨γ_b, hb, ?_⟩
    simpa [Nat.sub_self, zeroVec] using wellTypedHeap_subUsage
      (addVec_mono (scaleVec_mono (Grade.subGrade_refl p) hsub_b) (subUsage_refl _)) hheap
  | @caseSumInl r C A B A₀ B₀ a _ b | @caseSumInr r C A B A₀ B₀ a _ _ =>
    obtain ⟨hr, γ_s, γ_br, hs_case, hs, hl, hb⟩ := caseSum_usage_inv hu
    first
    | (have ha := inl_usage_inv hs
       refine ⟨r :: γ_br, hl, ?_⟩)
    | (have ha := inr_usage_inv hs
       refine ⟨r :: γ_br, hb, ?_⟩)
    all_goals
      simp only [List.length_cons, hdiff1]
      have hlen_br := hasUsage_length_tail hl
      rw [show addVec (scaleVec p (r :: γ_br)) (zeroVec 1 ++ γ_ctx) =
          Grade.mul p r :: addVec (scaleVec p γ_br) γ_ctx by simp [zeroVec, scaleVec, addVec]]
      apply WellTypedHeap.cons_pos (addVec_len_eq (by simp [hlen_br]) hctx)
        (mul_ne_zero hp hr) (Grade.subGrade_refl _) ha
      rw [show addVec (scaleVec (Grade.mul p r) γ_s) (addVec (scaleVec p γ_br) γ_ctx) =
          addVec (scaleVec p (addVec (scaleVec r γ_s) γ_br)) γ_ctx by
        rw [← addVec_assoc_any, ← scaleVec_mul p r γ_s, ← scaleVec_addVec_any]]
      exact wellTypedHeap_subUsage
        (addVec_mono (scaleVec_mono (Grade.subGrade_refl p) hs_case) (subUsage_refl _)) hheap
  | @indBoxBeta P Pa Pb M step v =>
    obtain ⟨γ_s, γ_n, hlen_s, hs_ind, hst, hroll⟩ := indBox_usage_inv hu
    have hv := roll_usage_inv hroll
    have hst_wk : HasUsage (H.length + 1) (scaleVec .omega (.zero :: γ_s)) (rename (· + 1) step) := by
      have hw := hasUsage_weaken_prefix 1 hst
      have hadd : 1 + H.length = H.length + 1 := by omega
      rw [hadd] at hw
      simpa [zeroVec, scaleVec] using hw
    have hv0 : HasUsage (H.length + 1) (.one :: zeroVec H.length) (.var 0) := by
      simpa [unitVec] using HasUsage.var (n := H.length + 1) (i := 0) (by omega)
    have hib := HasUsage.indBox (P := P) (Pa := rename (· + 1) Pa) (M := rename (liftRen (· + 1)) M)
      (by simp [hlen_s]) hst_wk hv0
    have hib_vec : addVec (scaleVec .omega (.zero :: γ_s)) (.one :: zeroVec H.length) =
        .one :: scaleVec .omega γ_s := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 1; rw [← hlen_s, ← scaleVec_length .omega γ_s]; exact addVec_zero
    rw [hib_vec] at hib
    have hrec := HasUsage.lam (A := .box P Pa) hib
    have hlift := liftAllPoly_usage P Pa (.box P Pa) M hlen_s hrec hv
    have happ0 := HasUsage.appZero (a := v) hst
    have happ1 := HasUsage.appPos (by decide : Grade.one ≠ .zero) happ0 hlift
    rw [scaleVec_one, ← addVec_assoc_any, omega_addVec_idem] at happ1
    refine ⟨γ_u, HasUsage.subUsage happ1 hs_ind, ?_⟩
    simpa [Nat.sub_self, zeroVec] using hheap
  | @outNuBeta P Pa Pb S coalg seed =>
    obtain ⟨hun⟩ : Nonempty (HasUsage H.length γ_u (.unfoldNu P Pb S coalg seed)) :=
      ⟨outNu_usage_inv hu⟩
    obtain ⟨γ_c, γ_s, hlen_c, hs_unf, hc, hs⟩ := unfoldNu_usage_inv hun
    have hc_wk : HasUsage (H.length + 1) (scaleVec .omega (.zero :: γ_c)) (rename (· + 1) coalg) := by
      have hw := hasUsage_weaken_prefix 1 hc
      have hadd : 1 + H.length = H.length + 1 := by omega
      rw [hadd] at hw
      simpa [zeroVec, scaleVec] using hw
    have hv0 : HasUsage (H.length + 1) (.one :: zeroVec H.length) (.var 0) := by
      simpa [unitVec] using HasUsage.var (n := H.length + 1) (i := 0) (by omega)
    have hun1 := HasUsage.unfoldNu (P := P) (Pa := rename (· + 1) Pa) (S := rename (· + 1) S)
      (by simp [hlen_c]) hc_wk hv0
    have hun_vec : addVec (scaleVec .omega (.zero :: γ_c)) (.one :: zeroVec H.length) =
        .one :: scaleVec .omega γ_c := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 1; rw [← hlen_c, ← scaleVec_length .omega γ_c]; exact addVec_zero
    rw [hun_vec] at hun1
    have hrec := HasUsage.lam (A := S) hun1
    have hv' := HasUsage.appPos (by decide : Grade.one ≠ .zero) hc hs
    have hmap := mapPoly_usage P Pa S (.nuBox P Pa) hlen_c hrec hv'
    rw [scaleVec_one, ← addVec_assoc_any, omega_addVec_idem] at hmap
    refine ⟨γ_u, HasUsage.subUsage hmap hs_unf, ?_⟩
    simpa [Nat.sub_self, zeroVec] using hheap
  | @indIBoxBeta I D Pa Pb M step idx idx' v =>
    obtain ⟨γ_s, γ_n, hlen_s, hs_ind, hst, hroll⟩ := indIBox_usage_inv hu
    have hv := iroll_usage_inv hroll
    have hst_wk : HasUsage (H.length + 2) (scaleVec .omega (.zero :: .zero :: γ_s))
        (rename (· + 2) step) := by
      have hw := hasUsage_weaken_prefix 2 hst
      have hadd : 2 + H.length = H.length + 2 := by omega
      rw [hadd] at hw
      simpa [zeroVec, scaleVec] using hw
    have hv0 : HasUsage (H.length + 2) (.one :: .zero :: zeroVec H.length) (.var 0) := by
      simpa [unitVec, zeroVec] using HasUsage.var (n := H.length + 2) (i := 0) (by omega)
    have hib := HasUsage.indIBox (I := I) (D := D) (Pa := rename (· + 2) Pa)
      (M := rename (liftRen (liftRen (· + 2))) M) (idx := .var 1)
      (by simp [hlen_s]) hst_wk hv0
    have hib_vec : addVec (scaleVec .omega (.zero :: .zero :: γ_s)) (.one :: .zero :: zeroVec H.length) =
        .one :: .zero :: scaleVec .omega γ_s := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 2; rw [← hlen_s, ← scaleVec_length .omega γ_s]; exact addVec_zero
    rw [hib_vec] at hib
    have hrec₁ := HasUsage.lam (A := .ibox I D (rename (· + 1) Pa) (.var 0)) hib
    have hrec := HasUsage.lam (A := .box I .unitTy) hrec₁
    have hlift := liftAllIPoly_usage I D D Pa [idx'] M hlen_s hrec hv
    have happ0 := HasUsage.appZero (a := v) (HasUsage.appZero (a := idx') hst)
    have happ1 := HasUsage.appPos (by decide : Grade.one ≠ .zero) happ0 hlift
    rw [scaleVec_one, ← addVec_assoc_any, omega_addVec_idem] at happ1
    refine ⟨γ_u, HasUsage.subUsage happ1 hs_ind, ?_⟩
    simpa [Nat.sub_self, zeroVec] using hheap
  | isectBaseBeta =>
    exact ⟨γ_u, (isectIntro_usage_inv (isectBase_usage_inv hu)).1,
      by simpa [Nat.sub_self, zeroVec] using hheap⟩
  | isectFiberBeta =>
    exact ⟨γ_u, (isectIntro_usage_inv (isectFiber_usage_inv hu)).2,
      by simpa [Nat.sub_self, zeroVec] using hheap⟩
  | @bindRet q v _ =>
    obtain ⟨hq, γ_m, γ_k, hs_bind, hret, hk⟩ := bindComp_usage_inv hu
    have hv := ret_usage_inv hret
    have hlen_k : γ_k.length = H.length := by
      have := hasUsage_length hk; simp only [List.length_cons, Nat.succ.injEq] at this; exact this
    refine ⟨q :: γ_k, hk, ?_⟩
    simp only [List.length_cons, hdiff1]
    have hout : addVec (scaleVec p (q :: γ_k)) (zeroVec 1 ++ γ_ctx) =
        Grade.mul p q :: addVec (scaleVec p γ_k) γ_ctx := by
      simp [zeroVec, scaleVec, addVec]
    rw [hout]
    apply WellTypedHeap.cons_pos (addVec_len_eq (by simp [hlen_k]) hctx)
      (mul_ne_zero hp hq) (Grade.subGrade_refl _) hv
    have hrearr : addVec (scaleVec (Grade.mul p q) γ_m) (addVec (scaleVec p γ_k) γ_ctx) =
        addVec (scaleVec p (addVec (scaleVec q γ_m) γ_k)) γ_ctx := by
      rw [← addVec_assoc_any,
        ← scaleVec_mul p q γ_m,
        ← scaleVec_addVec_any]
    rw [hrearr]
    exact wellTypedHeap_subUsage
      (addVec_mono (scaleVec_mono (Grade.subGrade_refl p) hs_bind) (subUsage_refl _)) hheap
  | @fixUnfold A _ =>
    obtain ⟨γ₀, hlen₀, hs_fix, hbody⟩ := fixComp_usage_inv hu
    have hfix : HasUsage H.length (scaleVec .omega γ₀) (.fixComp A u') :=
      HasUsage.fixComp hlen₀ hbody
    have hp_om : Grade.mul p .omega = .omega := by
      cases p <;> first | exact absurd rfl hp | rfl
    refine ⟨.omega :: scaleVec .omega γ₀, hbody, ?_⟩
    simp only [List.length_cons, hdiff1]
    have hout : addVec (scaleVec p (.omega :: scaleVec .omega γ₀)) (zeroVec 1 ++ γ_ctx) =
        .omega :: addVec (scaleVec .omega γ₀) γ_ctx := by
      simp [zeroVec, scaleVec, addVec, hp_om, scaleVec_mul]
    rw [hout]
    apply WellTypedHeap.cons_pos (addVec_len_eq (by simp [hlen₀]) hctx)
      (fun h => by simp at h) (Grade.subGrade_refl _) hfix
    have habs : addVec (scaleVec .omega (scaleVec .omega γ₀)) (addVec (scaleVec .omega γ₀) γ_ctx) =
        addVec (scaleVec p (scaleVec .omega γ₀)) γ_ctx := by
      rw [← addVec_assoc_any,
        addVec_comm_any (scaleVec .omega (scaleVec .omega γ₀)) (scaleVec .omega γ₀),
        omega_absorbVec, scaleVec_mul, hp_om]
    rw [habs]
    exact wellTypedHeap_subUsage
      (addVec_mono (scaleVec_mono (Grade.subGrade_refl p) hs_fix) (subUsage_refl _)) hheap

theorem heapStepAt_usage_preservation {p : Grade} {cfg cfg' : HeapConfig}
    {ev : HeapEvent} {γ_u γ_ctx : Usage}
    (hp : p ≠ .zero)
    (hstep : HeapStepAt p cfg ev cfg')
    (hu : HasUsage cfg.heap.length γ_u cfg.term)
    (hctx : γ_ctx.length = cfg.heap.length)
    (hheap : WellTypedHeap cfg.heap (addVec (scaleVec p γ_u) γ_ctx)) :
    ∃ γ_u' : Usage,
      HasUsage cfg'.heap.length γ_u' cfg'.term ∧
      WellTypedHeap cfg'.heap
        (addVec (scaleVec p γ_u') (zeroVec (cfg'.heap.length - cfg.heap.length) ++ γ_ctx)) := by
  induction hstep generalizing γ_u γ_ctx with
  | head hh => exact headHeapStep_usage_preservation hp hh hu hctx hheap
  | @cong p' F H H' u u' _ hinner ih =>
    dsimp only at hu hctx hheap ih ⊢
    obtain ⟨hFG, γ_in, γ_F, hu_in, hF_side, hsub_outer⟩ := evalFrame_usage_inv F hu
    have hlen_in := hasUsage_length hu_in
    have hlen_F := frameSideUsage_length hF_side
    have hrearr_in : addVec (scaleVec p' (addVec (scaleVec F.holeGrade γ_in) γ_F)) γ_ctx =
        addVec (scaleVec (Grade.mul p' F.holeGrade) γ_in) (addVec (scaleVec p' γ_F) γ_ctx) := by
      rw [scaleVec_addVec_any, scaleVec_mul p' F.holeGrade γ_in, addVec_assoc_any]
    have hheap_in : WellTypedHeap H
        (addVec (scaleVec (Grade.mul p' F.holeGrade) γ_in) (addVec (scaleVec p' γ_F) γ_ctx)) := by
      rw [← hrearr_in]
      exact wellTypedHeap_subUsage
        (addVec_mono (scaleVec_mono (Grade.subGrade_refl p') hsub_outer) (subUsage_refl _)) hheap
    obtain ⟨γ_in', hu_in', hheap_out⟩ := ih (mul_ne_zero hp hFG) hu_in
      (addVec_len_eq (by simp [hlen_F]) hctx) hheap_in
    let k := H'.length - H.length
    have hle : H.length ≤ H'.length := heapStepAt_length_le hinner
    have hlen_H' : k + H.length = H'.length := by omega
    have hF_shift : FrameSideUsage H'.length (zeroVec k ++ γ_F) (F.shift k) := by
      rw [← hlen_H']; exact frameSideUsage_shift k hF_side
    have hu_out := evalFrame_plug_usage hu_in' hF_shift
    rw [EvalFrame.holeGrade_shift] at hu_out
    refine ⟨addVec (scaleVec F.holeGrade γ_in') (zeroVec k ++ γ_F), hu_out, ?_⟩
    have hzk_push : zeroVec k ++ addVec (scaleVec p' γ_F) γ_ctx =
        addVec (scaleVec p' (zeroVec k ++ γ_F)) (zeroVec k ++ γ_ctx) := by
      rw [scaleVec_append, scaleVec_zeroVec, addVec_append (by simp), addVec_zeroVec]
    have hrearr_out : addVec (scaleVec p' (addVec (scaleVec F.holeGrade γ_in') (zeroVec k ++ γ_F)))
        (zeroVec k ++ γ_ctx) =
        addVec (scaleVec (Grade.mul p' F.holeGrade) γ_in')
          (zeroVec k ++ addVec (scaleVec p' γ_F) γ_ctx) := by
      rw [scaleVec_addVec_any, scaleVec_mul p' F.holeGrade γ_in', addVec_assoc_any, ← hzk_push]
    rw [hrearr_out]
    exact hheap_out

/-! ### Well-Typed Heap Configurations, `heap_preservation`, & `heap_no_zero_deref` -/

/-- Well-typed graded heap configuration `⟨H, t⟩` at closed result type `A`:
1. `termTyped`: `substHeap H t` inhabits `A` in `λ_GDS` (`[] ; [] ⊢^1 substHeap H t : A`),
2. `usageValid`: `t` has runtime usage `γ` (`HasUsage H.length γ t`) satisfied by `WellTypedHeap H γ`. -/
structure HeapConfigTyped (cfg : HeapConfig) (A : Term) : Prop where
  termTyped  : HasQType [] [] (substHeap cfg.heap cfg.term) A
  usageValid : ∃ γ : Usage, HasUsage cfg.heap.length γ cfg.term ∧ WellTypedHeap cfg.heap γ

/-- Any closed well-typed `λ_GDS` program `[] ; [] ⊢^1 t : A` forms a valid initial heap
configuration `⟨[], t⟩` at type `A`. -/
theorem initHeapConfig_typed {t A : Term} (ht : HasQType [] [] t A) :
    HeapConfigTyped ⟨[], t⟩ A where
  termTyped  := by simpa using ht
  usageValid := ⟨[], hasQType_to_usage ht, WellTypedHeap.nil⟩

/-- **Heap Type & Resource Preservation (`heap_preservation`)**:
Every operational heap step `HeapStep cfg cfg'` preserves both closed dependent typing and exact
per-cell resource accounting across the graded heap. -/
theorem heap_preservation {cfg cfg' : HeapConfig} {A : Term}
    (htyped : HeapConfigTyped cfg A) (hstep : HeapStep cfg cfg') :
    HeapConfigTyped cfg' A := by
  refine ⟨subject_reduction_and_linear_conservation htyped.termTyped
    (heap_simulates_step htyped.termTyped hstep), ?_⟩
  obtain ⟨ev, hev⟩ := hstep
  obtain ⟨γ, hu, hheap⟩ := htyped.usageValid
  have hlen_γ := hasUsage_length hu
  have hinit : addVec (scaleVec .one γ) (zeroVec cfg.heap.length) = γ := by
    rw [scaleVec_one, ← hlen_γ]; exact addVec_zero
  obtain ⟨γ', hu', hheap'⟩ := heapStepAt_usage_preservation (by decide : Grade.one ≠ .zero)
    hev hu (zeroVec_length _) (hinit.symm ▸ hheap)
  have hlen_γ' := hasUsage_length hu'
  have hle := heapStepAt_length_le hev
  have hz_out : zeroVec (cfg'.heap.length - cfg.heap.length) ++ zeroVec cfg.heap.length =
      zeroVec cfg'.heap.length := by
    rw [← zeroVec_append]
    exact congrArg zeroVec (by omega)
  have hout : addVec (scaleVec .one γ')
      (zeroVec (cfg'.heap.length - cfg.heap.length) ++ zeroVec cfg.heap.length) = γ' := by
    rw [hz_out, scaleVec_one, ← hlen_γ']; exact addVec_zero
  rw [hout] at hheap'
  exact ⟨γ', hu', hheap'⟩

/-- Multi-step preservation across `HeapSteps`. -/
theorem heap_preservation_steps {cfg cfg' : HeapConfig} {A : Term}
    (htyped : HeapConfigTyped cfg A) (hsteps : HeapSteps cfg cfg') :
    HeapConfigTyped cfg' A := by
  induction hsteps with
  | refl _ => exact htyped
  | step hs _ ih => exact ih (heap_preservation htyped hs)

/-- Multi-step preservation across `HeapTrace`. -/
theorem heap_preservation_trace {cfg cfg' : HeapConfig} {evs : List HeapEvent} {A : Term}
    (htyped : HeapConfigTyped cfg A) (htr : HeapTrace cfg evs cfg') :
    HeapConfigTyped cfg' A :=
  heap_preservation_steps htyped htr.toSteps

/-- Decomposing `HasUsage` along an arbitrary evaluation context `K : EvalCtx`. -/
theorem evalCtx_usage_inv {n : Nat} {γ : Usage} (K : EvalCtx) {u : Term}
    (h : HasUsage n γ (K.plug u)) :
    K.holeGrade ≠ .zero ∧ ∃ γ_u γ_K : Usage,
      γ_K.length = n ∧
      HasUsage n γ_u u ∧
      SubUsage (addVec (scaleVec K.holeGrade γ_u) γ_K) γ := by
  induction K generalizing γ with
  | nil =>
    refine ⟨by decide, γ, zeroVec n, zeroVec_length n, h, ?_⟩
    have hvec : addVec (scaleVec .one γ) (zeroVec n) = γ := by
      rw [scaleVec_one, ← hasUsage_length h]; exact addVec_zero
    dsimp only [EvalCtx.holeGrade]; rw [hvec]; exact subUsage_refl γ
  | cons F Fs ih =>
    obtain ⟨hFG, γ_mid, γ_F, hu_mid, hF_side, hsub_F⟩ := evalFrame_usage_inv F h
    obtain ⟨hFsG, γ_u, γ_Fs, hlen_Fs, hu, hsub_Fs⟩ := ih hu_mid
    have hlen_F := frameSideUsage_length hF_side
    refine ⟨mul_ne_zero hFG hFsG, γ_u, addVec (scaleVec F.holeGrade γ_Fs) γ_F,
      addVec_len_eq (by simp [hlen_Fs]) hlen_F, hu, ?_⟩
    have hrearr : addVec (scaleVec (Grade.mul F.holeGrade (EvalCtx.holeGrade Fs)) γ_u)
        (addVec (scaleVec F.holeGrade γ_Fs) γ_F) =
        addVec (scaleVec F.holeGrade (addVec (scaleVec (EvalCtx.holeGrade Fs) γ_u) γ_Fs)) γ_F := by
      rw [← addVec_assoc_any,
        ← scaleVec_mul F.holeGrade (EvalCtx.holeGrade Fs) γ_u,
        ← scaleVec_addVec_any]
    dsimp only [EvalCtx.holeGrade]; rw [hrearr]
    exact subUsage_trans
      (addVec_mono (scaleVec_mono (Grade.subGrade_refl F.holeGrade) hsub_Fs) (subUsage_refl γ_F))
      hsub_F

private theorem lookupCtx_of_lt {α : Type} {xs : List α} {i : Nat} (hi : i < xs.length) :
    ∃ x : α, lookupCtx xs i = some x := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨x, rfl⟩
    | succ j => exact ih (Nat.lt_of_succ_lt_succ hi)

/-- **Zero-Grade Dereference Freedom (`heap_no_zero_deref`)**:
In any well-typed heap configuration `⟨H, K.plug (.var i)⟩` with `.var i` in runtime dereference
position (`K : EvalCtx`), de Bruijn index `i` resolves to a valid heap cell `c` with
`c.grade ≠ .zero`, `consumeGrade c.grade ≠ none`, and a guaranteed non-faulting dereference
transition `HeapStepEv ⟨H, K.plug (.var i)⟩ (.deref (H.length - 1 - i)) cfg'`. -/
theorem heap_no_zero_deref {H : Heap} {K : EvalCtx} {i : Nat} {A : Term}
    (htyped : HeapConfigTyped ⟨H, K.plug (.var i)⟩ A) :
    ∃ c : HeapCell,
      lookupCtx H i = some c ∧
      c.grade ≠ .zero ∧
      consumeGrade c.grade ≠ none ∧
      (∃ cfg' : HeapConfig,
        HeapStepEv ⟨H, K.plug (.var i)⟩ (.deref (H.length - 1 - i)) cfg') := by
  obtain ⟨γ, hu, hheap⟩ := htyped.usageValid
  dsimp only at hu hheap
  obtain ⟨hKG, γ_var, γ_K, hlen_K, hvar, hsub_K⟩ := evalCtx_usage_inv K hu
  obtain ⟨hi_lt, hsub_var⟩ := var_usage_inv hvar
  obtain ⟨c, hlk⟩ := lookupCtx_of_lt hi_lt
  have hmono : SubUsage (addVec (unitVec H.length i K.holeGrade) γ_K) γ := by
    rw [← scaleVec_unitVec K.holeGrade H.length i]
    exact subUsage_trans
      (addVec_mono (scaleVec_mono (Grade.subGrade_refl K.holeGrade) hsub_var) (subUsage_refl γ_K))
      hsub_K
  obtain ⟨g', hcons, _⟩ := wellTypedHeap_consumeAt hKG hlk hlen_K
    (wellTypedHeap_subUsage hmono hheap)
  have ⟨_, hcnz⟩ := consumeAt_ne_zero_of_some hcons
  have hcg_ne : consumeGrade c.grade ≠ none := by
    cases hc : c.grade with
    | zero => exact absurd hc hcnz
    | one | omega => simp [consumeGrade]
  have hhead : HeapStepAt (Grade.mul .one K.holeGrade) ⟨H, .var i⟩ (.deref (H.length - 1 - i))
      ⟨updateCellGrade H i g', rename (· + (i + 1)) c.val⟩ := by
    rw [Grade.one_mul]
    exact HeapStepAt.head (HeadHeapStep.deref hlk hcons)
  exact ⟨c, hlk, hcnz, hcg_ne, ⟨_, heapStepAt_evalCtx_plug K hhead⟩⟩

/-! ### Heap Progress & Full Heap Type/Resource Safety (`heap_progress`, `heap_type_safety`) -/

private theorem isValue_psubst (σ : Nat → Term) {t : Term} (hv : IsValue t) :
    IsValue (psubst σ t) := by
  induction t with
  | ret e ih => exact ih hv
  | var | app | letPair | eqElim | absurd | unitElim | caseSum
  | indBox | outNu | indIBox | isectBase | isectFiber | bindComp | fixComp => exact hv.elim
  | _ => trivial

private theorem canonicalForm_of_psubst {σ : Nat → Term} {h : TypeHeadTag} {u : Term}
    (hv : IsValue u) (hc : CanonicalForm h (psubst σ u)) :
    CanonicalForm h u := by
  cases h <;> cases u <;> simp only [psubst, CanonicalForm, typeHead?] at hv hc ⊢
  all_goals first
    | exact hv.elim
    | exact hc.elim
    | rfl
    | (cases hc; done)
    | (rcases hc with ⟨_, rfl⟩; exact ⟨_, rfl⟩)
    | (rcases hc with ⟨_, h⟩; cases h <;> exact ⟨_, rfl⟩)
    | (rcases hc with ⟨_, _, h⟩; cases h <;> exact ⟨_, _, rfl⟩)
    | (rcases hc with ⟨_, _, _, _, h⟩; cases h <;> exact ⟨_, _, _, _, rfl⟩)
    | (rcases hc with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h <;>
        first | exact .inl ⟨_, _, _, rfl⟩ | exact .inr ⟨_, _, _, rfl⟩)
    | (rcases hc with ⟨_, h, _⟩; cases h <;> exact ⟨_, rfl, hv⟩)
    | (rcases hc with ⟨_, _, _, h⟩; cases h <;> exact ⟨_, _, _, rfl⟩)

private theorem heap_progress_frame {p : Grade} {H : Heap} (F : EvalFrame) {u A : Term}
    {γ_u γ_ctx : Usage}
    (hp : p ≠ .zero)
    (ht : HasQType [] [] (substHeap H (F.plug u)) A)
    (hu : HasUsage H.length γ_u (F.plug u))
    (hctx : γ_ctx.length = H.length)
    (hheap : WellTypedHeap H (addVec (scaleVec p γ_u) γ_ctx))
    (ih : ∀ {p' : Grade} {B : Term} {γ_in γ_c : Usage},
      p' ≠ .zero → HasQType [] [] (substHeap H u) B → HasUsage H.length γ_in u →
      γ_c.length = H.length → WellTypedHeap H (addVec (scaleVec p' γ_in) γ_c) →
      IsValue u ∨ ∃ ev H' u', HeapStepAt p' ⟨H, u⟩ ev ⟨H', u'⟩) :
    IsValue (F.plug u) ∨ ∃ ev H' t', HeapStepAt p ⟨H, F.plug u⟩ ev ⟨H', t'⟩ := by
  obtain ⟨B, hu_t, hhead⟩ := evalFrame_closed_hole_typed F ht
  obtain ⟨hFG, γ_in, γ_F, hu_in, hF_side, hsub_outer⟩ := evalFrame_usage_inv F hu
  have hlen_F := frameSideUsage_length hF_side
  have hrearr : addVec (scaleVec p (addVec (scaleVec F.holeGrade γ_in) γ_F)) γ_ctx =
      addVec (scaleVec (Grade.mul p F.holeGrade) γ_in) (addVec (scaleVec p γ_F) γ_ctx) := by
    rw [scaleVec_addVec_any, scaleVec_mul p F.holeGrade γ_in, addVec_assoc_any]
  have hheap_in : WellTypedHeap H
      (addVec (scaleVec (Grade.mul p F.holeGrade) γ_in) (addVec (scaleVec p γ_F) γ_ctx)) := by
    rw [← hrearr]
    exact wellTypedHeap_subUsage
      (addVec_mono (scaleVec_mono (Grade.subGrade_refl p) hsub_outer) (subUsage_refl _)) hheap
  rcases ih (mul_ne_zero hp hFG) hu_t hu_in (addVec_len_eq (by simp [hlen_F]) hctx) hheap_in with
    hv | ⟨ev, H', u', hs⟩
  · have hcan := fun tg (htg : F.scrutHead = some tg) =>
      canonicalForm_of_psubst hv (closed_canonical_values (isValue_psubst _ hv) hu_t (hhead tg htg))
    cases F with
    | retCong => exact .inl hv
    | appFun q a => obtain ⟨_, _, rfl⟩ := hcan _ rfl; exact .inr ⟨_, _, _, .head .appBeta⟩
    | letPairScrut q r C body => obtain ⟨_, _, _, _, rfl⟩ := hcan _ rfl; exact .inr ⟨_, _, _, .head .letPairBeta⟩
    | absurdScrut _ => exact (hcan _ rfl).elim
    | unitElimScrut _ _ => obtain rfl := hcan _ rfl; exact .inr ⟨_, _, _, .head .unitElimBeta⟩
    | caseSumScrut _ _ _ _ _ _ =>
      rcases hcan _ rfl with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · exact .inr ⟨_, _, _, .head .caseSumInl⟩
      · exact .inr ⟨_, _, _, .head .caseSumInr⟩
    | indBoxScrut _ _ _ _ => obtain ⟨_, _, rfl⟩ := hcan _ rfl; exact .inr ⟨_, _, _, .head .indBoxBeta⟩
    | outNuScrut _ _ => obtain ⟨_, _, _, _, rfl⟩ := hcan _ rfl; exact .inr ⟨_, _, _, .head .outNuBeta⟩
    | indIBoxScrut _ _ _ _ _ _ => obtain ⟨_, _, _, rfl⟩ := hcan _ rfl; exact .inr ⟨_, _, _, .head .indIBoxBeta⟩
    | isectBaseCong => obtain ⟨_, _, _, _, rfl⟩ := hcan _ rfl; exact .inr ⟨_, _, _, .head .isectBaseBeta⟩
    | isectFiberCong => obtain ⟨_, _, _, _, rfl⟩ := hcan _ rfl; exact .inr ⟨_, _, _, .head .isectFiberBeta⟩
    | bindLeft _ _ => obtain ⟨_, rfl, _⟩ := hcan _ rfl; exact .inr ⟨_, _, _, .head .bindRet⟩
  · exact .inr ⟨ev, H', _, .cong F hs⟩

theorem heap_progress_at {p : Grade} {H : Heap} {t A : Term} {γ_u γ_ctx : Usage}
    (hp : p ≠ .zero)
    (ht : HasQType [] [] (substHeap H t) A)
    (hu : HasUsage H.length γ_u t)
    (hctx : γ_ctx.length = H.length)
    (hheap : WellTypedHeap H (addVec (scaleVec p γ_u) γ_ctx)) :
    IsValue t ∨ ∃ ev H' t', HeapStepAt p ⟨H, t⟩ ev ⟨H', t'⟩ := by
  induction t generalizing p A γ_u γ_ctx with
  | var i =>
    obtain ⟨hi_lt, hsub_var⟩ := var_usage_inv hu
    obtain ⟨c, hlk⟩ := lookupCtx_of_lt hi_lt
    have hmono : SubUsage (addVec (unitVec H.length i p) γ_ctx) (addVec (scaleVec p γ_u) γ_ctx) := by
      rw [← scaleVec_unitVec p H.length i]
      exact addVec_mono (scaleVec_mono (Grade.subGrade_refl p) hsub_var) (subUsage_refl γ_ctx)
    obtain ⟨g', hcons, _⟩ := wellTypedHeap_consumeAt hp hlk hctx (wellTypedHeap_subUsage hmono hheap)
    exact .inr ⟨_, _, _, .head (.deref hlk hcons)⟩
  | eqElim _ _ _ _ _ _ => exact .inr ⟨_, _, _, .head .eqElimBeta⟩
  | fixComp _ _ => exact .inr ⟨_, _, _, .head .fixUnfold⟩
  | app q f a ihf _ =>
    exact heap_progress_frame (.appFun q a) hp ht hu hctx hheap ihf
  | letPair q r C s body _ ihs _ =>
    exact heap_progress_frame (.letPairScrut q r C body) hp ht hu hctx hheap ihs
  | absurd A₀ e _ ihe =>
    exact heap_progress_frame (.absurdScrut A₀) hp ht hu hctx hheap ihe
  | unitElim C u body _ ihu _ =>
    exact heap_progress_frame (.unitElimScrut C body) hp ht hu hctx hheap ihu
  | caseSum r C A₀ B₀ s l b _ _ _ ihs _ _ =>
    exact heap_progress_frame (.caseSumScrut r C A₀ B₀ l b) hp ht hu hctx hheap ihs
  | indBox P Pa M step s _ _ _ ihs =>
    exact heap_progress_frame (.indBoxScrut P Pa M step) hp ht hu hctx hheap ihs
  | outNu P Pa t _ iht =>
    exact heap_progress_frame (.outNuScrut P Pa) hp ht hu hctx hheap iht
  | indIBox I D Pa M step idx s _ _ _ _ ihs =>
    exact heap_progress_frame (.indIBoxScrut I D Pa M step idx) hp ht hu hctx hheap ihs
  | isectBase m ihm =>
    exact heap_progress_frame .isectBaseCong hp ht hu hctx hheap ihm
  | isectFiber m ihm =>
    exact heap_progress_frame .isectFiberCong hp ht hu hctx hheap ihm
  | ret e ihe =>
    exact heap_progress_frame .retCong hp ht hu hctx hheap ihe
  | bindComp q m k ihm _ =>
    exact heap_progress_frame (.bindLeft q k) hp ht hu hctx hheap ihm
  | _ => exact .inl trivial

/-- **Direct Graded Heap Progress (`heap_progress`)**:
Every well-typed graded heap configuration `⟨H, t⟩` across all 31 `Term` constructors is either
already an operational value (`IsValue t`) or takes a guaranteed non-faulting `HeapStep`. -/
theorem heap_progress {cfg : HeapConfig} {A : Term}
    (htyped : HeapConfigTyped cfg A) :
    IsValue cfg.term ∨ ∃ cfg' : HeapConfig, HeapStep cfg cfg' := by
  obtain ⟨γ, hu, hheap⟩ := htyped.usageValid
  have hinit : addVec (scaleVec .one γ) (zeroVec cfg.heap.length) = γ := by
    rw [scaleVec_one, ← hasUsage_length hu]; exact addVec_zero
  rcases heap_progress_at (by decide : Grade.one ≠ .zero) htyped.termTyped hu
    (zeroVec_length _) (hinit.symm ▸ hheap) with hv | ⟨ev, H', t', hs⟩
  · exact .inl hv
  · exact .inr ⟨⟨H', t'⟩, ev, hs⟩

/-- **Graded Heap Type & Resource Safety (`heap_type_safety`)**:
Combining `heap_preservation_steps`, `heap_progress`, and `heap_no_zero_deref`: along any
multi-step execution `HeapSteps cfg cfg'` from a well-typed configuration `HeapConfigTyped cfg A`,
`cfg'` remains well-typed, is never stuck (`IsValue cfg'.term ∨ ∃ cfg'', HeapStep cfg' cfg''`),
and never exposes a `0`-graded or already-consumed linear cell in runtime dereference position. -/
theorem heap_type_safety {cfg cfg' : HeapConfig} {A : Term}
    (htyped : HeapConfigTyped cfg A) (hsteps : HeapSteps cfg cfg') :
    HeapConfigTyped cfg' A ∧
    (IsValue cfg'.term ∨ ∃ cfg'' : HeapConfig, HeapStep cfg' cfg'') ∧
    (∀ (K : EvalCtx) (i : Nat), cfg'.term = K.plug (.var i) →
      ∃ c : HeapCell,
        lookupCtx cfg'.heap i = some c ∧
        c.grade ≠ .zero ∧
        consumeGrade c.grade ≠ none) := by
  have htyped' := heap_preservation_steps htyped hsteps
  refine ⟨htyped', heap_progress htyped', fun K i hplug => ?_⟩
  cases cfg' with
  | mk H' t' =>
    dsimp only at hplug ⊢
    subst hplug
    obtain ⟨c, hlk, hnz, hcg, _⟩ := heap_no_zero_deref htyped'
    exact ⟨c, hlk, hnz, hcg⟩

/-! ## 5. Zero-Grade Heap Non-Interference & Single-Pointer Linear Consumption -/

/-! ### 5.1 Zero-Grade Heap Equivalence & Runtime Heap Erasure -/

/-- Two heaps are `ZeroCellEquiv` when they have identical cell grades everywhere and identical
stored values at every non-zero cell (`1` or `ω`), allowing arbitrary term replacements inside
`0`-graded cells. -/
inductive ZeroCellEquiv : Heap → Heap → Prop where
  | nil : ZeroCellEquiv [] []
  | cons_zero (v₁ v₂ : Term) {H₁ H₂ : Heap} :
      ZeroCellEquiv H₁ H₂ →
      ZeroCellEquiv ({ val := v₁, grade := .zero } :: H₁)
                    ({ val := v₂, grade := .zero } :: H₂)
  | cons_pos {g : Grade} (hg : g ≠ .zero) (v : Term) {H₁ H₂ : Heap} :
      ZeroCellEquiv H₁ H₂ →
      ZeroCellEquiv ({ val := v, grade := g } :: H₁)
                    ({ val := v, grade := g } :: H₂)

theorem ZeroCellEquiv.cons_same (c : HeapCell) {H₁ H₂ : Heap}
    (h : ZeroCellEquiv H₁ H₂) : ZeroCellEquiv (c :: H₁) (c :: H₂) := by
  cases c with
  | mk v g =>
    by_cases hg : g = .zero
    · subst hg; exact ZeroCellEquiv.cons_zero v v h
    · exact ZeroCellEquiv.cons_pos hg v h

theorem ZeroCellEquiv.refl (H : Heap) : ZeroCellEquiv H H := by
  induction H with
  | nil => exact ZeroCellEquiv.nil
  | cons c _ ih => exact ih.cons_same c

theorem ZeroCellEquiv.symm {H₁ H₂ : Heap} (h : ZeroCellEquiv H₁ H₂) :
    ZeroCellEquiv H₂ H₁ := by
  induction h with
  | nil => exact ZeroCellEquiv.nil
  | cons_zero v₁ v₂ _ ih => exact ZeroCellEquiv.cons_zero v₂ v₁ ih
  | cons_pos hg v _ ih => exact ZeroCellEquiv.cons_pos hg v ih

theorem ZeroCellEquiv.trans {H₁ H₂ H₃ : Heap}
    (h₁₂ : ZeroCellEquiv H₁ H₂) (h₂₃ : ZeroCellEquiv H₂ H₃) :
    ZeroCellEquiv H₁ H₃ := by
  induction h₁₂ generalizing H₃ with
  | nil => cases h₂₃; exact ZeroCellEquiv.nil
  | cons_zero v₁ _ _ ih =>
    cases h₂₃ with
    | cons_zero _ v₃ hrest => exact ZeroCellEquiv.cons_zero v₁ v₃ (ih hrest)
    | cons_pos hg _ _ => exact absurd rfl hg
  | cons_pos hg v _ ih =>
    cases h₂₃ with
    | cons_zero _ _ _ => exact absurd rfl hg
    | cons_pos _ _ hrest => exact ZeroCellEquiv.cons_pos hg v (ih hrest)

theorem ZeroCellEquiv.length_eq {H₁ H₂ : Heap} (h : ZeroCellEquiv H₁ H₂) :
    H₁.length = H₂.length := by
  induction h with
  | nil => rfl
  | cons_zero _ _ _ ih | cons_pos _ _ _ ih => simp [ih]

theorem ZeroCellEquiv.heapGrades_eq {H₁ H₂ : Heap} (h : ZeroCellEquiv H₁ H₂) :
    heapGrades H₁ = heapGrades H₂ := by
  induction h with
  | nil => rfl
  | cons_zero _ _ _ ih | cons_pos _ _ _ ih =>
    simp only [heapGrades, List.map_cons]
    exact congrArg (_ :: ·) ih

theorem ZeroCellEquiv.wellTypedHeap_iff {H₁ H₂ : Heap} {γ : Usage}
    (h : ZeroCellEquiv H₁ H₂) : WellTypedHeap H₁ γ ↔ WellTypedHeap H₂ γ := by
  have dir : ∀ {A B : Heap} {δ : Usage}, ZeroCellEquiv A B → WellTypedHeap A δ → WellTypedHeap B δ := by
    intro A B δ heq hw
    induction heq generalizing δ with
    | nil => cases hw; exact WellTypedHeap.nil
    | cons_zero _ _ _ ih =>
      cases hw with
      | cons_zero _ hq htail => exact WellTypedHeap.cons_zero rfl hq (ih htail)
      | cons_pos _ hcnz _ _ _ => exact absurd rfl hcnz
    | @cons_pos g hg v A' B' hrest ih =>
      cases hw with
      | cons_zero hcz _ _ => exact absurd hcz hg
      | cons_pos hlen _ hq hval htail =>
        have hlen' : _ = B'.length := hlen.trans hrest.length_eq
        have hval' := hrest.length_eq ▸ hval
        exact WellTypedHeap.cons_pos hlen' hg hq hval' (ih htail)
  exact ⟨dir h, dir h.symm⟩

/-- Replaces `val` with `newVal` inside de Bruijn cell `i` whenever cell `i` has grade `.zero`
(leaving non-zero cells and out-of-bounds indices unchanged). -/
def modifyZeroCell : Heap → Nat → Term → Heap
  | [], _, _              => []
  | c :: cs, 0, newVal    =>
      match c.grade with
      | .zero => { val := newVal, grade := .zero } :: cs
      | _     => c :: cs
  | c :: cs, i + 1, newVal => c :: modifyZeroCell cs i newVal

theorem zeroCellEquiv_modifyZeroCell (H : Heap) (i : Nat) (newVal : Term) :
    ZeroCellEquiv H (modifyZeroCell H i newVal) := by
  induction H generalizing i with
  | nil => exact ZeroCellEquiv.nil
  | cons c cs ih =>
    cases i with
    | zero =>
      cases c with
      | mk v g =>
        cases g with
        | zero => exact ZeroCellEquiv.cons_zero v newVal (ZeroCellEquiv.refl cs)
        | one => exact ZeroCellEquiv.cons_pos (by decide) v (ZeroCellEquiv.refl cs)
        | omega => exact ZeroCellEquiv.cons_pos (by decide) v (ZeroCellEquiv.refl cs)
    | succ i => exact (ih i).cons_same c

/-- Erased runtime heap cell: `0`-graded cell payloads erase to `.rUnit`. -/
structure RHeapCell where
  val   : RTerm
  grade : Grade
  deriving DecidableEq, Repr, Inhabited

/-- Erases a single `HeapCell`, discarding `0`-graded term payloads. -/
def eraseCell (c : HeapCell) : RHeapCell where
  val   := match c.grade with | .zero => .rUnit | .one | .omega => erase c.val
  grade := c.grade

/-- Erases an entire `Heap` to its runtime store representation. -/
def eraseHeap (H : Heap) : List RHeapCell :=
  H.map eraseCell

/-- Erased runtime heap configuration. -/
structure RHeapConfig where
  heap : List RHeapCell
  term : RTerm
  deriving DecidableEq, Repr, Inhabited

/-- Erases a `HeapConfig` to `RHeapConfig`. -/
def eraseConfig (cfg : HeapConfig) : RHeapConfig :=
  ⟨eraseHeap cfg.heap, erase cfg.term⟩

theorem eraseHeap_eq_of_zeroCellEquiv {H₁ H₂ : Heap} (h : ZeroCellEquiv H₁ H₂) :
    eraseHeap H₁ = eraseHeap H₂ := by
  induction h with
  | nil => rfl
  | cons_zero _ _ _ ih =>
    simp only [eraseHeap, eraseCell, List.map_cons]
    exact congrArg (_ :: ·) ih
  | @cons_pos g hg _ _ _ _ ih =>
    cases g with
    | zero => exact absurd rfl hg
    | one | omega =>
      simp only [eraseHeap, eraseCell, List.map_cons]
      exact congrArg (_ :: ·) ih

theorem eraseConfig_eq_of_zeroCellEquiv {H₁ H₂ : Heap} (h : ZeroCellEquiv H₁ H₂) (t : Term) :
    eraseConfig ⟨H₁, t⟩ = eraseConfig ⟨H₂, t⟩ := by
  simp [eraseConfig, eraseHeap_eq_of_zeroCellEquiv h]

/-- In any term with `HasUsage n γ t`, a variable `i` of grade `.zero` in `γ` never occurs free
in `erase t`. -/
theorem erase_unused_of_zero_usage {n : Nat} {γ : Usage} {t : Term}
    (ht : HasUsage n γ t) :
    ∀ i : Nat, lookupGrade γ i = .zero → rFreeIn i (erase t) = false := by
  induction ht with
  | @var m idx hlt =>
    intro i hi
    simp only [erase, rFreeIn]
    by_cases heq : idx = i
    · subst heq; rw [lookupGrade_unitVec_self hlt .one] at hi; cases hi
    · simp [heq]
  | @zeroForm _ tm hzf =>
    intro i _
    cases tm <;> first | rfl | cases hzf
  | @lam _ _ q _ _ _ ihb =>
    intro i hi
    cases q with
    | zero => exact rFreeIn_rSubst0_unit (ihb (i + 1) hi)
    | one | omega => exact ihb (i + 1) hi
  | appZero _ ihf =>
    intro i hi; exact ihf i hi
  | @appPos _ γ₁ γ₂ q _ _ hq hf ha ihf iha =>
    intro i hi
    have hl : γ₁.length = (scaleVec q γ₂).length := by simp [hasUsage_length hf, hasUsage_length ha]
    rw [lookupGrade_addVec _ _ hl i, lookupGrade_scaleVec] at hi
    obtain ⟨hi₁, hi₂⟩ := Grade.add_eq_zero_iff.mp hi
    have hi₂' := Grade.mul_eq_zero_of_ne_zero hq hi₂
    cases q with
    | zero => exact absurd rfl hq
    | one | omega =>
      simp only [erase, rFreeIn]; rw [ihf i hi₁, iha i hi₂']; rfl
  | pairZero _ ihb =>
    intro i hi; exact ihb i hi
  | @pairPos _ γ₁ γ₂ q _ _ _ _ hq ha hb iha ihb =>
    intro i hi
    have hl : (scaleVec q γ₁).length = γ₂.length := by simp [hasUsage_length ha, hasUsage_length hb]
    rw [lookupGrade_addVec _ _ hl i, lookupGrade_scaleVec] at hi
    obtain ⟨hi₁, hi₂⟩ := Grade.add_eq_zero_iff.mp hi
    have hi₁' := Grade.mul_eq_zero_of_ne_zero hq hi₁
    cases q with
    | zero => exact absurd rfl hq
    | one | omega =>
      simp only [erase, rFreeIn]; rw [iha i hi₁', ihb i hi₂]; rfl
  | @letPair m γ_s γ_b q r _ _ _ hr hs hbody ihs ihb =>
    intro i hi
    have hlb : γ_b.length = m := by
      have := hasUsage_length hbody; simp only [List.length_cons, Nat.succ.injEq] at this; exact this
    have hl : (scaleVec r γ_s).length = γ_b.length := by simp [hasUsage_length hs, hlb]
    rw [lookupGrade_addVec _ _ hl i, lookupGrade_scaleVec] at hi
    obtain ⟨hi_s, hi_b⟩ := Grade.add_eq_zero_iff.mp hi
    have hi_s' := Grade.mul_eq_zero_of_ne_zero hr hi_s
    cases q with
    | zero =>
      simp only [erase, rFreeIn]
      rw [ihs i hi_s', rFreeIn_rDropFst (ihb (i + 2) hi_b)]; rfl
    | one | omega =>
      simp only [erase, rFreeIn]; rw [ihs i hi_s', ihb (i + 2) hi_b]; rfl
  | eqElim _ ihr => intro i hi; exact ihr i hi
  | absurd _ ihe => intro i hi; exact ihe i hi
  | @unitElim _ γ_u γ_b _ _ _ hu hb ihu ihb =>
    intro i hi
    have hl : γ_u.length = γ_b.length := (hasUsage_length hu).trans (hasUsage_length hb).symm
    rw [lookupGrade_addVec _ _ hl i] at hi
    obtain ⟨hi_u, hi_b⟩ := Grade.add_eq_zero_iff.mp hi
    simp only [erase, rFreeIn]; rw [ihu i hi_u, ihb i hi_b]; rfl
  | inl _ iha => intro i hi; exact iha i hi
  | inr _ ihb => intro i hi; exact ihb i hi
  | @caseSum m γ_s γ_br r _ _ _ _ _ _ hr hs hl_u _ ihs ihl ihr =>
    intro i hi
    have hl_br : γ_br.length = m := by
      have := hasUsage_length hl_u; simp only [List.length_cons, Nat.succ.injEq] at this; exact this
    have hl : (scaleVec r γ_s).length = γ_br.length := by simp [hasUsage_length hs, hl_br]
    rw [lookupGrade_addVec _ _ hl i, lookupGrade_scaleVec] at hi
    obtain ⟨hi_s, hi_br⟩ := Grade.add_eq_zero_iff.mp hi
    have hi_s' := Grade.mul_eq_zero_of_ne_zero hr hi_s
    simp only [erase, rFreeIn]
    rw [ihs i hi_s', ihl (i + 1) hi_br, ihr (i + 1) hi_br]; rfl
  | roll _ iha | outNu _ iha | iroll _ iha => intro i hi; exact iha i hi
  | @indBox _ γ_s γ_n _ _ _ _ _ hlen_s _ hs ihst ihs =>
    intro i hi
    have hl : (scaleVec .omega γ_s).length = γ_n.length := by simp [hlen_s, hasUsage_length hs]
    rw [lookupGrade_addVec _ _ hl i] at hi
    obtain ⟨hi_st, hi_s⟩ := Grade.add_eq_zero_iff.mp hi
    simp only [erase, rFreeIn]; rw [ihst i hi_st, ihs i hi_s]; rfl
  | @unfoldNu _ γ_s γ_n _ _ _ _ _ hlen_s _ hs ihst ihs =>
    intro i hi
    have hl : (scaleVec .omega γ_s).length = γ_n.length := by simp [hlen_s, hasUsage_length hs]
    rw [lookupGrade_addVec _ _ hl i] at hi
    obtain ⟨hi_st, hi_s⟩ := Grade.add_eq_zero_iff.mp hi
    simp only [erase, rFreeIn]; rw [ihst i hi_st, ihs i hi_s]; rfl
  | @indIBox _ γ_s γ_n _ _ _ _ _ _ _ hlen_s _ hs ihst ihs =>
    intro i hi
    have hl : (scaleVec .omega γ_s).length = γ_n.length := by simp [hlen_s, hasUsage_length hs]
    rw [lookupGrade_addVec _ _ hl i] at hi
    obtain ⟨hi_st, hi_s⟩ := Grade.add_eq_zero_iff.mp hi
    simp only [erase, rFreeIn]; rw [ihst i hi_st, ihs i hi_s]; rfl
  | isectIntro _ _ ihw _ => intro i hi; exact ihw i hi
  | isectBase _ ihm => intro i hi; exact ihm i hi
  | isectFiber _ ihm => intro i hi; exact ihm i hi
  | ret _ ihe => intro i hi; exact ihe i hi
  | @bindComp m γ_m γ_k q _ _ hq hm_u hk_u ihm ihk =>
    intro i hi
    have hl_k : γ_k.length = m := by
      have := hasUsage_length hk_u; simp only [List.length_cons, Nat.succ.injEq] at this; exact this
    have hl : (scaleVec q γ_m).length = γ_k.length := by simp [hasUsage_length hm_u, hl_k]
    rw [lookupGrade_addVec _ _ hl i, lookupGrade_scaleVec] at hi
    obtain ⟨hi_m, hi_k⟩ := Grade.add_eq_zero_iff.mp hi
    have hi_m' := Grade.mul_eq_zero_of_ne_zero hq hi_m
    simp only [erase, rFreeIn]; rw [ihm i hi_m', ihk (i + 1) hi_k]; rfl
  | fixComp _ _ ihb => intro i hi; exact ihb (i + 1) hi
  | subUsage _ hsub ih =>
    intro i hi
    have hle := lookupGrade_subUsage hsub i
    rw [hi] at hle
    exact ih i (Grade.subGrade_zero_inv hle)

theorem erase_heapSub_eq_of_nonzero {H₁ H₂ : Heap} {γ : Usage}
    (heq : ZeroCellEquiv H₁ H₂)
    (hheap : WellTypedHeap H₁ γ) :
    ∀ i : Nat, lookupGrade γ i ≠ .zero → erase (heapSub H₁ i) = erase (heapSub H₂ i) := by
  induction heq generalizing γ with
  | nil =>
    cases hheap; intro i hi; exact absurd rfl hi
  | cons_zero _ _ _ ih =>
    cases hheap with
    | cons_zero _ hq htail =>
      intro i hi
      cases i with
      | zero => exact absurd (Grade.subGrade_zero_inv hq) hi
      | succ j => exact ih htail j hi
    | cons_pos _ hcnz _ _ _ => exact absurd rfl hcnz
  | @cons_pos g hg v cs₁ cs₂ hrest ih =>
    cases hheap with
    | cons_zero hcz _ _ => exact absurd hcz hg
    | @cons_pos _ _ q γ_c γ_rest hlen _ _ hval htail =>
      have hlen_c := hasUsage_length hval
      intro i hi
      cases i with
      | zero =>
        simp only [heapSub, erase_psubst]
        apply rPsubst_agree_of_freeIn
        intro j hj
        have hnz_c : lookupGrade γ_c j ≠ .zero := by
          intro hz
          rw [erase_unused_of_zero_usage hval j hz] at hj
          cases hj
        have hnz_tot : lookupGrade (addVec (scaleVec g γ_c) γ_rest) j ≠ .zero := by
          rw [lookupGrade_addVec _ _ (by simp [hlen_c, hlen]) j, lookupGrade_scaleVec]
          intro hz
          exact hnz_c (Grade.mul_eq_zero_of_ne_zero hg (Grade.add_eq_zero_iff.mp hz).1)
        exact ih htail j hnz_tot
      | succ j =>
        have hnz_tot : lookupGrade (addVec (scaleVec g γ_c) γ_rest) j ≠ .zero := by
          rw [lookupGrade_addVec _ _ (by simp [hlen_c, hlen]) j]
          intro hz
          exact hi (Grade.add_eq_zero_iff.mp hz).2
        exact ih htail j hnz_tot

/-- Modifying any `0`-graded cell(s) in `H` leaves the erased substituted runtime term
`erase (substHeap H t)` strictly unchanged. -/
theorem erase_substHeap_eq_of_zeroCellEquiv {H₁ H₂ : Heap} {γ : Usage} {t : Term}
    (heq : ZeroCellEquiv H₁ H₂)
    (hu : HasUsage H₁.length γ t)
    (hheap : WellTypedHeap H₁ γ) :
    erase (substHeap H₁ t) = erase (substHeap H₂ t) := by
  simp only [substHeap, erase_psubst]
  apply rPsubst_agree_of_freeIn
  intro i hi
  have hnz : lookupGrade γ i ≠ .zero := by
    intro hz
    rw [erase_unused_of_zero_usage hu i hz] at hi
    cases hi
  exact erase_heapSub_eq_of_nonzero heq hheap i hnz

/-! ### 5.2 Lockstep Bisimulation & `zero_heap_noninterference` -/

theorem zeroCellEquiv_lookup_pos {H₁ H₂ : Heap} {i : Nat} {c : HeapCell}
    (heq : ZeroCellEquiv H₁ H₂)
    (hlk : lookupCtx H₁ i = some c)
    (hcnz : c.grade ≠ .zero) :
    lookupCtx H₂ i = some c := by
  induction heq generalizing i with
  | nil => cases hlk
  | cons_zero _ _ _ ih =>
    cases i with
    | zero =>
      simp only [lookupCtx, Option.some.injEq] at hlk
      subst hlk; exact absurd rfl hcnz
    | succ j => exact ih hlk
  | cons_pos _ _ _ ih =>
    cases i with
    | zero => exact hlk
    | succ j => exact ih hlk

theorem zeroCellEquiv_updateCellGrade {H₁ H₂ : Heap} {i : Nat} {c : HeapCell} (g' : Grade)
    (heq : ZeroCellEquiv H₁ H₂)
    (hlk : lookupCtx H₁ i = some c)
    (hcnz : c.grade ≠ .zero) :
    ZeroCellEquiv (updateCellGrade H₁ i g') (updateCellGrade H₂ i g') := by
  induction heq generalizing i with
  | nil => cases hlk
  | cons_zero v₁ v₂ _ ih =>
    cases i with
    | zero =>
      simp only [lookupCtx, Option.some.injEq] at hlk
      subst hlk; exact absurd rfl hcnz
    | succ j => exact ZeroCellEquiv.cons_zero v₁ v₂ (ih hlk)
  | cons_pos hg v hrest ih =>
    cases i with
    | zero => exact hrest.cons_same { val := v, grade := g' }
    | succ j => exact ZeroCellEquiv.cons_pos hg v (ih hlk)

theorem headHeapStep_noninterference {p : Grade} {H₁ H₂ H₁' : Heap} {t t' : Term} {ev : HeapEvent}
    (heq : ZeroCellEquiv H₁ H₂)
    (hstep : HeadHeapStep p H₁ t ev H₁' t') :
    ∃ H₂' : Heap, HeadHeapStep p H₂ t ev H₂' t' ∧ ZeroCellEquiv H₁' H₂' := by
  cases hstep with
  | @deref i c g' hlk hcons =>
    have ⟨_, hcnz⟩ := consumeAt_ne_zero_of_some hcons
    refine ⟨updateCellGrade H₂ i g', ?_, zeroCellEquiv_updateCellGrade g' heq hlk hcnz⟩
    rw [heq.length_eq]
    exact HeadHeapStep.deref (zeroCellEquiv_lookup_pos heq hlk hcnz) hcons
  | letPairBeta => exact ⟨_, HeadHeapStep.letPairBeta, (heq.cons_same _).cons_same _⟩
  | appBeta | caseSumInl | caseSumInr | bindRet | fixUnfold =>
    exact ⟨_, by constructor, heq.cons_same _⟩
  | eqElimBeta | unitElimBeta | indBoxBeta | outNuBeta | indIBoxBeta | isectBaseBeta
  | isectFiberBeta =>
    exact ⟨H₂, by constructor, heq⟩

theorem heapStepAt_noninterference {p : Grade} {H₁ H₂ H₁' : Heap} {t t' : Term} {ev : HeapEvent}
    (heq : ZeroCellEquiv H₁ H₂)
    (hstep : HeapStepAt p ⟨H₁, t⟩ ev ⟨H₁', t'⟩) :
    ∃ H₂' : Heap, HeapStepAt p ⟨H₂, t⟩ ev ⟨H₂', t'⟩ ∧ ZeroCellEquiv H₁' H₂' := by
  generalize hc₁ : HeapConfig.mk H₁ t = cfg₁ at hstep
  generalize hc₁' : HeapConfig.mk H₁' t' = cfg₁' at hstep
  induction hstep generalizing H₁ H₂ H₁' t t' with
  | head hh =>
    injection hc₁ with hH₁ ht₁; injection hc₁' with hH₁' ht₁'
    subst hH₁; subst ht₁; subst hH₁'; subst ht₁'
    obtain ⟨H₂', hh₂, heq'⟩ := headHeapStep_noninterference heq hh
    exact ⟨H₂', HeapStepAt.head hh₂, heq'⟩
  | @cong p' F Ha Ha' u u' _ _ ih =>
    injection hc₁ with hHa hta; injection hc₁' with hHa' hta'
    subst hHa; subst hta; subst hHa'; subst hta'
    obtain ⟨H₂', hinner₂, heq'⟩ := ih heq rfl rfl
    have hdiff : H₁'.length - H₁.length = H₂'.length - H₂.length := by
      rw [heq'.length_eq, heq.length_eq]
    rw [hdiff]
    exact ⟨H₂', HeapStepAt.cong F hinner₂, heq'⟩

theorem heapTrace_noninterference {H₁ H₂ H₁' : Heap} {t t' : Term} {evs : List HeapEvent}
    (heq : ZeroCellEquiv H₁ H₂)
    (htr : HeapTrace ⟨H₁, t⟩ evs ⟨H₁', t'⟩) :
    ∃ H₂' : Heap, HeapTrace ⟨H₂, t⟩ evs ⟨H₂', t'⟩ ∧ ZeroCellEquiv H₁' H₂' := by
  generalize hc₁ : (⟨H₁, t⟩ : HeapConfig) = cfg₁ at htr
  generalize hc₁' : (⟨H₁', t'⟩ : HeapConfig) = cfg₁' at htr
  induction htr generalizing H₁ H₂ H₁' t t' with
  | nil _ =>
    subst hc₁
    cases hc₁'
    exact ⟨H₂, HeapTrace.nil _, heq⟩
  | @cons _ cfg_mid _ ev evs' hs _ ih =>
    subst hc₁
    cases cfg_mid with
    | mk H_mid t_mid =>
      obtain ⟨H₂_mid, hs₂, heq_mid⟩ := heapStepAt_noninterference heq hs
      obtain ⟨H₂', htr₂, heq'⟩ := ih heq_mid rfl hc₁'
      exact ⟨H₂', HeapTrace.cons hs₂ htr₂, heq'⟩

/-- **Zero-Grade Heap Non-Interference (`zero_heap_noninterference`)**:
Modifying stored term payloads inside any `0`-graded cell(s) of `H` (`ZeroCellEquiv H₁ H₂`,
including `modifyZeroCell H₁ i newVal`) is completely invisible to runtime execution:
1. Single-step transitions (`HeapStep`) are lockstep bisimilar with **identical** active terms `t'`
   and preserved `ZeroCellEquiv`,
2. Multi-step labeled traces (`HeapTrace`) and unlabeled reductions (`HeapSteps`) emit **identical**
   event sequences `evs` and reach **identical** active terms `t'`,
3. Runtime heap erasures agree (`eraseConfig ⟨H₁, t⟩ = eraseConfig ⟨H₂, t⟩`), and
4. Substituted runtime erasures agree (`erase (substHeap H₁ t) = erase (substHeap H₂ t)`) on all
   well-typed configurations. -/
theorem zero_heap_noninterference {H₁ H₂ : Heap} (heq : ZeroCellEquiv H₁ H₂) (t : Term) :
    eraseConfig ⟨H₁, t⟩ = eraseConfig ⟨H₂, t⟩ ∧
    (∀ {H₁' : Heap} {t' : Term},
      HeapStep ⟨H₁, t⟩ ⟨H₁', t'⟩ →
      ∃ H₂' : Heap, HeapStep ⟨H₂, t⟩ ⟨H₂', t'⟩ ∧ ZeroCellEquiv H₁' H₂' ∧
        eraseConfig ⟨H₁', t'⟩ = eraseConfig ⟨H₂', t'⟩) ∧
    (∀ {H₂' : Heap} {t' : Term},
      HeapStep ⟨H₂, t⟩ ⟨H₂', t'⟩ →
      ∃ H₁' : Heap, HeapStep ⟨H₁, t⟩ ⟨H₁', t'⟩ ∧ ZeroCellEquiv H₁' H₂' ∧
        eraseConfig ⟨H₁', t'⟩ = eraseConfig ⟨H₂', t'⟩) ∧
    (∀ {evs : List HeapEvent} {H₁' : Heap} {t' : Term},
      HeapTrace ⟨H₁, t⟩ evs ⟨H₁', t'⟩ →
      ∃ H₂' : Heap, HeapTrace ⟨H₂, t⟩ evs ⟨H₂', t'⟩ ∧ ZeroCellEquiv H₁' H₂' ∧
        eraseConfig ⟨H₁', t'⟩ = eraseConfig ⟨H₂', t'⟩) ∧
    (∀ {H₁' : Heap} {t' : Term},
      HeapSteps ⟨H₁, t⟩ ⟨H₁', t'⟩ →
      ∃ H₂' : Heap, HeapSteps ⟨H₂, t⟩ ⟨H₂', t'⟩ ∧ ZeroCellEquiv H₁' H₂') ∧
    (∀ {A : Term}, HeapConfigTyped ⟨H₁, t⟩ A →
      erase (substHeap H₁ t) = erase (substHeap H₂ t)) := by
  refine ⟨eraseConfig_eq_of_zeroCellEquiv heq t, ?_, ?_, ?_, ?_, ?_⟩
  · intro H₁' t' ⟨ev, hs⟩
    obtain ⟨H₂', hs₂, heq'⟩ := heapStepAt_noninterference heq hs
    exact ⟨H₂', ⟨ev, hs₂⟩, heq', eraseConfig_eq_of_zeroCellEquiv heq' t'⟩
  · intro H₂' t' ⟨ev, hs⟩
    obtain ⟨H₁', hs₁, heq'⟩ := heapStepAt_noninterference heq.symm hs
    exact ⟨H₁', ⟨ev, hs₁⟩, heq'.symm, eraseConfig_eq_of_zeroCellEquiv heq'.symm t'⟩
  · intro evs H₁' t' htr
    obtain ⟨H₂', htr₂, heq'⟩ := heapTrace_noninterference heq htr
    exact ⟨H₂', htr₂, heq', eraseConfig_eq_of_zeroCellEquiv heq' t'⟩
  · intro H₁' t' hsteps
    obtain ⟨evs, htr⟩ := heapSteps_iff_exists_trace.mp hsteps
    obtain ⟨H₂', htr₂, heq'⟩ := heapTrace_noninterference heq htr
    exact ⟨H₂', htr₂.toSteps, heq'⟩
  · intro A htyped
    obtain ⟨γ, hu, hheap⟩ := htyped.usageValid
    exact erase_substHeap_eq_of_zeroCellEquiv heq hu hheap

/-! ### 5.3 Single-Pointer Consumption (`single_pointer_consumption`) -/

theorem consumeAt_one_grade_inv {p g' : Grade} (h : consumeAt p .one = some g') :
    p = .one ∧ g' = .zero := by
  cases p <;> simp [consumeAt, consumeGrade] at h ⊢
  exact h.symm

theorem headHeapStep_deref_linear {p : Grade} {H H' : Heap} {u u' : Term}
    {addr : Nat} {c : HeapCell}
    (hstep : HeadHeapStep p H u (.deref addr) H' u')
    (hcell : cellAtAddr H addr = some c)
    (hone : c.grade = .one) :
    H'.length = H.length ∧
    cellAtAddr H' addr = some { c with grade := .zero } ∧
    lookupCtx H' (H.length - 1 - addr) = some { c with grade := .zero } := by
  generalize hev : HeapEvent.deref addr = ev at hstep
  cases hstep with
  | @deref i c_i g' hlk hcons =>
    injection hev with haddr
    subst haddr
    have hc_eq : c_i = c := by
      rw [cellAtAddr_of_lookupCtx hlk] at hcell
      exact Option.some.inj hcell
    subst hc_eq
    rw [hone] at hcons
    obtain ⟨_, rfl⟩ := consumeAt_one_grade_inv hcons
    have hi_lt : i < H.length := lookupCtx_some_lt hlk
    have hidx : H.length - 1 - (H.length - 1 - i) = i := by omega
    exact ⟨updateCellGrade_length H i .zero,
      cellAtAddr_updateCellGrade_self .zero hlk,
      by rw [hidx]; exact lookupCtx_updateCellGrade_self .zero hlk⟩
  | _ => cases hev

theorem heapStepAt_deref_linear {p : Grade} {H H' : Heap} {t t' : Term}
    {addr : Nat} {c : HeapCell}
    (hstep : HeapStepAt p ⟨H, t⟩ (.deref addr) ⟨H', t'⟩)
    (hcell : cellAtAddr H addr = some c)
    (hone : c.grade = .one) :
    H'.length = H.length ∧
    cellAtAddr H' addr = some { c with grade := .zero } ∧
    lookupCtx H' (H.length - 1 - addr) = some { c with grade := .zero } := by
  generalize hc₁ : HeapConfig.mk H t = cfg₁ at hstep
  generalize hc₂ : HeapConfig.mk H' t' = cfg₂ at hstep
  generalize hev : HeapEvent.deref addr = ev at hstep
  induction hstep generalizing H H' t t' with
  | head hh =>
    injection hc₁ with hH _; injection hc₂ with hH' _
    subst hH; subst hH'; subst hev
    exact headHeapStep_deref_linear hh hcell hone
  | cong _ _ ih =>
    injection hc₁ with hH _; injection hc₂ with hH' _
    subst hH; subst hH'
    exact ih hcell rfl rfl hev

theorem headHeapStep_zero_addr_invariant {p : Grade} {H H' : Heap} {u u' : Term}
    {ev : HeapEvent} {addr : Nat} {c₀ : HeapCell}
    (hstep : HeadHeapStep p H u ev H' u')
    (hcell : cellAtAddr H addr = some c₀)
    (hzero : c₀.grade = .zero) :
    cellAtAddr H' addr = some c₀ ∧ ev ≠ .deref addr := by
  have hlt : addr < H.length := cellAtAddr_some_lt hcell
  cases hstep with
  | @deref i c_i g' hlk hcons =>
    have ⟨_, hcnz⟩ := consumeAt_ne_zero_of_some hcons
    have hne : addr ≠ H.length - 1 - i := by
      intro heq; subst heq
      rw [cellAtAddr_of_lookupCtx hlk] at hcell
      injection hcell with hceq; subst hceq
      exact hcnz hzero
    refine ⟨?_, fun h => hne (HeapEvent.deref.inj h).symm⟩
    rw [cellAtAddr_updateCellGrade_ne H i g' (lookupCtx_some_lt hlk) hne]
    exact hcell
  | appBeta | caseSumInl | caseSumInr | bindRet | fixUnfold =>
    exact ⟨(cellAtAddr_cons_lt _ H hlt).trans hcell, fun h => nomatch h⟩
  | @letPairBeta q r C A B a b _ =>
    let c₁ : HeapCell := { val := a, grade := Grade.mul (Grade.mul p r) q }
    let c₂ : HeapCell := { val := rename (· + 1) b, grade := Grade.mul p r }
    have hlt1 : addr < (c₁ :: H).length := by simp; omega
    exact ⟨(cellAtAddr_cons_lt c₂ (c₁ :: H) hlt1).trans ((cellAtAddr_cons_lt c₁ H hlt).trans hcell),
      fun h => nomatch h⟩
  | eqElimBeta | unitElimBeta | indBoxBeta | outNuBeta | indIBoxBeta | isectBaseBeta
  | isectFiberBeta =>
    exact ⟨hcell, fun h => nomatch h⟩

theorem heapStepAt_zero_addr_invariant {p : Grade} {cfg cfg' : HeapConfig}
    {ev : HeapEvent} {addr : Nat} {c₀ : HeapCell}
    (hstep : HeapStepAt p cfg ev cfg')
    (hcell : cellAtAddr cfg.heap addr = some c₀)
    (hzero : c₀.grade = .zero) :
    cellAtAddr cfg'.heap addr = some c₀ ∧ ev ≠ .deref addr := by
  induction hstep with
  | head hh => exact headHeapStep_zero_addr_invariant hh hcell hzero
  | cong _ _ ih => exact ih hcell

theorem heapTrace_zero_addr_invariant {cfg₁ cfg₂ : HeapConfig} {evs : List HeapEvent}
    {addr : Nat} {c₀ : HeapCell}
    (htr : HeapTrace cfg₁ evs cfg₂)
    (hcell : cellAtAddr cfg₁.heap addr = some c₀)
    (hzero : c₀.grade = .zero) :
    cellAtAddr cfg₂.heap addr = some c₀ ∧ .deref addr ∉ evs := by
  induction htr with
  | nil _ => exact ⟨hcell, by simp⟩
  | cons hs _ ih =>
    obtain ⟨hcell_mid, hne_ev⟩ := heapStepAt_zero_addr_invariant hs hcell hzero
    obtain ⟨hcell_end, hnot_mem⟩ := ih hcell_mid
    refine ⟨hcell_end, ?_⟩
    simp only [List.mem_cons, not_or]
    exact ⟨hne_ev.symm, hnot_mem⟩

/-- **Single-Pointer Linear Consumption (`single_pointer_consumption`)**:
Once a `1`-graded cell `c` at physical heap address `addr` (de Bruijn index `i = H.length - 1 - addr`)
is dereferenced by `HeapStepEv ⟨H, t⟩ (.deref addr) ⟨H', t'⟩`:
1. Its grade transitions strictly `.one ↦ .zero` in place (`H'.length = H.length`,
   `cellAtAddr H' addr = some { c with grade := .zero }`, and
   `lookupCtx H' (H.length - 1 - addr) = some { c with grade := .zero }`),
2. Across **every** subsequent execution trace `HeapTrace ⟨H', t'⟩ evs ⟨H'', t''⟩`, cell `addr`
   remains permanently at grade `.zero` (`cellAtAddr H'' addr = some { c with grade := .zero }`),
   is **never** dereferenced again (`.deref addr ∉ evs`), and never re-enters runtime dereference
   position (`∀ K : EvalCtx, t'' ≠ K.plug (.var (H''.length - 1 - addr))`). -/
theorem single_pointer_consumption {H H' : Heap} {t t' A : Term} {addr : Nat} {c : HeapCell}
    (htyped : HeapConfigTyped ⟨H, t⟩ A)
    (hderef : HeapStepEv ⟨H, t⟩ (.deref addr) ⟨H', t'⟩)
    (hcell : cellAtAddr H addr = some c)
    (hone : c.grade = .one) :
    H'.length = H.length ∧
    cellAtAddr H' addr = some { c with grade := .zero } ∧
    lookupCtx H' (H.length - 1 - addr) = some { c with grade := .zero } ∧
    (∀ {evs : List HeapEvent} {H'' : Heap} {t'' : Term},
      HeapTrace ⟨H', t'⟩ evs ⟨H'', t''⟩ →
      cellAtAddr H'' addr = some { c with grade := .zero } ∧
      .deref addr ∉ evs ∧
      (∀ K : EvalCtx, t'' ≠ K.plug (.var (H''.length - 1 - addr)))) := by
  obtain ⟨hlen_eq, hcell', hlk'⟩ := heapStepAt_deref_linear hderef hcell hone
  have htyped' : HeapConfigTyped ⟨H', t'⟩ A := heap_preservation htyped ⟨_, hderef⟩
  refine ⟨hlen_eq, hcell', hlk', ?_⟩
  intro evs H'' t'' htr
  obtain ⟨hcell'', hnot_mem⟩ := heapTrace_zero_addr_invariant htr hcell' rfl
  refine ⟨hcell'', hnot_mem, ?_⟩
  intro K hplug
  have htyped'' : HeapConfigTyped ⟨H'', t''⟩ A := heap_preservation_trace htyped' htr
  rw [hplug] at htyped''
  obtain ⟨c_bad, hlk_bad, hnz_bad, _, _⟩ := heap_no_zero_deref htyped''
  have hlt'' : addr < H''.length := cellAtAddr_some_lt hcell''
  simp only [cellAtAddr, hlt'', ite_true] at hcell''
  rw [hlk_bad] at hcell''
  injection hcell'' with hceq
  rw [hceq] at hnz_bad
  exact hnz_bad rfl

/-! ## 6. Verified Heap Runner & Concrete Linear/Erased Execution Witnesses -/

/-- Deterministic head step evaluator on `(p, H, t)`. -/
def headStepOpt (p : Grade) (H : Heap) : Term → Option (HeapEvent × Heap × Term)
  | .var i =>
      match lookupCtx H i with
      | some c =>
          match consumeAt p c.grade with
          | some g' =>
              some (.deref (H.length - 1 - i), updateCellGrade H i g', rename (· + (i + 1)) c.val)
          | none => none
      | none => none
  | .app q (.lam q' _ body) a =>
      if q' = q then
        some (.alloc 1, { val := a, grade := Grade.mul p q } :: H, body)
      else none
  | .letPair q r _ (.pair q' _ _ a b) body =>
      if q' = q then
        some (.alloc 2,
          { val := rename (· + 1) b, grade := Grade.mul p r } ::
          { val := a, grade := Grade.mul (Grade.mul p r) q } :: H, body)
      else none
  | .eqElim _ _ r _ _ _ => some (.silent, H, r)
  | .unitElim _ .star body      => some (.silent, H, body)
  | .caseSum r _ _ _ (.inl _ _ a) l _ =>
      some (.alloc 1, { val := a, grade := Grade.mul p r } :: H, l)
  | .caseSum r _ _ _ (.inr _ _ a) _ b =>
      some (.alloc 1, { val := a, grade := Grade.mul p r } :: H, b)
  | .indBox P Pa M step (.roll P' _ v) =>
      if P' = P then
        some (.silent, H,
          .app .one (.app .zero step v)
            (liftAllPoly P Pa (.box P Pa) M
              (.lam .one (.box P Pa)
                (.indBox P (rename (· + 1) Pa) (rename (liftRen (· + 1)) M) (rename (· + 1) step)
                  (.var 0))) v))
      else none
  | .outNu P Pa (.unfoldNu P' _ S coalg seed) =>
      if P' = P then
        some (.silent, H,
          mapPoly P Pa S (.nuBox P Pa)
            (.lam .one S (.unfoldNu P (rename (· + 1) Pa) (rename (· + 1) S) (rename (· + 1) coalg)
              (.var 0)))
            (.app .one coalg seed))
      else none
  | .indIBox I D Pa M step _ (.iroll I' D' _ idx' v) =>
      if I' = I then
        if D' = D then
          some (.silent, H,
            .app .one (.app .zero (.app .zero step idx') v)
              (liftAllIPoly I D D Pa [idx'] M
                (.lam .zero (.box I .unitTy)
                  (.lam .one (.ibox I D (rename (· + 1) Pa) (.var 0))
                    (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M)
                      (rename (· + 2) step) (.var 1) (.var 0)))) v))
        else none
      else none
  | .isectBase (.isectIntro _ _ w _)  => some (.silent, H, w)
  | .isectFiber (.isectIntro _ _ _ u) => some (.silent, H, u)
  | .bindComp q (.ret v) k =>
      some (.alloc 1, { val := v, grade := Grade.mul p q } :: H, k)
  | .fixComp A body =>
      some (.alloc 1, { val := .fixComp A body, grade := .omega } :: H, body)
  | _ => none

theorem headStepOpt_sound {p : Grade} {H H' : Heap} {t t' : Term} {ev : HeapEvent}
    (h : headStepOpt p H t = some (ev, H', t')) :
    HeadHeapStep p H t ev H' t' := by
  unfold headStepOpt at h
  split at h
  all_goals try (cases h; done)
  all_goals try (split at h <;> try (cases h; done))
  all_goals try (split at h <;> try (cases h; done))
  all_goals try (split at h <;> try (cases h; done))
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    try subst_vars
    first | exact HeadHeapStep.deref ‹_› ‹_› | constructor

private def mapFrameStep (F : EvalFrame) (H : Heap) :
    Option (HeapEvent × Heap × Term) → Option (HeapEvent × Heap × Term)
  | none => none
  | some (ev, H', u') => some (ev, H', (F.shift (H'.length - H.length)).plug u')

private theorem of_mapFrameStep {F : EvalFrame} {H H' : Heap} {t' : Term} {ev : HeapEvent}
    {res : Option (HeapEvent × Heap × Term)}
    (h : mapFrameStep F H res = some (ev, H', t')) :
    ∃ u' : Term, res = some (ev, H', u') ∧ t' = (F.shift (H'.length - H.length)).plug u' := by
  cases res with
  | none => cases h
  | some tr =>
    rcases tr with ⟨ev₀, H₀', u'⟩
    dsimp only [mapFrameStep] at h
    injection h with htuple
    rcases Prod.mk.inj htuple with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
    exact ⟨u', rfl, rfl⟩

/-- Deterministic single-step heap evaluator across all runtime frames. -/
def heapStepOptAt (p : Grade) (H : Heap) (t : Term) : Option (HeapEvent × Heap × Term) :=
  match headStepOpt p H t with
  | some res => some res
  | none =>
      match t with
      | .app q f a =>
          mapFrameStep (.appFun q a) H (heapStepOptAt (Grade.mul p .one) H f)
      | .letPair q r C s body =>
          mapFrameStep (.letPairScrut q r C body) H (heapStepOptAt (Grade.mul p r) H s)
      | .absurd A e =>
          mapFrameStep (.absurdScrut A) H (heapStepOptAt (Grade.mul p .one) H e)
      | .unitElim C u body =>
          mapFrameStep (.unitElimScrut C body) H (heapStepOptAt (Grade.mul p .one) H u)
      | .caseSum r C A B s l b =>
          mapFrameStep (.caseSumScrut r C A B l b) H (heapStepOptAt (Grade.mul p r) H s)
      | .indBox P Pa M step s =>
          mapFrameStep (.indBoxScrut P Pa M step) H (heapStepOptAt (Grade.mul p .one) H s)
      | .outNu P Pa t =>
          mapFrameStep (.outNuScrut P Pa) H (heapStepOptAt (Grade.mul p .one) H t)
      | .indIBox I D Pa M step idx s =>
          mapFrameStep (.indIBoxScrut I D Pa M step idx) H (heapStepOptAt (Grade.mul p .one) H s)
      | .isectBase m =>
          mapFrameStep .isectBaseCong H (heapStepOptAt (Grade.mul p .one) H m)
      | .isectFiber m =>
          mapFrameStep .isectFiberCong H (heapStepOptAt (Grade.mul p .one) H m)
      | .ret e =>
          mapFrameStep .retCong H (heapStepOptAt (Grade.mul p .one) H e)
      | .bindComp q m k =>
          mapFrameStep (.bindLeft q k) H (heapStepOptAt (Grade.mul p q) H m)
      | _ => none

theorem heapStepOptAt_sound {p : Grade} {H H' : Heap} {t t' : Term} {ev : HeapEvent}
    (h : heapStepOptAt p H t = some (ev, H', t')) :
    HeapStepAt p ⟨H, t⟩ ev ⟨H', t'⟩ := by
  induction t generalizing p t' with
  | _ =>
    unfold heapStepOptAt at h
    cases hh : headStepOpt p H _ with
    | some res =>
      rw [hh] at h; cases h; exact HeapStepAt.head (headStepOpt_sound hh)
    | none =>
      rw [hh] at h
      first
      | (cases h; done)
      | (obtain ⟨_, hu', rfl⟩ := of_mapFrameStep h
         first
         | exact .cong (.appFun _ _) (by solve_by_elim)
         | exact .cong (.letPairScrut _ _ _ _) (by solve_by_elim)
         | exact .cong (.absurdScrut _) (by solve_by_elim)
         | exact .cong (.unitElimScrut _ _) (by solve_by_elim)
         | exact .cong (.caseSumScrut _ _ _ _ _ _) (by solve_by_elim)
         | exact .cong (.indBoxScrut _ _ _ _) (by solve_by_elim)
         | exact .cong (.outNuScrut _ _) (by solve_by_elim)
         | exact .cong (.indIBoxScrut _ _ _ _ _ _) (by solve_by_elim)
         | exact .cong .isectBaseCong (by solve_by_elim)
         | exact .cong .isectFiberCong (by solve_by_elim)
         | exact .cong .retCong (by solve_by_elim)
         | exact .cong (.bindLeft _ _) (by solve_by_elim))

/-- Fuel-bounded deterministic heap trace runner (`p = .one`). -/
def runHeapTrace : Nat → HeapConfig → List HeapEvent × HeapConfig
  | 0, cfg => ([], cfg)
  | fuel + 1, cfg =>
      match heapStepOptAt .one cfg.heap cfg.term with
      | none => ([], cfg)
      | some (ev, H', t') =>
          let res := runHeapTrace fuel ⟨H', t'⟩
          (ev :: res.1, res.2)

/-- **Reflection Soundness for `runHeapTrace` (`heapTrace_of_runHeapTrace`)**:
Every fuel-bounded execution `runHeapTrace fuel cfg = (evs, cfg')` yields a verified `HeapTrace`. -/
theorem heapTrace_of_runHeapTrace {fuel : Nat} {cfg cfg' : HeapConfig} {evs : List HeapEvent}
    (h : runHeapTrace fuel cfg = (evs, cfg')) :
    HeapTrace cfg evs cfg' := by
  induction fuel generalizing cfg evs with
  | zero =>
    simp only [runHeapTrace, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact HeapTrace.nil cfg
  | succ fuel ih =>
    simp only [runHeapTrace] at h
    cases hs : heapStepOptAt .one cfg.heap cfg.term with
    | none =>
      rw [hs] at h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact HeapTrace.nil cfg
    | some stepRes =>
      rcases stepRes with ⟨ev, H', t'⟩
      rw [hs] at h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact HeapTrace.cons (heapStepOptAt_sound hs) (ih (Prod.eta _).symm)

/-! ### 6.1 Concrete Witness 1: Proof-Carrying Linear Package Unpack & Consumption -/

/-- Closed proof-carrying `0`-graded `Σ` package `(refl 7 :^0 Eq natTy 7 7, 7 :^1 natTy)` unpacked
linearly on the graded heap: allocates a `0`-graded proof cell at physical address `0` and a
`1`-graded linear `natLit 7` cell at physical address `1`, then consumes cell `1` (`1 ↦ 0`) while
leaving cell `0` untouched at `0`. -/
def proofLinearUnpackTerm : Term :=
  .letPair .zero .one natTy
    (.pair .zero (.eqTy natTy (natLit 7) (natLit 7)) natTy (.refl (natLit 7)) (natLit 7))
    (.var 0)

theorem proofLinearUnpack_heap_witness :
    let c_proof : HeapCell := { val := .refl (natLit 7), grade := .zero }
    let c_lin1  : HeapCell := { val := natLit 7, grade := .one }
    let c_lin0  : HeapCell := { val := natLit 7, grade := .zero }
    let cfg₀ : HeapConfig := ⟨[], proofLinearUnpackTerm⟩
    let cfg₁ : HeapConfig := ⟨[c_lin1, c_proof], .var 0⟩
    let cfg₂ : HeapConfig := ⟨[c_lin0, c_proof], natLit 7⟩
    HeapConfigTyped cfg₀ natTy ∧
    HeapStepEv cfg₀ (.alloc 2) cfg₁ ∧
    HeapStepEv cfg₁ (.deref 1) cfg₂ ∧
    HeapTrace cfg₀ [.alloc 2, .deref 1] cfg₂ ∧
    cellAtAddr cfg₁.heap 1 = some c_lin1 ∧
    cellAtAddr cfg₂.heap 1 = some c_lin0 ∧
    cellAtAddr cfg₂.heap 0 = some c_proof ∧
    .deref 0 ∉ ([.alloc 2, .deref 1] : List HeapEvent) := by
  intro c_proof c_lin1 c_lin0 cfg₀ cfg₁ cfg₂
  have h7 : HasQType [] [] (natLit 7) natTy := HasQTypeM.natLit_typed 7
  have hEqWf : HasZeroType [] (.eqTy natTy (natLit 7) (natLit 7)) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.natTy_wf (demote_to_zero h7) (demote_to_zero h7)
  have hPair : HasQType [] []
      (.pair .zero (.eqTy natTy (natLit 7) (natLit 7)) natTy (.refl (natLit 7)) (natLit 7))
      (.sigma .zero (.eqTy natTy (natLit 7) (natLit 7)) natTy) :=
    HasQTypeM.pair (σ := .one) (q := .zero) hEqWf HasQTypeM.natTy_wf
      (HasQTypeM.refl HasQTypeM.natTy_wf (demote_to_zero h7)) h7
  have hv0 : HasQType [natTy, .eqTy natTy (natLit 7) (natLit 7)] [.one, .zero] (.var 0) natTy :=
    HasQTypeM.var (σ := .one) (Γ := [natTy, .eqTy natTy (natLit 7) (natLit 7)])
      (i := 0) (A₀ := natTy) rfl HasQTypeM.natTy_wf
  have htyped₀ : HeapConfigTyped cfg₀ natTy :=
    initHeapConfig_typed (HasQTypeM.letPair (σ := .one) (q := .zero) (r := .one) (by decide)
      hEqWf HasQTypeM.natTy_wf HasQTypeM.natTy_wf hPair hv0)
  have hs₁ : HeapStepEv cfg₀ (.alloc 2) cfg₁ := by
    have h := HeapStepAt.head (p := .one)
      (HeadHeapStep.letPairBeta (H := []) (q := .zero) (r := .one)
        (C := natTy) (A := .eqTy natTy (natLit 7) (natLit 7)) (B := natTy)
        (a := .refl (natLit 7)) (b := natLit 7) (body := .var 0))
    simpa [cfg₀, cfg₁, c_lin1, c_proof, proofLinearUnpackTerm, Grade.one_mul, Grade.mul_zero] using h
  have hs₂ : HeapStepEv cfg₁ (.deref 1) cfg₂ := by
    have h := HeapStepAt.head (p := .one)
      (HeadHeapStep.deref (H := [c_lin1, c_proof]) (i := 0) (c := c_lin1) (g' := .zero) rfl rfl)
    simpa [cfg₁, cfg₂, c_lin1, c_lin0, c_proof, updateCellGrade] using h
  refine ⟨htyped₀, hs₁, hs₂, HeapTrace.cons hs₁ (HeapTrace.cons hs₂ (HeapTrace.nil _)),
    rfl, rfl, rfl, by decide⟩

/-! ### 6.2 Concrete Witness 2: Full `dupBox ppolyNat` Execution with `1 ↦ 0` & Untouched `0`-Proof -/

/-- Closed catamorphic duplication benchmark binding a `0`-graded equality proof cell
`refl (boxNatLit 1)` at physical address `0` and a `1`-graded linear input cell `boxNatLit 1` at
physical address `1`, then running `dupBox ppolyNat` to WHNF on the graded heap. -/
def dupBoxWithProofTerm : Term :=
  let EqOne   := Term.eqTy (.box ppolyNat .unitTy) (boxNatLit 1) (boxNatLit 1)
  let linBody := Term.app .one (.lam .one (.box ppolyNat .unitTy) (.app .one (dupBox ppolyNat) (.var 0)))
                   (boxNatLit 1)
  .app .zero (.lam .zero EqOne linBody) (.refl (boxNatLit 1))

theorem dupBoxWithProof_typed :
    HasQType [] [] dupBoxWithProofTerm (.sigma .one (.box ppolyNat .unitTy) (.box ppolyNat .unitTy)) := by
  let EqOne   := Term.eqTy (.box ppolyNat .unitTy) (boxNatLit 1) (boxNatLit 1)
  let OutPair := Term.sigma .one (.box ppolyNat .unitTy) (.box ppolyNat .unitTy)
  have hOutWf : ∀ Δ, HasZeroType Δ OutPair (.univ 0) :=
    fun _ => HasQTypeM.sigma HasQTypeM.natTy_wf HasQTypeM.natTy_wf
  have hEqWf : HasZeroType [] EqOne (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.natTy_wf (HasQTypeM.natLit_typed 1) (HasQTypeM.natLit_typed 1)
  have hdup_cl : scopedBelow 0 (dupBox ppolyNat) = true := rfl
  have hdup_wk : HasQType [.box ppolyNat .unitTy, EqOne] [.zero, .zero] (dupBox ppolyNat)
      (.pi .one (.box ppolyNat .unitTy) OutPair) := by
    have hw := hasQTypeM_weaken_prefix [.box ppolyNat .unitTy, EqOne] (linear_dup_box ppolyNat)
    rw [rename_closed _ hdup_cl] at hw
    exact hw
  have hv0 : HasQType [.box ppolyNat .unitTy, EqOne] [.one, .zero] (.var 0) (.box ppolyNat .unitTy) :=
    HasQTypeM.var (σ := .one) (Γ := [.box ppolyNat .unitTy, EqOne]) (i := 0) (A₀ := .box ppolyNat .unitTy)
      rfl HasQTypeM.natTy_wf
  have happ_in : HasQType [.box ppolyNat .unitTy, EqOne] [.one, .zero]
      (.app .one (dupBox ppolyNat) (.var 0)) OutPair := by
    have ha := HasQTypeM.app hdup_wk hv0
    simpa [Mode.toGrade, Grade.one_mul, scaleVec_one, addVec, OutPair, subst0, psubst] using ha
  have hlam1 : HasQType [EqOne] [.zero]
      (.lam .one (.box ppolyNat .unitTy) (.app .one (dupBox ppolyNat) (.var 0)))
      (.pi .one (.box ppolyNat .unitTy) OutPair) :=
    HasQTypeM.lam HasQTypeM.natTy_wf (hOutWf _) happ_in
  have h1_eq : HasQType [EqOne] [.zero] (boxNatLit 1) (.box ppolyNat .unitTy) := HasQTypeM.natLit_typed 1
  have happ1 : HasQType [EqOne] [.zero]
      (.app .one (.lam .one (.box ppolyNat .unitTy) (.app .one (dupBox ppolyNat) (.var 0))) (boxNatLit 1))
      OutPair := by
    have ha := HasQTypeM.app hlam1 h1_eq
    simpa [Mode.toGrade, Grade.one_mul, scaleVec_one, addVec, OutPair, subst0, psubst] using ha
  have hlam0 : HasQType [] []
      (.lam .zero EqOne (.app .one (.lam .one (.box ppolyNat .unitTy) (.app .one (dupBox ppolyNat) (.var 0)))
        (boxNatLit 1)))
      (.pi .zero EqOne OutPair) :=
    HasQTypeM.lam hEqWf (hOutWf _) happ1
  have hrefl : HasZeroType [] (.refl (boxNatLit 1)) EqOne :=
    HasQTypeM.refl HasQTypeM.natTy_wf (HasQTypeM.natLit_typed 1)
  have happ0 := HasQTypeM.app hlam0 hrefl
  simpa [dupBoxWithProofTerm, EqOne, Mode.toGrade, Grade.mul, zeroVec, scaleVec_zero, addVec,
    OutPair, subst0, psubst] using happ0

/-- **Concrete Graded Heap Execution of `dupBox ppolyNat` (`dupBox_polyNat_heap_witness`)**:
Running `dupBoxWithProofTerm` on the graded heap machine (`60` steps of fuel, terminating at WHNF):
1. Verifies a complete `HeapTrace ⟨[], dupBoxWithProofTerm⟩ evs cfg_end` preserving
   `HeapConfigTyped _ (box ppolyNat ⊗^1 box ppolyNat)`,
2. Physical address `0` (`0`-graded proof cell `refl (boxNatLit 1)`) stays untouched at grade
   `.zero` throughout execution (`cellAtAddr cfg_end.heap 0 = some { val := .refl (boxNatLit 1), grade := .zero }`)
   and is never dereferenced (`.deref 0 ∉ evs`),
3. Physical address `1` (`1`-graded linear input cell `boxNatLit 1`) is dereferenced **exactly once**
   (`evs.count (.deref 1) = 1`) and transitions `.one ↦ .zero`
   (`cellAtAddr cfg_end.heap 1 = some { val := boxNatLit 1, grade := .zero }`), and
4. Unfolding the final heap into `cfg_end.term` yields the exact duplicated pair
   `(.pair .one (.box ppolyNat .unitTy) (.box ppolyNat .unitTy) (boxNatLit 1) (boxNatLit 1))`. -/
theorem dupBox_polyNat_heap_witness :
    let run := runHeapTrace 60 ⟨[], dupBoxWithProofTerm⟩
    let evs := run.1
    let cfg_end := run.2
    HeapConfigTyped ⟨[], dupBoxWithProofTerm⟩ (.sigma .one (.box ppolyNat .unitTy) (.box ppolyNat .unitTy)) ∧
    HeapTrace ⟨[], dupBoxWithProofTerm⟩ evs cfg_end ∧
    HeapConfigTyped cfg_end (.sigma .one (.box ppolyNat .unitTy) (.box ppolyNat .unitTy)) ∧
    cellAtAddr cfg_end.heap 0 = some { val := .refl (boxNatLit 1), grade := .zero } ∧
    .deref 0 ∉ evs ∧
    evs.count (.deref 1) = 1 ∧
    cellAtAddr cfg_end.heap 1 = some { val := boxNatLit 1, grade := .zero } ∧
    substHeap cfg_end.heap cfg_end.term =
      .pair .one (.box ppolyNat .unitTy) (.box ppolyNat .unitTy) (boxNatLit 1) (boxNatLit 1) := by
  intro run evs cfg_end
  have htyped₀ := initHeapConfig_typed dupBoxWithProof_typed
  have htr : HeapTrace ⟨[], dupBoxWithProofTerm⟩ evs cfg_end :=
    heapTrace_of_runHeapTrace rfl
  refine ⟨htyped₀, htr, heap_preservation_trace htyped₀ htr,
    rfl, by decide, rfl, rfl, rfl⟩

end DisplayedSelf.Core.HeapSemantics


