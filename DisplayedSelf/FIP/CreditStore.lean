/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.FIP.SkewRig

/-!
# Reuse Credits over a Fixed Physical Store (`DisplayedSelf.FIP.CreditStore`)

A first-order calculus of fully-in-place programs over indexed data, and its machine.

**Two layers.** The machine state is physical: a store of fixed capacity whose slots are
either constructor cells or free slots of a recorded width, an environment of registers,
and code. Nothing in it is erased data. The logical layer (a ghost context `Δ` of index
values, the set of frozen addresses, and a typing context) appears only in the typing
invariant. The machine cannot read it, so it cannot mutate it.

**Credits.** `♢ k` is the type of a free `k`-word slot. At runtime there is exactly one way
to obtain a credit of positive size: a destructive match on a unique constructor cell of
that width, which turns the cell into a free slot. `reuse` spends a credit by overwriting
its slot with a new constructor, of any type, of the same width. At mode `0` every credit
is definitionally the canonical `★ k` (`Conv₀`), so credits cannot be observed by types.

**Ownership.** A context entry is owned (`uniq`), frozen and shared (`omega`), borrowed
(`lin`) or dead (`zero`), and the match rules are stated through the sub-grading of
`SkewRig`: a destructive match demands `uniq`, a read-only match demands `lin`.

**Results.** `StoreTyped` assigns to the owned entries of the environment pairwise disjoint
footprints of live cells and free slots. On well-typed configurations: `fip_progress`,
`fip_preservation` (including overwriting a cell with a cell of another type), and
`fip_store_conservation`: along any execution the number of cells and the number of words
in the store never change, no free slot is read as a cell, and no slot is overwritten at the
wrong width. Independently of typing, `zero_ghost_noninterference`: erased annotations
have no effect on any physical transition.

Termination is by a ghost measure. Each function signature carries a measure of its erased
parameters, the typing judgement is indexed by the measure of the function being typed, and
a `call` is typable only if the callee's measure at the call's erased arguments is strictly
smaller. `fip_terminates_of_measure` then shows that every well-typed configuration reaches
a `ret`, and `fip_total` that it does so without allocating or freeing.
-/

namespace DisplayedSelf.FIP.CreditStore

open DisplayedSelf.FIP.SkewRig
open DisplayedSelf.FIP.SkewRig.FIPGrade
open DisplayedSelf.Core.Grades (Mode)

/-! ## 1. The logical layer: ghost values and mode-`0` terms -/

/-- Logical values: what indices of types range over. -/
inductive LVal where
  | nat (n : Nat)
  | con (tag : Nat) (args : List LVal)

/-- The trivial logical value. Every credit denotes it. -/
def LVal.unit : LVal := .con 0 []

/-- The ghost context: logical values of the erased variables in scope. -/
abbrev GhostCtx := List LVal

/-- Mode-`0` terms: the terms that may appear in types and in erased argument positions.
Argument lists are spines built from `tnil` and `tcons`. A `roll` carries the reuse credit
its runtime counterpart would spend. -/
inductive LTm where
  /-- A ghost variable. -/
  | var (i : Nat)
  | lit (n : Nat)
  /-- The canonical credit `★ k`. -/
  | star (k : Nat)
  /-- A runtime credit register, read at mode `0`. -/
  | cvar (x : Nat)
  /-- A constructor built in the slot named by the credit `d`. -/
  | roll (tag : Nat) (d : LTm) (args : LTm)
  | tnil
  | tcons (a as : LTm)
  /-- A logical operation: index arithmetic and specification-level functions. -/
  | op (f : List LVal → LVal) (args : LTm)

mutual
/-- The logical value of a mode-`0` term. Credits are erased: `roll` ignores its credit. -/
def LTm.denote (Δ : GhostCtx) : LTm → LVal
  | .var i => (Δ[i]?).getD .unit
  | .lit n => .nat n
  | .star _ => .unit
  | .cvar _ => .unit
  | .roll tag _ args => .con tag (LTm.denoteArgs Δ args)
  | .tnil => .unit
  | .tcons a as => .con 0 (LTm.denote Δ a :: LTm.denoteArgs Δ as)
  | .op f args => f (LTm.denoteArgs Δ args)
/-- The logical values of an argument spine. -/
def LTm.denoteArgs (Δ : GhostCtx) : LTm → List LVal
  | .tnil => []
  | .tcons a as => LTm.denote Δ a :: LTm.denoteArgs Δ as
  | .var i => [(Δ[i]?).getD .unit]
  | .lit n => [.nat n]
  | .star _ => [.unit]
  | .cvar _ => [.unit]
  | .roll tag _ args => [.con tag (LTm.denoteArgs Δ args)]
  | .op f args => [f (LTm.denoteArgs Δ args)]
end

/-! ## 2. The physical layer: a store of fixed capacity -/

/-- A machine word: an immediate, or the address of a slot. -/
inductive PhysWord where
  | imm (n : Nat)
  | ptr (ℓ : Nat)
  deriving DecidableEq, Repr

/-- A slot of the store: a live constructor cell, or a free slot of recorded width. -/
inductive PhysSlot where
  | ctor (tag : Nat) (words : List PhysWord)
  | free (width : Nat)
  deriving DecidableEq, Repr

/-- The number of words a slot occupies, live or free. -/
def PhysSlot.width : PhysSlot → Nat
  | .ctor _ ws => ws.length
  | .free k => k

/-- The physical heap. Its length is fixed for the whole execution. -/
structure PhysStore where
  slots : List PhysSlot
  deriving DecidableEq, Repr

/-- Capacity in cells. -/
def storeCells (S : PhysStore) : Nat := S.slots.length

/-- Capacity in words. -/
def storeWords (S : PhysStore) : Nat := (S.slots.map PhysSlot.width).sum

namespace PhysStore

def read (S : PhysStore) (ℓ : Nat) : Option PhysSlot := S.slots[ℓ]?

/-- Overwrite a slot in place. -/
def write (S : PhysStore) (ℓ : Nat) (s : PhysSlot) : PhysStore := ⟨S.slots.set ℓ s⟩

theorem read_lt {S : PhysStore} {ℓ : Nat} {s : PhysSlot} (h : S.read ℓ = some s) :
    ℓ < storeCells S := (List.getElem?_eq_some_iff.mp h).1

theorem read_write_self {S : PhysStore} {ℓ : Nat} {s₀ : PhysSlot} (s : PhysSlot)
    (h : S.read ℓ = some s₀) : (S.write ℓ s).read ℓ = some s :=
  List.getElem?_set_self (read_lt h)

theorem read_write_ne {S : PhysStore} {ℓ ℓ' : Nat} (s : PhysSlot) (h : ℓ ≠ ℓ') :
    (S.write ℓ s).read ℓ' = S.read ℓ' :=
  List.getElem?_set_ne h

@[simp] theorem storeCells_write (S : PhysStore) (ℓ : Nat) (s : PhysSlot) :
    storeCells (S.write ℓ s) = storeCells S := List.length_set

private theorem sum_width_set (s s₀ : PhysSlot) (hw : s.width = s₀.width) :
    ∀ (l : List PhysSlot) (ℓ : Nat), l[ℓ]? = some s₀ →
      ((l.set ℓ s).map PhysSlot.width).sum = (l.map PhysSlot.width).sum
  | [], _, h => by simp at h
  | a :: l, 0, h => by
      have : a = s₀ := by simpa using h
      subst this
      simp [hw]
  | a :: l, ℓ + 1, h => by
      have ih := sum_width_set s s₀ hw l ℓ (by simpa using h)
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, ih]

/-- Overwriting a slot with one of the same width leaves the word count unchanged. -/
theorem storeWords_write {S : PhysStore} {ℓ : Nat} {s s₀ : PhysSlot}
    (h : S.read ℓ = some s₀) (hw : s.width = s₀.width) :
    storeWords (S.write ℓ s) = storeWords S :=
  sum_width_set s s₀ hw S.slots ℓ h

end PhysStore

open PhysStore

/-! ## 3. Types, ownership and constructor signatures -/

/-- Runtime types. Indices are logical values. -/
inductive Ty where
  /-- An immediate satisfying a refinement. -/
  | scalar (P : Nat → Prop)
  /-- A value of data type `tn` at index `idx`. -/
  | data (tn : Nat) (idx : List LVal)
  /-- `♢ k`: a free slot of `k` words. -/
  | credit (k : Nat)

/-- A field of a constructor or a parameter of a function: owned by its holder, or shared. -/
inductive Slot where
  | own (T : Ty)
  | shr (T : Ty)

/-- A register of the typing context. -/
inductive Entry where
  /-- Uniquely owned. -/
  | own (T : Ty)
  /-- Frozen and shared. -/
  | shr (T : Ty)
  /-- A read-only view, valid until the enclosing borrow ends. -/
  | bor (T : Ty)
  /-- Consumed. -/
  | dead

def Slot.toEntry : Slot → Entry
  | .own T => .own T
  | .shr T => .shr T

/-- The resource grade an entry supplies. -/
def Entry.grade : Entry → FIPGrade
  | .own _ => .uniq
  | .shr _ => .omega
  | .bor _ => .lin
  | .dead => .zero

def Entry.ty? : Entry → Option Ty
  | .own T | .shr T | .bor T => some T
  | .dead => none

def Entry.isShr : Entry → Bool
  | .shr _ => true
  | _ => false

/-- Ending a borrow invalidates every view. -/
def Entry.endBorrow : Entry → Entry
  | .bor _ => .dead
  | e => e

abbrev Ctx := List Entry

/-- No borrow is open. -/
def NoBor (Γ : Ctx) : Prop := ∀ T, Entry.bor T ∉ Γ

/-- A constructor. Its erased part is a tuple `gw` of `ghosts` logical values constrained
by `guard` (indices, Fordism equations, ordering invariants); none of it is stored. Its
runtime part is the list `fields`, one word each, whose types may mention `gw`. -/
structure CtorSig where
  ghosts : Nat
  guard : List LVal → Prop
  fields : List (List LVal → Slot)
  out : List LVal → List LVal

/-- The field slots at ghost instance `gw`. -/
def CtorSig.slots (c : CtorSig) (gw : List LVal) : List Slot := c.fields.map (· gw)

def CtorSig.entries (c : CtorSig) (gw : List LVal) : List Entry :=
  (c.slots gw).map Slot.toEntry

/-- Physical width of the constructor's cell: the number of runtime fields. -/
def CtorSig.arity (c : CtorSig) : Nat := c.fields.length

@[simp] theorem CtorSig.slots_length (c : CtorSig) (gw : List LVal) :
    (c.slots gw).length = c.fields.length := by simp [CtorSig.slots]

@[simp] theorem CtorSig.entries_length (c : CtorSig) (gw : List LVal) :
    (c.entries gw).length = c.fields.length := by simp [CtorSig.entries]

/-- A signature: for each data type, its constructors in tag order. -/
abbrev Sig := List (List CtorSig)

def Sig.ctor (sg : Sig) (tn tag : Nat) : Option CtorSig := (sg[tn]?).bind (·[tag]?)

/-! ## 4. Store typing: footprints -/

/-- `ReprL sg S F ws es L`: the words `ws` represent values of the entries `es` in store
`S`, and `L` lists the addresses they own: each live cell reached through owned fields, and
each free slot held as a credit. `F` is the set of frozen addresses; shared values lie
inside it and contribute nothing to `L`. An arity-0 constructor is an immediate and owns
nothing. -/
inductive ReprL (sg : Sig) (S : PhysStore) (F : List Nat) :
    List PhysWord → List Entry → List Nat → Prop where
  | nil : ReprL sg S F [] [] []
  | scalar {P : Nat → Prop} {n : Nat} {ws : List PhysWord} {es : List Entry} {L : List Nat} :
      P n → ReprL sg S F ws es L → ReprL sg S F (.imm n :: ws) (.own (.scalar P) :: es) L
  | atom {tn tag : Nat} {c : CtorSig} {gw idx : List LVal} {ws : List PhysWord}
      {es : List Entry} {L : List Nat} :
      sg.ctor tn tag = some c → c.fields = [] → gw.length = c.ghosts → c.guard gw →
      c.out gw = idx → ReprL sg S F ws es L →
      ReprL sg S F (.imm tag :: ws) (.own (.data tn idx) :: es) L
  | cell {ℓ tn tag : Nat} {fw : List PhysWord} {c : CtorSig} {gw idx : List LVal}
      {ws : List PhysWord} {es : List Entry} {L₁ L₂ : List Nat} :
      S.read ℓ = some (.ctor tag fw) → sg.ctor tn tag = some c → c.fields ≠ [] →
      gw.length = c.ghosts → c.guard gw → c.out gw = idx →
      ReprL sg S F fw (c.entries gw) L₁ → ReprL sg S F ws es L₂ →
      ReprL sg S F (.ptr ℓ :: ws) (.own (.data tn idx) :: es) (ℓ :: (L₁ ++ L₂))
  | credit0 {ws : List PhysWord} {es : List Entry} {L : List Nat} :
      ReprL sg S F ws es L → ReprL sg S F (.imm 0 :: ws) (.own (.credit 0) :: es) L
  | credit {ℓ k : Nat} {ws : List PhysWord} {es : List Entry} {L : List Nat} :
      S.read ℓ = some (.free (k + 1)) → ReprL sg S F ws es L →
      ReprL sg S F (.ptr ℓ :: ws) (.own (.credit (k + 1)) :: es) (ℓ :: L)
  | shared {w : PhysWord} {T : Ty} {L₁ : List Nat} {ws : List PhysWord} {es : List Entry}
      {L : List Nat} :
      ReprL sg S F [w] [.own T] L₁ → (∀ a ∈ L₁, a ∈ F) → ReprL sg S F ws es L →
      ReprL sg S F (w :: ws) (.shr T :: es) L
  | borrowed {w : PhysWord} {T : Ty} {L₁ : List Nat} {ws : List PhysWord} {es : List Entry}
      {L : List Nat} :
      ReprL sg S F [w] [.own T] L₁ → ReprL sg S F ws es L →
      ReprL sg S F (w :: ws) (.bor T :: es) L
  | dead {w : PhysWord} {ws : List PhysWord} {es : List Entry} {L : List Nat} :
      ReprL sg S F ws es L → ReprL sg S F (w :: ws) (.dead :: es) L

/-- **The store typing invariant.** The registers `ρ` represent the context `Γ`, and the
addresses owned by live unique pointers and live credits are pairwise distinct and disjoint
from the frozen set. -/
def StoreTyped (sg : Sig) (S : PhysStore) (F : List Nat) (ρ : List PhysWord) (Γ : Ctx) : Prop :=
  ∃ L, ReprL sg S F ρ Γ L ∧ L.Nodup ∧ ∀ a ∈ L, a ∉ F

section ReprLemmas

variable {sg : Sig} {S : PhysStore} {F : List Nat}

theorem ReprL.length_eq {ws : List PhysWord} {es : List Entry} {L : List Nat}
    (h : ReprL sg S F ws es L) : ws.length = es.length := by
  induction h <;> simp_all

theorem ReprL.append {ws₁ ws₂ : List PhysWord} {es₁ es₂ : List Entry} {L₁ L₂ : List Nat}
    (h₁ : ReprL sg S F ws₁ es₁ L₁) (h₂ : ReprL sg S F ws₂ es₂ L₂) :
    ReprL sg S F (ws₁ ++ ws₂) (es₁ ++ es₂) (L₁ ++ L₂) := by
  induction h₁ with
  | nil => exact h₂
  | scalar hP _ ih => exact .scalar hP ih
  | atom hc hf hg hgu ho _ ih => exact .atom hc hf hg hgu ho ih
  | cell hr hc hf hg hgu ho hfw _ _ ih =>
    simpa [List.append_assoc] using ReprL.cell hr hc hf hg hgu ho hfw ih
  | credit0 _ ih => exact .credit0 ih
  | credit hr _ ih => exact .credit hr ih
  | shared h1 hsub _ _ ih => exact .shared h1 hsub ih
  | borrowed h1 _ _ ih => exact .borrowed h1 ih
  | dead _ ih => exact .dead ih

theorem ReprL.cons_inv {ws : List PhysWord} {e : Entry} {es : List Entry} {L : List Nat}
    (h : ReprL sg S F ws (e :: es) L) :
    ∃ w ws' L₁ L₂, ws = w :: ws' ∧ L = L₁ ++ L₂ ∧
      ReprL sg S F [w] [e] L₁ ∧ ReprL sg S F ws' es L₂ := by
  cases h with
  | scalar hP ht => exact ⟨_, _, [], _, rfl, rfl, .scalar hP .nil, ht⟩
  | atom hc hf hg hgu ho ht => exact ⟨_, _, [], _, rfl, rfl, .atom hc hf hg hgu ho .nil, ht⟩
  | cell hr hc hf hg hgu ho hfw ht =>
    exact ⟨_, _, _, _, rfl, by simp, .cell hr hc hf hg hgu ho hfw .nil, ht⟩
  | credit0 ht => exact ⟨_, _, [], _, rfl, rfl, .credit0 .nil, ht⟩
  | credit hr ht => exact ⟨_, _, _, _, rfl, rfl, .credit hr .nil, ht⟩
  | shared h1 hsub ht => exact ⟨_, _, [], _, rfl, rfl, .shared h1 hsub .nil, ht⟩
  | borrowed h1 ht => exact ⟨_, _, [], _, rfl, rfl, .borrowed h1 .nil, ht⟩
  | dead ht => exact ⟨_, _, [], _, rfl, rfl, .dead .nil, ht⟩

/-- Enlarging the frozen set preserves representation. -/
theorem ReprL.mono {F' : List Nat} {ws : List PhysWord} {es : List Entry} {L : List Nat}
    (h : ReprL sg S F ws es L) (hF : ∀ a ∈ F, a ∈ F') : ReprL sg S F' ws es L := by
  induction h with
  | nil => exact .nil
  | scalar hP _ ih => exact .scalar hP ih
  | atom hc hf hg hgu ho _ ih => exact .atom hc hf hg hgu ho ih
  | cell hr hc hf hg hgu ho _ _ ihf ih => exact .cell hr hc hf hg hgu ho ihf ih
  | credit0 _ ih => exact .credit0 ih
  | credit hr _ ih => exact .credit hr ih
  | shared _ hsub _ ih1 ih => exact .shared ih1 (fun a ha => hF a (hsub a ha)) ih
  | borrowed _ _ ih1 ih => exact .borrowed ih1 ih
  | dead _ ih => exact .dead ih

theorem noBor_entries (c : CtorSig) (gw : List LVal) : NoBor (c.entries gw) := by
  intro T hT
  obtain ⟨s, _, hs⟩ := List.mem_map.mp hT
  cases s <;> cases hs

theorem NoBor.tail {e : Entry} {es : List Entry} (h : NoBor (e :: es)) : NoBor es :=
  fun T hT => h T (List.mem_cons_of_mem _ hT)

theorem noBor_single_own (T : Ty) : NoBor [Entry.own T] := by
  intro T' h
  cases List.mem_singleton.mp h

/-- **Frame.** Overwriting an address outside a forest's footprint and outside the frozen
set does not disturb the forest. Borrowed views are excluded: they are only valid while
the store is not written. -/
theorem ReprL.frame {ws : List PhysWord} {es : List Entry} {L : List Nat}
    (h : ReprL sg S F ws es L) {ℓ : Nat} (s : PhysSlot) (hb : NoBor es)
    (hL : ℓ ∉ L) (hF : ℓ ∉ F) : ReprL sg (S.write ℓ s) F ws es L := by
  induction h with
  | nil => exact .nil
  | scalar hP _ ih => exact .scalar hP (ih hb.tail hL)
  | atom hc hf hg hgu ho _ ih => exact .atom hc hf hg hgu ho (ih hb.tail hL)
  | @cell ℓ' _ _ _ c gw _ _ _ L₁ L₂ hr hc hf hg hgu ho _ _ ihf ih =>
    have hne : ℓ ≠ ℓ' := fun e => hL (e ▸ List.mem_cons_self)
    have h1 : ℓ ∉ L₁ := fun m => hL (List.mem_cons_of_mem _ (List.mem_append_left _ m))
    have h2 : ℓ ∉ L₂ := fun m => hL (List.mem_cons_of_mem _ (List.mem_append_right _ m))
    exact .cell ((read_write_ne s hne).trans hr) hc hf hg hgu ho
      (ihf (noBor_entries c gw) h1) (ih hb.tail h2)
  | credit0 _ ih => exact .credit0 (ih hb.tail hL)
  | @credit ℓ' _ _ _ _ hr _ ih =>
    have hne : ℓ ≠ ℓ' := fun e => hL (e ▸ List.mem_cons_self)
    exact .credit ((read_write_ne s hne).trans hr) (ih hb.tail (fun m => hL (List.mem_cons_of_mem _ m)))
  | shared _ hsub _ ih1 ih =>
    exact .shared (ih1 (noBor_single_own _) (fun m => hF (hsub _ m))) hsub (ih hb.tail hL)
  | borrowed _ _ _ _ => exact absurd List.mem_cons_self (hb _)
  | dead _ ih => exact .dead (ih hb.tail hL)

/-- Look up a register: its word, its own footprint inside the whole, and the means to
retype it in place (under a possibly larger frozen set). -/
theorem ReprL.at {ρ : List PhysWord} {Γ : Ctx} {L : List Nat} (h : ReprL sg S F ρ Γ L)
    {i : Nat} {e : Entry} (hi : Γ[i]? = some e) :
    ∃ w A Le B, ρ[i]? = some w ∧ L = A ++ (Le ++ B) ∧ ReprL sg S F [w] [e] Le ∧
      ∀ (F' : List Nat) (e' : Entry) (Le' : List Nat), (∀ a ∈ F, a ∈ F') →
        ReprL sg S F' [w] [e'] Le' → ReprL sg S F' ρ (Γ.set i e') (A ++ (Le' ++ B)) := by
  induction i generalizing ρ Γ L with
  | zero =>
    cases Γ with
    | nil => simp at hi
    | cons e₀ Γ' =>
      have he : e₀ = e := by simpa using hi
      subst he
      obtain ⟨w, ρ', L₁, L₂, rfl, rfl, h1, h2⟩ := h.cons_inv
      exact ⟨w, [], L₁, L₂, rfl, rfl, h1, fun F' e' Le' hF h' => h'.append (h2.mono hF)⟩
  | succ i ih =>
    cases Γ with
    | nil => simp at hi
    | cons e₀ Γ' =>
      obtain ⟨w₀, ρ', L₁, L₂, rfl, rfl, h1, h2⟩ := h.cons_inv
      obtain ⟨w, A, Le, B, hw, rfl, hwe, repl⟩ := ih h2 (by simpa using hi)
      refine ⟨w, L₁ ++ A, Le, B, by simpa using hw, by simp [List.append_assoc], hwe, ?_⟩
      intro F' e' Le' hF h'
      have := (h1.mono hF).append (repl F' e' Le' hF h')
      simpa [List.append_assoc] using this

theorem repr_scalar_inv {w : PhysWord} {P : Nat → Prop} {L : List Nat}
    (h : ReprL sg S F [w] [.own (.scalar P)] L) : ∃ n, w = .imm n ∧ P n ∧ L = [] := by
  cases h with
  | scalar hP ht => cases ht; exact ⟨_, rfl, hP, rfl⟩

theorem repr_data_inv {w : PhysWord} {tn : Nat} {idx : List LVal} {L : List Nat}
    (h : ReprL sg S F [w] [.own (.data tn idx)] L) :
    (∃ tag c gw, w = .imm tag ∧ sg.ctor tn tag = some c ∧ c.fields = [] ∧
      gw.length = c.ghosts ∧ c.guard gw ∧ c.out gw = idx ∧ L = []) ∨
    (∃ ℓ tag fw c gw L₁, w = .ptr ℓ ∧ S.read ℓ = some (.ctor tag fw) ∧
      sg.ctor tn tag = some c ∧ c.fields ≠ [] ∧ gw.length = c.ghosts ∧ c.guard gw ∧
      c.out gw = idx ∧ ReprL sg S F fw (c.entries gw) L₁ ∧ L = ℓ :: L₁) := by
  cases h with
  | atom hc hf hg hgu ho ht =>
    cases ht; exact .inl ⟨_, _, _, rfl, hc, hf, hg, hgu, ho, rfl⟩
  | cell hr hc hf hg hgu ho hfw ht =>
    cases ht; exact .inr ⟨_, _, _, _, _, _, rfl, hr, hc, hf, hg, hgu, ho, hfw, by simp⟩

theorem repr_credit_inv {w : PhysWord} {k : Nat} {L : List Nat}
    (h : ReprL sg S F [w] [.own (.credit k)] L) :
    (k = 0 ∧ w = .imm 0 ∧ L = []) ∨
    (∃ ℓ, 0 < k ∧ w = .ptr ℓ ∧ S.read ℓ = some (.free k) ∧ L = [ℓ]) := by
  cases h with
  | credit0 ht => cases ht; exact .inl ⟨rfl, rfl, rfl⟩
  | credit hr ht => cases ht; exact .inr ⟨_, Nat.succ_pos _, rfl, hr, rfl⟩

theorem repr_shr_inv {w : PhysWord} {T : Ty} {L : List Nat}
    (h : ReprL sg S F [w] [.shr T] L) :
    L = [] ∧ ∃ L₁, ReprL sg S F [w] [.own T] L₁ ∧ ∀ a ∈ L₁, a ∈ F := by
  cases h with
  | shared h1 hsub ht => cases ht; exact ⟨rfl, _, h1, hsub⟩

theorem repr_bor_inv {w : PhysWord} {T : Ty} {L : List Nat}
    (h : ReprL sg S F [w] [.bor T] L) : L = [] ∧ ∃ L₁, ReprL sg S F [w] [.own T] L₁ := by
  cases h with
  | borrowed h1 ht => cases ht; exact ⟨rfl, _, h1⟩

/-- An owned pointer owns the address it points to. -/
theorem repr_own_ptr_mem {ℓ : Nat} {T : Ty} {L : List Nat}
    (h : ReprL sg S F [.ptr ℓ] [.own T] L) : ℓ ∈ L := by
  cases h with
  | cell => exact List.mem_cons_self
  | credit => exact List.mem_cons_self

theorem ReprL.endBorrow {ws : List PhysWord} {es : List Entry} {L : List Nat}
    (h : ReprL sg S F ws es L) : ReprL sg S F ws (es.map Entry.endBorrow) L := by
  induction h with
  | nil => exact .nil
  | scalar hP _ ih => exact .scalar hP ih
  | atom hc hf hg hgu ho _ ih => exact .atom hc hf hg hgu ho ih
  | cell hr hc hf hg hgu ho hfw _ _ ih => exact .cell hr hc hf hg hgu ho hfw ih
  | credit0 _ ih => exact .credit0 ih
  | credit hr _ ih => exact .credit hr ih
  | shared h1 hsub _ _ ih => exact .shared h1 hsub ih
  | borrowed _ _ _ ih => exact .dead ih
  | dead _ ih => exact .dead ih

end ReprLemmas

/-! ## 5. Programs and the machine -/

/-- Programs in A-normal form. Registers are numbered in binding order, so a binding never
renumbers an earlier one. Calls are tail calls: the machine has no stack. The lists `gs`
(and the type name `tn`) are erased annotations; the machine never inspects them. -/
inductive Expr where
  /-- Return the listed registers. -/
  | ret (xs : List Nat)
  /-- Bind an immediate. -/
  | lit (n : Nat) (k : Expr)
  /-- Bind the result of a pure operation on an immediate. -/
  | prim (f : Nat → Nat) (x : Nat) (k : Expr)
  /-- Bind an arity-0 constructor: an immediate tag, no cell, no credit of positive size. -/
  | atom (tn tag : Nat) (gs : List LTm) (k : Expr)
  /-- Spend the credit in register `d`: overwrite its slot, in place, with a constructor. -/
  | reuse (d : Nat) (tn tag : Nat) (gs : List LTm) (xs : List Nat) (k : Expr)
  /-- Destructive match. In branch `tag`, binds a credit for the scrutinee's cell and then
  its fields. -/
  | dmatch (x : Nat) (brs : Nat → Expr)
  /-- Read-only match. Binds views of the fields; the scrutinee keeps its ownership. -/
  | bmatch (x : Nat) (brs : Nat → Expr)
  /-- End the open borrow. -/
  | unborrow (k : Expr)
  /-- Give up uniqueness: the value becomes immutable and shared. -/
  | freeze (x : Nat) (k : Expr)
  /-- Tail call. -/
  | call (f : Nat) (gs : List LTm) (xs : List Nat)

/-- Read a list of registers. -/
def lookupAll (ρ : List PhysWord) : List Nat → Option (List PhysWord)
  | [] => some []
  | x :: xs =>
    match ρ[x]?, lookupAll ρ xs with
    | some w, some ws => some (w :: ws)
    | _, _ => none

/-- A machine state. All of it is physical. -/
structure Config where
  store : PhysStore
  env : List PhysWord
  code : Expr

/-- One machine step. There is no allocation instruction and no deallocation instruction.
`reuse` is unchecked: it overwrites whatever slot its register names, at whatever width the
new constructor has. That it always lands on a free slot of exactly that width is a theorem
about well-typed programs, not a runtime test. -/
def step (P : List Expr) (c : Config) : Option Config :=
  match c.code with
  | .ret _ => none
  | .lit n k => some ⟨c.store, c.env ++ [.imm n], k⟩
  | .prim f x k =>
    match c.env[x]? with
    | some (.imm n) => some ⟨c.store, c.env ++ [.imm (f n)], k⟩
    | _ => none
  | .atom _ tag _ k => some ⟨c.store, c.env ++ [.imm tag], k⟩
  | .reuse d _ tag _ xs k =>
    match c.env[d]?, lookupAll c.env xs with
    | some (.ptr ℓ), some ws => some ⟨c.store.write ℓ (.ctor tag ws), c.env ++ [.ptr ℓ], k⟩
    | _, _ => none
  | .dmatch x brs =>
    match c.env[x]? with
    | some (.imm tag) => some ⟨c.store, c.env ++ [.imm 0], brs tag⟩
    | some (.ptr ℓ) =>
      match c.store.read ℓ with
      | some (.ctor tag fw) =>
        some ⟨c.store.write ℓ (.free fw.length), c.env ++ .ptr ℓ :: fw, brs tag⟩
      | _ => none
    | none => none
  | .bmatch x brs =>
    match c.env[x]? with
    | some (.imm tag) => some ⟨c.store, c.env, brs tag⟩
    | some (.ptr ℓ) =>
      match c.store.read ℓ with
      | some (.ctor tag fw) => some ⟨c.store, c.env ++ fw, brs tag⟩
      | _ => none
    | none => none
  | .unborrow k => some ⟨c.store, c.env, k⟩
  | .freeze _ k => some ⟨c.store, c.env, k⟩
  | .call f _ xs =>
    match P[f]?, lookupAll c.env xs with
    | some body, some ws => some ⟨c.store, ws, body⟩
    | _, _ => none

/-- The step relation. -/
def Step (P : List Expr) (c c' : Config) : Prop := step P c = some c'

/-- Multi-step execution. -/
inductive FIPSteps (P : List Expr) : Config → Config → Prop where
  | refl (c : Config) : FIPSteps P c c
  | step {c₁ c₂ c₃ : Config} : Step P c₁ c₂ → FIPSteps P c₂ c₃ → FIPSteps P c₁ c₃

theorem FIPSteps.trans {P : List Expr} {c₁ c₂ c₃ : Config}
    (h₁ : FIPSteps P c₁ c₂) (h₂ : FIPSteps P c₂ c₃) : FIPSteps P c₁ c₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

/-! ## 6. Typing -/

/-- Passing registers to slots. An owned non-scalar argument is consumed; a scalar is
copied; a shared argument stays shared. A borrowed view cannot be passed at all, so it
cannot escape its borrow. -/
inductive TakeArgs : Ctx → List Nat → List Slot → Ctx → Prop where
  | nil {Γ : Ctx} : TakeArgs Γ [] [] Γ
  | scalar {Γ Γ' : Ctx} {x : Nat} {xs : List Nat} {ss : List Slot} {P' P : Nat → Prop} :
      Γ[x]? = some (.own (.scalar P')) → (∀ n, P' n → P n) → TakeArgs Γ xs ss Γ' →
      TakeArgs Γ (x :: xs) (.own (.scalar P) :: ss) Γ'
  | move {Γ Γ' : Ctx} {x : Nat} {xs : List Nat} {ss : List Slot} {T : Ty} :
      Γ[x]? = some (.own T) → TakeArgs (Γ.set x .dead) xs ss Γ' →
      TakeArgs Γ (x :: xs) (.own T :: ss) Γ'
  | share {Γ Γ' : Ctx} {x : Nat} {xs : List Nat} {ss : List Slot} {T : Ty} :
      Γ[x]? = some (.shr T) → TakeArgs Γ xs ss Γ' →
      TakeArgs Γ (x :: xs) (.shr T :: ss) Γ'

/-- How a field appears through a read-only match. Scalars are copied out. A field of a
shared value is shared. An owned field of a unique or borrowed value is a borrowed view. -/
def viewEntry (shared : Bool) : Slot → Entry
  | .own (.scalar P) => .own (.scalar P)
  | .own (.data tn idx) =>
    match shared with
    | true => .shr (.data tn idx)
    | false => .bor (.data tn idx)
  | .own (.credit k) =>
    match shared with
    | true => .shr (.credit k)
    | false => .bor (.credit k)
  | .shr T => .shr T

/-- A function signature, over a tuple `gw` of erased parameters. The postcondition
constrains the slots of the returned registers. -/
structure FunSig where
  ghosts : Nat
  pre : List LVal → Prop
  params : List LVal → List Slot
  post : List LVal → List Slot → Prop
  /-- A ghost measure of the erased parameters. A call is typable only if it strictly
  lowers the measure of the function it is made from. -/
  measure : List LVal → Nat := fun _ => 0

/-- The mode-`1` typing judgement `Δ; Γ ⊢ e ⊣ Q`. `Δ` holds the logical values of erased
variables; erased annotations are read through it and nothing else is. The two match rules
are stated through the sub-grading of the skew rig: `dmatch` demands `uniq` of its
scrutinee and `bmatch` demands `lin`. While a borrow is open the store may not be written:
`reuse` and `dmatch` require `NoBor`. The parameter `μ` is the ghost measure of the function
whose body is being typed: every `call` must go to a function whose measure, at the erased
arguments of the call, is strictly below `μ`. -/
inductive HasTy (sg : Sig) (fs : List FunSig) (μ : Nat) :
    GhostCtx → Ctx → Expr → (List Slot → Prop) → Prop where
  | ret {Δ : GhostCtx} {Γ Γ' : Ctx} {xs : List Nat} {ss : List Slot} {Q : List Slot → Prop} :
      TakeArgs Γ xs ss Γ' → Q ss → HasTy sg fs μ Δ Γ (.ret xs) Q
  | lit {Δ : GhostCtx} {Γ : Ctx} {n : Nat} {k : Expr} {P : Nat → Prop} {Q : List Slot → Prop} :
      P n → HasTy sg fs μ Δ (Γ ++ [.own (.scalar P)]) k Q → HasTy sg fs μ Δ Γ (.lit n k) Q
  | prim {Δ : GhostCtx} {Γ : Ctx} {f : Nat → Nat} {x : Nat} {k : Expr} {P P' : Nat → Prop}
      {Q : List Slot → Prop} :
      Γ[x]? = some (.own (.scalar P)) → (∀ n, P n → P' (f n)) →
      HasTy sg fs μ Δ (Γ ++ [.own (.scalar P')]) k Q → HasTy sg fs μ Δ Γ (.prim f x k) Q
  | atom {Δ : GhostCtx} {Γ : Ctx} {tn tag : Nat} {gs : List LTm} {k : Expr} {c : CtorSig}
      {Q : List Slot → Prop} :
      sg.ctor tn tag = some c → c.fields = [] → gs.length = c.ghosts →
      c.guard (gs.map (LTm.denote Δ)) →
      HasTy sg fs μ Δ (Γ ++ [.own (.data tn (c.out (gs.map (LTm.denote Δ))))]) k Q →
      HasTy sg fs μ Δ Γ (.atom tn tag gs k) Q
  | reuse {Δ : GhostCtx} {Γ Γ' : Ctx} {d tn tag m : Nat} {gs : List LTm} {xs : List Nat}
      {k : Expr} {c : CtorSig} {Q : List Slot → Prop} :
      NoBor Γ → sg.ctor tn tag = some c → Γ[d]? = some (.own (.credit (m + 1))) →
      c.fields.length = m + 1 → gs.length = c.ghosts → c.guard (gs.map (LTm.denote Δ)) →
      TakeArgs (Γ.set d .dead) xs (c.slots (gs.map (LTm.denote Δ))) Γ' →
      HasTy sg fs μ Δ (Γ' ++ [.own (.data tn (c.out (gs.map (LTm.denote Δ))))]) k Q →
      HasTy sg fs μ Δ Γ (.reuse d tn tag gs xs k) Q
  | dmatch {Δ : GhostCtx} {Γ : Ctx} {x tn : Nat} {idx : List LVal} {e : Entry}
      {brs : Nat → Expr} {Q : List Slot → Prop} :
      NoBor Γ → Γ[x]? = some e → SubFIP .uniq e.grade → e.ty? = some (.data tn idx) →
      (∀ (tag : Nat) (c : CtorSig) (gw : List LVal), sg.ctor tn tag = some c →
        gw.length = c.ghosts → c.guard gw → c.out gw = idx →
        HasTy sg fs μ (Δ ++ gw)
          (Γ.set x .dead ++ .own (.credit c.fields.length) :: c.entries gw) (brs tag) Q) →
      HasTy sg fs μ Δ Γ (.dmatch x brs) Q
  | bmatch {Δ : GhostCtx} {Γ : Ctx} {x tn : Nat} {idx : List LVal} {e : Entry}
      {brs : Nat → Expr} {Q : List Slot → Prop} :
      Γ[x]? = some e → SubFIP .lin e.grade → e.ty? = some (.data tn idx) →
      (∀ (tag : Nat) (c : CtorSig) (gw : List LVal), sg.ctor tn tag = some c →
        gw.length = c.ghosts → c.guard gw → c.out gw = idx →
        HasTy sg fs μ (Δ ++ gw) (Γ ++ (c.slots gw).map (viewEntry e.isShr)) (brs tag) Q) →
      HasTy sg fs μ Δ Γ (.bmatch x brs) Q
  | unborrow {Δ : GhostCtx} {Γ : Ctx} {k : Expr} {Q : List Slot → Prop} :
      HasTy sg fs μ Δ (Γ.map Entry.endBorrow) k Q → HasTy sg fs μ Δ Γ (.unborrow k) Q
  | freeze {Δ : GhostCtx} {Γ : Ctx} {x tn : Nat} {idx : List LVal} {k : Expr}
      {Q : List Slot → Prop} :
      Γ[x]? = some (.own (.data tn idx)) →
      HasTy sg fs μ Δ (Γ.set x (.shr (.data tn idx))) k Q → HasTy sg fs μ Δ Γ (.freeze x k) Q
  | call {Δ : GhostCtx} {Γ Γ' : Ctx} {f : Nat} {gs : List LTm} {xs : List Nat} {sig : FunSig}
      {Q : List Slot → Prop} :
      fs[f]? = some sig → gs.length = sig.ghosts → sig.pre (gs.map (LTm.denote Δ)) →
      sig.measure (gs.map (LTm.denote Δ)) < μ →
      TakeArgs Γ xs (sig.params (gs.map (LTm.denote Δ))) Γ' →
      (∀ ss, sig.post (gs.map (LTm.denote Δ)) ss → Q ss) →
      HasTy sg fs μ Δ Γ (.call f gs xs) Q

/-- Every declared function has a body that meets its signature at every erased instance. -/
def ProgTyped (sg : Sig) (fs : List FunSig) (P : List Expr) : Prop :=
  ∀ (f : Nat) (sig : FunSig), fs[f]? = some sig → ∃ body, P[f]? = some body ∧
    ∀ gw, gw.length = sig.ghosts → sig.pre gw →
      HasTy sg fs (sig.measure gw) gw ((sig.params gw).map Slot.toEntry) body (sig.post gw)

/-- A well-typed configuration. The logical layer (ghost context `Δ`, frozen set `F`,
typing context `Γ`) is quantified here and appears nowhere in the machine state. -/
def CfgTypedAt (sg : Sig) (fs : List FunSig) (Q : List Slot → Prop) (μ : Nat) (c : Config) :
    Prop :=
  ∃ (Δ : GhostCtx) (F : List Nat) (Γ : Ctx) (Q' : List Slot → Prop),
    StoreTyped sg c.store F c.env Γ ∧ HasTy sg fs μ Δ Γ c.code Q' ∧ ∀ ss, Q' ss → Q ss

/-- A well-typed configuration, at some measure. -/
def CfgTyped (sg : Sig) (fs : List FunSig) (Q : List Slot → Prop) (c : Config) : Prop :=
  ∃ μ, CfgTypedAt sg fs Q μ c

/-- How the measure moves in one step: it is unchanged by every instruction except a call,
which strictly lowers it. -/
def StepMeasure (e : Expr) (μ μ' : Nat) : Prop :=
  (∀ f gs xs, e = .call f gs xs → μ' < μ) ∧ ((∀ f gs xs, e ≠ .call f gs xs) → μ' = μ)

theorem stepMeasure_of_not_call {e : Expr} (μ : Nat) (h : ∀ f gs xs, e ≠ .call f gs xs) :
    StepMeasure e μ μ :=
  ⟨fun f gs xs he => absurd he (h f gs xs), fun _ => rfl⟩

/-! ## 7. Soundness -/

section Soundness

variable {sg : Sig} {S : PhysStore} {F : List Nat}

def Entry.isBor : Entry → Bool
  | .bor _ => true
  | _ => false

/-- A decision procedure for `NoBor` on concrete contexts. -/
theorem noBor_of_all {Γ : Ctx} (h : Γ.all (fun e => !e.isBor) = true) : NoBor Γ := by
  intro T hT
  have := List.all_eq_true.mp h _ hT
  simp [Entry.isBor] at this

theorem noBor_set_dead {Γ : Ctx} (h : NoBor Γ) (x : Nat) : NoBor (Γ.set x .dead) := by
  intro T hT
  rcases List.mem_or_eq_of_mem_set hT with hm | he
  · exact h T hm
  · cases he

theorem TakeArgs.noBor {Γ Γ' : Ctx} {xs : List Nat} {ss : List Slot}
    (h : TakeArgs Γ xs ss Γ') (hb : NoBor Γ) : NoBor Γ' := by
  induction h with
  | nil => exact hb
  | scalar _ _ _ ih => exact ih hb
  | move _ _ ih => exact ih (noBor_set_dead hb _)
  | share _ _ ih => exact ih hb

theorem TakeArgs.length_eq {Γ Γ' : Ctx} {xs : List Nat} {ss : List Slot}
    (h : TakeArgs Γ xs ss Γ') : xs.length = ss.length := by
  induction h <;> simp_all

private theorem perm_mid (A Le B : List Nat) : (A ++ (Le ++ B)).Perm (Le ++ (A ++ B)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right B

/-- Reading arguments out of a typed environment: the words exist, they represent the
slots, and the footprint splits between what was passed and what stays behind. -/
theorem takeArgs_repr {Γ Γ' : Ctx} {xs : List Nat} {ss : List Slot} (h : TakeArgs Γ xs ss Γ')
    {ρ : List PhysWord} {L : List Nat} (hρ : ReprL sg S F ρ Γ L) :
    ∃ ws La Lr, lookupAll ρ xs = some ws ∧ ReprL sg S F ws (ss.map Slot.toEntry) La ∧
      ReprL sg S F ρ Γ' Lr ∧ L.Perm (La ++ Lr) := by
  induction h generalizing L with
  | nil => exact ⟨[], [], L, rfl, .nil, hρ, .refl _⟩
  | scalar hx himp _ ih =>
    obtain ⟨w, A, Le, B, hw, _, hwe, _⟩ := hρ.at hx
    obtain ⟨n, rfl, hP, _⟩ := repr_scalar_inv hwe
    obtain ⟨ws, La, Lr, hl, ha, hr, hp⟩ := ih hρ
    exact ⟨.imm n :: ws, La, Lr, by simp [lookupAll, hw, hl], .scalar (himp n hP) ha, hr, hp⟩
  | move hx _ ih =>
    obtain ⟨w, A, Le, B, hw, rfl, hwe, repl⟩ := hρ.at hx
    have h0 := repl F .dead [] (fun _ h => h) (.dead .nil)
    obtain ⟨ws, La, Lr, hl, ha, hr, hp⟩ := ih h0
    refine ⟨w :: ws, Le ++ La, Lr, by simp [lookupAll, hw, hl], hwe.append ha, hr, ?_⟩
    have hp' : (Le ++ (A ++ B)).Perm (Le ++ (La ++ Lr)) := hp.append_left Le
    rw [List.append_assoc]
    exact (perm_mid A Le B).trans hp'
  | share hx _ ih =>
    obtain ⟨w, A, Le, B, hw, _, hwe, _⟩ := hρ.at hx
    obtain ⟨rfl, _⟩ := repr_shr_inv hwe
    obtain ⟨ws, La, Lr, hl, ha, hr, hp⟩ := ih hρ
    exact ⟨w :: ws, La, Lr, by simp [lookupAll, hw, hl], hwe.append ha, hr, hp⟩

/-- The fields of a cell, seen through a read-only match, own nothing. -/
theorem reprL_view (b : Bool) : ∀ (ss : List Slot) {fw : List PhysWord} {L₁ : List Nat},
    ReprL sg S F fw (ss.map Slot.toEntry) L₁ → (b = true → ∀ a ∈ L₁, a ∈ F) →
    ReprL sg S F fw (ss.map (viewEntry b)) []
  | [], _, _, h, _ => by cases h; exact .nil
  | s :: ss, _, _, h, hsub => by
    obtain ⟨w, fw', La, Lb, rfl, rfl, h1, h2⟩ := ReprL.cons_inv h
    have ih := reprL_view b ss h2 (fun hb a ha => hsub hb a (List.mem_append_right _ ha))
    have hLa : b = true → ∀ a ∈ La, a ∈ F :=
      fun hb a ha => hsub hb a (List.mem_append_left _ ha)
    cases s with
    | own T =>
      cases T with
      | scalar P =>
        obtain ⟨n, rfl, hP, _⟩ := repr_scalar_inv h1
        exact .scalar hP ih
      | data tn idx =>
        cases b with
        | true => exact .shared h1 (hLa rfl) ih
        | false => exact .borrowed h1 ih
      | credit k =>
        cases b with
        | true => exact .shared h1 (hLa rfl) ih
        | false => exact .borrowed h1 ih
    | shr T =>
      obtain ⟨_, L₂, h1', hs⟩ := repr_shr_inv h1
      exact .shared h1' hs ih

/-- One step of a well-typed configuration: it is finished or it steps; the step preserves
typing and changes neither the number of cells nor the number of words. -/
theorem typed_step_at {fs : List FunSig} {P : List Expr} {Q : List Slot → Prop}
    (hP : ProgTyped sg fs P) {μ : Nat} {c : Config} (hc : CfgTypedAt sg fs Q μ c) :
    (∃ xs, c.code = .ret xs) ∨
    ∃ c' μ', step P c = some c' ∧ CfgTypedAt sg fs Q μ' c' ∧
      storeCells c'.store = storeCells c.store ∧ storeWords c'.store = storeWords c.store ∧
      StepMeasure c.code μ μ' := by
  obtain ⟨S, ρ, e⟩ := c
  obtain ⟨Δ, F, Γ, Q', ⟨L, hρ, hnd, hLF⟩, hty, hQ⟩ := hc
  simp only at hρ hty
  cases hty with
  | ret => exact .inl ⟨_, rfl⟩
  | @lit _ _ n k _ _ hPn hk =>
    refine .inr ⟨⟨S, ρ ++ [.imm n], k⟩, μ, rfl, ⟨Δ, F, _, Q', ⟨L, ?_, hnd, hLF⟩, hk, hQ⟩, rfl, rfl, stepMeasure_of_not_call μ (fun _ _ _ h => nomatch h)⟩
    simpa using hρ.append (ReprL.scalar hPn .nil)
  | @prim _ _ f x k _ _ _ hx himp hk =>
    obtain ⟨w, A, Le, B, hw, _, hwe, _⟩ := hρ.at hx
    obtain ⟨n, rfl, hPn, _⟩ := repr_scalar_inv hwe
    refine .inr ⟨⟨S, ρ ++ [.imm (f n)], k⟩, μ, by simp [step, hw],
      ⟨Δ, F, _, Q', ⟨L, ?_, hnd, hLF⟩, hk, hQ⟩, rfl, rfl, stepMeasure_of_not_call μ (fun _ _ _ h => nomatch h)⟩
    simpa using hρ.append (ReprL.scalar (himp n hPn) .nil)
  | @atom _ _ tn tag gs k c _ hc hf hgl hgu hk =>
    refine .inr ⟨⟨S, ρ ++ [.imm tag], k⟩, μ, rfl, ⟨Δ, F, _, Q', ⟨L, ?_, hnd, hLF⟩, hk, hQ⟩, rfl, rfl, stepMeasure_of_not_call μ (fun _ _ _ h => nomatch h)⟩
    simpa using hρ.append (ReprL.atom hc hf (by simpa using hgl) hgu rfl .nil)
  | @reuse _ _ Γ' d tn tag m gs xs k c _ hnb hc hd hlen hgl hgu hta hk =>
    obtain ⟨w, A, Le, B, hw, hL, hwe, repl⟩ := hρ.at hd
    rcases repr_credit_inv hwe with ⟨h0, _⟩ | ⟨ℓ, _, rfl, hfree, rfl⟩
    · exact absurd h0 (Nat.succ_ne_zero _)
    have h0 := repl F .dead [] (fun _ h => h) (.dead .nil)
    obtain ⟨ws, La, Lr, hl, ha, hr, hp⟩ := takeArgs_repr hta h0
    subst hL
    have hperm : (A ++ ([ℓ] ++ B)).Perm (ℓ :: (La ++ Lr)) :=
      (perm_mid A [ℓ] B).trans (hp.cons ℓ)
    have hℓ : ℓ ∉ La ++ Lr := (List.nodup_cons.mp (hperm.nodup_iff.mp hnd)).1
    have hℓF : ℓ ∉ F := hLF ℓ (by simp)
    have hws : ws.length = m + 1 :=
      ha.length_eq.trans ((CtorSig.entries_length c _).trans hlen)
    have ha' := ha.frame (.ctor tag ws) (noBor_entries c _)
      (fun hm => hℓ (List.mem_append_left _ hm)) hℓF
    have hr' := hr.frame (.ctor tag ws) (hta.noBor (noBor_set_dead hnb _))
      (fun hm => hℓ (List.mem_append_right _ hm)) hℓF
    have hcell : ReprL sg (S.write ℓ (.ctor tag ws)) F [.ptr ℓ]
        [.own (.data tn (c.out (gs.map (LTm.denote Δ))))] (ℓ :: (La ++ [])) :=
      .cell (read_write_self _ hfree) hc
        (fun h => absurd (hlen.symm.trans (congrArg List.length h)) (Nat.succ_ne_zero m))
        (by simpa using hgl) hgu rfl ha' .nil
    have hp2 : (Lr ++ (ℓ :: (La ++ []))).Perm (A ++ ([ℓ] ++ B)) := by
      rw [List.append_nil]
      exact List.perm_middle.trans ((List.perm_append_comm.cons ℓ).trans hperm.symm)
    refine .inr ⟨⟨S.write ℓ (.ctor tag ws), ρ ++ [.ptr ℓ], k⟩, μ, by simp [step, hw, hl],
      ⟨Δ, F, _, Q', ⟨_, hr'.append hcell, hp2.nodup_iff.mpr hnd,
        fun a ha => hLF a (hp2.mem_iff.mp ha)⟩, hk, hQ⟩,
      storeCells_write _ _ _, storeWords_write hfree hws, stepMeasure_of_not_call μ (fun _ _ _ h => nomatch h)⟩
  | @dmatch _ _ x tn idx e brs _ hnb hx hsub hty' hbr =>
    cases e with
    | shr T => simp [Entry.grade, SubFIP, subB] at hsub
    | bor T => simp [Entry.grade, SubFIP, subB] at hsub
    | dead => simp [Entry.ty?] at hty'
    | own T =>
      obtain rfl : T = .data tn idx := by simpa [Entry.ty?] using hty'
      obtain ⟨w, A, Le, B, hw, hL, hwe, repl⟩ := hρ.at hx
      have h0 := repl F .dead [] (fun _ h => h) (.dead .nil)
      rcases repr_data_inv hwe with ⟨tag, c, gw, rfl, hc, hf, hg, hgu, ho, rfl⟩ |
        ⟨ℓ, tag, fw, c, gw, L₁, rfl, hr, hc, hf, hg, hgu, ho, hfw, rfl⟩
      · have hb := hbr tag c gw hc hg hgu ho
        refine .inr ⟨⟨S, ρ ++ [.imm 0], brs tag⟩, μ, by simp [step, hw],
          ⟨Δ ++ gw, F, _, Q', ⟨L, ?_, hnd, hLF⟩, hb, hQ⟩, rfl, rfl, stepMeasure_of_not_call μ (fun _ _ _ h => nomatch h)⟩
        have := h0.append (ReprL.credit0 (sg := sg) (S := S) (F := F) .nil)
        simpa [CtorSig.entries, CtorSig.slots, hf, hL] using this
      · subst hL
        have hperm : (A ++ ((ℓ :: L₁) ++ B)).Perm (ℓ :: (L₁ ++ (A ++ ([] ++ B)))) :=
          perm_mid A (ℓ :: L₁) B
        obtain ⟨hℓ, -⟩ := List.nodup_cons.mp (hperm.nodup_iff.mp hnd)
        have hℓF : ℓ ∉ F := hLF ℓ (by simp)
        obtain ⟨k', hk'⟩ : ∃ k', c.fields.length = k' + 1 :=
          Nat.exists_eq_add_one_of_ne_zero (fun h => hf (List.length_eq_zero_iff.mp h))
        have hfwl : fw.length = k' + 1 :=
          hfw.length_eq.trans ((CtorSig.entries_length c gw).trans hk')
        have h0' := h0.frame (.free fw.length) (noBor_set_dead hnb _)
          (fun hm => hℓ (List.mem_append_right _ hm)) hℓF
        have hfw' := hfw.frame (.free fw.length) (noBor_entries c gw)
          (fun hm => hℓ (List.mem_append_left _ hm)) hℓF
        have hcr : ReprL sg (S.write ℓ (.free fw.length)) F (.ptr ℓ :: fw)
            (.own (.credit (k' + 1)) :: c.entries gw) (ℓ :: L₁) :=
          .credit (by rw [← hfwl]; exact read_write_self _ hr) hfw'
        have hb := hbr tag c gw hc hg hgu ho
        rw [hk'] at hb
        have hp2 : ((A ++ ([] ++ B)) ++ (ℓ :: L₁)).Perm (A ++ ((ℓ :: L₁) ++ B)) :=
          List.perm_append_comm.trans (perm_mid A (ℓ :: L₁) B).symm
        refine .inr ⟨⟨S.write ℓ (.free fw.length), ρ ++ .ptr ℓ :: fw, brs tag⟩, μ,
          by simp [step, hw, hr],
          ⟨Δ ++ gw, F, _, Q', ⟨_, h0'.append hcr, hp2.nodup_iff.mpr hnd,
            fun a ha => hLF a (hp2.mem_iff.mp ha)⟩, hb, hQ⟩,
          storeCells_write _ _ _, storeWords_write hr rfl, stepMeasure_of_not_call μ (fun _ _ _ h => nomatch h)⟩
  | @bmatch _ _ x tn idx e brs _ hx hsub hty' hbr =>
    obtain ⟨w, A, Le, B, hw, _, hwe, _⟩ := hρ.at hx
    have hown : ∃ L', ReprL sg S F [w] [.own (.data tn idx)] L' ∧
        (e.isShr = true → ∀ a ∈ L', a ∈ F) := by
      cases e with
      | own T =>
        obtain rfl : T = .data tn idx := by simpa [Entry.ty?] using hty'
        exact ⟨Le, hwe, fun h => by simp [Entry.isShr] at h⟩
      | shr T =>
        obtain rfl : T = .data tn idx := by simpa [Entry.ty?] using hty'
        obtain ⟨_, L₁, h1, hs⟩ := repr_shr_inv hwe
        exact ⟨L₁, h1, fun _ => hs⟩
      | bor T =>
        obtain rfl : T = .data tn idx := by simpa [Entry.ty?] using hty'
        obtain ⟨_, L₁, h1⟩ := repr_bor_inv hwe
        exact ⟨L₁, h1, fun h => by simp [Entry.isShr] at h⟩
      | dead => simp [Entry.ty?] at hty'
    obtain ⟨L', hown, hsh⟩ := hown
    rcases repr_data_inv hown with ⟨tag, c, gw, rfl, hc, hf, hg, hgu, ho, rfl⟩ |
      ⟨ℓ, tag, fw, c, gw, L₁, rfl, hr, hc, hf, hg, hgu, ho, hfw, rfl⟩
    · have hb := hbr tag c gw hc hg hgu ho
      refine .inr ⟨⟨S, ρ, brs tag⟩, μ, by simp [step, hw],
        ⟨Δ ++ gw, F, _, Q', ⟨L, ?_, hnd, hLF⟩, hb, hQ⟩, rfl, rfl, stepMeasure_of_not_call μ (fun _ _ _ h => nomatch h)⟩
      simpa [CtorSig.slots, hf] using hρ
    · have hb := hbr tag c gw hc hg hgu ho
      have hv := reprL_view e.isShr (c.slots gw) hfw
        (fun hs a ha => hsh hs a (List.mem_cons_of_mem _ ha))
      refine .inr ⟨⟨S, ρ ++ fw, brs tag⟩, μ, by simp [step, hw, hr],
        ⟨Δ ++ gw, F, _, Q', ⟨L, ?_, hnd, hLF⟩, hb, hQ⟩, rfl, rfl, stepMeasure_of_not_call μ (fun _ _ _ h => nomatch h)⟩
      simpa using hρ.append hv
  | @unborrow _ _ k _ hk =>
    exact .inr ⟨⟨S, ρ, k⟩, μ, rfl, ⟨Δ, F, _, Q', ⟨L, hρ.endBorrow, hnd, hLF⟩, hk, hQ⟩, rfl, rfl, stepMeasure_of_not_call μ (fun _ _ _ h => nomatch h)⟩
  | @freeze _ _ x tn idx k _ hx hk =>
    obtain ⟨w, A, Le, B, hw, hL, hwe, repl⟩ := hρ.at hx
    subst hL
    have hnew := repl (Le ++ F) (.shr (.data tn idx)) []
      (fun a h => List.mem_append_right _ h)
      (.shared (hwe.mono (fun a h => List.mem_append_right _ h))
        (fun a h => List.mem_append_left _ h) .nil)
    have hperm' : (A ++ (Le ++ B)).Perm (Le ++ (A ++ ([] ++ B))) := by simpa using perm_mid A Le B
    obtain ⟨-, hndr, hdisj⟩ := List.nodup_append.mp (hperm'.nodup_iff.mp hnd)
    refine .inr ⟨⟨S, ρ, k⟩, μ, rfl, ⟨Δ, Le ++ F, _, Q', ⟨_, hnew, hndr, ?_⟩, hk, hQ⟩, rfl, rfl, stepMeasure_of_not_call μ (fun _ _ _ h => nomatch h)⟩
    intro a ha hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hdisj a h1 a ha rfl
    · exact hLF a (hperm'.mem_iff.mpr (List.mem_append_right _ ha)) h2
  | @call _ _ Γ' f gs xs sig _ hf hgl hpre hlt hta hpost =>
    obtain ⟨body, hbody, hbt⟩ := hP f sig hf
    obtain ⟨ws, La, Lr, hl, ha, _, hp⟩ := takeArgs_repr hta hρ
    exact .inr ⟨⟨S, ws, body⟩, sig.measure (gs.map (LTm.denote Δ)), by simp [step, hbody, hl],
      ⟨gs.map (LTm.denote Δ), F, _, sig.post (gs.map (LTm.denote Δ)),
        ⟨La, ha, (List.nodup_append.mp (hp.nodup_iff.mp hnd)).1,
          fun a ha' => hLF a (hp.mem_iff.mpr (List.mem_append_left _ ha'))⟩,
        hbt _ (by simpa using hgl) hpre, fun ss h => hQ ss (hpost ss h)⟩, rfl, rfl,
      fun _ _ _ _ => hlt, fun h => absurd rfl (h f gs xs)⟩

/-- One step of a well-typed configuration, forgetting the measure. -/
theorem typed_step {fs : List FunSig} {P : List Expr} {Q : List Slot → Prop}
    (hP : ProgTyped sg fs P) {c : Config} (hc : CfgTyped sg fs Q c) :
    (∃ xs, c.code = .ret xs) ∨
    ∃ c', step P c = some c' ∧ CfgTyped sg fs Q c' ∧
      storeCells c'.store = storeCells c.store ∧ storeWords c'.store = storeWords c.store := by
  obtain ⟨μ, hc⟩ := hc
  rcases typed_step_at hP hc with h | ⟨c', μ', hs, ht, h1, h2, -⟩
  · exact .inl h
  · exact .inr ⟨c', hs, ⟨μ', ht⟩, h1, h2⟩

end Soundness

/-! ## 8. Progress, preservation and store conservation -/

section Headlines

variable {sg : Sig} {fs : List FunSig} {P : List Expr} {Q : List Slot → Prop}

/-- **Progress.** A well-typed configuration has returned or can step. In particular it
never reads a free slot as a cell and never finds a register missing. -/
theorem fip_progress (hP : ProgTyped sg fs P) {c : Config} (hc : CfgTyped sg fs Q c) :
    (∃ xs, c.code = .ret xs) ∨ ∃ c', Step P c c' := by
  rcases typed_step hP hc with h | ⟨c', hs, _⟩
  · exact .inl h
  · exact .inr ⟨c', hs⟩

/-- **Preservation.** Typing and disjoint ownership survive every step: a destructive match
that frees a cell, and a `reuse` that overwrites the free slot with a constructor of any
type of the same width. -/
theorem fip_preservation (hP : ProgTyped sg fs P) {c c' : Config} (hc : CfgTyped sg fs Q c)
    (hs : Step P c c') : CfgTyped sg fs Q c' := by
  rcases typed_step hP hc with ⟨xs, hx⟩ | ⟨c'', hs', ht, _⟩
  · simp [Step, step, hx] at hs
  · obtain rfl : c'' = c' := Option.some.inj (hs'.symm.trans hs)
    exact ht

/-- One step of a well-typed configuration allocates nothing and frees nothing. -/
theorem fip_step_conservation (hP : ProgTyped sg fs P) {c c' : Config}
    (hc : CfgTyped sg fs Q c) (hs : Step P c c') :
    storeCells c'.store = storeCells c.store ∧ storeWords c'.store = storeWords c.store := by
  rcases typed_step hP hc with ⟨xs, hx⟩ | ⟨c'', hs', _, h⟩
  · simp [Step, step, hx] at hs
  · obtain rfl : c'' = c' := Option.some.inj (hs'.symm.trans hs)
    exact h

/-- Typing is preserved along executions. -/
theorem fip_preservation_steps (hP : ProgTyped sg fs P) {c c' : Config}
    (hc : CfgTyped sg fs Q c) (hs : FIPSteps P c c') : CfgTyped sg fs Q c' := by
  induction hs with
  | refl => exact hc
  | step h _ ih => exact ih (fip_preservation hP hc h)

/-- **Store conservation.** Along any execution of a well-typed configuration, the store
keeps exactly its cells and exactly its words: nothing is allocated and nothing is
freed. The final configuration is again well-typed, so it has returned or can step: no
free slot was read as a cell and no slot was overwritten at the wrong width. -/
theorem fip_store_conservation (hP : ProgTyped sg fs P) {c₀ c_f : Config}
    (hc : CfgTyped sg fs Q c₀) (hs : FIPSteps P c₀ c_f) :
    storeCells c_f.store = storeCells c₀.store ∧
    storeWords c_f.store = storeWords c₀.store ∧
    CfgTyped sg fs Q c_f ∧
    ((∃ xs, c_f.code = .ret xs) ∨ ∃ c', Step P c_f c') := by
  induction hs with
  | refl => exact ⟨rfl, rfl, hc, fip_progress hP hc⟩
  | step h _ ih =>
    obtain ⟨h1, h2⟩ := fip_step_conservation hP hc h
    obtain ⟨i1, i2, i3, i4⟩ := ih (fip_preservation hP hc h)
    exact ⟨i1.trans h1, i2.trans h2, i3, i4⟩

/-- A returned configuration holds its results: the returned registers exist, represent
slots satisfying the postcondition, and own pairwise distinct addresses. -/
theorem fip_result {c : Config} {xs : List Nat} (hc : CfgTyped sg fs Q c)
    (hcode : c.code = .ret xs) :
    ∃ ws ss F L, lookupAll c.env xs = some ws ∧ Q ss ∧
      ReprL sg c.store F ws (ss.map Slot.toEntry) L ∧ L.Nodup := by
  obtain ⟨S, ρ, e⟩ := c
  obtain ⟨μ, Δ, F, Γ, Q', ⟨L, hρ, hnd, hLF⟩, hty, hQ⟩ := hc
  simp only at hcode hρ hty
  subst hcode
  cases hty with
  | ret hta hq =>
    obtain ⟨ws, La, Lr, hl, ha, _, hp⟩ := takeArgs_repr hta hρ
    exact ⟨ws, _, F, La, hl, hQ _ hq, ha, (List.nodup_append.mp (hp.nodup_iff.mp hnd)).1⟩

/-- **No width mismatch.** In a well-typed configuration about to `reuse`, the credit
register holds the address of a free slot whose width is exactly the number of words about
to be written. -/
theorem reuse_overwrites_free_slot_of_exact_width {c : Config} {d tn tag : Nat}
    {gs : List LTm} {xs : List Nat} {k : Expr} (hc : CfgTyped sg fs Q c)
    (hcode : c.code = .reuse d tn tag gs xs k) :
    ∃ ℓ, c.env[d]? = some (.ptr ℓ) ∧ c.store.read ℓ = some (.free xs.length) ∧
      0 < xs.length := by
  obtain ⟨S, ρ, e⟩ := c
  obtain ⟨μ, Δ, F, Γ, Q', ⟨L, hρ, hnd, hLF⟩, hty, hQ⟩ := hc
  simp only at hcode hρ hty
  subst hcode
  cases hty with
  | reuse hnb hc hd hlen hgl hgu hta hk =>
    obtain ⟨w, A, Le, B, hw, _, hwe, _⟩ := hρ.at hd
    have hxs : xs.length = _ := hta.length_eq
    rw [CtorSig.slots_length, hlen] at hxs
    rcases repr_credit_inv hwe with ⟨h0, _⟩ | ⟨ℓ, _, rfl, hfree, _⟩
    · exact absurd h0 (Nat.succ_ne_zero _)
    · exact ⟨ℓ, hw, by rw [hxs]; exact hfree, by omega⟩

/-- Any live entry at a data type is backed by a representation at that type. -/
theorem repr_entry_data {S : PhysStore} {F : List Nat} {w : PhysWord} {e : Entry} {tn : Nat}
    {idx : List LVal} {Le : List Nat} (h : ReprL sg S F [w] [e] Le)
    (hty : e.ty? = some (.data tn idx)) :
    ∃ L', ReprL sg S F [w] [.own (.data tn idx)] L' := by
  cases e with
  | own T =>
    obtain rfl : T = .data tn idx := by simpa [Entry.ty?] using hty
    exact ⟨Le, h⟩
  | shr T =>
    obtain rfl : T = .data tn idx := by simpa [Entry.ty?] using hty
    obtain ⟨_, L₁, h1, _⟩ := repr_shr_inv h
    exact ⟨L₁, h1⟩
  | bor T =>
    obtain rfl : T = .data tn idx := by simpa [Entry.ty?] using hty
    obtain ⟨_, L₁, h1⟩ := repr_bor_inv h
    exact ⟨L₁, h1⟩
  | dead => simp [Entry.ty?] at hty

/-- **No use after free.** In a well-typed configuration about to match, destructively or
read-only, the scrutinee is an immediate constructor or points to a live constructor
cell, never to a free slot. -/
theorem match_reads_live_cell {c : Config} {x : Nat} {brs : Nat → Expr}
    (hc : CfgTyped sg fs Q c) (hcode : c.code = .dmatch x brs ∨ c.code = .bmatch x brs) :
    (∃ tag, c.env[x]? = some (.imm tag)) ∨
    ∃ ℓ tag fw, c.env[x]? = some (.ptr ℓ) ∧ c.store.read ℓ = some (.ctor tag fw) := by
  obtain ⟨S, ρ, e⟩ := c
  obtain ⟨μ, Δ, F, Γ, Q', ⟨L, hρ, hnd, hLF⟩, hty, hQ⟩ := hc
  simp only at hcode hρ hty
  have key : ∀ {e : Entry} {tn : Nat} {idx : List LVal}, Γ[x]? = some e →
      e.ty? = some (.data tn idx) →
      (∃ tag, ρ[x]? = some (.imm tag)) ∨
      ∃ ℓ tag fw, ρ[x]? = some (.ptr ℓ) ∧ S.read ℓ = some (.ctor tag fw) := by
    intro e tn idx hx hty'
    obtain ⟨w, A, Le, B, hw, _, hwe, _⟩ := hρ.at hx
    obtain ⟨L', hown⟩ := repr_entry_data hwe hty'
    rcases repr_data_inv hown with ⟨tag, _, _, rfl, _⟩ | ⟨ℓ, tag, fw, _, _, _, rfl, hr, _⟩
    · exact .inl ⟨tag, hw⟩
    · exact .inr ⟨ℓ, tag, fw, hw, hr⟩
  rcases hcode with rfl | rfl
  · cases hty with
    | dmatch _ hx _ hty' _ => exact key hx hty'
  · cases hty with
    | bmatch hx _ hty' _ => exact key hx hty'

/-- **Destructive matching demands uniqueness.** A `dmatch` is typable only when its
scrutinee is uniquely owned and no borrow is open. -/
theorem dmatch_demands_uniq {μ : Nat} {Δ : GhostCtx} {Γ : Ctx} {x : Nat} {brs : Nat → Expr}
    (h : HasTy sg fs μ Δ Γ (.dmatch x brs) Q) : NoBor Γ ∧ ∃ T, Γ[x]? = some (.own T) := by
  cases h with
  | @dmatch _ _ _ tn idx e _ _ hnb hx hsub hty hbr =>
    refine ⟨hnb, ?_⟩
    cases e with
    | own T => exact ⟨T, hx⟩
    | shr T => simp [Entry.grade, SubFIP, subB] at hsub
    | bor T => simp [Entry.grade, SubFIP, subB] at hsub
    | dead => simp [Entry.ty?] at hty

/-- Shared data and borrowed views are never destructed, whatever the branches are. -/
theorem no_dmatch_on_shared_or_borrowed {μ : Nat} {Δ : GhostCtx} {Γ : Ctx} {x : Nat} {brs : Nat → Expr}
    {e : Entry} (hx : Γ[x]? = some e) (he : e.grade = .omega ∨ e.grade = .lin) :
    ¬ HasTy sg fs μ Δ Γ (.dmatch x brs) Q := by
  intro h
  obtain ⟨-, T, hT⟩ := dmatch_demands_uniq h
  obtain rfl : e = .own T := Option.some.inj (hx.symm.trans hT)
  rcases he with he | he <;> simp [Entry.grade] at he

end Headlines

/-! ## 9. What the store typing invariant says -/

section Invariant

variable {sg : Sig} {S : PhysStore} {F : List Nat} {ρ : List PhysWord} {Γ : Ctx}

/-- A live credit `♢ (k+1)` is the address, in bounds, of a free slot of width `k + 1`. -/
theorem storeTyped_credit (h : StoreTyped sg S F ρ Γ) {i k : Nat}
    (hi : Γ[i]? = some (.own (.credit (k + 1)))) :
    ∃ ℓ, ρ[i]? = some (.ptr ℓ) ∧ S.read ℓ = some (.free (k + 1)) ∧ ℓ < storeCells S := by
  obtain ⟨L, hρ, _, _⟩ := h
  obtain ⟨w, A, Le, B, hw, _, hwe, _⟩ := hρ.at hi
  rcases repr_credit_inv hwe with ⟨h0, _⟩ | ⟨ℓ, _, rfl, hfree, _⟩
  · exact absurd h0 (Nat.succ_ne_zero _)
  · exact ⟨ℓ, hw, hfree, read_lt hfree⟩

/-- A live unique value is an immediate constructor of arity 0, or the address, in bounds,
of a constructor cell whose width is the arity of its constructor. -/
theorem storeTyped_uniq (h : StoreTyped sg S F ρ Γ) {i tn : Nat} {idx : List LVal}
    (hi : Γ[i]? = some (.own (.data tn idx))) :
    (∃ tag c, ρ[i]? = some (.imm tag) ∧ sg.ctor tn tag = some c ∧ c.arity = 0) ∨
    ∃ ℓ tag fw c, ρ[i]? = some (.ptr ℓ) ∧ S.read ℓ = some (.ctor tag fw) ∧
      sg.ctor tn tag = some c ∧ fw.length = c.arity ∧ ℓ < storeCells S := by
  obtain ⟨L, hρ, _, _⟩ := h
  obtain ⟨w, A, Le, B, hw, _, hwe, _⟩ := hρ.at hi
  rcases repr_data_inv hwe with ⟨tag, c, _, rfl, hc, hf, _⟩ |
    ⟨ℓ, tag, fw, c, gw, _, rfl, hr, hc, _, _, _, _, hfw, _⟩
  · exact .inl ⟨tag, c, hw, hc, by simp [CtorSig.arity, hf]⟩
  · exact .inr ⟨ℓ, tag, fw, c, hw, hr, hc, by simpa [CtorSig.arity] using hfw.length_eq, read_lt hr⟩

/-- **Disjoint ownership.** Two distinct live owned registers that hold pointers hold
different addresses, whether they are unique cells, credits, or one of each. -/
theorem storeTyped_disjoint (h : StoreTyped sg S F ρ Γ) {i j ℓᵢ ℓⱼ : Nat} {Tᵢ Tⱼ : Ty}
    (hij : i ≠ j) (hi : Γ[i]? = some (.own Tᵢ)) (hj : Γ[j]? = some (.own Tⱼ))
    (hwi : ρ[i]? = some (.ptr ℓᵢ)) (hwj : ρ[j]? = some (.ptr ℓⱼ)) : ℓᵢ ≠ ℓⱼ := by
  obtain ⟨L, hρ, hnd, _⟩ := h
  obtain ⟨w, A, Le, B, hw, rfl, hwe, repl⟩ := hρ.at hi
  obtain rfl : w = .ptr ℓᵢ := Option.some.inj (hw.symm.trans hwi)
  have h0 := repl F .dead [] (fun _ h => h) (.dead .nil)
  have hj' : (Γ.set i .dead)[j]? = some (.own Tⱼ) := by
    rw [List.getElem?_set_ne hij]; exact hj
  obtain ⟨w', A', Le', B', hw', hL', hwe', _⟩ := h0.at hj'
  obtain rfl : w' = .ptr ℓⱼ := Option.some.inj (hw'.symm.trans hwj)
  have hmi : ℓᵢ ∈ Le := repr_own_ptr_mem hwe
  have hmj : ℓⱼ ∈ A ++ B := by
    have : ℓⱼ ∈ A ++ ([] ++ B) := by
      rw [hL']
      exact List.mem_append_right _ (List.mem_append_left _ (repr_own_ptr_mem hwe'))
    simpa using this
  obtain ⟨-, -, hdisj⟩ := List.nodup_append.mp ((perm_mid A Le B).nodup_iff.mp hnd)
  exact hdisj ℓᵢ hmi ℓⱼ hmj

/-- A live owned pointer is not frozen: shared data is never reachable for overwrite. -/
theorem storeTyped_not_frozen (h : StoreTyped sg S F ρ Γ) {i ℓ : Nat} {T : Ty}
    (hi : Γ[i]? = some (.own T)) (hw : ρ[i]? = some (.ptr ℓ)) : ℓ ∉ F := by
  obtain ⟨L, hρ, _, hLF⟩ := h
  obtain ⟨w, A, Le, B, hw', rfl, hwe, _⟩ := hρ.at hi
  obtain rfl : w = .ptr ℓ := Option.some.inj (hw'.symm.trans hw)
  exact hLF ℓ (List.mem_append_right _ (List.mem_append_left _ (repr_own_ptr_mem hwe)))

end Invariant

/-! ## 10. Credits at mode `0` and at mode `1` -/

/-- `IsCredit σ Γ t k`: the term `t` is a credit of size `k` at mode `σ`. The canonical
credit `★ k` exists at every size at mode `0`, and at mode `1` only at size `0`. A credit
register is a credit at either mode. -/
inductive IsCredit : Mode → Ctx → LTm → Nat → Prop where
  | star0 {σ : Mode} {Γ : Ctx} : IsCredit σ Γ (.star 0) 0
  | ghost {Γ : Ctx} {k : Nat} : IsCredit .zero Γ (.star k) k
  | var {σ : Mode} {Γ : Ctx} {x k : Nat} :
      Γ[x]? = some (.own (.credit k)) → IsCredit σ Γ (.cvar x) k

/-- At mode `1`, a credit of positive size is a register; there is no closed term for it. -/
theorem runtime_credit_canonical {Γ : Ctx} {t : LTm} {k : Nat}
    (h : IsCredit .one Γ t (k + 1)) :
    ∃ x, t = .cvar x ∧ Γ[x]? = some (.own (.credit (k + 1))) := by
  cases h with
  | var hx => exact ⟨_, rfl, hx⟩

/-- And that register holds a real free slot of exactly that width. -/
theorem runtime_credit_backed {sg : Sig} {S : PhysStore} {F : List Nat} {ρ : List PhysWord}
    {Γ : Ctx} (hst : StoreTyped sg S F ρ Γ) {t : LTm} {k : Nat}
    (h : IsCredit .one Γ t (k + 1)) :
    ∃ x ℓ, t = .cvar x ∧ ρ[x]? = some (.ptr ℓ) ∧ S.read ℓ = some (.free (k + 1)) := by
  obtain ⟨x, rfl, hx⟩ := runtime_credit_canonical h
  obtain ⟨ℓ, hw, hfree, _⟩ := storeTyped_credit hst hx
  exact ⟨x, ℓ, rfl, hw, hfree⟩

/-- A free slot after a step was free before it, or is the cell a destructive match just
consumed. Positive credits arise from `dmatch` and from nowhere else. -/
theorem free_slot_origin {P : List Expr} {c c' : Config} (hs : step P c = some c')
    {ℓ k : Nat} (hfree : c'.store.read ℓ = some (.free k)) :
    c.store.read ℓ = some (.free k) ∨
    ∃ x brs tag fw, c.code = .dmatch x brs ∧ c.env[x]? = some (.ptr ℓ) ∧
      c.store.read ℓ = some (.ctor tag fw) ∧ fw.length = k := by
  obtain ⟨S, ρ, e⟩ := c
  cases e with
  | ret xs => simp [step] at hs
  | lit n k' => simp [step] at hs; subst hs; exact .inl hfree
  | prim f x k' =>
    cases hw : ρ[x]? with
    | none => simp [step, hw] at hs
    | some w =>
      cases w with
      | imm n => simp [step, hw] at hs; subst hs; exact .inl hfree
      | ptr ℓ' => simp [step, hw] at hs
  | atom tn tag gs k' => simp [step] at hs; subst hs; exact .inl hfree
  | reuse d tn tag gs xs k' =>
    cases hd : ρ[d]? with
    | none => simp [step, hd] at hs
    | some w =>
      cases w with
      | imm n => simp [step, hd] at hs
      | ptr ℓ' =>
        cases hl : lookupAll ρ xs with
        | none => simp [step, hd, hl] at hs
        | some ws =>
          simp [step, hd, hl] at hs
          subst hs
          by_cases hℓ : ℓ' = ℓ
          · subst hℓ
            simp [PhysStore.read, PhysStore.write, List.getElem?_set] at hfree
          · rw [read_write_ne _ hℓ] at hfree
            exact .inl hfree
  | dmatch x brs =>
    cases hw : ρ[x]? with
    | none => simp [step, hw] at hs
    | some w =>
      cases w with
      | imm n => simp [step, hw] at hs; subst hs; exact .inl hfree
      | ptr ℓ' =>
        cases hr : S.read ℓ' with
        | none => simp [step, hw, hr] at hs
        | some sl =>
          cases sl with
          | free k₀ => simp [step, hw, hr] at hs
          | ctor tag fw =>
            simp [step, hw, hr] at hs
            subst hs
            by_cases hℓ : ℓ' = ℓ
            · subst hℓ
              rw [read_write_self _ hr] at hfree
              have hk : fw.length = k := by simpa using hfree
              exact .inr ⟨x, brs, tag, fw, rfl, hw, hr, hk⟩
            · rw [read_write_ne _ hℓ] at hfree
              exact .inl hfree
  | bmatch x brs =>
    cases hw : ρ[x]? with
    | none => simp [step, hw] at hs
    | some w =>
      cases w with
      | imm n => simp [step, hw] at hs; subst hs; exact .inl hfree
      | ptr ℓ' =>
        cases hr : S.read ℓ' with
        | none => simp [step, hw, hr] at hs
        | some sl =>
          cases sl with
          | free k₀ => simp [step, hw, hr] at hs
          | ctor tag fw => simp [step, hw, hr] at hs; subst hs; exact .inl hfree
  | unborrow k' => simp [step] at hs; subst hs; exact .inl hfree
  | freeze x k' => simp [step] at hs; subst hs; exact .inl hfree
  | call f gs xs =>
    cases hb : P[f]? with
    | none => simp [step, hb] at hs
    | some body =>
      cases hl : lookupAll ρ xs with
      | none => simp [step, hb, hl] at hs
      | some ws => simp [step, hb, hl] at hs; subst hs; exact .inl hfree

/-- Mode-`0` definitional equality: a congruence in which any two credits of one size are
equal. -/
inductive Conv₀ (Γ : Ctx) : LTm → LTm → Prop where
  | refl (t : LTm) : Conv₀ Γ t t
  | symm {t u : LTm} : Conv₀ Γ t u → Conv₀ Γ u t
  | trans {t u v : LTm} : Conv₀ Γ t u → Conv₀ Γ u v → Conv₀ Γ t v
  /-- `d ≡ ★ k`, hence any two credits of size `k` are convertible. -/
  | credit_eta {d₁ d₂ : LTm} {k : Nat} :
      IsCredit .zero Γ d₁ k → IsCredit .zero Γ d₂ k → Conv₀ Γ d₁ d₂
  | roll (tag : Nat) {d d' a a' : LTm} :
      Conv₀ Γ d d' → Conv₀ Γ a a' → Conv₀ Γ (.roll tag d a) (.roll tag d' a')
  | tcons {a a' as as' : LTm} :
      Conv₀ Γ a a' → Conv₀ Γ as as' → Conv₀ Γ (.tcons a as) (.tcons a' as')
  | op (f : List LVal → LVal) {a a' : LTm} : Conv₀ Γ a a' → Conv₀ Γ (.op f a) (.op f a')

/-- Every credit of size `k` is convertible to the canonical `★ k`. -/
theorem credit_conv_star {Γ : Ctx} {d : LTm} {k : Nat} (h : IsCredit .zero Γ d k) :
    Conv₀ Γ d (.star k) :=
  .credit_eta h .ghost

/-- Convertible terms have the same logical value, in every ghost context. -/
theorem conv₀_sound {Γ : Ctx} {t u : LTm} (h : Conv₀ Γ t u) (Δ : GhostCtx) :
    t.denote Δ = u.denote Δ ∧ t.denoteArgs Δ = u.denoteArgs Δ := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩
  | credit_eta h₁ h₂ =>
    cases h₁ <;> cases h₂ <;> simp [LTm.denote, LTm.denoteArgs]
  | roll tag _ _ _ iha => simp [LTm.denote, LTm.denoteArgs, iha.2]
  | tcons _ _ iha ihas => simp [LTm.denote, LTm.denoteArgs, iha.1, ihas.2]
  | op f _ iha => simp [LTm.denote, LTm.denoteArgs, iha.2]

/-- **Credits are irrelevant at mode `0`.** Two constructor terms that differ only in the
reuse credit they would spend are definitionally equal, and no type family or motive can
tell them apart: every `M` over logical values takes the same value on both. -/
theorem mode_zero_credit_irrelevance {Γ : Ctx} {d₁ d₂ : LTm} {k : Nat}
    (h₁ : IsCredit .zero Γ d₁ k) (h₂ : IsCredit .zero Γ d₂ k) (tag : Nat) (args : LTm) :
    Conv₀ Γ (.roll tag d₁ args) (.roll tag d₂ args) ∧
    ∀ (Δ : GhostCtx) (M : LVal → Ty),
      M ((LTm.roll tag d₁ args).denote Δ) = M ((LTm.roll tag d₂ args).denote Δ) := by
  have hc : Conv₀ Γ (.roll tag d₁ args) (.roll tag d₂ args) :=
    .roll tag (.credit_eta h₁ h₂) (.refl args)
  exact ⟨hc, fun Δ M => congrArg M (conv₀_sound hc Δ).1⟩

/-- The same, for a runtime credit against the canonical one: a constructor built in a
real reused slot is, in types, the constructor built from `★ k`. -/
theorem roll_credit_register_conv_star {Γ : Ctx} {x k : Nat}
    (hx : Γ[x]? = some (.own (.credit k))) (tag : Nat) (args : LTm) :
    Conv₀ Γ (.roll tag (.cvar x) args) (.roll tag (.star k) args) :=
  (mode_zero_credit_irrelevance (.var hx) .ghost tag args).1

/-- Typing reads erased annotations only through their logical values. -/
theorem hasTy_reuse_congr_ghost {μ : Nat} {sg : Sig} {fs : List FunSig} {Δ : GhostCtx} {Γ : Ctx}
    {d tn tag : Nat} {gs gs' : List LTm} {xs : List Nat} {k : Expr} {Q : List Slot → Prop}
    (hg : gs'.map (LTm.denote Δ) = gs.map (LTm.denote Δ))
    (h : HasTy sg fs μ Δ Γ (.reuse d tn tag gs xs k) Q) :
    HasTy sg fs μ Δ Γ (.reuse d tn tag gs' xs k) Q := by
  cases h with
  | reuse hnb hc hd hlen hgl hgu hta hk =>
    have hl : gs'.length = gs.length := by simpa using congrArg List.length hg
    refine .reuse (Γ' := _) hnb hc hd hlen (hl.trans hgl) (hg ▸ hgu) (hg ▸ hta) ?_
    rw [hg]; exact hk

/-- Consequently a `reuse` whose erased index mentions a constructor term is typed the same
whichever credit that term names. -/
theorem hasTy_reuse_credit_irrelevant {μ : Nat} {sg : Sig} {fs : List FunSig} {Δ : GhostCtx} {Γ Γc : Ctx}
    {d tn tag tag' k₀ : Nat} {d₁ d₂ args : LTm} {xs : List Nat} {k : Expr}
    {Q : List Slot → Prop} (h₁ : IsCredit .zero Γc d₁ k₀) (h₂ : IsCredit .zero Γc d₂ k₀)
    (h : HasTy sg fs μ Δ Γ (.reuse d tn tag [.roll tag' d₁ args] xs k) Q) :
    HasTy sg fs μ Δ Γ (.reuse d tn tag [.roll tag' d₂ args] xs k) Q :=
  hasTy_reuse_congr_ghost
    (by simp [(conv₀_sound (mode_zero_credit_irrelevance h₂ h₁ tag' args).1 Δ).1]) h

/-! ## 11. Erased annotations do not influence the machine -/

/-- Two programs that differ only in erased annotations: ghost argument lists and the
type names recorded at constructors. -/
inductive GhostEq : Expr → Expr → Prop where
  | ret (xs : List Nat) : GhostEq (.ret xs) (.ret xs)
  | lit (n : Nat) {k k' : Expr} : GhostEq k k' → GhostEq (.lit n k) (.lit n k')
  | prim (f : Nat → Nat) (x : Nat) {k k' : Expr} :
      GhostEq k k' → GhostEq (.prim f x k) (.prim f x k')
  | atom (tn tn' tag : Nat) (gs gs' : List LTm) {k k' : Expr} :
      GhostEq k k' → GhostEq (.atom tn tag gs k) (.atom tn' tag gs' k')
  | reuse (d tn tn' tag : Nat) (gs gs' : List LTm) (xs : List Nat) {k k' : Expr} :
      GhostEq k k' → GhostEq (.reuse d tn tag gs xs k) (.reuse d tn' tag gs' xs k')
  | dmatch (x : Nat) {brs brs' : Nat → Expr} :
      (∀ t, GhostEq (brs t) (brs' t)) → GhostEq (.dmatch x brs) (.dmatch x brs')
  | bmatch (x : Nat) {brs brs' : Nat → Expr} :
      (∀ t, GhostEq (brs t) (brs' t)) → GhostEq (.bmatch x brs) (.bmatch x brs')
  | unborrow {k k' : Expr} : GhostEq k k' → GhostEq (.unborrow k) (.unborrow k')
  | freeze (x : Nat) {k k' : Expr} : GhostEq k k' → GhostEq (.freeze x k) (.freeze x k')
  | call (f : Nat) (gs gs' : List LTm) (xs : List Nat) :
      GhostEq (.call f gs xs) (.call f gs' xs)

/-- Erase every annotation. -/
def eraseGhost : Expr → Expr
  | .ret xs => .ret xs
  | .lit n k => .lit n (eraseGhost k)
  | .prim f x k => .prim f x (eraseGhost k)
  | .atom _ tag _ k => .atom 0 tag [] (eraseGhost k)
  | .reuse d _ tag _ xs k => .reuse d 0 tag [] xs (eraseGhost k)
  | .dmatch x brs => .dmatch x fun t => eraseGhost (brs t)
  | .bmatch x brs => .bmatch x fun t => eraseGhost (brs t)
  | .unborrow k => .unborrow (eraseGhost k)
  | .freeze x k => .freeze x (eraseGhost k)
  | .call f _ xs => .call f [] xs

theorem GhostEq.refl (e : Expr) : GhostEq e e := by
  induction e with
  | ret xs => exact .ret xs
  | lit n k ih => exact .lit n ih
  | prim f x k ih => exact .prim f x ih
  | atom tn tag gs k ih => exact .atom tn tn tag gs gs ih
  | reuse d tn tag gs xs k ih => exact .reuse d tn tn tag gs gs xs ih
  | dmatch x brs ih => exact .dmatch x ih
  | bmatch x brs ih => exact .bmatch x ih
  | unborrow k ih => exact .unborrow ih
  | freeze x k ih => exact .freeze x ih
  | call f gs xs => exact .call f gs gs xs

/-- Every program is ghost-equivalent to its erasure. -/
theorem ghostEq_eraseGhost (e : Expr) : GhostEq e (eraseGhost e) := by
  induction e with
  | ret xs => exact .ret xs
  | lit n k ih => exact .lit n ih
  | prim f x k ih => exact .prim f x ih
  | atom tn tag gs k ih => exact .atom tn 0 tag gs [] ih
  | reuse d tn tag gs xs k ih => exact .reuse d tn 0 tag gs [] xs ih
  | dmatch x brs ih => exact .dmatch x ih
  | bmatch x brs ih => exact .bmatch x ih
  | unborrow k ih => exact .unborrow ih
  | freeze x k ih => exact .freeze x ih
  | call f gs xs => exact .call f gs [] xs

/-- Function tables that agree up to erased annotations. -/
def ProgGhostEq (P P' : List Expr) : Prop :=
  ∀ f : Nat, (P[f]? = none ∧ P'[f]? = none) ∨
    ∃ b b', P[f]? = some b ∧ P'[f]? = some b' ∧ GhostEq b b'

theorem progGhostEq_erase (P : List Expr) : ProgGhostEq P (P.map eraseGhost) := by
  intro f
  cases h : P[f]? with
  | none => exact .inl ⟨rfl, by simp [h]⟩
  | some b => exact .inr ⟨b, eraseGhost b, rfl, by simp [h], ghostEq_eraseGhost b⟩

/-- **Erased data does not interfere.** From the same store and registers, two programs that
differ only in `0`-graded annotations take the same step: the resulting stores are equal,
the resulting registers are equal, and the residual programs again differ only in erased
annotations. -/
theorem zero_ghost_noninterference {P P' : List Expr} (hP : ProgGhostEq P P')
    {S : PhysStore} {ρ : List PhysWord} {e e' : Expr} (he : GhostEq e e') {c : Config}
    (hs : step P ⟨S, ρ, e⟩ = some c) :
    ∃ c', step P' ⟨S, ρ, e'⟩ = some c' ∧ c'.store = c.store ∧ c'.env = c.env ∧
      GhostEq c.code c'.code := by
  cases he with
  | ret xs => simp [step] at hs
  | @lit n k k' hk =>
    simp [step] at hs; subst hs
    exact ⟨⟨S, ρ ++ [.imm n], k'⟩, rfl, rfl, rfl, hk⟩
  | @prim f x k k' hk =>
    cases hw : ρ[x]? with
    | none => simp [step, hw] at hs
    | some w =>
      cases w with
      | imm n =>
        simp [step, hw] at hs; subst hs
        exact ⟨⟨S, ρ ++ [.imm (f n)], k'⟩, by simp [step, hw], rfl, rfl, hk⟩
      | ptr ℓ => simp [step, hw] at hs
  | @atom tn tn' tag gs gs' k k' hk =>
    simp [step] at hs; subst hs
    exact ⟨⟨S, ρ ++ [.imm tag], k'⟩, rfl, rfl, rfl, hk⟩
  | @reuse d tn tn' tag gs gs' xs k k' hk =>
    cases hd : ρ[d]? with
    | none => simp [step, hd] at hs
    | some w =>
      cases w with
      | imm n => simp [step, hd] at hs
      | ptr ℓ =>
        cases hl : lookupAll ρ xs with
        | none => simp [step, hd, hl] at hs
        | some ws =>
          simp [step, hd, hl] at hs; subst hs
          exact ⟨⟨S.write ℓ (.ctor tag ws), ρ ++ [.ptr ℓ], k'⟩, by simp [step, hd, hl],
            rfl, rfl, hk⟩
  | @dmatch x brs brs' hb =>
    cases hw : ρ[x]? with
    | none => simp [step, hw] at hs
    | some w =>
      cases w with
      | imm n =>
        simp [step, hw] at hs; subst hs
        exact ⟨⟨S, ρ ++ [.imm 0], brs' n⟩, by simp [step, hw], rfl, rfl, hb n⟩
      | ptr ℓ =>
        cases hr : S.read ℓ with
        | none => simp [step, hw, hr] at hs
        | some sl =>
          cases sl with
          | free k₀ => simp [step, hw, hr] at hs
          | ctor tag fw =>
            simp [step, hw, hr] at hs; subst hs
            exact ⟨⟨S.write ℓ (.free fw.length), ρ ++ .ptr ℓ :: fw, brs' tag⟩,
              by simp [step, hw, hr], rfl, rfl, hb tag⟩
  | @bmatch x brs brs' hb =>
    cases hw : ρ[x]? with
    | none => simp [step, hw] at hs
    | some w =>
      cases w with
      | imm n =>
        simp [step, hw] at hs; subst hs
        exact ⟨⟨S, ρ, brs' n⟩, by simp [step, hw], rfl, rfl, hb n⟩
      | ptr ℓ =>
        cases hr : S.read ℓ with
        | none => simp [step, hw, hr] at hs
        | some sl =>
          cases sl with
          | free k₀ => simp [step, hw, hr] at hs
          | ctor tag fw =>
            simp [step, hw, hr] at hs; subst hs
            exact ⟨⟨S, ρ ++ fw, brs' tag⟩, by simp [step, hw, hr], rfl, rfl, hb tag⟩
  | @unborrow k k' hk =>
    simp [step] at hs; subst hs
    exact ⟨⟨S, ρ, k'⟩, rfl, rfl, rfl, hk⟩
  | @freeze x k k' hk =>
    simp [step] at hs; subst hs
    exact ⟨⟨S, ρ, k'⟩, rfl, rfl, rfl, hk⟩
  | call f gs gs' xs =>
    rcases hP f with ⟨hn, _⟩ | ⟨b, b', hb, hb', hbb⟩
    · simp [step, hn] at hs
    · cases hl : lookupAll ρ xs with
      | none => simp [step, hb, hl] at hs
      | some ws =>
        simp [step, hb, hl] at hs; subst hs
        exact ⟨⟨S, ws, b'⟩, by simp [step, hb', hl], rfl, rfl, hbb⟩

/-- Non-interference along whole executions: the two runs pass through the same stores and
the same registers, step for step. -/
theorem zero_ghost_noninterference_steps {P P' : List Expr} (hP : ProgGhostEq P P')
    {c₁ c₁' : Config} (h : FIPSteps P c₁ c₁') :
    ∀ c₂ : Config, c₂.store = c₁.store → c₂.env = c₁.env → GhostEq c₁.code c₂.code →
      ∃ c₂', FIPSteps P' c₂ c₂' ∧ c₂'.store = c₁'.store ∧ c₂'.env = c₁'.env ∧
        GhostEq c₁'.code c₂'.code := by
  induction h with
  | refl c => exact fun c₂ hS hρ he => ⟨c₂, .refl c₂, hS, hρ, he⟩
  | @step c₁ c₂ c₃ hs _ ih =>
    intro d hS hρ he
    obtain ⟨S, ρ, e⟩ := c₁
    obtain ⟨S', ρ', e'⟩ := d
    simp only at hS hρ he
    subst hS hρ
    obtain ⟨d', hd, hS', hρ', he'⟩ := zero_ghost_noninterference hP he hs
    obtain ⟨d'', hsteps, r1, r2, r3⟩ := ih d' hS' hρ' he'
    exact ⟨d'', .step hd hsteps, r1, r2, r3⟩

/-- A program and its erasure compute the same stores: annotations can be dropped before
execution. -/
theorem erased_program_same_store {P : List Expr} {c c' : Config} (h : FIPSteps P c c') :
    ∃ d', FIPSteps (P.map eraseGhost) ⟨c.store, c.env, eraseGhost c.code⟩ d' ∧
      d'.store = c'.store ∧ d'.env = c'.env :=
  let ⟨d', hs, h1, h2, _⟩ := zero_ghost_noninterference_steps (progGhostEq_erase P) h
    ⟨c.store, c.env, eraseGhost c.code⟩ rfl rfl (ghostEq_eraseGhost c.code)
  ⟨d', hs, h1, h2⟩

/-! ## 12. Running programs: a fuelled runner, and termination without calls -/

/-- Iterate `step` at most `n` times. -/
def runFuel (P : List Expr) : Nat → Config → Config
  | 0, c => c
  | n + 1, c =>
    match step P c with
    | some c' => runFuel P n c'
    | none => c

theorem runFuel_steps (P : List Expr) : ∀ (n : Nat) (c : Config), FIPSteps P c (runFuel P n c)
  | 0, c => .refl c
  | n + 1, c => by
    unfold runFuel
    cases h : step P c with
    | none => exact .refl c
    | some c' => exact .step h (runFuel_steps P n c')

/-- Programs that make no calls. -/
inductive CallFree : Expr → Prop where
  | ret (xs : List Nat) : CallFree (.ret xs)
  | lit {n : Nat} {k : Expr} : CallFree k → CallFree (.lit n k)
  | prim {f : Nat → Nat} {x : Nat} {k : Expr} : CallFree k → CallFree (.prim f x k)
  | atom {tn tag : Nat} {gs : List LTm} {k : Expr} : CallFree k → CallFree (.atom tn tag gs k)
  | reuse {d tn tag : Nat} {gs : List LTm} {xs : List Nat} {k : Expr} :
      CallFree k → CallFree (.reuse d tn tag gs xs k)
  | dmatch {x : Nat} {brs : Nat → Expr} : (∀ t, CallFree (brs t)) → CallFree (.dmatch x brs)
  | bmatch {x : Nat} {brs : Nat → Expr} : (∀ t, CallFree (brs t)) → CallFree (.bmatch x brs)
  | unborrow {k : Expr} : CallFree k → CallFree (.unborrow k)
  | freeze {x : Nat} {k : Expr} : CallFree k → CallFree (.freeze x k)

/-- A step continues with an immediate subterm, unless it is a call. -/
theorem step_code {P : List Expr} {S : PhysStore} {ρ : List PhysWord} {e : Expr} {c' : Config}
    (hs : step P ⟨S, ρ, e⟩ = some c') :
    match e with
    | .lit _ k | .prim _ _ k | .atom _ _ _ k | .reuse _ _ _ _ _ k | .unborrow k
    | .freeze _ k => c'.code = k
    | .dmatch _ brs | .bmatch _ brs => ∃ t, c'.code = brs t
    | .ret _ | .call _ _ _ => True := by
  cases e with
  | ret xs => trivial
  | call f gs xs => trivial
  | lit n k => simp [step] at hs; subst hs; rfl
  | atom tn tag gs k => simp [step] at hs; subst hs; rfl
  | unborrow k => simp [step] at hs; subst hs; rfl
  | freeze x k => simp [step] at hs; subst hs; rfl
  | prim f x k =>
    cases hw : ρ[x]? with
    | none => simp [step, hw] at hs
    | some w =>
      cases w with
      | imm n => simp [step, hw] at hs; subst hs; rfl
      | ptr ℓ => simp [step, hw] at hs
  | reuse d tn tag gs xs k =>
    cases hd : ρ[d]? with
    | none => simp [step, hd] at hs
    | some w =>
      cases w with
      | imm n => simp [step, hd] at hs
      | ptr ℓ =>
        cases hl : lookupAll ρ xs with
        | none => simp [step, hd, hl] at hs
        | some ws => simp [step, hd, hl] at hs; subst hs; rfl
  | dmatch x brs =>
    cases hw : ρ[x]? with
    | none => simp [step, hw] at hs
    | some w =>
      cases w with
      | imm n => simp [step, hw] at hs; subst hs; exact ⟨n, rfl⟩
      | ptr ℓ =>
        cases hr : S.read ℓ with
        | none => simp [step, hw, hr] at hs
        | some sl =>
          cases sl with
          | free k₀ => simp [step, hw, hr] at hs
          | ctor tag fw => simp [step, hw, hr] at hs; subst hs; exact ⟨tag, rfl⟩
  | bmatch x brs =>
    cases hw : ρ[x]? with
    | none => simp [step, hw] at hs
    | some w =>
      cases w with
      | imm n => simp [step, hw] at hs; subst hs; exact ⟨n, rfl⟩
      | ptr ℓ =>
        cases hr : S.read ℓ with
        | none => simp [step, hw, hr] at hs
        | some sl =>
          cases sl with
          | free k₀ => simp [step, hw, hr] at hs
          | ctor tag fw => simp [step, hw, hr] at hs; subst hs; exact ⟨tag, rfl⟩

/-- **Call-free well-typed programs terminate.** From any well-typed configuration whose
code makes no calls, the machine reaches a `ret`. -/
theorem fip_terminates_callFree {sg : Sig} {fs : List FunSig} {P : List Expr}
    {Q : List Slot → Prop} (hP : ProgTyped sg fs P) :
    ∀ (e : Expr), CallFree e → ∀ (S : PhysStore) (ρ : List PhysWord),
      CfgTyped sg fs Q ⟨S, ρ, e⟩ →
      ∃ c_f xs, FIPSteps P ⟨S, ρ, e⟩ c_f ∧ c_f.code = .ret xs := by
  have go : ∀ {S : PhysStore} {ρ : List PhysWord} {e k : Expr},
      CfgTyped sg fs Q ⟨S, ρ, e⟩ → (∀ xs, e ≠ .ret xs) →
      (∀ c', step P ⟨S, ρ, e⟩ = some c' → c'.code = k) →
      (∀ (S' : PhysStore) (ρ' : List PhysWord), CfgTyped sg fs Q ⟨S', ρ', k⟩ →
        ∃ c_f xs, FIPSteps P ⟨S', ρ', k⟩ c_f ∧ c_f.code = .ret xs) →
      ∃ c_f xs, FIPSteps P ⟨S, ρ, e⟩ c_f ∧ c_f.code = .ret xs := by
    intro S ρ e k hc hne hcode ih
    rcases fip_progress hP hc with ⟨xs, h⟩ | ⟨⟨S', ρ', e'⟩, hs⟩
    · exact absurd h (hne xs)
    · obtain rfl : e' = k := hcode _ hs
      obtain ⟨c_f, xs, h, hx⟩ := ih S' ρ' (fip_preservation hP hc hs)
      exact ⟨c_f, xs, .step hs h, hx⟩
  intro e
  induction e with
  | ret xs => exact fun _ S ρ _ => ⟨_, xs, .refl _, rfl⟩
  | call f gs xs => exact fun hf => nomatch hf
  | lit n k ih =>
    intro hf S ρ hc
    cases hf with
    | lit hk => exact go hc (fun _ h => nomatch h) (fun _ hs => step_code hs) (ih hk)
  | prim f x k ih =>
    intro hf S ρ hc
    cases hf with
    | prim hk => exact go hc (fun _ h => nomatch h) (fun _ hs => step_code hs) (ih hk)
  | atom tn tag gs k ih =>
    intro hf S ρ hc
    cases hf with
    | atom hk => exact go hc (fun _ h => nomatch h) (fun _ hs => step_code hs) (ih hk)
  | reuse d tn tag gs xs k ih =>
    intro hf S ρ hc
    cases hf with
    | reuse hk => exact go hc (fun _ h => nomatch h) (fun _ hs => step_code hs) (ih hk)
  | unborrow k ih =>
    intro hf S ρ hc
    cases hf with
    | unborrow hk => exact go hc (fun _ h => nomatch h) (fun _ hs => step_code hs) (ih hk)
  | freeze x k ih =>
    intro hf S ρ hc
    cases hf with
    | freeze hk => exact go hc (fun _ h => nomatch h) (fun _ hs => step_code hs) (ih hk)
  | dmatch x brs ih =>
    intro hf S ρ hc
    cases hf with
    | dmatch hk =>
      rcases fip_progress hP hc with ⟨xs, h⟩ | ⟨⟨S', ρ', e'⟩, hs⟩
      · exact nomatch h
      · obtain ⟨t, rfl⟩ : ∃ t, e' = brs t := step_code hs
        obtain ⟨c_f, xs, h, hx⟩ := ih t (hk t) S' ρ' (fip_preservation hP hc hs)
        exact ⟨c_f, xs, .step hs h, hx⟩
  | bmatch x brs ih =>
    intro hf S ρ hc
    cases hf with
    | bmatch hk =>
      rcases fip_progress hP hc with ⟨xs, h⟩ | ⟨⟨S', ρ', e'⟩, hs⟩
      · exact nomatch h
      · obtain ⟨t, rfl⟩ : ∃ t, e' = brs t := step_code hs
        obtain ⟨c_f, xs, h, hx⟩ := ih t (hk t) S' ρ' (fip_preservation hP hc hs)
        exact ⟨c_f, xs, .step hs h, hx⟩

/-! ## 13. Total correctness: termination by a ghost measure -/

/-- **Measure-decreasing termination.** If a program table is well-typed, then from any
well-typed configuration the machine reaches a `ret`. The reason is the call rule: a `call`
is typable only if the callee's ghost measure, at the erased arguments of the call, is
strictly below the measure of the function the call is made from; every other instruction
moves to an immediate subterm of the code. Together with `fip_store_conservation`, the run
allocates and frees nothing. The measure is read from the erased arguments alone, so it is
a `0`-graded quantity that costs no word. -/
theorem fip_terminates_of_measure {sg : Sig} {fs : List FunSig} {P : List Expr}
    {Q : List Slot → Prop} (hP : ProgTyped sg fs P) {c₀ : Config}
    (hc : CfgTyped sg fs Q c₀) :
    ∃ c_f xs, FIPSteps P c₀ c_f ∧ c_f.code = .ret xs := by
  obtain ⟨μ₀, hc⟩ := hc
  have key : ∀ μ : Nat, ∀ (e : Expr) (S : PhysStore) (ρ : List PhysWord),
      CfgTypedAt sg fs Q μ ⟨S, ρ, e⟩ →
      ∃ c_f xs, FIPSteps P ⟨S, ρ, e⟩ c_f ∧ c_f.code = .ret xs := by
    intro μ
    induction μ using Nat.strongRecOn with
    | _ μ ihμ =>
      -- one step, then continue at the successor's code
      have go : ∀ {S : PhysStore} {ρ : List PhysWord} {e : Expr},
          CfgTypedAt sg fs Q μ ⟨S, ρ, e⟩ → (∀ xs, e ≠ .ret xs) →
          (∀ c' μ', step P ⟨S, ρ, e⟩ = some c' → StepMeasure e μ μ' →
            CfgTypedAt sg fs Q μ' c' →
            ∃ c_f xs, FIPSteps P c' c_f ∧ c_f.code = .ret xs) →
          ∃ c_f xs, FIPSteps P ⟨S, ρ, e⟩ c_f ∧ c_f.code = .ret xs := by
        intro S ρ e hc hne cont
        rcases typed_step_at hP hc with ⟨xs, h⟩ | ⟨c', μ', hs, ht, -, -, hm⟩
        · exact absurd h (hne xs)
        · obtain ⟨c_f, xs, h, hx⟩ := cont c' μ' hs hm ht
          exact ⟨c_f, xs, .step hs h, hx⟩
      intro e
      induction e with
      | ret xs => exact fun S ρ _ => ⟨_, xs, .refl _, rfl⟩
      | call f gs xs =>
        intro S ρ hc
        refine go hc (fun _ h => nomatch h) ?_
        intro c' μ' hs hm ht
        obtain ⟨S', ρ', e'⟩ := c'
        exact ihμ μ' (hm.1 f gs xs rfl) e' S' ρ' ht
      | lit n k ih =>
        intro S ρ hc
        refine go hc (fun _ h => nomatch h) ?_
        intro c' μ' hs hm ht
        obtain ⟨S', ρ', e'⟩ := c'
        obtain rfl : μ' = μ := hm.2 (fun _ _ _ h => nomatch h)
        obtain rfl : e' = k := step_code hs
        exact ih S' ρ' ht
      | prim f x k ih =>
        intro S ρ hc
        refine go hc (fun _ h => nomatch h) ?_
        intro c' μ' hs hm ht
        obtain ⟨S', ρ', e'⟩ := c'
        obtain rfl : μ' = μ := hm.2 (fun _ _ _ h => nomatch h)
        obtain rfl : e' = k := step_code hs
        exact ih S' ρ' ht
      | atom tn tag gs k ih =>
        intro S ρ hc
        refine go hc (fun _ h => nomatch h) ?_
        intro c' μ' hs hm ht
        obtain ⟨S', ρ', e'⟩ := c'
        obtain rfl : μ' = μ := hm.2 (fun _ _ _ h => nomatch h)
        obtain rfl : e' = k := step_code hs
        exact ih S' ρ' ht
      | reuse d tn tag gs xs k ih =>
        intro S ρ hc
        refine go hc (fun _ h => nomatch h) ?_
        intro c' μ' hs hm ht
        obtain ⟨S', ρ', e'⟩ := c'
        obtain rfl : μ' = μ := hm.2 (fun _ _ _ h => nomatch h)
        obtain rfl : e' = k := step_code hs
        exact ih S' ρ' ht
      | unborrow k ih =>
        intro S ρ hc
        refine go hc (fun _ h => nomatch h) ?_
        intro c' μ' hs hm ht
        obtain ⟨S', ρ', e'⟩ := c'
        obtain rfl : μ' = μ := hm.2 (fun _ _ _ h => nomatch h)
        obtain rfl : e' = k := step_code hs
        exact ih S' ρ' ht
      | freeze x k ih =>
        intro S ρ hc
        refine go hc (fun _ h => nomatch h) ?_
        intro c' μ' hs hm ht
        obtain ⟨S', ρ', e'⟩ := c'
        obtain rfl : μ' = μ := hm.2 (fun _ _ _ h => nomatch h)
        obtain rfl : e' = k := step_code hs
        exact ih S' ρ' ht
      | dmatch x brs ih =>
        intro S ρ hc
        refine go hc (fun _ h => nomatch h) ?_
        intro c' μ' hs hm ht
        obtain ⟨S', ρ', e'⟩ := c'
        obtain rfl : μ' = μ := hm.2 (fun _ _ _ h => nomatch h)
        obtain ⟨t, rfl⟩ : ∃ t, e' = brs t := step_code hs
        exact ih t S' ρ' ht
      | bmatch x brs ih =>
        intro S ρ hc
        refine go hc (fun _ h => nomatch h) ?_
        intro c' μ' hs hm ht
        obtain ⟨S', ρ', e'⟩ := c'
        obtain rfl : μ' = μ := hm.2 (fun _ _ _ h => nomatch h)
        obtain ⟨t, rfl⟩ : ∃ t, e' = brs t := step_code hs
        exact ih t S' ρ' ht
  obtain ⟨S, ρ, e⟩ := c₀
  exact key μ₀ e S ρ hc

/-- **Total correctness with zero allocation.** From a well-typed configuration, every
execution that is run to completion keeps exactly its cells and words, and one exists. -/
theorem fip_total {sg : Sig} {fs : List FunSig} {P : List Expr} {Q : List Slot → Prop}
    (hP : ProgTyped sg fs P) {c₀ : Config} (hc : CfgTyped sg fs Q c₀) :
    ∃ c_f xs, FIPSteps P c₀ c_f ∧ c_f.code = .ret xs ∧ CfgTyped sg fs Q c_f ∧
      storeCells c_f.store = storeCells c₀.store ∧ storeWords c_f.store = storeWords c₀.store := by
  obtain ⟨c_f, xs, hs, hx⟩ := fip_terminates_of_measure hP hc
  obtain ⟨h1, h2, h3, -⟩ := fip_store_conservation hP hc hs
  exact ⟨c_f, xs, hs, hx, h3, h1, h2⟩

/-- A returned, well-typed configuration is again a typed store for its results: this is
what lets one run be followed by another. -/
theorem fip_result_typed {sg : Sig} {fs : List FunSig} {Q : List Slot → Prop} {c : Config}
    {xs : List Nat} (hc : CfgTyped sg fs Q c) (hcode : c.code = .ret xs) :
    ∃ ws ss F, lookupAll c.env xs = some ws ∧ Q ss ∧
      StoreTyped sg c.store F ws (ss.map Slot.toEntry) := by
  obtain ⟨S, ρ, e⟩ := c
  obtain ⟨μ, Δ, F, Γ, Q', ⟨L, hρ, hnd, hLF⟩, hty, hQ⟩ := hc
  simp only at hcode hρ hty
  subst hcode
  cases hty with
  | ret hta hq =>
    obtain ⟨ws, La, Lr, hl, ha, _, hp⟩ := takeArgs_repr hta hρ
    exact ⟨ws, _, F, hl, hQ _ hq, La, ha, (List.nodup_append.mp (hp.nodup_iff.mp hnd)).1,
      fun a ha' => hLF a (hp.mem_iff.mpr (List.mem_append_left _ ha'))⟩

end DisplayedSelf.FIP.CreditStore
