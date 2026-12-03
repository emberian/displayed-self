/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Checker
import DisplayedSelf.Core.PolarizedData

/-!
# Universal Zero-Cost Linear Refinements & Ornaments (`DisplayedSelf.Core.Refinement`)

Exploits the additive nature of Kopylov–Stump dependent intersection (`Term.isect`) in `λ_GDS`
with **zero new core AST constructors** and **syntactic `erase w = erase p` by `rfl`**:

1. **Universal Zero-Cost Linear Refinements (`Refined A P`)**:
   - `Refined A P := .isect A (.sigma .zero P (rename (· + 2) A))` generalizes `SelfTrueBool`
     to arbitrary open types `A : U_{l₁}` (including `1`-graded linear types!) and arbitrary
     `0`-graded predicates `P : A ⊢^0 U_{l₂}`.
   - `refineIntro A P w h` types at arbitrary mode `σ` and linear usage `γ`, with
     `erase (refineIntro A P w h) = erase w` **by `rfl`**.
   - `refineVal m := .isectBase m` preserves exact linear usage `γ` at zero runtime cost.
   - `refineProof P m` extracts `HasZeroType Γ (refineProof P m) P[m.base]` at **`zeroVec`
     (`0` linear consumption)** via `demote_to_zero`.
   - Iterated refinement towers `Refined2 A P₁ P₂ := Refined (Refined A P₁) P₂` compose
     dependent invariants with $O(1)$ `rfl`-erased projections.
2. **Diehl–Firsov–Stump (ICFP 2018) Zero-Cost Ornaments in Linear Predicative QTT (`VecBool`)**:
   - `ListBool := .box ppolyListBool .unitTy`, linear `addNat`, linear `lenListBool`, and linear
     `appListBool : ListBool ⊸ ListBool ⊸ ListBool`.
   - `VecBool n := Refined ListBool (Eq natTy (lenListBool x) n)`.
   - Zero-cost forgetful coercion `v2l : VecBool n ⊸ ListBool` (`erase = λ x. x` by `rfl`).
   - Zero-cost enriching coercion `l2v : Π (xs :^1 ListBool), VecBool (lenListBool xs)`
     (`erase = λ x. x` by `rfl`).
   - Zero-cost dependent program reuse `appL2appV : VecBool n ⊸ VecBool m ⊸ VecBool (addNat n m)`
     lifting `appListBool` + erased length-homomorphism proof with identical runtime erasure.
   - Safe linear `vuncons : VecBool (succNat n) ⊸ boolTy ⊗^1 VecBool n` via `indBox` + `eqElim`
     large elimination (zero `absurd` needed), plus operational reduction witness on `[true, false]`.
3. **Payload-Polymorphic Ornaments (`VecRefined l A n`)**: `lenList0 l A : ListBox A →_0 natTy`
   and `VecRefined l A n := Refined (ListBox A) (len x = n)` for every `A :^0 U_l`, with
   `v2lParam` / `l2vParam` coercions typed in any context and erasing to `λ x. x` by `rfl`.
-/

namespace DisplayedSelf.Core.Refinement

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.Checker
open DisplayedSelf.Core.PolarizedData (ListBox LB LB_wf listBox_wf varTy)
open DisplayedSelf.Functorial.Dilemma (PolyDesc polyBool polyNat polyListBool)

/-! ## 1. Universal Zero-Cost Linear Refinements (`Refined`, `refineIntro`, `refineVal`, `refineProof`) -/

/-- Kopylov–Sterling–Harper zero-cost refinement type `{ x : A |^0 P(x) }` inside existing `Term`.
The second component of `.sigma` sits under both `x : A` and `h : P(x)`, hence `rename (· + 2) A`. -/
def Refined (A P : Term) : Term :=
  .isect A (.sigma .zero P (rename (· + 2) A))

/-- Zero-cost refinement introduction `[w | (h :^0 P[w], w)] : Refined A P`.
Because `.pair .zero` erases its first component unboxed, `erase w = erase p` holds by `rfl`. -/
def refineIntro (A P w h : Term) : Term :=
  .isectIntro A (.sigma .zero P (rename (· + 2) A)) w
    (.pair .zero (subst0 w P) (rename (· + 1) A) h w)

/-- Zero-cost runtime value projection `m.base : A` (preserves exact linear usage `γ`). -/
def refineVal (m : Term) : Term :=
  .isectBase m

/-- Zero-usage static proof extraction `m.proof :^0 P[m.base]` (`zeroVec` linear cost). -/
def refineProof (P m : Term) : Term :=
  .letPair .zero .one (rename (· + 1) (subst0 (.isectBase m) P)) (.isectFiber m) (.var 1)

@[simp] theorem erase_refineIntro (A P w h : Term) :
    erase (refineIntro A P w h) = erase w := rfl

@[simp] theorem erase_refineVal (m : Term) :
    erase (refineVal m) = erase m := rfl

private theorem psubst_lift2_rename2 (σ : Nat → Term) (A : Term) :
    psubst (liftSub (liftSub σ)) (rename (· + 2) A) = rename (· + 2) (psubst σ A) := by
  simpa [liftSubN] using liftSubN_add 2 σ A

private theorem subst0_lift_rename2 (w A : Term) :
    psubst (liftSub (consSub w varSub)) (rename (· + 2) A) = rename (· + 1) A := by
  rw [psubst_rename, rename_eq_psubst]
  exact psubst_ext A (fun _ => rfl)

theorem psubst_Refined (σ : Nat → Term) (A P : Term) :
    psubst σ (Refined A P) = Refined (psubst σ A) (psubst (liftSub σ) P) := by
  simp only [Refined, psubst, psubst_lift2_rename2]

theorem rename_Refined (ξ : Nat → Nat) (A P : Term) :
    rename ξ (Refined A P) = Refined (rename ξ A) (rename (liftRen ξ) P) := by
  simp only [Refined, rename]
  congr 1; congr 1
  rw [rename_rename, rename_rename]
  exact rename_ext A (fun _ => rfl)

theorem subst0_Refined (u A P : Term) :
    subst0 u (Refined A P) = Refined (subst0 u A) (psubst (liftSub (consSub u varSub)) P) :=
  psubst_Refined _ A P

theorem Refined_wf {Γ : Ctx} {A P : Term} {l₁ l₂ : Nat}
    (hA : HasZeroType Γ A (.univ l₁))
    (hP : HasZeroType (A :: Γ) P (.univ l₂)) :
    HasZeroType Γ (Refined A P) (.univ (uMax l₁ l₂)) := by
  have hA2 : HasZeroType (P :: A :: Γ) (rename (· + 2) A) (.univ l₁) := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken_prefix [P, A] hA
  have hSig : HasZeroType (A :: Γ) (.sigma .zero P (rename (· + 2) A)) (.univ (uMax l₂ l₁)) :=
    HasQTypeM.sigma hP hA2
  have hu : uMax l₁ (uMax l₂ l₁) = uMax l₁ l₂ := by
    simp only [uMax, Nat.max_def]
    by_cases h₁ : l₂ ≤ l₁ <;> by_cases h₂ : l₁ ≤ l₂ <;> simp [h₁, h₂] <;> omega
  simpa [Refined, hu] using HasQTypeM.isect hA hSig

/-- **Universal Linear Refinement Introduction (`refineIntro_typed`)**:
Works at **arbitrary mode `σ` and arbitrary linear usage `γ`** with zero proof allocation and
syntactic `erase w = erase p` by `rfl`. -/
theorem refineIntro_typed {σ : Mode} {Γ : Ctx} {γ : Usage} {A P w h : Term} {l₁ l₂ : Nat}
    (hA : HasZeroType Γ A (.univ l₁))
    (hP : HasZeroType (A :: Γ) P (.univ l₂))
    (hw : HasQTypeM σ Γ γ w A)
    (hh : HasZeroType Γ h (subst0 w P)) :
    HasQTypeM σ Γ γ (refineIntro A P w h) (Refined A P) := by
  have hA2 : HasZeroType (P :: A :: Γ) (rename (· + 2) A) (.univ l₁) := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken_prefix [P, A] hA
  have hSig : HasZeroType (A :: Γ) (.sigma .zero P (rename (· + 2) A)) (.univ (uMax l₂ l₁)) :=
    HasQTypeM.sigma hP hA2
  have hPw : HasZeroType Γ (subst0 w P) (.univ l₂) :=
    qtt_type_subst_zero hP (demote_to_zero hw)
  have hA1 : HasZeroType (subst0 w P :: Γ) (rename (· + 1) A) (.univ l₁) :=
    hasQTypeM_weaken0 hA
  have hpair : HasQTypeM σ Γ γ (.pair .zero (subst0 w P) (rename (· + 1) A) h w)
      (.sigma .zero (subst0 w P) (rename (· + 1) A)) := by
    have hp := HasQTypeM.pair (σ := σ) (q := .zero) hPw hA1
      (by simpa [Mode.mul, Mode.ofGrade] using hh)
      (by simpa [subst0_rename_one] using hw)
    simpa [Mode.toGrade, Grade.mul_zero, scaleVec_zero, zeroVec_length,
      ← hasQTypeM_length hw, zero_addVec] using hp
  have hsub_fib : subst0 w (.sigma .zero P (rename (· + 2) A)) =
      .sigma .zero (subst0 w P) (rename (· + 1) A) := by
    simp only [subst0, psubst, subst0_lift_rename2]
  exact HasQTypeM.isectIntro hA hSig hw (hsub_fib ▸ hpair) (RConv.refl _)

/-- **Zero-Cost Value Projection (`refineVal_typed`)**:
Extracts `m.base : A` preserving exact linear usage `γ` with `erase (refineVal m) = erase m`. -/
theorem refineVal_typed {σ : Mode} {Γ : Ctx} {γ : Usage} {A P m : Term}
    (hm : HasQTypeM σ Γ γ m (Refined A P)) :
    HasQTypeM σ Γ γ (refineVal m) A :=
  HasQTypeM.isectBase hm

/-- **Zero-Usage Static Proof Extraction (`refineProof_typed`)**:
Extracts `refineProof P m :^0 P[m.base]` at **`zeroVec` (`0` linear cost!)** via `demote_to_zero`,
leaving a linear `m :^1 Refined A P` completely unconsumed for downstream runtime use! -/
theorem refineProof_typed {σ : Mode} {Γ : Ctx} {γ : Usage} {A P m : Term} {l₂ : Nat}
    (hP : HasZeroType (A :: Γ) P (.univ l₂))
    (hm : HasQTypeM σ Γ γ m (Refined A P)) :
    HasZeroType Γ (refineProof P m) (subst0 (refineVal m) P) := by
  have hm₀ : HasZeroType Γ m (Refined A P) := demote_to_zero hm
  obtain ⟨_, hRefWf⟩ := qtt_type_regularity hm₀
  obtain ⟨l₁, _, hA, _⟩ := isect_type_inv hRefWf
  have hbase₀ : HasZeroType Γ (refineVal m) A := HasQTypeM.isectBase hm₀
  have hPb_wf : HasZeroType Γ (subst0 (refineVal m) P) (.univ l₂) :=
    qtt_type_subst_zero hP hbase₀
  have hfib₀ : HasZeroType Γ (.isectFiber m)
      (.sigma .zero (subst0 (refineVal m) P) (rename (· + 1) A)) := by
    have hf := HasQTypeM.isectFiber hm₀
    simpa only [refineVal, HasZeroType, subst0, psubst, subst0_lift_rename2] using hf
  have hA1 : HasZeroType (subst0 (refineVal m) P :: Γ) (rename (· + 1) A) (.univ l₁) :=
    hasQTypeM_weaken0 hA
  have hC : HasZeroType (.sigma .zero (subst0 (refineVal m) P) (rename (· + 1) A) :: Γ)
      (rename (· + 1) (subst0 (refineVal m) P)) (.univ l₂) :=
    hasQTypeM_weaken0 hPb_wf
  have hvar1 : HasZeroType (rename (· + 1) A :: subst0 (refineVal m) P :: Γ) (.var 1)
      (pairMotive .zero (subst0 (refineVal m) P) (rename (· + 1) A)
        (rename (· + 1) (subst0 (refineVal m) P))) := by
    rw [pairMotive_const]
    exact HasZeroType.varAt (i := 1) (A₀ := subst0 (refineVal m) P) rfl rfl
      (hasQTypeM_weaken_prefix [rename (· + 1) A, subst0 (refineVal m) P] hPb_wf)
  have hlp := HasQTypeM.letPair (σ := .zero) (q := .zero) (r := .one) (by decide)
    hPb_wf hA1 hC hfib₀ hvar1
  simpa only [refineProof, refineVal, HasZeroType, Mode.toGrade, Grade.zero_mul, scaleVec_zero,
    zeroVec_length, addVec_zeroVec, subst0_rename_one] using hlp

/-- Operational β-laws and `rfl` zero-cost erasure for `Refined`. -/
theorem refine_zero_cost_erasure (A P w h m : Term) :
    erase (refineIntro A P w h) = erase w ∧
    erase (refineVal m) = erase m ∧
    PureSteps (refineVal (refineIntro A P w h)) w ∧
    PureSteps (refineProof P (refineIntro A P w h)) h := by
  refine ⟨rfl, rfl, .single .isectBaseBeta, ?_⟩
  refine .step (.letPairScrut .isectFiberBeta) ?_
  exact .single (by simpa [subst2, psubst, consSub] using
    (PureStep.letPairBeta (q := .zero) (r := .one)
      (C := rename (· + 1) (subst0 (.isectBase (refineIntro A P w h)) P))
      (A := subst0 w P) (B := rename (· + 1) A) (a := h) (b := w) (body := .var 1)))

/-! ### 1.1 Iterated Kopylov Refinement Towers (`Refined2`) -/

/-- Two-layer Kopylov refinement tower `Refined (Refined A P₁) P₂` (iterates arbitrarily!). -/
def Refined2 (A P₁ P₂ : Term) : Term :=
  Refined (Refined A P₁) P₂

def refine2Intro (A P₁ P₂ w h₁ h₂ : Term) : Term :=
  refineIntro (Refined A P₁) P₂ (refineIntro A P₁ w h₁) h₂

def refine2Val (m : Term) : Term :=
  refineVal (refineVal m)

/-- Iterated Kopylov refinement tower typing + $O(1)$ `rfl`-erased projections at linear usage `γ`. -/
theorem refine2_tower_typed_and_zero_cost {σ : Mode} {Γ : Ctx} {γ : Usage}
    {A P₁ P₂ w h₁ h₂ : Term} {l₁ l₂ l₃ : Nat}
    (hA : HasZeroType Γ A (.univ l₁))
    (hP₁ : HasZeroType (A :: Γ) P₁ (.univ l₂))
    (hP₂ : HasZeroType (Refined A P₁ :: Γ) P₂ (.univ l₃))
    (hw : HasQTypeM σ Γ γ w A)
    (hh₁ : HasZeroType Γ h₁ (subst0 w P₁))
    (hh₂ : HasZeroType Γ h₂ (subst0 (refineIntro A P₁ w h₁) P₂)) :
    HasQTypeM σ Γ γ (refine2Intro A P₁ P₂ w h₁ h₂) (Refined2 A P₁ P₂) ∧
    HasQTypeM σ Γ γ (refine2Val (refine2Intro A P₁ P₂ w h₁ h₂)) A ∧
    erase (refine2Intro A P₁ P₂ w h₁ h₂) = erase w ∧
    erase (refine2Val (refine2Intro A P₁ P₂ w h₁ h₂)) = erase w := by
  have h1 := refineIntro_typed hA hP₁ hw hh₁
  have h2 := refineIntro_typed (Refined_wf hA hP₁) hP₂ h1 hh₂
  exact ⟨h2, refineVal_typed (refineVal_typed h2), rfl, rfl⟩

/-! ## 2. Diehl–Firsov–Stump (ICFP 2018) Zero-Cost Ornaments in Linear QTT (`VecBool`) -/

/-- Raw unrolled boolean type `Unit + Unit` (matching the element payload inside `polyListBool`). -/
abbrev rawBoolTy : Term := .sumTy .unitTy .unitTy

/-- Strictly positive polynomial list of booleans `ListBool := box polyListBool : U₀`. -/
abbrev ListBool : Term := .box ppolyListBool .unitTy

/-- Empty list `nilBool : ListBool`. -/
def nilBool : Term :=
  .roll ppolyListBool .unitTy (.inl .unitTy (.sigma .one rawBoolTy ListBool) .star)

/-- Cons constructor `consBool b xs : ListBool` taking a `boolTy` element (unpacked via `ifBool`
into `rawBoolTy`, or direct raw cons `consRawBool`). -/
def consRawBool (rb xs : Term) : Term :=
  .roll ppolyListBool .unitTy (.inr .unitTy (.sigma .one rawBoolTy ListBool)
    (.pair .one rawBoolTy ListBool rb xs))

/-- Linear helper converting `boolTy := box polyBool` to `rawBoolTy := Unit + Unit`. -/
def boolToRaw : Term :=
  .lam .one boolTy
    (ifBool rawBoolTy (.var 0)
      (.inl .unitTy .unitTy .star)
      (.inr .unitTy .unitTy .star))

/-- Linear `consBool : boolTy ⊸ ListBool ⊸ ListBool`. -/
def consBoolFn : Term :=
  .lam .one boolTy (.lam .one ListBool
    (consRawBool (.app .one boolToRaw (.var 1)) (.var 0)))

/-- Linear natural addition `addNat : natTy ⊸ natTy ⊸ natTy` via `foldBox polyNat`. -/
def addNat : Term :=
  let T := Term.pi .one natTy natTy
  let step := Term.lam .one (.sumTy .unitTy T)
    (.caseSum .one T .unitTy T (.var 0)
      (.unitElim T (.var 0) (.lam .one natTy (.var 0)))
      (.lam .one natTy (succNat (.app .one (.var 1) (.var 0)))))
  .lam .one natTy (foldBox ppolyNat .unitTy T step (.var 0))

/-- Linear length catamorphism `lenListBool : ListBool ⊸ natTy` via `foldBox polyListBool`. -/
def lenListBool : Term :=
  let Pair := Term.sigma .one rawBoolTy natTy
  let step := Term.lam .one (.sumTy .unitTy Pair)
    (.caseSum .one natTy .unitTy Pair (.var 0)
      (.unitElim natTy (.var 0) zeroNat)
      (.letPair .one .one natTy (.var 0)
        (.caseSum .one natTy .unitTy .unitTy (.var 1)
          (.unitElim natTy (.var 0) (succNat (.var 1)))
          (.unitElim natTy (.var 0) (succNat (.var 1))))))
  .lam .one ListBool (foldBox ppolyListBool .unitTy natTy step (.var 0))

/-- Zero-grade length catamorphism `lenListBool0 : ListBool →_0 natTy` via `foldBox polyListBool`:
because it ignores the head element `rb` at `Mode.zero` without inspecting it,
`lenListBool0 (consRawBool rb tl)` reduces **definitionally** to `succNat (lenListBool0 tl)` even
on open variables `rb, tl`! -/
def lenListBool0 : Term :=
  let Pair := Term.sigma .one rawBoolTy natTy
  let step := Term.lam .one (.sumTy .unitTy Pair)
    (.caseSum .one natTy .unitTy Pair (.var 0)
      (.unitElim natTy (.var 0) zeroNat)
      (.letPair .one .one natTy (.var 0) (succNat (.var 0))))
  .lam .zero ListBool (foldBox ppolyListBool .unitTy natTy step (.var 0))

/-- Linear list append `appListBool : ListBool ⊸ ListBool ⊸ ListBool` via `foldBox polyListBool`. -/
def appListBool : Term :=
  let T := Term.pi .one ListBool ListBool
  let Pair := Term.sigma .one rawBoolTy T
  let step := Term.lam .one (.sumTy .unitTy Pair)
    (.caseSum .one T .unitTy Pair (.var 0)
      (.unitElim T (.var 0) (.lam .one ListBool (.var 0)))
      (.letPair .one .one T (.var 0)
        (.lam .one ListBool (consRawBool (.var 2) (.app .one (.var 1) (.var 0))))))
  .lam .one ListBool (foldBox ppolyListBool .unitTy T step (.var 0))

theorem addNat_typed :
    HasQType [] [] addNat (.pi .one natTy (.pi .one natTy natTy)) :=
  checkQType_sound (fuel := 60) (convFuel := 10) rfl

theorem lenListBool_typed :
    HasQType [] [] lenListBool (.pi .one ListBool natTy) :=
  checkQType_sound (fuel := 60) (convFuel := 10) rfl

theorem lenListBool0_typed :
    HasZeroType [] lenListBool0 (.pi .zero ListBool natTy) :=
  checkZeroType_sound (fuel := 60) (convFuel := 10) rfl

theorem appListBool_typed :
    HasQType [] [] appListBool (.pi .one ListBool (.pi .one ListBool ListBool)) :=
  checkQType_sound (fuel := 60) (convFuel := 10) rfl

theorem consBoolFn_typed :
    HasQType [] [] consBoolFn (.pi .one boolTy (.pi .one ListBool ListBool)) :=
  checkQType_sound (fuel := 60) (convFuel := 10) rfl

theorem nilBool_typed : HasQType [] [] nilBool ListBool :=
  checkQType_sound (fuel := 40) (convFuel := 8) rfl

/-- **Zero-Cost Ornamented Linear Vectors (`VecBool n`)**:
`VecBool n := Refined ListBool (Eq natTy (lenListBool0 @0 x) n)` — a length-indexed vector
representation sharing the exact runtime layout of `ListBool` (`0` length field, `0` proof box!). -/
def VecBool (n : Term) : Term :=
  Refined ListBool (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 1) n))

private theorem lenListBool0_closed : scopedBelow 0 lenListBool0 = true := rfl
private theorem addNat_closed : scopedBelow 0 addNat = true := rfl
private theorem appListBool_closed : scopedBelow 0 appListBool = true := rfl

theorem VecBool_wf {Γ : Ctx} {n : Term} (hn : HasZeroType Γ n natTy) :
    HasZeroType Γ (VecBool n) (.univ 0) := by
  have hlen : HasZeroType (ListBool :: Γ) lenListBool0 (.pi .zero ListBool natTy) := by
    have hw := hasQTypeM_weaken_prefix (ListBool :: Γ) lenListBool0_typed
    simpa [HasZeroType, zeroVec, rename_closed _ lenListBool0_closed, rename] using hw
  have hv0 : HasZeroType (ListBool :: Γ) (.var 0) ListBool :=
    HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
  have happ : HasZeroType (ListBool :: Γ) (.app .zero lenListBool0 (.var 0)) natTy := by
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, zeroVec_length,
      addVec_zeroVec, subst0, psubst] using HasQTypeM.app (σ := .zero) hlen hv0
  have hn1 : HasZeroType (ListBool :: Γ) (rename (· + 1) n) natTy := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 hn
  exact Refined_wf (HasQTypeM.box HasQTypeM.unitTy) (HasQTypeM.eqTy HasQTypeM.natTy_wf happ hn1)

/-- **Zero-Cost Forgetful Coercion (`v2l`)**: `VecBool n ⊸ ListBool`, erasing to `λ x. x` by `rfl`! -/
def v2l (n : Term) : Term :=
  .lam .one (VecBool n) (refineVal (.var 0))

theorem v2l_typed_and_zero_cost {Γ : Ctx} {n : Term} (hn : HasZeroType Γ n natTy) :
    HasQType Γ (zeroVec Γ.length) (v2l n) (.pi .one (VecBool n) ListBool) ∧
    erase (v2l n) = .rLam (.rVar 0) := by
  have hVwf := VecBool_wf hn
  have hv0 : HasQType (VecBool n :: Γ) (.one :: zeroVec Γ.length) (.var 0) (rename (· + 1) (VecBool n)) := by
    simpa [unitVec, zeroVec, Mode.toGrade] using
      HasQTypeM.var (σ := .one) (Γ := VecBool n :: Γ) (i := 0) (A₀ := VecBool n) rfl
        (hasQTypeM_weaken0 hVwf)
  have hval : HasQType (VecBool n :: Γ) (.one :: zeroVec Γ.length) (refineVal (.var 0)) ListBool := by
    unfold VecBool at hv0
    rw [rename_Refined] at hv0
    exact refineVal_typed hv0
  exact ⟨HasQTypeM.lam hVwf (HasQTypeM.box HasQTypeM.unitTy) hval, rfl⟩

/-- **Zero-Cost Enriching Coercion (`l2v`)**: `Π (xs :^1 ListBool), VecBool (lenListBool0 @0 xs)`,
erasing to `λ x. x` by `rfl`! -/
def l2v : Term :=
  .lam .one ListBool
    (refineIntro ListBool
      (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (.app .zero lenListBool0 (.var 1)))
      (.var 0)
      (.refl (.app .zero lenListBool0 (.var 0))))

theorem l2v_typed_and_zero_cost :
    HasQType [] [] l2v (.pi .one ListBool (VecBool (.app .zero lenListBool0 (.var 0)))) ∧
    erase l2v = .rLam (.rVar 0) := by
  refine ⟨checkQType_sound (fuel := 80) (convFuel := 12) rfl, rfl⟩

/-- **Zero-Cost Dependent Program Reuse (`appL2appV`, Diehl–Firsov–Stump ICFP 2018)**:
Lifts linear `appListBool : ListBool ⊸ ListBool ⊸ ListBool` together with an erased `0`-graded
length-homomorphism certificate `lenAppPf` to `VecBool n ⊸ VecBool m ⊸ VecBool (addNat n m)`
with **syntactically identical runtime erasure** to `appListBool` (`rfl`)! -/
def lenAppSpec : Term :=
  .pi .zero ListBool
    (.pi .zero ListBool
      (.eqTy natTy
        (.app .zero lenListBool0 (.app .one (.app .one appListBool (.var 1)) (.var 0)))
        (.app .one (.app .one addNat (.app .zero lenListBool0 (.var 1))) (.app .zero lenListBool0 (.var 0)))))

def appL2appV (n m lenAppPf : Term) : Term :=
  let P_res := Term.eqTy natTy (.app .zero lenListBool0 (.var 0))
    (.app .one (.app .one addNat (rename (· + 3) n)) (rename (· + 3) m))
  let xsBase := refineVal (.var 1)
  let ysBase := refineVal (.var 0)
  let resVal := Term.app .one (.app .one appListBool xsBase) ysBase
  let pfLenApp := Term.app .zero (.app .zero (rename (· + 2) lenAppPf) xsBase) ysBase
  let pfx := refineProof (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 3) n)) (.var 1)
  let pfy := refineProof (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 3) m)) (.var 0)
  let step1 := Term.eqElim natTy
    (.eqTy natTy (rename (· + 1) (.app .zero lenListBool0 resVal))
      (.app .one (.app .one addNat (.var 0)) (.app .zero lenListBool0 (rename (· + 1) ysBase))))
    pfLenApp (.app .zero lenListBool0 xsBase) (rename (· + 2) n) pfx
  let step2 := Term.eqElim natTy
    (.eqTy natTy (rename (· + 1) (.app .zero lenListBool0 resVal))
      (.app .one (.app .one addNat (rename (· + 3) n)) (.var 0)))
    step1 (.app .zero lenListBool0 ysBase) (rename (· + 2) m) pfy
  .lam .one (VecBool n)
    (.lam .one (rename (· + 1) (VecBool m))
      (refineIntro ListBool P_res resVal step2))

theorem appL2appV_erasure_identical (n m lenAppPf : Term) :
    erase (appL2appV n m lenAppPf) =
      .rLam (.rLam (.rApp (.rApp (erase appListBool) (.rVar 1)) (.rVar 0))) := rfl

private theorem psubst_consSub_rename1 (u t : Term) :
    psubst (consSub u varSub) (rename (· + 1) t) = t :=
  subst0_rename_one u t

private theorem weakenZ {Γ : Ctx} (Δ : Ctx) {t A : Term} (h : HasZeroType Γ t A) :
    HasZeroType (Δ ++ Γ) (rename (· + Δ.length) t) (rename (· + Δ.length) A) := by
  simpa [HasZeroType, zeroVec_append] using hasQTypeM_weaken_prefix Δ h

private theorem weakenZ1 {Γ : Ctx} (W : Term) {t A : Term} (h : HasZeroType Γ t A) :
    HasZeroType (W :: Γ) (rename (· + 1) t) (rename (· + 1) A) :=
  weakenZ [W] h

theorem appL2appV_typed_and_zero_cost {Γ : Ctx} {n m lenAppPf : Term}
    (hn : HasZeroType Γ n natTy) (hm : HasZeroType Γ m natTy)
    (hlenApp : HasZeroType Γ lenAppPf lenAppSpec) :
    HasQType Γ (zeroVec Γ.length) (appL2appV n m lenAppPf)
      (.pi .one (VecBool n)
        (.pi .one (rename (· + 1) (VecBool m))
          (rename (· + 2) (VecBool (.app .one (.app .one addNat n) m))))) ∧
    erase (appL2appV n m lenAppPf) =
      .rLam (.rLam (.rApp (.rApp (erase appListBool) (.rVar 1)) (.rVar 0))) := by
  refine ⟨?_, rfl⟩
  have hVn := VecBool_wf hn
  have hVm := VecBool_wf hm
  have hadd_wk : ∀ Δ, HasZeroType Δ addNat (.pi .one natTy (.pi .one natTy natTy)) := fun Δ => by
    simpa [HasZeroType, zeroVec, rename_closed _ addNat_closed, rename] using
      demote_to_zero (hasQTypeM_weaken_prefix Δ addNat_typed)
  have hlen_wk : ∀ Δ, HasZeroType Δ lenListBool0 (.pi .zero ListBool natTy) := fun Δ => by
    simpa [HasZeroType, zeroVec, rename_closed _ lenListBool0_closed, rename] using
      hasQTypeM_weaken_prefix Δ lenListBool0_typed
  have happ_wk : ∀ Δ, HasQType Δ (zeroVec Δ.length) appListBool
      (.pi .one ListBool (.pi .one ListBool ListBool)) := fun Δ => by
    simpa [rename_closed _ appListBool_closed, rename] using
      hasQTypeM_weaken_prefix Δ appListBool_typed
  have hAddNm : HasZeroType Γ (.app .one (.app .one addNat n) m) natTy := by
    have h1 := HasQTypeM.app (σ := .zero) (hadd_wk Γ) hn
    have h2 := HasQTypeM.app (σ := .zero) (by simpa [subst0, psubst] using h1) hm
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero,
      zeroVec_length, addVec_zeroVec, subst0, psubst] using h2
  have hVres := VecBool_wf hAddNm
  let Γ₁ := VecBool n :: Γ
  let Γ₂ := rename (· + 1) (VecBool m) :: Γ₁
  have hn₂ : HasZeroType Γ₂ (rename (· + 2) n) natTy :=
    weakenZ [rename (· + 1) (VecBool m), VecBool n] hn
  have hm₂ : HasZeroType Γ₂ (rename (· + 2) m) natTy :=
    weakenZ [rename (· + 1) (VecBool m), VecBool n] hm
  have hxs_v : HasQType Γ₂ (.zero :: .one :: zeroVec Γ.length) (.var 1) (rename (· + 2) (VecBool n)) := by
    have h := HasQTypeM.var (σ := .one) (Γ := Γ₂) (i := 1) (A₀ := VecBool n) rfl
      (weakenZ [rename (· + 1) (VecBool m), VecBool n] hVn)
    simpa [unitVec, zeroVec, Mode.toGrade, Γ₂, Γ₁] using h
  have hys_v : HasQType Γ₂ (.one :: .zero :: zeroVec Γ.length) (.var 0) (rename (· + 2) (VecBool m)) := by
    have hVm2 : HasZeroType Γ₂ (rename (· + 1) (rename (· + 1) (VecBool m))) (.univ 0) :=
      weakenZ1 (rename (· + 1) (VecBool m)) (weakenZ1 (VecBool n) hVm)
    have h := HasQTypeM.var (σ := .one) (Γ := Γ₂) (i := 0) (A₀ := rename (· + 1) (VecBool m)) rfl hVm2
    simpa [unitVec, zeroVec, Mode.toGrade, Γ₂, Γ₁, rename_rename] using h
  have hxs_v' : HasQType Γ₂ (.zero :: .one :: zeroVec Γ.length) (.var 1)
      (Refined ListBool (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 3) n))) := by
    simpa only [VecBool, rename_Refined, rename, liftRen, rename_closed _ lenListBool0_closed,
      rename_rename] using hxs_v
  have hys_v' : HasQType Γ₂ (.one :: .zero :: zeroVec Γ.length) (.var 0)
      (Refined ListBool (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 3) m))) := by
    simpa only [VecBool, rename_Refined, rename, liftRen, rename_closed _ lenListBool0_closed,
      rename_rename] using hys_v
  have hxs : HasQType Γ₂ (.zero :: .one :: zeroVec Γ.length) (refineVal (.var 1)) ListBool :=
    refineVal_typed hxs_v'
  have hys : HasQType Γ₂ (.one :: .zero :: zeroVec Γ.length) (refineVal (.var 0)) ListBool :=
    refineVal_typed hys_v'
  have hres : HasQType Γ₂ (.one :: .one :: zeroVec Γ.length)
      (.app .one (.app .one appListBool (refineVal (.var 1))) (refineVal (.var 0))) ListBool := by
    have h1 : HasQType Γ₂ (.zero :: .one :: zeroVec Γ.length)
        (.app .one appListBool (refineVal (.var 1))) (.pi .one ListBool ListBool) := by
      have ha := HasQTypeM.app (σ := .one) (q := .one) (happ_wk Γ₂) hxs
      simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_one, Γ₂, Γ₁, zeroVec, addVec,
        Grade.zero_add, zero_addVec, subst0, psubst] using ha
    have h2 := HasQTypeM.app (σ := .one) (q := .one) h1 hys
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_one, Γ₂, Γ₁, zeroVec, addVec,
      Grade.zero_add, Grade.add_zero, addVec_zeroVec, subst0, psubst] using h2
  have hxs₀ : HasZeroType Γ₂ (refineVal (.var 1)) ListBool := demote_to_zero hxs
  have hys₀ : HasZeroType Γ₂ (refineVal (.var 0)) ListBool := demote_to_zero hys
  have hres₀ : HasZeroType Γ₂ (.app .one (.app .one appListBool (refineVal (.var 1))) (refineVal (.var 0))) ListBool :=
    demote_to_zero hres
  have hlen_xs₀ : HasZeroType Γ₂ (.app .zero lenListBool0 (refineVal (.var 1))) natTy := by
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, zeroVec_length,
      addVec_zeroVec, subst0, psubst] using HasQTypeM.app (σ := .zero) (hlen_wk Γ₂) hxs₀
  have hlen_ys₀ : HasZeroType Γ₂ (.app .zero lenListBool0 (refineVal (.var 0))) natTy := by
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, zeroVec_length,
      addVec_zeroVec, subst0, psubst] using HasQTypeM.app (σ := .zero) (hlen_wk Γ₂) hys₀
  have hlen_res₀ : HasZeroType Γ₂ (.app .zero lenListBool0
      (.app .one (.app .one appListBool (refineVal (.var 1))) (refineVal (.var 0)))) natTy := by
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, zeroVec_length,
      addVec_zeroVec, subst0, psubst] using HasQTypeM.app (σ := .zero) (hlen_wk Γ₂) hres₀
  have hp_lenApp : HasZeroType Γ₂
      (.app .zero (.app .zero (rename (· + 2) lenAppPf) (refineVal (.var 1))) (refineVal (.var 0)))
      (.eqTy natTy
        (.app .zero lenListBool0 (.app .one (.app .one appListBool (refineVal (.var 1))) (refineVal (.var 0))))
        (.app .one (.app .one addNat (.app .zero lenListBool0 (refineVal (.var 1))))
          (.app .zero lenListBool0 (refineVal (.var 0))))) := by
    have hspec_cl : scopedBelow 0 lenAppSpec = true := rfl
    have hwk : HasZeroType Γ₂ (rename (· + 2) lenAppPf) lenAppSpec := by
      simpa [rename_closed _ hspec_cl] using weakenZ [rename (· + 1) (VecBool m), VecBool n] hlenApp
    have ha1 := HasQTypeM.app (σ := .zero) hwk hxs₀
    have ha2 := HasQTypeM.app (σ := .zero)
      (by simpa [lenAppSpec, subst0, psubst, liftSub, psubst_closed _ lenListBool0_closed,
        psubst_closed _ appListBool_closed, psubst_closed _ addNat_closed] using ha1) hys₀
    have hsub_x : psubst (consSub (refineVal (.var 0)) varSub) (rename (· + 1) (refineVal (.var 1))) =
        refineVal (.var 1) := subst0_rename_one _ _
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, zeroVec_length,
      addVec_zeroVec, subst0, psubst, consSub, psubst_closed _ lenListBool0_closed,
      psubst_closed _ appListBool_closed, psubst_closed _ addNat_closed, hsub_x] using ha2
  have hPx_wf : HasZeroType (ListBool :: Γ₂)
      (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 3) n)) (.univ 0) := by
    have hlen_v0 : HasZeroType (ListBool :: Γ₂) (.app .zero lenListBool0 (.var 0)) natTy := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, zeroVec_length,
        addVec_zeroVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hlen_wk (ListBool :: Γ₂)) (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy))
    exact HasQTypeM.eqTy HasQTypeM.natTy_wf hlen_v0
      (by simpa [HasZeroType, zeroVec, rename_rename, Nat.add_assoc, rename] using weakenZ1 ListBool hn₂)
  have hPy_wf : HasZeroType (ListBool :: Γ₂)
      (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 3) m)) (.univ 0) := by
    have hlen_v0 : HasZeroType (ListBool :: Γ₂) (.app .zero lenListBool0 (.var 0)) natTy := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, zeroVec_length,
        addVec_zeroVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hlen_wk (ListBool :: Γ₂)) (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy))
    exact HasQTypeM.eqTy HasQTypeM.natTy_wf hlen_v0
      (by simpa [HasZeroType, zeroVec, rename_rename, Nat.add_assoc, rename] using weakenZ1 ListBool hm₂)
  have hpfx : HasZeroType Γ₂
      (refineProof (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 3) n)) (.var 1))
      (.eqTy natTy (.app .zero lenListBool0 (refineVal (.var 1))) (rename (· + 2) n)) := by
    have h := refineProof_typed hPx_wf hxs_v'
    have hsub : subst0 (refineVal (.var 1)) (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 3) n)) =
        .eqTy natTy (.app .zero lenListBool0 (refineVal (.var 1))) (rename (· + 2) n) := by
      simp only [subst0, psubst, psubst_closed _ lenListBool0_closed, consSub]
      congr 1; rw [psubst_rename, rename_eq_psubst]; exact psubst_ext n (fun _ => rfl)
    rwa [hsub] at h
  have hpfy : HasZeroType Γ₂
      (refineProof (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 3) m)) (.var 0))
      (.eqTy natTy (.app .zero lenListBool0 (refineVal (.var 0))) (rename (· + 2) m)) := by
    have h := refineProof_typed hPy_wf hys_v'
    have hsub : subst0 (refineVal (.var 0)) (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 3) m)) =
        .eqTy natTy (.app .zero lenListBool0 (refineVal (.var 0))) (rename (· + 2) m) := by
      simp only [subst0, psubst, psubst_closed _ lenListBool0_closed, consSub]
      congr 1; rw [psubst_rename, rename_eq_psubst]; exact psubst_ext m (fun _ => rfl)
    rwa [hsub] at h
  let resVal := Term.app .one (.app .one appListBool (refineVal (.var 1))) (refineVal (.var 0))
  let C₁ := Term.eqTy natTy (rename (· + 1) (.app .zero lenListBool0 resVal))
    (.app .one (.app .one addNat (.var 0)) (.app .zero lenListBool0 (rename (· + 1) (refineVal (.var 0)))))
  have hC₁_wf : HasZeroType (natTy :: Γ₂) C₁ (.univ 0) := by
    have hl1 := weakenZ1 natTy hlen_res₀
    have hv0 : HasZeroType (natTy :: Γ₂) (.var 0) natTy := HasZeroType.varAt rfl rfl HasQTypeM.natTy_wf
    have hl2 : HasZeroType (natTy :: Γ₂) (.app .zero lenListBool0 (rename (· + 1) (refineVal (.var 0)))) natTy := by
      simpa [rename, rename_closed _ lenListBool0_closed] using weakenZ1 natTy hlen_ys₀
    have ha1 := HasQTypeM.app (σ := .zero) (hadd_wk (natTy :: Γ₂)) hv0
    have ha2 := HasQTypeM.app (σ := .zero) (by simpa [subst0, psubst] using ha1) hl2
    exact HasQTypeM.eqTy HasQTypeM.natTy_wf hl1 (by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, zeroVec_length,
        addVec_zeroVec, subst0, psubst] using ha2)
  let step1Term := Term.eqElim natTy C₁
    (.app .zero (.app .zero (rename (· + 2) lenAppPf) (refineVal (.var 1))) (refineVal (.var 0)))
    (.app .zero lenListBool0 (refineVal (.var 1))) (rename (· + 2) n)
    (refineProof (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 3) n)) (.var 1))
  have hstep1 : HasZeroType Γ₂ step1Term
      (.eqTy natTy (.app .zero lenListBool0 resVal)
        (.app .one (.app .one addNat (rename (· + 2) n)) (.app .zero lenListBool0 (refineVal (.var 0))))) := by
    have he := HasQTypeM.eqElim (σ := .zero) HasQTypeM.natTy_wf hC₁_wf
      (by simpa [C₁, subst0, psubst, psubst_consSub_rename1, psubst_closed _ addNat_closed,
        psubst_closed _ lenListBool0_closed] using hp_lenApp)
      hlen_xs₀ hn₂ hpfx
    simpa [step1Term, C₁, subst0, psubst, psubst_consSub_rename1, psubst_closed _ addNat_closed,
      psubst_closed _ lenListBool0_closed] using he
  let C₂ := Term.eqTy natTy (rename (· + 1) (.app .zero lenListBool0 resVal))
    (.app .one (.app .one addNat (rename (· + 3) n)) (.var 0))
  have hC₂_wf : HasZeroType (natTy :: Γ₂) C₂ (.univ 0) := by
    have hl1 := weakenZ1 natTy hlen_res₀
    have hv0 : HasZeroType (natTy :: Γ₂) (.var 0) natTy := HasZeroType.varAt rfl rfl HasQTypeM.natTy_wf
    have hn3 : HasZeroType (natTy :: Γ₂) (rename (· + 3) n) natTy := by
      simpa [rename_rename, Nat.add_assoc, rename] using weakenZ1 natTy hn₂
    have ha1 := HasQTypeM.app (σ := .zero) (hadd_wk (natTy :: Γ₂)) hn3
    have ha2 := HasQTypeM.app (σ := .zero) (by simpa [subst0, psubst] using ha1) hv0
    exact HasQTypeM.eqTy HasQTypeM.natTy_wf hl1 (by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, zeroVec_length,
        addVec_zeroVec, subst0, psubst] using ha2)
  have hstep2 : HasZeroType Γ₂
      (.eqElim natTy C₂ step1Term (.app .zero lenListBool0 (refineVal (.var 0))) (rename (· + 2) m)
        (refineProof (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 3) m)) (.var 0)))
      (.eqTy natTy (.app .zero lenListBool0 resVal)
        (.app .one (.app .one addNat (rename (· + 2) n)) (rename (· + 2) m))) := by
    have hsub3 : ∀ u, psubst (consSub u varSub) (rename (· + 3) n) = rename (· + 2) n := fun u => by
      rw [psubst_rename, rename_eq_psubst]; exact psubst_ext n (fun _ => rfl)
    have he := HasQTypeM.eqElim (σ := .zero) HasQTypeM.natTy_wf hC₂_wf
      (by simpa [C₂, subst0, psubst, psubst_consSub_rename1, psubst_closed _ addNat_closed, hsub3] using hstep1)
      hlen_ys₀ hm₂ hpfy
    simpa [C₂, subst0, psubst, psubst_consSub_rename1, psubst_closed _ addNat_closed, hsub3] using he
  let P_res := Term.eqTy natTy (.app .zero lenListBool0 (.var 0))
    (.app .one (.app .one addNat (rename (· + 3) n)) (rename (· + 3) m))
  have hPres_wf : HasZeroType (ListBool :: Γ₂) P_res (.univ 0) := by
    have hlen_v0 : HasZeroType (ListBool :: Γ₂) (.app .zero lenListBool0 (.var 0)) natTy := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, zeroVec_length,
        addVec_zeroVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hlen_wk (ListBool :: Γ₂)) (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy))
    have hn3 : HasZeroType (ListBool :: Γ₂) (rename (· + 3) n) natTy := by
      simpa [rename_rename, Nat.add_assoc, rename] using weakenZ1 ListBool hn₂
    have hm3 : HasZeroType (ListBool :: Γ₂) (rename (· + 3) m) natTy := by
      simpa [rename_rename, Nat.add_assoc, rename] using weakenZ1 ListBool hm₂
    have ha1 := HasQTypeM.app (σ := .zero) (hadd_wk (ListBool :: Γ₂)) hn3
    have ha2 := HasQTypeM.app (σ := .zero) (by simpa [subst0, psubst] using ha1) hm3
    exact HasQTypeM.eqTy HasQTypeM.natTy_wf hlen_v0 (by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, zeroVec_length,
        addVec_zeroVec, subst0, psubst] using ha2)
  have hsub_Pres : subst0 resVal P_res =
      .eqTy natTy (.app .zero lenListBool0 resVal)
        (.app .one (.app .one addNat (rename (· + 2) n)) (rename (· + 2) m)) := by
    simp only [P_res, subst0, psubst, consSub, psubst_closed _ lenListBool0_closed,
      psubst_closed _ addNat_closed]
    congr 1; congr 1
    · congr 1; rw [psubst_rename, rename_eq_psubst]; exact psubst_ext n (fun _ => rfl)
    · rw [psubst_rename, rename_eq_psubst]; exact psubst_ext m (fun _ => rfl)
  have href := refineIntro_typed (HasQTypeM.box HasQTypeM.unitTy) hPres_wf hres (hsub_Pres.symm ▸ hstep2)
  have htarget_eq : Refined ListBool P_res = rename (· + 2) (VecBool (.app .one (.app .one addNat n) m)) := by
    simp only [VecBool, P_res, rename_Refined, rename, liftRen,
      rename_closed _ lenListBool0_closed, rename_closed _ addNat_closed, rename_rename]
  rw [htarget_eq] at href
  have hVres₂ : HasZeroType Γ₂ (rename (· + 2) (VecBool (.app .one (.app .one addNat n) m))) (.univ 0) :=
    weakenZ [rename (· + 1) (VecBool m), VecBool n] hVres
  have hVm₁ : HasZeroType Γ₁ (rename (· + 1) (VecBool m)) (.univ 0) := weakenZ1 (VecBool n) hVm
  have hlam2 := HasQTypeM.lam (q := .one) hVm₁ hVres₂
    (by simpa [Mode.toGrade, Grade.one_mul] using href)
  have hlam1 := HasQTypeM.lam (q := .one) hVn (HasQTypeM.pi hVm₁ hVres₂)
    (by simpa [Mode.toGrade, Grade.one_mul] using hlam2)
  exact hlam1

/-- **Polymorphic `Mode.zero` Induction Principle for `ListBool` Inside `λ_GDS` (`listBoolElim`)**:
Type: `Π (M :^0 ListBool →_0 U₀), M nilBool →_0 (Π (rb :^0 rawBoolTy) (tl :^0 ListBool), M tl →_0 M (consRawBool rb tl)) →_0 Π (xs :^0 ListBool), M xs`.
Because `M`, `nilCase`, and `consCase` are bound as variables, `listBoolElim_typed` certifies
once in milliseconds and instantiates cleanly for ANY `ListBool` property (`lenAppProofTerm`,
`repackUnrollProofTerm`, etc.) without re-checking the `indBox` boilerplate! -/
def listBoolElimTy : Term :=
  .pi .zero (.pi .zero ListBool (.univ 0))
    (.pi .zero (.app .zero (.var 0) nilBool)
      (.pi .zero
        (.pi .zero rawBoolTy
          (.pi .zero ListBool
            (.pi .zero (.app .zero (.var 3) (.var 0))
              (.app .zero (.var 4) (consRawBool (.var 2) (.var 1))))))
        (.pi .zero ListBool (.app .zero (.var 3) (.var 0)))))

def listBoolElim : Term :=
  let P := Term.sigma .one rawBoolTy ListBool
  let S := Term.sumTy .unitTy P
  let L_all := Term.sigma .zero .unitTy
    (.sigma .zero (.eqTy S (.inl .unitTy P (.var 0)) (.var 1))
      (.sigma .zero (.eqTy .unitTy .star (.var 1)) .unitTy))
  let rbAll (rb : Term) := Term.sumTy
    (.sigma .zero .unitTy
      (.sigma .zero (.eqTy rawBoolTy (.inl .unitTy .unitTy (.var 0)) (rename (· + 1) rb))
        (.sigma .zero (.eqTy .unitTy .star (.var 1)) .unitTy)))
    (.sigma .zero .unitTy
      (.sigma .zero (.eqTy rawBoolTy (.inr .unitTy .unitTy (.var 0)) (rename (· + 1) rb))
        (.sigma .zero (.eqTy .unitTy .star (.var 1)) .unitTy)))
  let R_all := Term.sigma .zero P
    (.sigma .zero (.eqTy S (.inr .unitTy P (.var 0)) (.var 1))
      (.sigma .zero rawBoolTy
        (.sigma .zero ListBool
          (.sigma .zero (.eqTy P (.pair .one rawBoolTy ListBool (.var 1) (.var 0)) (.var 3))
            (.sigma .one (rbAll (.var 2)) (.app .zero (.var 10) (.var 2)))))))
  let step := Term.lam .zero S
    (.lam .one (.sumTy L_all R_all)
      (.caseSum .one (.app .zero (.var 6) (.roll ppolyListBool .unitTy (.var 2)))
        (rename (· + 1) L_all) (rename (· + 1) R_all) (.var 0)
        (.letPair .zero .one (.app .zero (.var 7) (.roll ppolyListBool .unitTy (.var 3))) (.var 0)
          (.letPair .zero .one (.app .zero (.var 9) (.roll ppolyListBool .unitTy (.var 5))) (.var 0)
            (.letPair .zero .one (.app .zero (.var 11) (.roll ppolyListBool .unitTy (.var 7))) (.var 0)
              (.eqElim S (.app .zero (.var 13) (.roll ppolyListBool .unitTy (.var 0)))
                (.eqElim .unitTy (.app .zero (.var 13) (.roll ppolyListBool .unitTy (.inl .unitTy P (.var 0))))
                  (.var 11) .star (.var 5) (.var 1))
                (.inl .unitTy P (.var 5)) (.var 8) (.var 3)))))
        (.letPair .zero .one (.app .zero (.var 7) (.roll ppolyListBool .unitTy (.var 3))) (.var 0)
          (.letPair .zero .one (.app .zero (.var 9) (.roll ppolyListBool .unitTy (.var 5))) (.var 0)
            (.letPair .zero .one (.app .zero (.var 11) (.roll ppolyListBool .unitTy (.var 7))) (.var 0)
              (.letPair .zero .one (.app .zero (.var 13) (.roll ppolyListBool .unitTy (.var 9))) (.var 0)
                (.letPair .zero .one (.app .zero (.var 15) (.roll ppolyListBool .unitTy (.var 11))) (.var 0)
                  (.letPair .one .one (.app .zero (.var 17) (.roll ppolyListBool .unitTy (.var 13))) (.var 0)
                    (.eqElim S (.app .zero (.var 19) (.roll ppolyListBool .unitTy (.var 0)))
                      (.eqElim P (.app .zero (.var 19) (.roll ppolyListBool .unitTy (.inr .unitTy P (.var 0))))
                        (.app .zero (.app .zero (.app .zero (.var 16) (.var 7)) (.var 5)) (.var 0))
                        (.pair .one rawBoolTy ListBool (.var 7) (.var 5)) (.var 11) (.var 3))
                      (.inr .unitTy P (.var 11)) (.var 14) (.var 9))))))))))
  .lam .zero (.pi .zero ListBool (.univ 0))
    (.lam .zero (.app .zero (.var 0) nilBool)
      (.lam .zero
        (.pi .zero rawBoolTy
          (.pi .zero ListBool
            (.pi .zero (.app .zero (.var 3) (.var 0))
              (.app .zero (.var 4) (consRawBool (.var 2) (.var 1))))))
        (.lam .zero ListBool
          (.indBox ppolyListBool .unitTy (.app .zero (.var 4) (.var 0)) step (.var 0)))))

theorem listBoolElim_typed : HasZeroType [] listBoolElim listBoolElimTy :=
  checkZeroType_sound (fuel := 160) (convFuel := 16) rfl

/-- Generic instantiation helper for `listBoolElim`: given closed `Mfn`, `nilBody`, `consFn`,
produces `HasZeroType [] (((listBoolElim @0 Mfn) @0 nilBody) @0 consFn) (.pi .zero ListBool (.app .zero Mfn (.var 0)))`. -/
private theorem listBoolElim_apply {Mfn nilBody consFn : Term}
    (hM_cl : scopedBelow 0 Mfn = true)
    (hM : HasZeroType [] Mfn (.pi .zero ListBool (.univ 0)))
    (hnil : HasZeroType [] nilBody (.app .zero Mfn nilBool))
    (hcons : HasZeroType [] consFn
      (.pi .zero rawBoolTy
        (.pi .zero ListBool
          (.pi .zero (.app .zero Mfn (.var 0))
            (.app .zero Mfn (consRawBool (.var 2) (.var 1))))))) :
    HasZeroType [] (.app .zero (.app .zero (.app .zero listBoolElim Mfn) nilBody) consFn)
      (.pi .zero ListBool (.app .zero Mfn (.var 0))) := by
  have hp : ∀ θ, psubst θ Mfn = Mfn := fun θ => psubst_closed θ hM_cl
  have hr : ∀ ξ, rename ξ Mfn = Mfn := fun ξ => rename_closed ξ hM_cl
  have h1 := HasQTypeM.app (σ := .zero) listBoolElim_typed hM
  have h1' : HasZeroType [] (.app .zero listBoolElim Mfn)
      (.pi .zero (.app .zero Mfn nilBool)
        (.pi .zero
          (.pi .zero rawBoolTy
            (.pi .zero ListBool
              (.pi .zero (.app .zero Mfn (.var 0))
                (.app .zero Mfn (consRawBool (.var 2) (.var 1))))))
          (.pi .zero ListBool (.app .zero Mfn (.var 0))))) := by
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec,
      subst0, psubst, liftSub, consSub, consRawBool, rename, hp, hr,
      psubst_closed _ (show scopedBelow 0 nilBool = true from rfl)] using h1
  have h2 := HasQTypeM.app (σ := .zero) h1' hnil
  have h2' : HasZeroType [] (.app .zero (.app .zero listBoolElim Mfn) nilBody)
      (.pi .zero
        (.pi .zero rawBoolTy
          (.pi .zero ListBool
            (.pi .zero (.app .zero Mfn (.var 0))
              (.app .zero Mfn (consRawBool (.var 2) (.var 1))))))
        (.pi .zero ListBool (.app .zero Mfn (.var 0)))) := by
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec,
      subst0, psubst, liftSub, consSub, consRawBool, rename, hp, hr] using h2
  have h3 := HasQTypeM.app (σ := .zero) h2' hcons
  simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec,
    subst0, psubst, liftSub, consSub, rename, hp, hr] using h3

/-- **Internal Proof of `lenAppSpec` Inside `λ_GDS`**:
Proves `∀ (xs ys :^0 ListBool), Eq Nat (lenListBool0 (appListBool xs ys)) (addNat (lenListBool0 xs) (lenListBool0 ys))`
directly via `listBoolElim` (`indBox polyListBool`, 0 external hypotheses!). -/
def lenAppMotiveFn : Term :=
  .lam .zero ListBool
    (.pi .zero ListBool
      (.eqTy natTy
        (.app .zero lenListBool0 (.app .one (.app .one appListBool (.var 1)) (.var 0)))
        (.app .one (.app .one addNat (.app .zero lenListBool0 (.var 1))) (.app .zero lenListBool0 (.var 0)))))

def lenAppNil : Term :=
  .lam .zero ListBool (.refl (.app .zero lenListBool0 (.var 0)))

def lenAppCons : Term :=
  let branch (tag : Term → Term) :=
    let lhs := Term.app .zero lenListBool0 (.app .one (.app .one appListBool (.var 3)) (.var 0))
    let rhs := Term.app .one (.app .one addNat (.app .zero lenListBool0 (.var 3))) (.app .zero lenListBool0 (.var 0))
    Term.unitElim (.app .zero lenAppMotiveFn (consRawBool (tag (.var 0)) (.var 3))) (.var 0)
      (.lam .zero ListBool
        (.eqElim natTy (.eqTy natTy (succNat (rename (· + 1) lhs)) (succNat (.var 0)))
          (.refl (succNat lhs)) lhs rhs (.app .zero (.var 2) (.var 0))))
  .lam .zero rawBoolTy
    (.lam .zero ListBool
      (.lam .zero (.app .zero lenAppMotiveFn (.var 0))
        (.caseSum .one (.app .zero lenAppMotiveFn (consRawBool (.var 0) (.var 2)))
          .unitTy .unitTy (.var 2)
          (branch (fun u => .inl .unitTy .unitTy u))
          (branch (fun u => .inr .unitTy .unitTy u)))))

def lenAppProofTerm : Term :=
  .app .zero (.app .zero (.app .zero listBoolElim lenAppMotiveFn) lenAppNil) lenAppCons

private theorem appListBool_cons_inl_conv (tl ys : Term) :
    Conv (.app .one (.app .one appListBool (consRawBool (.inl .unitTy .unitTy .star) tl)) ys)
      (consRawBool (.inl .unitTy .unitTy .star) (.app .one (.app .one appListBool tl) ys)) := by
  have hopen : Conv (.app .one (.app .one appListBool (consRawBool (.inl .unitTy .unitTy .star) (.var 1))) (.var 0))
      (consRawBool (.inl .unitTy .unitTy .star) (.app .one (.app .one appListBool (.var 1)) (.var 0))) :=
    conv_of_cdIter (j := 18) (k := 18) rfl
  have hsub := Conv.psubst_right (σ := consSub ys (consSub tl varSub)) hopen
  simpa [consRawBool, psubst, consSub, liftSub, rename,
    psubst_closed _ (show scopedBelow 0 appListBool = true from rfl)] using hsub

private theorem appListBool_cons_inr_conv (tl ys : Term) :
    Conv (.app .one (.app .one appListBool (consRawBool (.inr .unitTy .unitTy .star) tl)) ys)
      (consRawBool (.inr .unitTy .unitTy .star) (.app .one (.app .one appListBool tl) ys)) := by
  have hopen : Conv (.app .one (.app .one appListBool (consRawBool (.inr .unitTy .unitTy .star) (.var 1))) (.var 0))
      (consRawBool (.inr .unitTy .unitTy .star) (.app .one (.app .one appListBool (.var 1)) (.var 0))) :=
    conv_of_cdIter (j := 18) (k := 18) rfl
  have hsub := Conv.psubst_right (σ := consSub ys (consSub tl varSub)) hopen
  simpa [consRawBool, psubst, consSub, liftSub, rename,
    psubst_closed _ (show scopedBelow 0 appListBool = true from rfl)] using hsub

private theorem lenListBool0_cons_conv (rb tl : Term) :
    Conv (.app .zero lenListBool0 (consRawBool rb tl))
      (succNat (.app .zero lenListBool0 tl)) := by
  have hopen : Conv (.app .zero lenListBool0 (consRawBool (.var 1) (.var 0)))
      (succNat (.app .zero lenListBool0 (.var 0))) :=
    conv_of_cdIter (j := 16) (k := 16) rfl
  have hsub := Conv.psubst_right (σ := consSub tl (consSub rb varSub)) hopen
  simpa [consRawBool, succNat, psubst, consSub, liftSub,
    psubst_closed _ lenListBool0_closed] using hsub

private theorem addNat_succ_conv (n m : Term) :
    Conv (.app .one (.app .one addNat (succNat n)) m)
      (succNat (.app .one (.app .one addNat n) m)) := by
  have hopen : Conv (.app .one (.app .one addNat (succNat (.var 1))) (.var 0))
      (succNat (.app .one (.app .one addNat (.var 1)) (.var 0))) :=
    conv_of_cdIter (j := 16) (k := 16) rfl
  have hsub := Conv.psubst_right (σ := consSub m (consSub n varSub)) hopen
  simpa [succNat, psubst, consSub, liftSub,
    psubst_closed _ (show scopedBelow 0 addNat = true from rfl)] using hsub

private theorem conv_eqTy {A x₁ x₂ y₁ y₂ : Term} (hx : Conv x₁ x₂) (hy : Conv y₁ y₂) :
    Conv (.eqTy A x₁ y₁) (.eqTy A x₂ y₂) :=
  (Conv.map (f := fun t => .eqTy A t y₁) (fun h => ParRed.eqTy (ParRed.refl A) h (ParRed.refl y₁)) hx).trans
    (Conv.map (f := fun t => .eqTy A x₂ t) (fun h => ParRed.eqTy (ParRed.refl A) (ParRed.refl x₂) h) hy)

private theorem lenAppMotiveFn_beta (xs : Term) :
    Conv (.app .zero lenAppMotiveFn xs)
      (.pi .zero ListBool
        (.eqTy natTy
          (.app .zero lenListBool0 (.app .one (.app .one appListBool (rename (· + 1) xs)) (.var 0)))
          (.app .one (.app .one addNat (.app .zero lenListBool0 (rename (· + 1) xs))) (.app .zero lenListBool0 (.var 0))))) := by
  have hpar : ParRed (.app .zero lenAppMotiveFn xs)
      (subst0 xs
        (.pi .zero ListBool
          (.eqTy natTy
            (.app .zero lenListBool0 (.app .one (.app .one appListBool (.var 1)) (.var 0)))
            (.app .one (.app .one addNat (.app .zero lenListBool0 (.var 1))) (.app .zero lenListBool0 (.var 0)))))) :=
    ParRed.appBeta (.refl _) (.refl _)
  simpa [subst0, psubst, consSub, liftSub, rename,
    psubst_closed _ lenListBool0_closed,
    psubst_closed _ (show scopedBelow 0 appListBool = true from rfl),
    psubst_closed _ (show scopedBelow 0 addNat = true from rfl)] using Conv.par hpar

private theorem lenAppCons_typed :
    HasZeroType [] lenAppCons
      (.pi .zero rawBoolTy
        (.pi .zero ListBool
          (.pi .zero (.app .zero lenAppMotiveFn (.var 0))
            (.app .zero lenAppMotiveFn (consRawBool (.var 2) (.var 1)))))) := by
  have hM0 : HasZeroType [] lenAppMotiveFn (.pi .zero ListBool (.univ 0)) :=
    checkZeroType_sound (fuel := 80) (convFuel := 12) rfl
  have hM_cl : scopedBelow 0 lenAppMotiveFn = true := rfl
  have hM_wk : ∀ Δ, HasZeroType Δ lenAppMotiveFn (.pi .zero ListBool (.univ 0)) := fun Δ => by
    simpa [HasZeroType, zeroVec, rename_closed _ hM_cl, rename] using hasQTypeM_weaken_prefix Δ hM0
  have hlen_wk : ∀ Δ, HasZeroType Δ lenListBool0 (.pi .zero ListBool natTy) := fun Δ => by
    simpa [HasZeroType, zeroVec, rename_closed _ lenListBool0_closed, rename] using
      hasQTypeM_weaken_prefix Δ lenListBool0_typed
  have happ_wk : ∀ Δ, HasZeroType Δ appListBool (.pi .one ListBool (.pi .one ListBool ListBool)) := fun Δ => by
    simpa [HasZeroType, zeroVec, rename_closed _ (show scopedBelow 0 appListBool = true from rfl), rename] using
      hasQTypeM_weaken_prefix Δ (demote_to_zero appListBool_typed)
  have hadd_wk : ∀ Δ, HasZeroType Δ addNat (.pi .one natTy (.pi .one natTy natTy)) := fun Δ => by
    simpa [HasZeroType, zeroVec, rename_closed _ (show scopedBelow 0 addNat = true from rfl), rename] using
      hasQTypeM_weaken_prefix Δ (demote_to_zero addNat_typed)
  have hRawBool_wf : ∀ Δ, HasZeroType Δ rawBoolTy (.univ 0) := fun _ =>
    HasQTypeM.sumTy HasQTypeM.unitTy HasQTypeM.unitTy
  let Γ₁ : Ctx := [rawBoolTy]
  let Γ₂ : Ctx := [ListBool, rawBoolTy]
  let Γ₃ : Ctx := [.app .zero lenAppMotiveFn (.var 0), ListBool, rawBoolTy]
  let Γ₄ : Ctx := .unitTy :: Γ₃
  let Γ₅ : Ctx := ListBool :: Γ₄
  have hih_ty_wf : HasZeroType Γ₂ (.app .zero lenAppMotiveFn (.var 0)) (.univ 0) := by
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
      HasQTypeM.app (σ := .zero) (hM_wk Γ₂) (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy))
  have hrb3 : HasZeroType Γ₃ (.var 2) rawBoolTy := HasZeroType.varAt rfl rfl (hRawBool_wf Γ₃)
  have htl3 : HasZeroType Γ₃ (.var 1) ListBool := HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
  have hcons3 : HasZeroType Γ₃ (consRawBool (.var 2) (.var 1)) ListBool :=
    HasQTypeM.roll (P := ppolyListBool) HasQTypeM.unitTy
      (HasQTypeM.inr HasQTypeM.unitTy (HasQTypeM.sigma (hRawBool_wf Γ₃) (HasQTypeM.box HasQTypeM.unitTy))
        (HasQTypeM.pair (σ := .zero) (hRawBool_wf Γ₃) (HasQTypeM.box HasQTypeM.unitTy) hrb3 htl3))
  have hret3_wf : HasZeroType Γ₃ (.app .zero lenAppMotiveFn (consRawBool (.var 2) (.var 1))) (.univ 0) := by
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
      HasQTypeM.app (σ := .zero) (hM_wk Γ₃) hcons3
  have hCsum_wf : HasZeroType (rawBoolTy :: Γ₃)
      (.app .zero lenAppMotiveFn (consRawBool (.var 0) (.var 2))) (.univ 0) := by
    let Δ := rawBoolTy :: Γ₃
    have hc : HasZeroType Δ (consRawBool (.var 0) (.var 2)) ListBool :=
      HasQTypeM.roll (P := ppolyListBool) HasQTypeM.unitTy
        (HasQTypeM.inr HasQTypeM.unitTy (HasQTypeM.sigma (hRawBool_wf Δ) (HasQTypeM.box HasQTypeM.unitTy))
          (HasQTypeM.pair (σ := .zero) (hRawBool_wf Δ) (HasQTypeM.box HasQTypeM.unitTy)
            (HasZeroType.varAt rfl rfl (hRawBool_wf Δ))
            (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy))))
    simpa [Δ, HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
      HasQTypeM.app (σ := .zero) (hM_wk Δ) hc
  -- Inner body in `Γ₅ = [ListBool, .unitTy, ih, ListBool, rawBoolTy]`:
  let lhs := Term.app .zero lenListBool0 (.app .one (.app .one appListBool (.var 3)) (.var 0))
  let rhs := Term.app .one (.app .one addNat (.app .zero lenListBool0 (.var 3))) (.app .zero lenListBool0 (.var 0))
  have htl5 : HasZeroType Γ₅ (.var 3) ListBool := HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
  have hys5 : HasZeroType Γ₅ (.var 0) ListBool := HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
  have hlhs5 : HasZeroType Γ₅ lhs natTy := by
    have h1 : HasZeroType Γ₅ (.app .one appListBool (.var 3)) (.pi .one ListBool ListBool) := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (happ_wk Γ₅) htl5
    have h2 : HasZeroType Γ₅ (.app .one (.app .one appListBool (.var 3)) (.var 0)) ListBool := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) h1 hys5
    simpa [lhs, HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
      HasQTypeM.app (σ := .zero) (hlen_wk Γ₅) h2
  have hrhs5 : HasZeroType Γ₅ rhs natTy := by
    have hl_tl : HasZeroType Γ₅ (.app .zero lenListBool0 (.var 3)) natTy := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hlen_wk Γ₅) htl5
    have hl_ys : HasZeroType Γ₅ (.app .zero lenListBool0 (.var 0)) natTy := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hlen_wk Γ₅) hys5
    have h1 : HasZeroType Γ₅ (.app .one addNat (.app .zero lenListBool0 (.var 3))) (.pi .one natTy natTy) := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hadd_wk Γ₅) hl_tl
    simpa [rhs, HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
      HasQTypeM.app (σ := .zero) h1 hl_ys
  have hih5_raw : HasZeroType Γ₅ (.var 2) (.app .zero lenAppMotiveFn (.var 3)) := by
    have hwf : HasZeroType Γ₅ (.app .zero lenAppMotiveFn (.var 3)) (.univ 0) := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hM_wk Γ₅) htl5
    exact HasZeroType.varAt (Γ := Γ₅) (i := 2) (A₀ := .app .zero lenAppMotiveFn (.var 0))
      (A := .app .zero lenAppMotiveFn (.var 3)) rfl (by simp [rename, rename_closed _ hM_cl]) hwf
  have hih5_pi_wf : HasZeroType Γ₅
      (.pi .zero ListBool
        (.eqTy natTy
          (.app .zero lenListBool0 (.app .one (.app .one appListBool (.var 4)) (.var 0)))
          (.app .one (.app .one addNat (.app .zero lenListBool0 (.var 4))) (.app .zero lenListBool0 (.var 0)))))
      (.univ 0) := by
    let Γ₆ := ListBool :: Γ₅
    have htl6 : HasZeroType Γ₆ (.var 4) ListBool := HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
    have hys6 : HasZeroType Γ₆ (.var 0) ListBool := HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
    have hl6 : HasZeroType Γ₆ (.app .zero lenListBool0 (.app .one (.app .one appListBool (.var 4)) (.var 0))) natTy := by
      have h1 : HasZeroType Γ₆ (.app .one appListBool (.var 4)) (.pi .one ListBool ListBool) := by
        simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
          HasQTypeM.app (σ := .zero) (happ_wk Γ₆) htl6
      have h2 : HasZeroType Γ₆ (.app .one (.app .one appListBool (.var 4)) (.var 0)) ListBool := by
        simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
          HasQTypeM.app (σ := .zero) h1 hys6
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hlen_wk Γ₆) h2
    have hr6 : HasZeroType Γ₆ (.app .one (.app .one addNat (.app .zero lenListBool0 (.var 4))) (.app .zero lenListBool0 (.var 0))) natTy := by
      have ha : HasZeroType Γ₆ (.app .zero lenListBool0 (.var 4)) natTy := by
        simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
          HasQTypeM.app (σ := .zero) (hlen_wk Γ₆) htl6
      have hb : HasZeroType Γ₆ (.app .zero lenListBool0 (.var 0)) natTy := by
        simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
          HasQTypeM.app (σ := .zero) (hlen_wk Γ₆) hys6
      have hc : HasZeroType Γ₆ (.app .one addNat (.app .zero lenListBool0 (.var 4))) (.pi .one natTy natTy) := by
        simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
          HasQTypeM.app (σ := .zero) (hadd_wk Γ₆) ha
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) hc hb
    exact HasQTypeM.pi (HasQTypeM.box HasQTypeM.unitTy) (HasQTypeM.eqTy HasQTypeM.natTy_wf hl6 hr6)
  have hih5_pi : HasZeroType Γ₅ (.var 2)
      (.pi .zero ListBool
        (.eqTy natTy
          (.app .zero lenListBool0 (.app .one (.app .one appListBool (.var 4)) (.var 0)))
          (.app .one (.app .one addNat (.app .zero lenListBool0 (.var 4))) (.app .zero lenListBool0 (.var 0))))) :=
    HasQTypeM.conv hih5_raw hih5_pi_wf (by simpa [rename] using lenAppMotiveFn_beta (.var 3))
  have hp5 : HasZeroType Γ₅ (.app .zero (.var 2) (.var 0)) (.eqTy natTy lhs rhs) := by
    have ha := HasQTypeM.app (σ := .zero) hih5_pi hys5
    simpa [lhs, rhs, HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec,
      subst0, psubst, consSub, liftSub,
      psubst_closed _ lenListBool0_closed,
      psubst_closed _ (show scopedBelow 0 appListBool = true from rfl),
      psubst_closed _ (show scopedBelow 0 addNat = true from rfl)] using ha
  have hC_wf : HasZeroType (natTy :: Γ₅)
      (.eqTy natTy (succNat (rename (· + 1) lhs)) (succNat (.var 0))) (.univ 0) := by
    have hlhs6 : HasZeroType (natTy :: Γ₅) (rename (· + 1) lhs) natTy := by
      simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := natTy) hlhs5
    exact HasQTypeM.eqTy HasQTypeM.natTy_wf
      (HasQTypeM.roll (P := ppolyNat) HasQTypeM.unitTy (HasQTypeM.inr HasQTypeM.unitTy HasQTypeM.natTy_wf hlhs6))
      (HasQTypeM.roll (P := ppolyNat) HasQTypeM.unitTy (HasQTypeM.inr HasQTypeM.unitTy HasQTypeM.natTy_wf
        (HasZeroType.varAt rfl rfl HasQTypeM.natTy_wf)))
  have hsucc_lhs : HasZeroType Γ₅ (succNat lhs) natTy :=
    HasQTypeM.roll (P := ppolyNat) HasQTypeM.unitTy (HasQTypeM.inr HasQTypeM.unitTy HasQTypeM.natTy_wf hlhs5)
  have heq5 : HasZeroType Γ₅
      (.eqElim natTy (.eqTy natTy (succNat (rename (· + 1) lhs)) (succNat (.var 0)))
        (.refl (succNat lhs)) lhs rhs (.app .zero (.var 2) (.var 0)))
      (.eqTy natTy (succNat lhs) (succNat rhs)) := by
    have he := HasQTypeM.eqElim (σ := .zero) HasQTypeM.natTy_wf hC_wf
      (by simpa [HasZeroType, zeroVec, succNat, subst0, psubst, consSub, psubst_consSub_rename1] using
        HasQTypeM.refl HasQTypeM.natTy_wf hsucc_lhs)
      hlhs5 hrhs5 hp5
    simpa [HasZeroType, zeroVec, succNat, subst0, psubst, consSub, psubst_consSub_rename1] using he
  -- Helper typing either `inl` or `inr` branch in `Γ₄ = .unitTy :: Γ₃`:
  have hbranch : ∀ (tag : Term → Term)
      (htag_wf : ∀ Δ u, HasZeroType Δ u .unitTy → HasZeroType Δ (tag u) rawBoolTy)
      (htag_psub : ∀ σ u, psubst σ (tag u) = tag (psubst σ u))
      (htag_app : Conv (.app .one (.app .one appListBool (consRawBool (tag .star) (.var 3))) (.var 0))
        (consRawBool (tag .star) (.app .one (.app .one appListBool (.var 3)) (.var 0)))),
      HasZeroType Γ₄
        (.unitElim (.app .zero lenAppMotiveFn (consRawBool (tag (.var 0)) (.var 3))) (.var 0)
          (.lam .zero ListBool
            (.eqElim natTy (.eqTy natTy (succNat (rename (· + 1) lhs)) (succNat (.var 0)))
              (.refl (succNat lhs)) lhs rhs (.app .zero (.var 2) (.var 0)))))
        (.app .zero lenAppMotiveFn (consRawBool (tag (.var 0)) (.var 2))) := by
    intro tag htag_wf htag_psub htag_app
    have hu4 : HasZeroType Γ₄ (.var 0) .unitTy := HasZeroType.varAt rfl rfl HasQTypeM.unitTy
    have htl4 : HasZeroType Γ₄ (.var 2) ListBool := HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
    have hCu_wf : HasZeroType (.unitTy :: Γ₄)
        (.app .zero lenAppMotiveFn (consRawBool (tag (.var 0)) (.var 3))) (.univ 0) := by
      let Δ := .unitTy :: Γ₄
      have hc : HasZeroType Δ (consRawBool (tag (.var 0)) (.var 3)) ListBool :=
        HasQTypeM.roll (P := ppolyListBool) HasQTypeM.unitTy
          (HasQTypeM.inr HasQTypeM.unitTy (HasQTypeM.sigma (hRawBool_wf Δ) (HasQTypeM.box HasQTypeM.unitTy))
            (HasQTypeM.pair (σ := .zero) (hRawBool_wf Δ) (HasQTypeM.box HasQTypeM.unitTy)
              (htag_wf Δ (.var 0) (HasZeroType.varAt rfl rfl HasQTypeM.unitTy))
              (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy))))
      simpa [Δ, HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hM_wk Δ) hc
    let target5 := Term.eqTy natTy
      (.app .zero lenListBool0 (.app .one (.app .one appListBool (consRawBool (tag .star) (.var 3))) (.var 0)))
      (.app .one (.app .one addNat (.app .zero lenListBool0 (consRawBool (tag .star) (.var 3)))) (.app .zero lenListBool0 (.var 0)))
    have htarget5_wf : HasZeroType Γ₅ target5 (.univ 0) := by
      have hcons5 : HasZeroType Γ₅ (consRawBool (tag .star) (.var 3)) ListBool :=
        HasQTypeM.roll (P := ppolyListBool) HasQTypeM.unitTy
          (HasQTypeM.inr HasQTypeM.unitTy (HasQTypeM.sigma (hRawBool_wf Γ₅) (HasQTypeM.box HasQTypeM.unitTy))
            (HasQTypeM.pair (σ := .zero) (hRawBool_wf Γ₅) (HasQTypeM.box HasQTypeM.unitTy) (htag_wf Γ₅ .star HasQTypeM.star) htl5))
      have hl : HasZeroType Γ₅ (.app .zero lenListBool0 (.app .one (.app .one appListBool (consRawBool (tag .star) (.var 3))) (.var 0))) natTy := by
        have h1 : HasZeroType Γ₅ (.app .one appListBool (consRawBool (tag .star) (.var 3))) (.pi .one ListBool ListBool) := by
          simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
            HasQTypeM.app (σ := .zero) (happ_wk Γ₅) hcons5
        have h2 : HasZeroType Γ₅ (.app .one (.app .one appListBool (consRawBool (tag .star) (.var 3))) (.var 0)) ListBool := by
          simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
            HasQTypeM.app (σ := .zero) h1 hys5
        simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
          HasQTypeM.app (σ := .zero) (hlen_wk Γ₅) h2
      have hr : HasZeroType Γ₅ (.app .one (.app .one addNat (.app .zero lenListBool0 (consRawBool (tag .star) (.var 3)))) (.app .zero lenListBool0 (.var 0))) natTy := by
        have ha : HasZeroType Γ₅ (.app .zero lenListBool0 (consRawBool (tag .star) (.var 3))) natTy := by
          simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
            HasQTypeM.app (σ := .zero) (hlen_wk Γ₅) hcons5
        have hb : HasZeroType Γ₅ (.app .zero lenListBool0 (.var 0)) natTy := by
          simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
            HasQTypeM.app (σ := .zero) (hlen_wk Γ₅) hys5
        have hc : HasZeroType Γ₅ (.app .one addNat (.app .zero lenListBool0 (consRawBool (tag .star) (.var 3)))) (.pi .one natTy natTy) := by
          simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
            HasQTypeM.app (σ := .zero) (hadd_wk Γ₅) ha
        simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
          HasQTypeM.app (σ := .zero) hc hb
      exact HasQTypeM.eqTy HasQTypeM.natTy_wf hl hr
    have hconv_lhs : Conv (.app .zero lenListBool0 (.app .one (.app .one appListBool (consRawBool (tag .star) (.var 3))) (.var 0))) (succNat lhs) :=
      (Conv.app_right lenListBool0 htag_app).trans
        (lenListBool0_cons_conv (tag .star) (.app .one (.app .one appListBool (.var 3)) (.var 0)))
    have hconv_rhs : Conv (.app .one (.app .one addNat (.app .zero lenListBool0 (consRawBool (tag .star) (.var 3)))) (.app .zero lenListBool0 (.var 0))) (succNat rhs) :=
      (Conv.app_left (Conv.app_right addNat (lenListBool0_cons_conv (tag .star) (.var 3))) (.app .zero lenListBool0 (.var 0))).trans
        (addNat_succ_conv (.app .zero lenListBool0 (.var 3)) (.app .zero lenListBool0 (.var 0)))
    have hbody5 : HasZeroType Γ₅
        (.eqElim natTy (.eqTy natTy (succNat (rename (· + 1) lhs)) (succNat (.var 0)))
          (.refl (succNat lhs)) lhs rhs (.app .zero (.var 2) (.var 0))) target5 :=
      HasQTypeM.conv heq5 htarget5_wf (conv_eqTy hconv_lhs.symm hconv_rhs.symm)
    have hcons4_star : HasZeroType Γ₄ (consRawBool (tag .star) (.var 2)) ListBool :=
      HasQTypeM.roll (P := ppolyListBool) HasQTypeM.unitTy
        (HasQTypeM.inr HasQTypeM.unitTy (HasQTypeM.sigma (hRawBool_wf Γ₄) (HasQTypeM.box HasQTypeM.unitTy))
          (HasQTypeM.pair (σ := .zero) (hRawBool_wf Γ₄) (HasQTypeM.box HasQTypeM.unitTy) (htag_wf Γ₄ .star HasQTypeM.star) htl4))
    have hret4_star_wf : HasZeroType Γ₄ (.app .zero lenAppMotiveFn (consRawBool (tag .star) (.var 2))) (.univ 0) := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hM_wk Γ₄) hcons4_star
    have hlam4 : HasZeroType Γ₄
        (.lam .zero ListBool
          (.eqElim natTy (.eqTy natTy (succNat (rename (· + 1) lhs)) (succNat (.var 0)))
            (.refl (succNat lhs)) lhs rhs (.app .zero (.var 2) (.var 0))))
        (.app .zero lenAppMotiveFn (consRawBool (tag .star) (.var 2))) := by
      have hl : HasZeroType Γ₄
          (.lam .zero ListBool
            (.eqElim natTy (.eqTy natTy (succNat (rename (· + 1) lhs)) (succNat (.var 0)))
              (.refl (succNat lhs)) lhs rhs (.app .zero (.var 2) (.var 0))))
          (.pi .zero ListBool target5) :=
        HasQTypeM.lam (σ := .zero) (q := .zero) (HasQTypeM.box HasQTypeM.unitTy) htarget5_wf hbody5
      have hbeta := lenAppMotiveFn_beta (consRawBool (tag .star) (.var 2))
      have htag_ren : rename (· + 1) (tag .star) = tag .star := by
        rw [rename_eq_psubst, htag_psub]; rfl
      have hbeta' : Conv (.pi .zero ListBool target5) (.app .zero lenAppMotiveFn (consRawBool (tag .star) (.var 2))) := by
        simpa [target5, consRawBool, rename, htag_ren] using hbeta.symm
      exact HasQTypeM.conv hl hret4_star_wf hbeta'
    have hue := HasQTypeM.unitElim (σ := .zero) hCu_wf hu4
      (by simpa [HasZeroType, zeroVec, consRawBool, subst0, psubst, htag_psub, consSub,
        psubst_closed _ hM_cl] using hlam4)
    simpa [HasZeroType, zeroVec, consRawBool, subst0, psubst, htag_psub, consSub,
      psubst_closed _ hM_cl, addVec_zeroVec] using hue
  have hbrL := hbranch (fun u => .inl .unitTy .unitTy u)
    (fun _ _ hu => HasQTypeM.inl HasQTypeM.unitTy HasQTypeM.unitTy hu)
    (fun _ _ => rfl) (appListBool_cons_inl_conv (.var 3) (.var 0))
  have hbrR := hbranch (fun u => .inr .unitTy .unitTy u)
    (fun _ _ hu => HasQTypeM.inr HasQTypeM.unitTy HasQTypeM.unitTy hu)
    (fun _ _ => rfl) (appListBool_cons_inr_conv (.var 3) (.var 0))
  have hbody3 : HasZeroType Γ₃
      (.caseSum .one (.app .zero lenAppMotiveFn (consRawBool (.var 0) (.var 2)))
        .unitTy .unitTy (.var 2)
        (.unitElim (.app .zero lenAppMotiveFn (consRawBool (.inl .unitTy .unitTy (.var 0)) (.var 3))) (.var 0)
          (.lam .zero ListBool
            (.eqElim natTy (.eqTy natTy (succNat (rename (· + 1) lhs)) (succNat (.var 0)))
              (.refl (succNat lhs)) lhs rhs (.app .zero (.var 2) (.var 0)))))
        (.unitElim (.app .zero lenAppMotiveFn (consRawBool (.inr .unitTy .unitTy (.var 0)) (.var 3))) (.var 0)
          (.lam .zero ListBool
            (.eqElim natTy (.eqTy natTy (succNat (rename (· + 1) lhs)) (succNat (.var 0)))
              (.refl (succNat lhs)) lhs rhs (.app .zero (.var 2) (.var 0))))))
      (.app .zero lenAppMotiveFn (consRawBool (.var 2) (.var 1))) := by
    have hcs := HasQTypeM.caseSum (σ := .zero) (r := .one) (by decide)
      HasQTypeM.unitTy HasQTypeM.unitTy hCsum_wf hrb3
      (by simpa [Γ₄, HasZeroType, zeroVec, Mode.toGrade, Grade.mul, inlMotive, consRawBool,
        rawBoolTy, ListBool, psubst, consSub, rename, psubst_closed _ hM_cl] using hbrL)
      (by simpa [Γ₄, HasZeroType, zeroVec, Mode.toGrade, Grade.mul, inrMotive, consRawBool,
        rawBoolTy, ListBool, psubst, consSub, rename, psubst_closed _ hM_cl] using hbrR)
    simpa [HasZeroType, zeroVec, Mode.toGrade, Grade.mul, scaleVec_zero, addVec_zeroVec,
      subst0, psubst, consSub, consRawBool, psubst_closed _ hM_cl] using hcs
  have hpi2_wf : HasZeroType Γ₂
      (.pi .zero (.app .zero lenAppMotiveFn (.var 0))
        (.app .zero lenAppMotiveFn (consRawBool (.var 2) (.var 1)))) (.univ 0) :=
    HasQTypeM.pi hih_ty_wf hret3_wf
  have hpi1_wf : HasZeroType Γ₁
      (.pi .zero ListBool
        (.pi .zero (.app .zero lenAppMotiveFn (.var 0))
          (.app .zero lenAppMotiveFn (consRawBool (.var 2) (.var 1))))) (.univ 0) :=
    HasQTypeM.pi (HasQTypeM.box HasQTypeM.unitTy) hpi2_wf
  exact HasQTypeM.lam (σ := .zero) (q := .zero) (hRawBool_wf []) hpi1_wf
    (HasQTypeM.lam (σ := .zero) (q := .zero) (HasQTypeM.box HasQTypeM.unitTy) hpi2_wf
      (HasQTypeM.lam (σ := .zero) (q := .zero) hih_ty_wf hret3_wf hbody3))

theorem lenAppProof_typed : HasZeroType [] lenAppProofTerm lenAppSpec := by
  have hM : HasZeroType [] lenAppMotiveFn (.pi .zero ListBool (.univ 0)) :=
    checkZeroType_sound (fuel := 80) (convFuel := 12) rfl
  have hnil : HasZeroType [] lenAppNil (.app .zero lenAppMotiveFn nilBool) :=
    checkZeroType_sound (fuel := 100) (convFuel := 20) rfl
  have hraw := listBoolElim_apply rfl hM hnil lenAppCons_typed
  have hSpec_wf : HasZeroType [] lenAppSpec (.univ 0) :=
    checkZeroType_sound (fuel := 80) (convFuel := 12) rfl
  have hconv : Conv (.pi .zero ListBool (.app .zero lenAppMotiveFn (.var 0))) lenAppSpec := by
    have hb := lenAppMotiveFn_beta (.var 0)
    exact Conv.map (fun h => ParRed.pi (.refl _) h) (by simpa [rename] using hb)
  exact HasQTypeM.conv hraw hSpec_wf hconv

private theorem lenAppProofTerm_closed : scopedBelow 0 lenAppProofTerm = true := rfl

/-- **Unconditional Zero-Cost Ornament Append (`appL2appV_unconditional`)**:
Lifts linear `appListBool : ListBool ⊸ ListBool ⊸ ListBool` to
`VecBool n ⊸ VecBool m ⊸ VecBool (addNat n m)` for arbitrary open `n, m : natTy` in ANY context `Γ`,
discharging `lenAppSpec` internally via `lenAppProofTerm` (ZERO external proof hypotheses!)
with syntactically identical runtime erasure to `appListBool` by `rfl`! -/
def appL2appVUncond (n m : Term) : Term :=
  appL2appV n m lenAppProofTerm

theorem appL2appV_unconditional {Γ : Ctx} {n m : Term}
    (hn : HasZeroType Γ n natTy) (hm : HasZeroType Γ m natTy) :
    HasQType Γ (zeroVec Γ.length) (appL2appVUncond n m)
      (.pi .one (VecBool n)
        (.pi .one (rename (· + 1) (VecBool m))
          (rename (· + 2) (VecBool (.app .one (.app .one addNat n) m))))) ∧
    erase (appL2appVUncond n m) =
      .rLam (.rLam (.rApp (.rApp (erase appListBool) (.rVar 1)) (.rVar 0))) := by
  have hpf : HasZeroType Γ lenAppProofTerm lenAppSpec := by
    have hw := hasQTypeM_weaken_prefix Γ lenAppProof_typed
    rw [rename_closed _ lenAppProofTerm_closed,
      rename_closed _ (show scopedBelow 0 lenAppSpec = true from rfl)] at hw
    simpa [HasZeroType, zeroVec] using hw
  exact appL2appV_typed_and_zero_cost hn hm hpf

/-! ### 2.1 Safe Linear `vuncons` via `indBox` + `eqElim` Large Elimination (Unconditional, Zero `absurd`!) -/

/-- Type-level large elimination `unconsMotive : natTy → U₀`:
maps `0 ↦ Unit` and `succ k ↦ boolTy ⊗^1 VecBool k`. -/
def unconsMotiveStep : Term :=
  let S := Term.sumTy .unitTy natTy
  let L_all := Term.sigma .zero .unitTy
    (.sigma .zero (.eqTy S (.inl .unitTy natTy (.var 0)) (.var 1))
      (.sigma .zero (.eqTy .unitTy .star (.var 1)) .unitTy))
  let R_all := Term.sigma .zero natTy
    (.sigma .zero (.eqTy S (.inr .unitTy natTy (.var 0)) (.var 1)) (.univ 0))
  .lam .zero S
    (.lam .one (.sumTy L_all R_all)
      (.caseSum .one (.univ 0) (rename (· + 1) L_all) (rename (· + 1) R_all) (.var 0)
        .unitTy
        (.letPair .zero .one (.univ 0) (.var 0)
          (.sigma .one boolTy (VecBool (.var 2))))))

def unconsMotive (n : Term) : Term :=
  .indBox ppolyNat .unitTy (.univ 0) unconsMotiveStep n

/-- Repacks one unrolled layer `Unit + (rawBoolTy ⊗^1 ListBool)` back into `ListBool`. -/
def repackRawList (r : Term) : Term :=
  .caseSum .one ListBool .unitTy (.sigma .one rawBoolTy ListBool) r
    (.unitElim ListBool (.var 0) nilBool)
    (.letPair .one .one ListBool (.var 0) (consRawBool (.var 1) (.var 0)))

/-- Linearly unrolls one layer of `ListBool` into `Unit + (rawBoolTy ⊗^1 ListBool)`. -/
def unrollListBool : Term :=
  let Out := Term.sumTy .unitTy (.sigma .one rawBoolTy ListBool)
  let Pair := Term.sigma .one rawBoolTy Out
  let step := Term.lam .one (.sumTy .unitTy Pair)
    (.caseSum .one Out .unitTy Pair (.var 0)
      (.unitElim Out (.var 0) (.inl .unitTy (.sigma .one rawBoolTy ListBool) .star))
      (.letPair .one .one Out (.var 0)
        (.inr .unitTy (.sigma .one rawBoolTy ListBool)
          (.pair .one rawBoolTy ListBool (.var 1) (repackRawList (.var 0))))))
  .lam .one ListBool (foldBox ppolyListBool .unitTy Out step (.var 0))

theorem unrollListBool_typed :
    HasQType [] [] unrollListBool
      (.pi .one ListBool (.sumTy .unitTy (.sigma .one rawBoolTy ListBool))) :=
  checkQType_sound (fuel := 80) (convFuel := 12) rfl

/-- Dependent linear elimination on an unrolled layer `r : Unit + (rawBoolTy ⊗^1 ListBool)` into
`unconsMotive (lenListBool0 @0 (repackRawList r))`:
- `inl ()` returns `.star : Unit ≡ unconsMotive 0`,
- `inr (rb, tl)` returns `(.roll ppolyBool .unitTy rb, l2v tl) : boolTy ⊗^1 VecBool (lenListBool0 @0 tl) ≡ unconsMotive (succ (lenListBool0 @0 tl))`!
Zero `absurd` needed — certified directly by `checkQType_sound rfl`! -/
def unconsUnrolled : Term :=
  let Out := Term.sumTy .unitTy (.sigma .one rawBoolTy ListBool)
  let M := unconsMotive (.app .zero lenListBool0 (repackRawList (.var 0)))
  .lam .one Out
    (.caseSum .one M .unitTy (.sigma .one rawBoolTy ListBool) (.var 0)
      (.unitElim (unconsMotive (.app .zero lenListBool0 (repackRawList (.inl .unitTy (.sigma .one rawBoolTy ListBool) (.var 0)))))
        (.var 0) .star)
      (.letPair .one .one
        (unconsMotive (.app .zero lenListBool0 (repackRawList (.inr .unitTy (.sigma .one rawBoolTy ListBool) (.var 0)))))
        (.var 0)
        (.pair .one boolTy (VecBool (.app .zero lenListBool0 (.var 1)))
          (.roll ppolyBool .unitTy (.var 1)) (.app .one l2v (.var 0)))))

theorem unconsUnrolled_typed :
    HasQType [] [] unconsUnrolled
      (.pi .one (.sumTy .unitTy (.sigma .one rawBoolTy ListBool))
        (unconsMotive (.app .zero lenListBool0 (repackRawList (.var 0))))) :=
  checkQType_sound (fuel := 120) (convFuel := 24) (by decide +kernel)

/-- Safe linear `vuncons : VecBool (succNat n) ⊸ boolTy ⊗^1 VecBool n` via `unconsMotive` + `eqElim`
large elimination (zero `absurd` needed!). -/
def vunconsWithProof (n xs hRepack : Term) : Term :=
  let r := Term.app .one unrollListBool (refineVal xs)
  let rawRes := Term.app .one unconsUnrolled r
  let pfLen := refineProof (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 1) (succNat n))) xs
  let pf1 := Term.eqElim ListBool
    (.eqTy natTy (.app .zero lenListBool0 (rename (· + 1) (repackRawList r)))
      (.app .zero lenListBool0 (.var 0)))
    (.refl (.app .zero lenListBool0 (repackRawList r)))
    (repackRawList r) (refineVal xs) hRepack
  let pf2 := Term.eqElim natTy
    (.eqTy natTy (.app .zero lenListBool0 (rename (· + 1) (repackRawList r))) (.var 0))
    pf1 (.app .zero lenListBool0 (refineVal xs)) (succNat n) pfLen
  .eqElim natTy (unconsMotive (.var 0)) rawRes
    (.app .zero lenListBool0 (repackRawList r)) (succNat n) pf2

theorem unconsMotive_wf {Γ : Ctx} {n : Term} (hn : HasZeroType Γ n natTy) :
    HasZeroType Γ (unconsMotive n) (.univ 0) := by
  have hstep_cl : scopedBelow 0 unconsMotiveStep = true := rfl
  have hstep0 : HasZeroType [] unconsMotiveStep (indBoxStepTy ppolyNat .unitTy (.univ 0)) :=
    checkZeroType_sound (fuel := 100) (convFuel := 16) rfl
  have hstep : HasZeroType Γ unconsMotiveStep (indBoxStepTy ppolyNat .unitTy (.univ 0)) := by
    have hw := hasQTypeM_weaken_prefix Γ hstep0
    simpa [HasZeroType, zeroVec, rename_closed _ hstep_cl,
      rename_closed _ (show scopedBelow 0 (indBoxStepTy ppolyNat .unitTy (.univ 0)) = true from rfl)] using hw
  have hi := HasQTypeM.indBox (σ := .zero) (γ_s := zeroVec Γ.length) (zeroVec_length Γ.length)
    HasQTypeM.unitTy (HasQTypeM.univ 0) (by simpa [Mode.toGrade, Grade.mul, scaleVec_zero] using hstep) hn
  simpa [unconsMotive, HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero,
    addVec_zeroVec, subst0, psubst] using hi

private theorem conv_psubst {t₁ t₂ : Term} (h : Conv t₁ t₂) (σ : Nat → Term) :
    Conv (psubst σ t₁) (psubst σ t₂) := by
  induction h with
  | refl _ => exact .refl _
  | par h => exact .par (ParRed.psubst (fun _ => ParRed.refl _) h)
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem unconsMotive_succ_conv (n : Term) :
    Conv (unconsMotive (succNat n)) (.sigma .one boolTy (VecBool (rename (· + 1) n))) := by
  have hopen : Conv (unconsMotive (succNat (.var 0))) (.sigma .one boolTy (VecBool (.var 1))) :=
    conv_of_cdIter (j := 16) (k := 16) rfl
  have hsub := conv_psubst hopen (consSub n varSub)
  have h1 : psubst (consSub n varSub) (unconsMotive (succNat (.var 0))) = unconsMotive (succNat n) := by
    simp [unconsMotive, succNat, psubst, psubst_closed _ (show scopedBelow 0 unconsMotiveStep = true from rfl)]
  have h2 : psubst (consSub n varSub) (.sigma .one boolTy (VecBool (.var 1))) =
      .sigma .one boolTy (VecBool (rename (· + 1) n)) := by
    simp only [VecBool, psubst, psubst_Refined, psubst_closed _ lenListBool0_closed,
      liftSub, consSub, rename, rename_rename]
  rw [h1, h2] at hsub
  exact hsub

theorem repackRawList_typed {Γ : Ctx} {r : Term}
    (hr : HasZeroType Γ r (.sumTy .unitTy (.sigma .one rawBoolTy ListBool))) :
    HasZeroType Γ (repackRawList r) ListBool := by
  have hfn0 : HasZeroType [] (.lam .one (.sumTy .unitTy (.sigma .one rawBoolTy ListBool)) (repackRawList (.var 0)))
      (.pi .one (.sumTy .unitTy (.sigma .one rawBoolTy ListBool)) ListBool) :=
    checkZeroType_sound (fuel := 60) (convFuel := 10) rfl
  have hfn_cl : scopedBelow 0 (.lam .one (.sumTy .unitTy (.sigma .one rawBoolTy ListBool)) (repackRawList (.var 0))) = true := rfl
  have hfn : HasZeroType Γ (.lam .one (.sumTy .unitTy (.sigma .one rawBoolTy ListBool)) (repackRawList (.var 0)))
      (.pi .one (.sumTy .unitTy (.sigma .one rawBoolTy ListBool)) ListBool) := by
    have hw := hasQTypeM_weaken_prefix Γ hfn0
    rw [rename_closed _ hfn_cl] at hw
    simpa [HasZeroType, zeroVec, rename] using hw
  have ha := HasQTypeM.app (σ := .zero) hfn hr
  have hstep : Step (.app .one (.lam .one (.sumTy .unitTy (.sigma .one rawBoolTy ListBool)) (repackRawList (.var 0))) r)
      (repackRawList r) := by
    have hb : Step (.app .one (.lam .one (.sumTy .unitTy (.sigma .one rawBoolTy ListBool)) (repackRawList (.var 0))) r)
        (subst0 r (repackRawList (.var 0))) := Step.appBeta
    simpa [repackRawList, consRawBool, subst0, psubst, liftSub, consSub, rename,
      psubst_closed _ (show scopedBelow 0 nilBool = true from rfl)] using hb
  simpa [HasZeroType, zeroVec, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero,
    zeroVec_length, addVec_zeroVec, subst0, psubst] using subject_reductionM ha hstep

/-- **Safe Linear `vuncons` Typing Theorem (`vunconsWithProof_typed`, Zero `absurd`!)**:
For ANY closed `n : natTy`, `xs :^1 VecBool (succNat n)`, and erased roundtrip witness
`hRepack :^0 Eq ListBool (repackRawList (unrollListBool xs.base)) xs.base`,
`vunconsWithProof n xs hRepack` has type `boolTy ⊗^1 VecBool n`! -/
theorem vunconsWithProof_typed {n xs hRepack : Term}
    (hn : HasZeroType [] n natTy)
    (hxs : HasQType [] [] xs (VecBool (succNat n)))
    (hRep : HasZeroType [] hRepack
      (.eqTy ListBool (repackRawList (.app .one unrollListBool (refineVal xs))) (refineVal xs))) :
    HasQType [] [] (vunconsWithProof n xs hRepack) (.sigma .one boolTy (VecBool (rename (· + 1) n))) := by
  let r := Term.app .one unrollListBool (refineVal xs)
  have hxs_val : HasQType [] [] (refineVal xs) ListBool := refineVal_typed hxs
  have hr : HasQType [] [] r (.sumTy .unitTy (.sigma .one rawBoolTy ListBool)) := by
    simpa [r, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0, psubst] using
      HasQTypeM.app unrollListBool_typed hxs_val
  have hraw : HasQType [] [] (.app .one unconsUnrolled r)
      (unconsMotive (.app .zero lenListBool0 (repackRawList r))) := by
    have ha := HasQTypeM.app unconsUnrolled_typed hr
    have hsub : subst0 r (unconsMotive (.app .zero lenListBool0 (repackRawList (.var 0)))) =
        unconsMotive (.app .zero lenListBool0 (repackRawList r)) := by
      simp [unconsMotive, repackRawList, consRawBool, subst0, psubst, liftSub, consSub, rename,
        psubst_closed _ (show scopedBelow 0 unconsMotiveStep = true from rfl),
        psubst_closed _ lenListBool0_closed,
        psubst_closed _ (show scopedBelow 0 nilBool = true from rfl)]
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, hsub] using ha
  have hlen_fn : ∀ Δ, HasZeroType Δ lenListBool0 (.pi .zero ListBool natTy) := fun Δ => by
    simpa [HasZeroType, zeroVec, rename_closed _ lenListBool0_closed, rename] using
      hasQTypeM_weaken_prefix Δ lenListBool0_typed
  have hrepack_wf : HasZeroType [] (repackRawList r) ListBool :=
    repackRawList_typed (demote_to_zero hr)
  have hlen_rep : HasZeroType [] (.app .zero lenListBool0 (repackRawList r)) natTy := by
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0, psubst] using
      HasQTypeM.app (σ := .zero) (hlen_fn []) hrepack_wf
  have hlen_xs : HasZeroType [] (.app .zero lenListBool0 (refineVal xs)) natTy := by
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0, psubst] using
      HasQTypeM.app (σ := .zero) (hlen_fn []) (demote_to_zero hxs_val)
  have hsucc_n : HasZeroType [] (succNat n) natTy :=
    HasQTypeM.roll (P := ppolyNat) HasQTypeM.unitTy (HasQTypeM.inr HasQTypeM.unitTy HasQTypeM.natTy_wf hn)
  have hPxs_wf : HasZeroType [ListBool]
      (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 1) (succNat n))) (.univ 0) := by
    have hl0 : HasZeroType [ListBool] (.app .zero lenListBool0 (.var 0)) natTy := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hlen_fn [ListBool]) (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy))
    exact HasQTypeM.eqTy HasQTypeM.natTy_wf hl0 (by simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 hsucc_n)
  have hpfLen : HasZeroType []
      (refineProof (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 1) (succNat n))) xs)
      (.eqTy natTy (.app .zero lenListBool0 (refineVal xs)) (succNat n)) := by
    have h := refineProof_typed hPxs_wf hxs
    simpa [subst0, psubst, consSub, psubst_closed _ lenListBool0_closed, psubst_consSub_rename1] using h
  have hC1_wf : HasZeroType [ListBool]
      (.eqTy natTy (.app .zero lenListBool0 (rename (· + 1) (repackRawList r)))
        (.app .zero lenListBool0 (.var 0))) (.univ 0) := by
    have hl1 : HasZeroType [ListBool] (.app .zero lenListBool0 (rename (· + 1) (repackRawList r))) natTy := by
      simpa [HasZeroType, zeroVec, rename, rename_closed _ lenListBool0_closed] using hasQTypeM_weaken0 (W := ListBool) hlen_rep
    have hl2 : HasZeroType [ListBool] (.app .zero lenListBool0 (.var 0)) natTy := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hlen_fn [ListBool]) (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy))
    exact HasQTypeM.eqTy HasQTypeM.natTy_wf hl1 hl2
  let pf1Term := Term.eqElim ListBool
    (.eqTy natTy (.app .zero lenListBool0 (rename (· + 1) (repackRawList r)))
      (.app .zero lenListBool0 (.var 0)))
    (.refl (.app .zero lenListBool0 (repackRawList r)))
    (repackRawList r) (refineVal xs) hRepack
  have hpf1 : HasZeroType [] pf1Term
      (.eqTy natTy (.app .zero lenListBool0 (repackRawList r)) (.app .zero lenListBool0 (refineVal xs))) := by
    have he := HasQTypeM.eqElim (σ := .zero) (HasQTypeM.box HasQTypeM.unitTy) hC1_wf
      (by simpa [HasZeroType, zeroVec, subst0, psubst, consSub, psubst_closed _ lenListBool0_closed,
        psubst_consSub_rename1] using HasQTypeM.refl HasQTypeM.natTy_wf hlen_rep)
      hrepack_wf (demote_to_zero hxs_val) hRep
    simpa [pf1Term, HasZeroType, zeroVec, subst0, psubst, consSub, psubst_closed _ lenListBool0_closed,
      psubst_consSub_rename1] using he
  have hC2_wf : HasZeroType [natTy]
      (.eqTy natTy (.app .zero lenListBool0 (rename (· + 1) (repackRawList r))) (.var 0)) (.univ 0) := by
    have hl1 : HasZeroType [natTy] (.app .zero lenListBool0 (rename (· + 1) (repackRawList r))) natTy := by
      simpa [HasZeroType, zeroVec, rename, rename_closed _ lenListBool0_closed] using hasQTypeM_weaken0 (W := natTy) hlen_rep
    exact HasQTypeM.eqTy HasQTypeM.natTy_wf hl1 (HasZeroType.varAt rfl rfl HasQTypeM.natTy_wf)
  have hpf2 : HasZeroType []
      (.eqElim natTy
        (.eqTy natTy (.app .zero lenListBool0 (rename (· + 1) (repackRawList r))) (.var 0))
        pf1Term (.app .zero lenListBool0 (refineVal xs)) (succNat n)
        (refineProof (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 1) (succNat n))) xs))
      (.eqTy natTy (.app .zero lenListBool0 (repackRawList r)) (succNat n)) := by
    have he := HasQTypeM.eqElim (σ := .zero) HasQTypeM.natTy_wf hC2_wf
      (by simpa [HasZeroType, zeroVec, subst0, psubst, consSub, psubst_closed _ lenListBool0_closed,
        psubst_consSub_rename1] using hpf1)
      hlen_xs hsucc_n hpfLen
    simpa [HasZeroType, zeroVec, subst0, psubst, consSub, psubst_closed _ lenListBool0_closed,
      psubst_consSub_rename1] using he
  have hM_wf : HasZeroType [natTy] (unconsMotive (.var 0)) (.univ 0) :=
    unconsMotive_wf (HasZeroType.varAt rfl rfl HasQTypeM.natTy_wf)
  have hfinal := HasQTypeM.eqElim (σ := .one) HasQTypeM.natTy_wf hM_wf
    (by simpa [unconsMotive, subst0, psubst, consSub,
      psubst_closed _ (show scopedBelow 0 unconsMotiveStep = true from rfl)] using hraw)
    hlen_rep hsucc_n hpf2
  have hfinal' : HasQType [] [] (vunconsWithProof n xs hRepack) (unconsMotive (succNat n)) := by
    simpa [vunconsWithProof, r, unconsMotive, subst0, psubst, consSub,
      psubst_closed _ (show scopedBelow 0 unconsMotiveStep = true from rfl)] using hfinal
  have hOut_wf : HasZeroType [] (.sigma .one boolTy (VecBool (rename (· + 1) n))) (.univ 0) :=
    HasQTypeM.sigma HasQTypeM.boolTy_wf (VecBool_wf (by
      simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := boolTy) hn))
  exact HasQTypeM.conv hfinal' hOut_wf (unconsMotive_succ_conv n)

/-- **Internal Proof of `ListBool` `repack ∘ unroll = id` Inside `λ_GDS`**:
Proves `∀ (xs :^0 ListBool), Eq ListBool (repackRawList (unrollListBool xs)) xs` directly via
`indBox polyListBool` (0 external hypotheses!). -/
def repackUnrollSpec : Term :=
  .pi .zero ListBool (.eqTy ListBool (repackRawList (.app .one unrollListBool (.var 0))) (.var 0))

def repackUnrollMotiveFn : Term :=
  .lam .zero ListBool (.eqTy ListBool (repackRawList (.app .one unrollListBool (.var 0))) (.var 0))

def repackUnrollNil : Term :=
  .refl nilBool

def repackUnrollCons : Term :=
  let branch (tag : Term → Term) :=
    let r0 := repackRawList (.app .one unrollListBool (.var 2))
    Term.unitElim (.app .zero repackUnrollMotiveFn (consRawBool (tag (.var 0)) (.var 3))) (.var 0)
      (.eqElim ListBool
        (.eqTy ListBool (consRawBool (tag .star) (rename (· + 1) r0)) (consRawBool (tag .star) (.var 0)))
        (.refl (consRawBool (tag .star) r0)) r0 (.var 2) (.var 1))
  .lam .zero rawBoolTy
    (.lam .zero ListBool
      (.lam .zero (.app .zero repackUnrollMotiveFn (.var 0))
        (.caseSum .one (.app .zero repackUnrollMotiveFn (consRawBool (.var 0) (.var 2)))
          .unitTy .unitTy (.var 2)
          (branch (fun u => .inl .unitTy .unitTy u))
          (branch (fun u => .inr .unitTy .unitTy u)))))

def repackUnrollProofTerm : Term :=
  .app .zero (.app .zero (.app .zero listBoolElim repackUnrollMotiveFn) repackUnrollNil) repackUnrollCons

private theorem repackUnroll_cons_inl_conv (tl : Term) :
    Conv (repackRawList (.app .one unrollListBool (consRawBool (.inl .unitTy .unitTy .star) tl)))
      (consRawBool (.inl .unitTy .unitTy .star) (repackRawList (.app .one unrollListBool tl))) := by
  have hopen : Conv (repackRawList (.app .one unrollListBool (consRawBool (.inl .unitTy .unitTy .star) (.var 0))))
      (consRawBool (.inl .unitTy .unitTy .star) (repackRawList (.app .one unrollListBool (.var 0)))) :=
    conv_of_cdIter (j := 20) (k := 20) rfl
  have hsub := Conv.psubst_right (σ := consSub tl varSub) hopen
  simpa [repackRawList, consRawBool, psubst, consSub, liftSub, rename,
    psubst_closed _ (show scopedBelow 0 unrollListBool = true from rfl),
    psubst_closed _ (show scopedBelow 0 nilBool = true from rfl)] using hsub

private theorem repackUnroll_cons_inr_conv (tl : Term) :
    Conv (repackRawList (.app .one unrollListBool (consRawBool (.inr .unitTy .unitTy .star) tl)))
      (consRawBool (.inr .unitTy .unitTy .star) (repackRawList (.app .one unrollListBool tl))) := by
  have hopen : Conv (repackRawList (.app .one unrollListBool (consRawBool (.inr .unitTy .unitTy .star) (.var 0))))
      (consRawBool (.inr .unitTy .unitTy .star) (repackRawList (.app .one unrollListBool (.var 0)))) :=
    conv_of_cdIter (j := 20) (k := 20) rfl
  have hsub := Conv.psubst_right (σ := consSub tl varSub) hopen
  simpa [repackRawList, consRawBool, psubst, consSub, liftSub, rename,
    psubst_closed _ (show scopedBelow 0 unrollListBool = true from rfl),
    psubst_closed _ (show scopedBelow 0 nilBool = true from rfl)] using hsub

private theorem repackUnrollMotiveFn_beta (xs : Term) :
    Conv (.app .zero repackUnrollMotiveFn xs)
      (.eqTy ListBool (repackRawList (.app .one unrollListBool xs)) xs) := by
  have hopen : Conv (.app .zero repackUnrollMotiveFn (.var 0))
      (.eqTy ListBool (repackRawList (.app .one unrollListBool (.var 0))) (.var 0)) :=
    conv_of_cdIter (j := 2) (k := 2) rfl
  have hsub := Conv.psubst_right (σ := consSub xs varSub) hopen
  simpa [repackRawList, consRawBool, psubst, consSub, liftSub, rename,
    psubst_closed _ (show scopedBelow 0 repackUnrollMotiveFn = true from rfl),
    psubst_closed _ (show scopedBelow 0 unrollListBool = true from rfl),
    psubst_closed _ (show scopedBelow 0 nilBool = true from rfl)] using hsub

private theorem repackUnrollCons_typed :
    HasZeroType [] repackUnrollCons
      (.pi .zero rawBoolTy
        (.pi .zero ListBool
          (.pi .zero (.app .zero repackUnrollMotiveFn (.var 0))
            (.app .zero repackUnrollMotiveFn (consRawBool (.var 2) (.var 1)))))) := by
  have hM0 : HasZeroType [] repackUnrollMotiveFn (.pi .zero ListBool (.univ 0)) :=
    checkZeroType_sound (fuel := 80) (convFuel := 12) rfl
  have hM_cl : scopedBelow 0 repackUnrollMotiveFn = true := rfl
  have hM_wk : ∀ Δ, HasZeroType Δ repackUnrollMotiveFn (.pi .zero ListBool (.univ 0)) := fun Δ => by
    simpa [HasZeroType, zeroVec, rename_closed _ hM_cl, rename] using hasQTypeM_weaken_prefix Δ hM0
  have hunroll_wk : ∀ Δ, HasZeroType Δ unrollListBool
      (.pi .one ListBool (.sumTy .unitTy (.sigma .one rawBoolTy ListBool))) := fun Δ => by
    simpa [HasZeroType, zeroVec, rename_closed _ (show scopedBelow 0 unrollListBool = true from rfl), rename] using
      hasQTypeM_weaken_prefix Δ (demote_to_zero unrollListBool_typed)
  have hRawBool_wf : ∀ Δ, HasZeroType Δ rawBoolTy (.univ 0) := fun _ =>
    HasQTypeM.sumTy HasQTypeM.unitTy HasQTypeM.unitTy
  let Γ₂ : Ctx := [ListBool, rawBoolTy]
  let Γ₃ : Ctx := [.app .zero repackUnrollMotiveFn (.var 0), ListBool, rawBoolTy]
  let Γ₄ : Ctx := .unitTy :: Γ₃
  have hih_ty_wf : HasZeroType Γ₂ (.app .zero repackUnrollMotiveFn (.var 0)) (.univ 0) := by
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
      HasQTypeM.app (σ := .zero) (hM_wk Γ₂) (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy))
  have hrb3 : HasZeroType Γ₃ (.var 2) rawBoolTy := HasZeroType.varAt rfl rfl (hRawBool_wf Γ₃)
  have htl3 : HasZeroType Γ₃ (.var 1) ListBool := HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
  have hcons3 : HasZeroType Γ₃ (consRawBool (.var 2) (.var 1)) ListBool :=
    HasQTypeM.roll (P := ppolyListBool) HasQTypeM.unitTy
      (HasQTypeM.inr HasQTypeM.unitTy (HasQTypeM.sigma (hRawBool_wf Γ₃) (HasQTypeM.box HasQTypeM.unitTy))
        (HasQTypeM.pair (σ := .zero) (hRawBool_wf Γ₃) (HasQTypeM.box HasQTypeM.unitTy) hrb3 htl3))
  have hret3_wf : HasZeroType Γ₃ (.app .zero repackUnrollMotiveFn (consRawBool (.var 2) (.var 1))) (.univ 0) := by
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
      HasQTypeM.app (σ := .zero) (hM_wk Γ₃) hcons3
  -- Sum motive `C_sum := .app .zero repackUnrollMotiveFn (consRawBool (.var 0) (.var 2))` in `rawBoolTy :: Γ₃`
  have hCsum_wf : HasZeroType (rawBoolTy :: Γ₃)
      (.app .zero repackUnrollMotiveFn (consRawBool (.var 0) (.var 2))) (.univ 0) := by
    let Δ := rawBoolTy :: Γ₃
    have hc : HasZeroType Δ (consRawBool (.var 0) (.var 2)) ListBool :=
      HasQTypeM.roll (P := ppolyListBool) HasQTypeM.unitTy
        (HasQTypeM.inr HasQTypeM.unitTy (HasQTypeM.sigma (hRawBool_wf Δ) (HasQTypeM.box HasQTypeM.unitTy))
          (HasQTypeM.pair (σ := .zero) (hRawBool_wf Δ) (HasQTypeM.box HasQTypeM.unitTy)
            (HasZeroType.varAt rfl rfl (hRawBool_wf Δ))
            (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy))))
    simpa [Δ, HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
      HasQTypeM.app (σ := .zero) (hM_wk Δ) hc
  -- Helper typing either `inl` or `inr` branch in `Γ₄ = .unitTy :: Γ₃`:
  have hbranch : ∀ (tag : Term → Term)
      (htag_wf : ∀ Δ u, HasZeroType Δ u .unitTy → HasZeroType Δ (tag u) rawBoolTy)
      (htag_psub : ∀ σ u, psubst σ (tag u) = tag (psubst σ u))
      (htag_star : Conv (repackRawList (.app .one unrollListBool (consRawBool (tag .star) (.var 2))))
        (consRawBool (tag .star) (repackRawList (.app .one unrollListBool (.var 2))))),
      let r0 := repackRawList (.app .one unrollListBool (.var 2))
      HasZeroType Γ₄
        (.unitElim (.app .zero repackUnrollMotiveFn (consRawBool (tag (.var 0)) (.var 3))) (.var 0)
          (.eqElim ListBool
            (.eqTy ListBool (consRawBool (tag .star) (rename (· + 1) r0)) (consRawBool (tag .star) (.var 0)))
            (.refl (consRawBool (tag .star) r0)) r0 (.var 2) (.var 1)))
        (.app .zero repackUnrollMotiveFn (consRawBool (tag (.var 0)) (.var 2))) := by
    intro tag htag_wf htag_psub htag_star r0
    have hu4 : HasZeroType Γ₄ (.var 0) .unitTy := HasZeroType.varAt rfl rfl HasQTypeM.unitTy
    have htl4 : HasZeroType Γ₄ (.var 2) ListBool := HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
    have hr0_4 : HasZeroType Γ₄ r0 ListBool :=
      repackRawList_typed (by
        simpa [r0, HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
          HasQTypeM.app (σ := .zero) (hunroll_wk Γ₄) htl4)
    have hih4_raw : HasZeroType Γ₄ (.var 1) (.app .zero repackUnrollMotiveFn (.var 2)) := by
      have hwf : HasZeroType Γ₄ (.app .zero repackUnrollMotiveFn (.var 2)) (.univ 0) := by
        simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
          HasQTypeM.app (σ := .zero) (hM_wk Γ₄) htl4
      exact HasZeroType.varAt (Γ := Γ₄) (i := 1) (A₀ := .app .zero repackUnrollMotiveFn (.var 0))
        (A := .app .zero repackUnrollMotiveFn (.var 2)) rfl (by simp [rename, rename_closed _ hM_cl]) hwf
    have hih4_eq : HasZeroType Γ₄ (.var 1) (.eqTy ListBool r0 (.var 2)) :=
      HasQTypeM.conv hih4_raw (HasQTypeM.eqTy (HasQTypeM.box HasQTypeM.unitTy) hr0_4 htl4)
        (repackUnrollMotiveFn_beta (.var 2))
    have hCu_wf : HasZeroType (.unitTy :: Γ₄)
        (.app .zero repackUnrollMotiveFn (consRawBool (tag (.var 0)) (.var 3))) (.univ 0) := by
      let Δ := .unitTy :: Γ₄
      have hc : HasZeroType Δ (consRawBool (tag (.var 0)) (.var 3)) ListBool :=
        HasQTypeM.roll (P := ppolyListBool) HasQTypeM.unitTy
          (HasQTypeM.inr HasQTypeM.unitTy (HasQTypeM.sigma (hRawBool_wf Δ) (HasQTypeM.box HasQTypeM.unitTy))
            (HasQTypeM.pair (σ := .zero) (hRawBool_wf Δ) (HasQTypeM.box HasQTypeM.unitTy)
              (htag_wf Δ (.var 0) (HasZeroType.varAt rfl rfl HasQTypeM.unitTy))
              (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy))))
      simpa [Δ, HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hM_wk Δ) hc
    have hCeq_wf : HasZeroType (ListBool :: Γ₄)
        (.eqTy ListBool (consRawBool (tag .star) (rename (· + 1) r0)) (consRawBool (tag .star) (.var 0))) (.univ 0) := by
      let Δ := ListBool :: Γ₄
      have hr0_5 : HasZeroType Δ (rename (· + 1) r0) ListBool := by
        simpa [Δ, HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := ListBool) hr0_4
      have hL : HasZeroType Δ (consRawBool (tag .star) (rename (· + 1) r0)) ListBool :=
        HasQTypeM.roll (P := ppolyListBool) HasQTypeM.unitTy
          (HasQTypeM.inr HasQTypeM.unitTy (HasQTypeM.sigma (hRawBool_wf Δ) (HasQTypeM.box HasQTypeM.unitTy))
            (HasQTypeM.pair (σ := .zero) (hRawBool_wf Δ) (HasQTypeM.box HasQTypeM.unitTy) (htag_wf Δ .star HasQTypeM.star) hr0_5))
      have hR : HasZeroType Δ (consRawBool (tag .star) (.var 0)) ListBool :=
        HasQTypeM.roll (P := ppolyListBool) HasQTypeM.unitTy
          (HasQTypeM.inr HasQTypeM.unitTy (HasQTypeM.sigma (hRawBool_wf Δ) (HasQTypeM.box HasQTypeM.unitTy))
            (HasQTypeM.pair (σ := .zero) (hRawBool_wf Δ) (HasQTypeM.box HasQTypeM.unitTy) (htag_wf Δ .star HasQTypeM.star)
              (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy))))
      exact HasQTypeM.eqTy (HasQTypeM.box HasQTypeM.unitTy) hL hR
    have hcons_r0 : HasZeroType Γ₄ (consRawBool (tag .star) r0) ListBool :=
      HasQTypeM.roll (P := ppolyListBool) HasQTypeM.unitTy
        (HasQTypeM.inr HasQTypeM.unitTy (HasQTypeM.sigma (hRawBool_wf Γ₄) (HasQTypeM.box HasQTypeM.unitTy))
          (HasQTypeM.pair (σ := .zero) (hRawBool_wf Γ₄) (HasQTypeM.box HasQTypeM.unitTy) (htag_wf Γ₄ .star HasQTypeM.star) hr0_4))
    have hcons_tl : HasZeroType Γ₄ (consRawBool (tag .star) (.var 2)) ListBool :=
      HasQTypeM.roll (P := ppolyListBool) HasQTypeM.unitTy
        (HasQTypeM.inr HasQTypeM.unitTy (HasQTypeM.sigma (hRawBool_wf Γ₄) (HasQTypeM.box HasQTypeM.unitTy))
          (HasQTypeM.pair (σ := .zero) (hRawBool_wf Γ₄) (HasQTypeM.box HasQTypeM.unitTy) (htag_wf Γ₄ .star HasQTypeM.star) htl4))
    have hret_star_wf : HasZeroType Γ₄ (.app .zero repackUnrollMotiveFn (consRawBool (tag .star) (.var 2))) (.univ 0) := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hM_wk Γ₄) hcons_tl
    have heq : HasZeroType Γ₄
        (.eqElim ListBool
          (.eqTy ListBool (consRawBool (tag .star) (rename (· + 1) r0)) (consRawBool (tag .star) (.var 0)))
          (.refl (consRawBool (tag .star) r0)) r0 (.var 2) (.var 1))
        (.eqTy ListBool (consRawBool (tag .star) r0) (consRawBool (tag .star) (.var 2))) := by
      have he := HasQTypeM.eqElim (σ := .zero) (HasQTypeM.box HasQTypeM.unitTy) hCeq_wf
        (by simpa [HasZeroType, zeroVec, consRawBool, subst0, psubst, htag_psub, consSub, psubst_consSub_rename1] using
          HasQTypeM.refl (HasQTypeM.box HasQTypeM.unitTy) hcons_r0)
        hr0_4 htl4 hih4_eq
      simpa [HasZeroType, zeroVec, consRawBool, subst0, psubst, htag_psub, consSub, psubst_consSub_rename1] using he
    have heq' : HasZeroType Γ₄
        (.eqElim ListBool
          (.eqTy ListBool (consRawBool (tag .star) (rename (· + 1) r0)) (consRawBool (tag .star) (.var 0)))
          (.refl (consRawBool (tag .star) r0)) r0 (.var 2) (.var 1))
        (.app .zero repackUnrollMotiveFn (consRawBool (tag .star) (.var 2))) :=
      HasQTypeM.conv heq hret_star_wf
        ((conv_eqTy htag_star.symm (.refl _)).trans (repackUnrollMotiveFn_beta (consRawBool (tag .star) (.var 2))).symm)
    have hue := HasQTypeM.unitElim (σ := .zero) hCu_wf hu4
      (by simpa [HasZeroType, zeroVec, consRawBool, subst0, psubst, htag_psub, consSub,
        psubst_closed _ hM_cl] using heq')
    simpa [HasZeroType, zeroVec, consRawBool, subst0, psubst, htag_psub, consSub,
      psubst_closed _ hM_cl, addVec_zeroVec] using hue
  have hbrL := hbranch (fun u => .inl .unitTy .unitTy u)
    (fun _ _ hu => HasQTypeM.inl HasQTypeM.unitTy HasQTypeM.unitTy hu)
    (fun _ _ => rfl) (repackUnroll_cons_inl_conv (.var 2))
  have hbrR := hbranch (fun u => .inr .unitTy .unitTy u)
    (fun _ _ hu => HasQTypeM.inr HasQTypeM.unitTy HasQTypeM.unitTy hu)
    (fun _ _ => rfl) (repackUnroll_cons_inr_conv (.var 2))
  have hbody3 : HasZeroType Γ₃
      (.caseSum .one (.app .zero repackUnrollMotiveFn (consRawBool (.var 0) (.var 2)))
        .unitTy .unitTy (.var 2)
        (.unitElim (.app .zero repackUnrollMotiveFn (consRawBool (.inl .unitTy .unitTy (.var 0)) (.var 3))) (.var 0)
          (.eqElim ListBool
            (.eqTy ListBool (consRawBool (.inl .unitTy .unitTy .star) (rename (· + 1) (repackRawList (.app .one unrollListBool (.var 2)))))
              (consRawBool (.inl .unitTy .unitTy .star) (.var 0)))
            (.refl (consRawBool (.inl .unitTy .unitTy .star) (repackRawList (.app .one unrollListBool (.var 2)))))
            (repackRawList (.app .one unrollListBool (.var 2))) (.var 2) (.var 1)))
        (.unitElim (.app .zero repackUnrollMotiveFn (consRawBool (.inr .unitTy .unitTy (.var 0)) (.var 3))) (.var 0)
          (.eqElim ListBool
            (.eqTy ListBool (consRawBool (.inr .unitTy .unitTy .star) (rename (· + 1) (repackRawList (.app .one unrollListBool (.var 2)))))
              (consRawBool (.inr .unitTy .unitTy .star) (.var 0)))
            (.refl (consRawBool (.inr .unitTy .unitTy .star) (repackRawList (.app .one unrollListBool (.var 2)))))
            (repackRawList (.app .one unrollListBool (.var 2))) (.var 2) (.var 1))))
      (.app .zero repackUnrollMotiveFn (consRawBool (.var 2) (.var 1))) := by
    have hcs := HasQTypeM.caseSum (σ := .zero) (r := .one) (by decide)
      HasQTypeM.unitTy HasQTypeM.unitTy hCsum_wf hrb3
      (by simpa [Γ₄, HasZeroType, zeroVec, Mode.toGrade, Grade.mul, inlMotive, consRawBool,
        rawBoolTy, ListBool, psubst, consSub, rename, psubst_closed _ hM_cl] using hbrL)
      (by simpa [Γ₄, HasZeroType, zeroVec, Mode.toGrade, Grade.mul, inrMotive, consRawBool,
        rawBoolTy, ListBool, psubst, consSub, rename, psubst_closed _ hM_cl] using hbrR)
    simpa [HasZeroType, zeroVec, Mode.toGrade, Grade.mul, scaleVec_zero, addVec_zeroVec,
      subst0, psubst, consSub, consRawBool, psubst_closed _ hM_cl] using hcs
  have hpi2_wf : HasZeroType Γ₂
      (.pi .zero (.app .zero repackUnrollMotiveFn (.var 0))
        (.app .zero repackUnrollMotiveFn (consRawBool (.var 2) (.var 1)))) (.univ 0) :=
    HasQTypeM.pi hih_ty_wf hret3_wf
  have hpi1_wf : HasZeroType [rawBoolTy]
      (.pi .zero ListBool
        (.pi .zero (.app .zero repackUnrollMotiveFn (.var 0))
          (.app .zero repackUnrollMotiveFn (consRawBool (.var 2) (.var 1))))) (.univ 0) :=
    HasQTypeM.pi (HasQTypeM.box HasQTypeM.unitTy) hpi2_wf
  exact HasQTypeM.lam (σ := .zero) (q := .zero) (hRawBool_wf []) hpi1_wf
    (HasQTypeM.lam (σ := .zero) (q := .zero) (HasQTypeM.box HasQTypeM.unitTy) hpi2_wf
      (HasQTypeM.lam (σ := .zero) (q := .zero) hih_ty_wf hret3_wf hbody3))

theorem repackUnrollProof_typed : HasZeroType [] repackUnrollProofTerm repackUnrollSpec := by
  have hM : HasZeroType [] repackUnrollMotiveFn (.pi .zero ListBool (.univ 0)) :=
    checkZeroType_sound (fuel := 80) (convFuel := 12) rfl
  have hnil : HasZeroType [] repackUnrollNil (.app .zero repackUnrollMotiveFn nilBool) :=
    checkZeroType_sound (fuel := 100) (convFuel := 20) rfl
  have hraw := listBoolElim_apply rfl hM hnil repackUnrollCons_typed
  have hSpec_wf : HasZeroType [] repackUnrollSpec (.univ 0) :=
    checkZeroType_sound (fuel := 80) (convFuel := 12) rfl
  have hconv : Conv (.pi .zero ListBool (.app .zero repackUnrollMotiveFn (.var 0))) repackUnrollSpec :=
    Conv.map (fun h => ParRed.pi (.refl _) h) (repackUnrollMotiveFn_beta (.var 0))
  exact HasQTypeM.conv hraw hSpec_wf hconv

private theorem repackUnrollProofTerm_closed : scopedBelow 0 repackUnrollProofTerm = true := rfl

/-- **Unconditional Safe Linear `vuncons` (`VecBool (succNat n) ⊸ boolTy ⊗^1 VecBool n`)**:
Discharges the `repack ∘ unroll = id` η-law internally via `repackUnrollProofTerm` — zero external
hypotheses, works for ANY length `n : natTy`! -/
def vuncons (n : Term) : Term :=
  .lam .one (VecBool (succNat n))
    (vunconsWithProof (rename (· + 1) n) (.var 0)
      (.app .zero repackUnrollProofTerm (refineVal (.var 0))))

theorem vuncons_typed {n : Term} (hn : HasZeroType [] n natTy) :
    HasQType [] [] (vuncons n)
      (.pi .one (VecBool (succNat n)) (.sigma .one boolTy (VecBool (rename (· + 2) n)))) := by
  let Vsn := VecBool (succNat n)
  have hsn : HasZeroType [] (succNat n) natTy :=
    HasQTypeM.roll (P := ppolyNat) HasQTypeM.unitTy (HasQTypeM.inr HasQTypeM.unitTy HasQTypeM.natTy_wf hn)
  have hVsn_wf : HasZeroType [] Vsn (.univ 0) := VecBool_wf hsn
  have hOut_wf : HasZeroType [Vsn] (.sigma .one boolTy (VecBool (rename (· + 2) n))) (.univ 0) :=
    HasQTypeM.sigma HasQTypeM.boolTy_wf
      (VecBool_wf (by
        simpa [HasZeroType, zeroVec, rename_rename, Nat.add_assoc, rename] using
          weakenZ1 boolTy (weakenZ1 Vsn hn)))
  -- Type body in `[Vsn]` at usage `[.one]`:
  have hxs : HasQType [Vsn] [.one] (.var 0) (rename (· + 1) Vsn) := by
    simpa [unitVec, zeroVec, Mode.toGrade] using
      HasQTypeM.var (σ := .one) (Γ := [Vsn]) (i := 0) (A₀ := Vsn) rfl (hasQTypeM_weaken0 hVsn_wf)
  have hxs' : HasQType [Vsn] [.one] (.var 0) (VecBool (succNat (rename (· + 1) n))) := by
    simpa only [Vsn, VecBool, succNat, rename_Refined, rename, liftRen,
      rename_closed _ lenListBool0_closed, rename_rename] using hxs
  have hxs_val : HasQType [Vsn] [.one] (refineVal (.var 0)) ListBool := refineVal_typed hxs'
  let r := Term.app .one unrollListBool (refineVal (.var 0))
  have hunroll_wk : HasQType [Vsn] [.zero] unrollListBool
      (.pi .one ListBool (.sumTy .unitTy (.sigma .one rawBoolTy ListBool))) := by
    have hw := hasQTypeM_weaken0 (W := Vsn) unrollListBool_typed
    rw [rename_closed _ (show scopedBelow 0 unrollListBool = true from rfl),
      rename_closed _ (show scopedBelow 0 (.pi .one ListBool (.sumTy .unitTy (.sigma .one rawBoolTy ListBool))) = true from rfl)] at hw
    exact hw
  have hr : HasQType [Vsn] [.one] r (.sumTy .unitTy (.sigma .one rawBoolTy ListBool)) := by
    simpa [r, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, Grade.add, subst0, psubst] using
      HasQTypeM.app hunroll_wk hxs_val
  have huncons_wk : HasQType [Vsn] [.zero] unconsUnrolled
      (.pi .one (.sumTy .unitTy (.sigma .one rawBoolTy ListBool))
        (unconsMotive (.app .zero lenListBool0 (repackRawList (.var 0))))) := by
    have hw := hasQTypeM_weaken0 (W := Vsn) unconsUnrolled_typed
    rw [rename_closed _ (show scopedBelow 0 unconsUnrolled = true from rfl),
      rename_closed _ (show scopedBelow 0 (.pi .one (.sumTy .unitTy (.sigma .one rawBoolTy ListBool))
        (unconsMotive (.app .zero lenListBool0 (repackRawList (.var 0))))) = true from rfl)] at hw
    exact hw
  have hraw : HasQType [Vsn] [.one] (.app .one unconsUnrolled r)
      (unconsMotive (.app .zero lenListBool0 (repackRawList r))) := by
    have ha := HasQTypeM.app huncons_wk hr
    have hsub : subst0 r (unconsMotive (.app .zero lenListBool0 (repackRawList (.var 0)))) =
        unconsMotive (.app .zero lenListBool0 (repackRawList r)) := by
      simp [unconsMotive, repackRawList, consRawBool, subst0, psubst, liftSub, consSub, rename,
        psubst_closed _ (show scopedBelow 0 unconsMotiveStep = true from rfl),
        psubst_closed _ lenListBool0_closed,
        psubst_closed _ (show scopedBelow 0 nilBool = true from rfl)]
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, Grade.add, hsub] using ha
  have hlen_fn : ∀ Δ, HasZeroType Δ lenListBool0 (.pi .zero ListBool natTy) := fun Δ => by
    have hw := hasQTypeM_weaken_prefix Δ lenListBool0_typed
    rw [rename_closed _ lenListBool0_closed] at hw
    simpa [HasZeroType, zeroVec, rename] using hw
  have hrepack_wf : HasZeroType [Vsn] (repackRawList r) ListBool :=
    repackRawList_typed (demote_to_zero hr)
  have hlen_rep : HasZeroType [Vsn] (.app .zero lenListBool0 (repackRawList r)) natTy := by
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, Grade.add, subst0, psubst] using
      HasQTypeM.app (σ := .zero) (hlen_fn [Vsn]) hrepack_wf
  have hlen_xs : HasZeroType [Vsn] (.app .zero lenListBool0 (refineVal (.var 0))) natTy := by
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, Grade.add, subst0, psubst] using
      HasQTypeM.app (σ := .zero) (hlen_fn [Vsn]) (demote_to_zero hxs_val)
  have hsn1 : HasZeroType [Vsn] (succNat (rename (· + 1) n)) natTy := by
    simpa [succNat, rename] using weakenZ1 Vsn hsn
  have hPxs_wf : HasZeroType [ListBool, Vsn]
      (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 1) (succNat (rename (· + 1) n)))) (.univ 0) := by
    have hl0 : HasZeroType [ListBool, Vsn] (.app .zero lenListBool0 (.var 0)) natTy := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, Grade.add, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hlen_fn [ListBool, Vsn]) (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy))
    exact HasQTypeM.eqTy HasQTypeM.natTy_wf hl0 (weakenZ1 ListBool hsn1)
  have hpfLen : HasZeroType [Vsn]
      (refineProof (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 1) (succNat (rename (· + 1) n)))) (.var 0))
      (.eqTy natTy (.app .zero lenListBool0 (refineVal (.var 0))) (succNat (rename (· + 1) n))) := by
    have h := refineProof_typed hPxs_wf hxs'
    simpa [subst0, psubst, consSub, psubst_closed _ lenListBool0_closed, psubst_consSub_rename1] using h
  have hRep_wk : HasZeroType [Vsn] repackUnrollProofTerm repackUnrollSpec := by
    have hw := hasQTypeM_weaken0 (W := Vsn) repackUnrollProof_typed
    rw [rename_closed _ repackUnrollProofTerm_closed,
      rename_closed _ (show scopedBelow 0 repackUnrollSpec = true from rfl)] at hw
    simpa [HasZeroType, zeroVec] using hw
  have hRep : HasZeroType [Vsn] (.app .zero repackUnrollProofTerm (refineVal (.var 0)))
      (.eqTy ListBool (repackRawList r) (refineVal (.var 0))) := by
    have ha := HasQTypeM.app (σ := .zero) hRep_wk (demote_to_zero hxs_val)
    have hsub : subst0 (refineVal (.var 0))
        (.eqTy ListBool (repackRawList (.app .one unrollListBool (.var 0))) (.var 0)) =
        .eqTy ListBool (repackRawList r) (refineVal (.var 0)) := by
      simp [r, repackRawList, consRawBool, subst0, psubst, liftSub, consSub, rename,
        psubst_closed _ (show scopedBelow 0 unrollListBool = true from rfl),
        psubst_closed _ (show scopedBelow 0 nilBool = true from rfl)]
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, Grade.add, hsub] using ha
  have hC1_wf : HasZeroType [ListBool, Vsn]
      (.eqTy natTy (.app .zero lenListBool0 (rename (· + 1) (repackRawList r)))
        (.app .zero lenListBool0 (.var 0))) (.univ 0) := by
    have hl1 : HasZeroType [ListBool, Vsn] (.app .zero lenListBool0 (rename (· + 1) (repackRawList r))) natTy := by
      simpa [HasZeroType, zeroVec, rename, rename_closed _ lenListBool0_closed] using weakenZ1 ListBool hlen_rep
    have hl2 : HasZeroType [ListBool, Vsn] (.app .zero lenListBool0 (.var 0)) natTy := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, Grade.add, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hlen_fn [ListBool, Vsn]) (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy))
    exact HasQTypeM.eqTy HasQTypeM.natTy_wf hl1 hl2
  let pf1Term := Term.eqElim ListBool
    (.eqTy natTy (.app .zero lenListBool0 (rename (· + 1) (repackRawList r)))
      (.app .zero lenListBool0 (.var 0)))
    (.refl (.app .zero lenListBool0 (repackRawList r)))
    (repackRawList r) (refineVal (.var 0)) (.app .zero repackUnrollProofTerm (refineVal (.var 0)))
  have hpf1 : HasZeroType [Vsn] pf1Term
      (.eqTy natTy (.app .zero lenListBool0 (repackRawList r)) (.app .zero lenListBool0 (refineVal (.var 0)))) := by
    have he := HasQTypeM.eqElim (σ := .zero) (HasQTypeM.box HasQTypeM.unitTy) hC1_wf
      (by simpa [HasZeroType, zeroVec, subst0, psubst, consSub, psubst_closed _ lenListBool0_closed,
        psubst_consSub_rename1] using HasQTypeM.refl HasQTypeM.natTy_wf hlen_rep)
      hrepack_wf (demote_to_zero hxs_val) hRep
    simpa [pf1Term, HasZeroType, zeroVec, subst0, psubst, consSub, psubst_closed _ lenListBool0_closed,
      psubst_consSub_rename1] using he
  have hC2_wf : HasZeroType [natTy, Vsn]
      (.eqTy natTy (.app .zero lenListBool0 (rename (· + 1) (repackRawList r))) (.var 0)) (.univ 0) := by
    have hl1 : HasZeroType [natTy, Vsn] (.app .zero lenListBool0 (rename (· + 1) (repackRawList r))) natTy := by
      simpa [HasZeroType, zeroVec, rename, rename_closed _ lenListBool0_closed] using weakenZ1 natTy hlen_rep
    exact HasQTypeM.eqTy HasQTypeM.natTy_wf hl1 (HasZeroType.varAt rfl rfl HasQTypeM.natTy_wf)
  have hpf2 : HasZeroType [Vsn]
      (.eqElim natTy
        (.eqTy natTy (.app .zero lenListBool0 (rename (· + 1) (repackRawList r))) (.var 0))
        pf1Term (.app .zero lenListBool0 (refineVal (.var 0))) (succNat (rename (· + 1) n))
        (refineProof (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 1) (succNat (rename (· + 1) n)))) (.var 0)))
      (.eqTy natTy (.app .zero lenListBool0 (repackRawList r)) (succNat (rename (· + 1) n))) := by
    have he := HasQTypeM.eqElim (σ := .zero) HasQTypeM.natTy_wf hC2_wf
      (by simpa [HasZeroType, zeroVec, subst0, psubst, consSub, psubst_closed _ lenListBool0_closed,
        psubst_consSub_rename1] using hpf1)
      hlen_xs hsn1 hpfLen
    simpa [HasZeroType, zeroVec, subst0, psubst, consSub, psubst_closed _ lenListBool0_closed,
      psubst_consSub_rename1] using he
  have hM_wf : HasZeroType [natTy, Vsn] (unconsMotive (.var 0)) (.univ 0) :=
    unconsMotive_wf (HasZeroType.varAt rfl rfl HasQTypeM.natTy_wf)
  have hfinal := HasQTypeM.eqElim (σ := .one) HasQTypeM.natTy_wf hM_wf
    (by simpa [unconsMotive, subst0, psubst, consSub,
      psubst_closed _ (show scopedBelow 0 unconsMotiveStep = true from rfl)] using hraw)
    hlen_rep hsn1 hpf2
  have hfinal' : HasQType [Vsn] [.one]
      (vunconsWithProof (rename (· + 1) n) (.var 0) (.app .zero repackUnrollProofTerm (refineVal (.var 0))))
      (unconsMotive (succNat (rename (· + 1) n))) := by
    simpa [vunconsWithProof, r, unconsMotive, subst0, psubst, consSub,
      psubst_closed _ (show scopedBelow 0 unconsMotiveStep = true from rfl)] using hfinal
  have hconv : Conv (unconsMotive (succNat (rename (· + 1) n)))
      (.sigma .one boolTy (VecBool (rename (· + 2) n))) := by
    simpa [rename_rename, Nat.add_assoc] using unconsMotive_succ_conv (rename (· + 1) n)
  have hbody := HasQTypeM.conv hfinal' hOut_wf hconv
  exact HasQTypeM.lam (q := .one) hVsn_wf hOut_wf (by simpa [Mode.toGrade, Grade.one_mul] using hbody)

/-- Concrete length-2 ornamented vector `[true, false] : VecBool 2`. -/
def vecTrueFalse : Term :=
  let xs := consRawBool (.inl .unitTy .unitTy .star)
    (consRawBool (.inr .unitTy .unitTy .star) nilBool)
  refineIntro ListBool (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (natLit 2)) xs (.refl (natLit 2))

theorem vecTrueFalse_typed : HasQType [] [] vecTrueFalse (VecBool (natLit 2)) :=
  checkQType_sound (fuel := 120) (convFuel := 20) rfl

/-- **Live End-to-End Unconditional `vuncons` Witness**:
`vuncons 1 @1 vecTrueFalse` checks linearly at `boolTy ⊗^1 VecBool 1` using the internal
`repackUnrollProofTerm` (ZERO external proofs!) and evaluates its head to `trueB`, its tail
definitionally to `[false]`, and its tail's length to `1`! -/
def vunconsTrueFalse : Term :=
  .app .one (vuncons (natLit 1)) vecTrueFalse

theorem vunconsTrueFalse_typed :
    HasQType [] [] vunconsTrueFalse (.sigma .one boolTy (VecBool (natLit 1))) := by
  have h := HasQTypeM.app (vuncons_typed (HasQTypeM.natLit_typed 1)) vecTrueFalse_typed
  have hcl : scopedBelow 0 (.sigma .one boolTy (VecBool (natLit 1))) = true := rfl
  simpa [vunconsTrueFalse, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0,
    psubst_closed _ hcl, rename_closed _ (show scopedBelow 0 (natLit 1) = true from rfl)] using h

theorem vunconsTrueFalse_head_and_tail_steps :
    Steps (ifBool natTy (.letPair .one .one boolTy vunconsTrueFalse (.var 1)) (natLit 1) (natLit 0)) (natLit 1) ∧
    Conv (.letPair .one .one boolTy vunconsTrueFalse (.var 1)) trueB ∧
    Conv (.letPair .one .one ListBool vunconsTrueFalse (refineVal (.var 0)))
      (consRawBool (.inr .unitTy .unitTy .star) nilBool) ∧
    Conv (.app .one lenListBool (.letPair .one .one ListBool vunconsTrueFalse (refineVal (.var 0))))
      (natLit 1) := by
  have hhead_step : Steps (ifBool natTy (.letPair .one .one boolTy vunconsTrueFalse (.var 1)) (natLit 1) (natLit 0))
      (natLit 1) :=
    steps_of_runSteps (k := 360) rfl
  have hhead : Conv (.letPair .one .one boolTy vunconsTrueFalse (.var 1)) trueB :=
    conv_of_cdIter (j := 32) (k := 0) rfl
  have htail : Conv (.letPair .one .one ListBool vunconsTrueFalse (refineVal (.var 0)))
      (consRawBool (.inr .unitTy .unitTy .star) nilBool) :=
    conv_of_cdIter (j := 32) (k := 0) rfl
  have hlen1 : Conv (.app .one lenListBool (consRawBool (.inr .unitTy .unitTy .star) nilBool)) (natLit 1) :=
    conv_of_cdIter (j := 20) (k := 0) rfl
  have hlen : Conv (.app .one lenListBool (.letPair .one .one ListBool vunconsTrueFalse (refineVal (.var 0))))
      (natLit 1) :=
    (Conv.map (fun h => ParRed.appCong (.refl _) h) htail).trans hlen1
  exact ⟨hhead_step, hhead, htail, hlen⟩

/-! ## 3. Additive `&` Choice (`isect`) vs. Multiplicative `⊗` (`Σ^1`) Separation

In linear type theory, `isect A B` with syntactic erasure agreement `erase w = erase p` is an
**additive conjunction (`&`)** restricted to computationally identical witnesses:
- **Positive Additive Choice (`isect_additive_choice_typed`)**: a single linear `m :^1 .isect A B`
  with budget `γ` supports *either* projection `.isectBase m : A` *or* `.isectFiber m : B[m.base]`
  at the exact same linear budget `γ`, and zero-cost width subtyping `isectWidthSubLin : .isect A B ⊸ A`
  erases to `λ x. x` by `rfl`.
- **Additive-vs-Multiplicative Separation (`additive_both_projections_require_omega`)**:
  simultaneously projecting two runtime consumers out of the same variable `.var 0` into a
  multiplicative linear pair `.pair .one` forces grade `.omega` (`1 + 1 = ω`). Hence independent
  linear resources that must be unpacked simultaneously belong in multiplicative `Σ^1` (with
  `letPair`), while zero-cost ghost invariants and refinement views belong in additive `isect`
  (`Refined`). (Note: NuPRL-style record extension `r.ℓ₀ := a` changes runtime behavior at `ℓ₀`
  and therefore is NOT typeable under syntactic `erase w = erase p`; we make no claim of
  syntactic Kopylov record extension.) -/

/-- Zero-cost linear width subtyping coercion `ι (x : A) . B ⊸ A` (`erase = λ x. x` by `rfl`). -/
def isectWidthSubLin (A B : Term) : Term :=
  .lam .one (.isect A B) (.isectBase (.var 0))

theorem isectWidthSubLin_typed_and_zero_cost {Γ : Ctx} {A B : Term} {l₁ l₂ : Nat}
    (hA : HasZeroType Γ A (.univ l₁)) (hB : HasZeroType (A :: Γ) B (.univ l₂)) :
    HasQType Γ (zeroVec Γ.length) (isectWidthSubLin A B) (.pi .one (.isect A B) (rename (· + 1) A)) ∧
    erase (isectWidthSubLin A B) = .rLam (.rVar 0) := by
  have hAB := HasQTypeM.isect (σ := .zero) hA hB
  have hA1 : HasZeroType (.isect A B :: Γ) (rename (· + 1) A) (.univ l₁) := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := .isect A B) hA
  have hv0 : HasQType (.isect A B :: Γ) (.one :: zeroVec Γ.length) (.var 0) (rename (· + 1) (.isect A B)) := by
    simpa [unitVec, zeroVec, Mode.toGrade] using
      HasQTypeM.var (σ := .one) (Γ := .isect A B :: Γ) (i := 0) (A₀ := .isect A B) rfl
        (hasQTypeM_weaken0 (W := .isect A B) hAB)
  have hbase : HasQType (.isect A B :: Γ) (.one :: zeroVec Γ.length) (.isectBase (.var 0)) (rename (· + 1) A) := by
    simpa [rename] using HasQTypeM.isectBase hv0
  exact ⟨HasQTypeM.lam (q := .one) hAB hA1 (by simpa [Mode.toGrade, Grade.one_mul] using hbase), rfl⟩

/-- **Positive Additive `&` Choice**: a single linear `m :^1 .isect A B` at budget `γ` supports
either `.isectBase m : A` or `.isectFiber m : B[m.base]` at the exact same linear budget `γ`. -/
theorem isect_additive_choice_typed {Γ : Ctx} {γ : Usage} {m A B : Term}
    (hm : HasQType Γ γ m (.isect A B)) :
    HasQType Γ γ (.isectBase m) A ∧
    HasQType Γ γ (.isectFiber m) (subst0 (.isectBase m) B) :=
  ⟨HasQTypeM.isectBase hm, HasQTypeM.isectFiber hm⟩

/-- **Additive-vs-Multiplicative Separation (`additive_both_projections_require_omega`)**:
For ANY context `R :: Δ`, ANY two runtime subterms `e₁, e₂` that each consume variable `0`
at runtime (slot 0 non-zero in every `Mode.one` derivation), pairing them into a multiplicative
linear pair `.pair .one A₁ A₂ e₁ e₂` forces variable `0`'s grade `g` to be `.omega` (`g ≠ .one`). -/
theorem additive_both_projections_require_omega {R A₁ A₂ e₁ e₂ T : Term} {Δ : Ctx} {g : Grade} {γ : Usage}
    (he₁ : ∀ {g₁ : Grade} {γ₁ : Usage} {T₁ : Term}, HasQType (R :: Δ) (g₁ :: γ₁) e₁ T₁ → g₁ ≠ .zero)
    (he₂ : ∀ {g₂ : Grade} {γ₂ : Usage} {T₂ : Term}, HasQType (R :: Δ) (g₂ :: γ₂) e₂ T₂ → g₂ ≠ .zero)
    (h : HasQType (R :: Δ) (g :: γ) (.pair .one A₁ A₂ e₁ e₂) T) :
    g = .omega := by
  unfold HasQType at h
  generalize hσ : Mode.one = σ at h
  generalize hΓ : R :: Δ = Γ at h
  generalize ht : Term.pair .one A₁ A₂ e₁ e₂ = t at h
  generalize hγ : g :: γ = γ' at h
  induction h generalizing g γ with
  | @pair _ _ γ₁ γ₂ _ _ _ _ _ _ _ hA hB ha hb =>
      cases ht; cases hσ; subst hΓ
      cases γ₁ with
      | nil => exact Nat.noConfusion (hasQTypeM_length ha)
      | cons g₁ γ₁' =>
          cases γ₂ with
          | nil => exact Nat.noConfusion (hasQTypeM_length hb)
          | cons g₂ γ₂' =>
              simp [Mode.toGrade, Grade.one_mul, scaleVec, addVec] at hγ
              rcases hγ with ⟨rfl, _⟩
              have hg₁ : g₁ ≠ .zero := he₁ (by simpa [Mode.ofGrade] using ha)
              have hg₂ : g₂ ≠ .zero := he₂ hb
              cases g₁ with
              | zero => exact (hg₁ rfl).elim
              | one =>
                  cases g₂ with
                  | zero => exact (hg₂ rfl).elim
                  | one => rfl
                  | omega => rfl
              | omega =>
                  cases g₂ with
                  | zero => exact (hg₂ rfl).elim
                  | one => rfl
                  | omega => rfl
  | subType _ _ _ ih _ => exact ih hσ hΓ ht hγ
  | subUsage _ hsub ih =>
      subst hγ
      cases hsub with
      | cons hle _ =>
          have hω := ih hσ hΓ ht rfl
          subst hω
          cases hle
          rfl
  | _ => cases ht

/-! ## 3. Polymorphic Zero-Cost Linear Ornaments over `ListBox A : U_l`

The `VecBool` development above is the `A := Bool` instance of a payload-polymorphic one:
`lenList0 l A : ListBox A →_0 natTy` ignores elements at grade `0`, so `VecRefined l A n` is a
refinement of `ListBox A` whose coercions erase to the identity for every payload `A :^0 U_l`. -/

/-- Algebra of the length catamorphism, in context `[ListBox A, A : U_l]`: `1 + A ⊗ Nat ⊸ Nat`.
The element component is dropped, which is sound only at grade `0` (see `lenListPoly`). -/
def lenStepP : Term :=
  .lam .one (.sumTy .unitTy (.sigma .one (.var 1) natTy))
    (.caseSum .one natTy .unitTy (.sigma .one (.var 2) natTy) (.var 0)
      (.unitElim natTy (.var 0) zeroNat)
      (.letPair .one .one natTy (.var 0) (succNat (.var 0))))

/-- `lenListPoly l : Π (A :^0 U_l), ListBox A →_0 natTy`. -/
def lenListPoly (l : Nat) : Term :=
  .lam .zero (.univ l) (.lam .zero (LB 0) (foldBox ppolyList (.var 1) natTy lenStepP (.var 0)))

private theorem subst0_natTy (u : Term) : subst0 u natTy = natTy := rfl

theorem lenStepP_typed (l : Nat) :
    HasZeroType [LB 0, .univ l] lenStepP (.pi .one (.sumTy .unitTy (.sigma .one (.var 1) natTy)) natTy) := by
  let Γ2 : Ctx := [LB 0, .univ l]
  let V : Term := .sumTy .unitTy (.sigma .one (.var 1) natTy)
  let Γ3 : Ctx := V :: Γ2
  have hA2 : HasZeroType Γ2 (.var 1) (.univ l) := varTy (Γ := Γ2) (k := 1) (l := l) rfl
  have hSig2 : HasZeroType Γ2 (.sigma .one (.var 1) natTy) (.univ (uMax l 0)) :=
    HasQTypeM.sigma hA2 HasQTypeM.natTy_wf
  have hV2 : HasZeroType Γ2 V (.univ (uMax 0 (uMax l 0))) := HasQTypeM.sumTy HasQTypeM.unitTy hSig2
  have hSig3 : HasZeroType Γ3 (.sigma .one (.var 2) natTy) (.univ (uMax l 0)) :=
    HasQTypeM.sigma (varTy (Γ := Γ3) (k := 2) (l := l) rfl) HasQTypeM.natTy_wf
  have hscrut : HasZeroType Γ3 (.var 0) (.sumTy .unitTy (.sigma .one (.var 2) natTy)) :=
    HasZeroType.varAt (Γ := Γ3) (i := 0) rfl rfl
      (HasQTypeM.sumTy HasQTypeM.unitTy
        (HasQTypeM.sigma (varTy (Γ := Γ3) (k := 2) (l := l) rfl) HasQTypeM.natTy_wf))
  have hleft : HasZeroType (.unitTy :: Γ3) (.unitElim natTy (.var 0) zeroNat) natTy := by
    have hu : HasZeroType (.unitTy :: Γ3) (.var 0) .unitTy :=
      HasZeroType.varAt (Γ := .unitTy :: Γ3) (i := 0) rfl rfl HasQTypeM.unitTy
    have h := HasQTypeM.unitElim (σ := .zero) (C := natTy) HasQTypeM.natTy_wf hu
      (HasQTypeM.zeroNat_typed (σ := .zero))
    simpa only [HasZeroType, addVec_zeroVec, subst0_natTy] using h
  have hright : HasZeroType (.sigma .one (.var 2) natTy :: Γ3)
      (.letPair .one .one natTy (.var 0) (succNat (.var 0))) natTy := by
    have hp : HasZeroType (.sigma .one (.var 2) natTy :: Γ3) (.var 0) (.sigma .one (.var 3) natTy) :=
      HasZeroType.varAt (Γ := .sigma .one (.var 2) natTy :: Γ3) (i := 0) rfl rfl
        (HasQTypeM.sigma (varTy (Γ := .sigma .one (.var 2) natTy :: Γ3) (k := 3) (l := l) rfl) HasQTypeM.natTy_wf)
    have hb : HasZeroType (natTy :: .var 3 :: .sigma .one (.var 2) natTy :: Γ3) (succNat (.var 0))
        (pairMotive .one (.var 3) natTy natTy) := by
      have hv : HasZeroType (natTy :: .var 3 :: .sigma .one (.var 2) natTy :: Γ3) (.var 0) natTy :=
        HasZeroType.varAt (Γ := natTy :: .var 3 :: .sigma .one (.var 2) natTy :: Γ3) (i := 0) rfl rfl
          HasQTypeM.natTy_wf
      exact HasQTypeM.succNat_typed hv
    have h := HasQTypeM.letPair (σ := .zero) (q := .one) (r := .one) (A := .var 3) (B := natTy) (C := natTy)
      (γ_b := zeroVec (Γ3.length + 1)) (by decide)
      (varTy (Γ := .sigma .one (.var 2) natTy :: Γ3) (k := 3) (l := l) rfl) HasQTypeM.natTy_wf
      HasQTypeM.natTy_wf hp (by simpa [HasZeroType, zeroVec, Mode.toGrade, Grade.mul] using hb)
    simpa [HasZeroType, zeroVec, addVec, Mode.toGrade, Grade.mul, subst0_natTy] using h
  have hcase : HasZeroType Γ3
      (.caseSum .one natTy .unitTy (.sigma .one (.var 2) natTy) (.var 0)
        (.unitElim natTy (.var 0) zeroNat)
        (.letPair .one .one natTy (.var 0) (succNat (.var 0)))) natTy := by
    have h := HasQTypeM.caseSum (σ := .zero) (r := .one) (C := natTy) (A := .unitTy)
      (B := .sigma .one (.var 2) natTy) (γ_br := zeroVec Γ3.length) (by decide) HasQTypeM.unitTy hSig3
      HasQTypeM.natTy_wf hscrut hleft
      hright
    simpa [HasZeroType, zeroVec, addVec, Mode.toGrade, Grade.mul, subst0_natTy] using h
  have h := HasQTypeM.lam (σ := .zero) (q := .one) hV2 HasQTypeM.natTy_wf hcase
  exact h

theorem lenListPoly_typed (l : Nat) :
    HasZeroType [] (lenListPoly l) (.pi .zero (.univ l) (.pi .zero (LB 0) natTy)) := by
  let Γ1 : Ctx := [.univ l]
  let Γ2 : Ctx := [LB 0, .univ l]
  have hLB : HasZeroType Γ1 (LB 0) (.univ l) := LB_wf (Γ := Γ1) (k := 0) (l := l) rfl
  have hfold : HasZeroType Γ2 (foldBox ppolyList (.var 1) natTy lenStepP (.var 0)) natTy :=
    foldBox_typed (σ := .zero) (γ_s := zeroVec 2) (P := ppolyList) (Pa := .var 1) (R := natTy)
      (lp := l) (l := 0) rfl (varTy (Γ := Γ2) (k := 1) (l := l) rfl) HasQTypeM.natTy_wf
      (lenStepP_typed l)
      (HasZeroType.varAt (Γ := Γ2) (i := 0) rfl rfl (LB_wf (Γ := Γ2) (k := 1) (l := l) rfl))
  have h1 : HasZeroType Γ1 (.lam .zero (LB 0) (foldBox ppolyList (.var 1) natTy lenStepP (.var 0)))
      (.pi .zero (LB 0) natTy) :=
    HasQTypeM.lam (σ := .zero) (q := .zero) hLB HasQTypeM.natTy_wf hfold
  exact HasQTypeM.lam (σ := .zero) (q := .zero) (HasQTypeM.univ l)
    (HasQTypeM.pi hLB HasQTypeM.natTy_wf) h1

private theorem lenListPoly_closed (l : Nat) : scopedBelow 0 (lenListPoly l) = true := rfl

/-- Zero-grade length catamorphism over `ListBox A`, polymorphic in the payload type `A :^0 U_l`:
`lenList0 l A : ListBox A →_0 natTy`. -/
def lenList0 (l : Nat) (A : Term) : Term := .app .zero (lenListPoly l) A

theorem psubst_lenList0 (σ : Nat → Term) (l : Nat) (A : Term) :
    psubst σ (lenList0 l A) = lenList0 l (psubst σ A) := by
  simp only [lenList0, psubst, psubst_closed σ (lenListPoly_closed l)]

theorem rename_lenList0 (ξ : Nat → Nat) (l : Nat) (A : Term) :
    rename ξ (lenList0 l A) = lenList0 l (rename ξ A) := by
  simp only [lenList0, rename, rename_closed ξ (lenListPoly_closed l)]

theorem lenList0_typed {Γ : Ctx} {A : Term} {l : Nat} (hA : HasZeroType Γ A (.univ l)) :
    HasZeroType Γ (lenList0 l A) (.pi .zero (ListBox A) natTy) := by
  have hw := hasQTypeM_weaken_prefix Γ (lenListPoly_typed l)
  have hT : scopedBelow 0 (Term.pi .zero (.univ l) (.pi .zero (LB 0) natTy)) = true := rfl
  rw [rename_closed _ (lenListPoly_closed l), rename_closed _ hT] at hw
  exact HasZeroType.app (by simpa [HasZeroType, zeroVec] using hw) hA

/-- **Polymorphic Zero-Cost Linear Vectors**: `VecRefined l A n := { xs :^1 ListBox A |^0 len xs = n }`
for an arbitrary payload `A :^0 U_l`, sharing the runtime layout of `ListBox A`. -/
def VecRefined (l : Nat) (A n : Term) : Term :=
  Refined (ListBox A)
    (.eqTy natTy (.app .zero (lenList0 l (rename (· + 1) A)) (.var 0)) (rename (· + 1) n))

theorem VecRefined_wf {Γ : Ctx} {A n : Term} {l : Nat}
    (hA : HasZeroType Γ A (.univ l)) (hn : HasZeroType Γ n natTy) :
    HasZeroType Γ (VecRefined l A n) (.univ (uMax l 0)) := by
  have hA1 : HasZeroType (ListBox A :: Γ) (rename (· + 1) A) (.univ l) := hasQTypeM_weaken0 hA
  have hlen := lenList0_typed hA1
  have hv0 : HasZeroType (ListBox A :: Γ) (.var 0) (ListBox (rename (· + 1) A)) :=
    HasZeroType.varAt (Γ := ListBox A :: Γ) (i := 0) rfl rfl (listBox_wf hA1)
  have happ : HasZeroType (ListBox A :: Γ) (.app .zero (lenList0 l (rename (· + 1) A)) (.var 0)) natTy :=
    HasZeroType.app hlen hv0
  have hn1 : HasZeroType (ListBox A :: Γ) (rename (· + 1) n) natTy := hasQTypeM_weaken0 hn
  exact Refined_wf (listBox_wf hA) (HasQTypeM.eqTy HasQTypeM.natTy_wf happ hn1)

/-- **Zero-Cost Forgetful Coercion** `VecRefined l A n ⊸ ListBox A`, erasing to `λ x. x` by `rfl`. -/
def v2lParam (l : Nat) (A n : Term) : Term :=
  .lam .one (VecRefined l A n) (refineVal (.var 0))

theorem v2lParam_typed_and_zero_cost {Γ : Ctx} {A n : Term} {l : Nat}
    (hA : HasZeroType Γ A (.univ l)) (hn : HasZeroType Γ n natTy) :
    HasQType Γ (zeroVec Γ.length) (v2lParam l A n)
      (.pi .one (VecRefined l A n) (rename (· + 1) (ListBox A))) ∧
    erase (v2lParam l A n) = .rLam (.rVar 0) := by
  have hVwf := VecRefined_wf hA hn
  have hv0 : HasQType (VecRefined l A n :: Γ) (.one :: zeroVec Γ.length) (.var 0)
      (rename (· + 1) (VecRefined l A n)) := by
    simpa [unitVec, zeroVec, Mode.toGrade] using
      HasQTypeM.var (σ := .one) (Γ := VecRefined l A n :: Γ) (i := 0) (A₀ := VecRefined l A n) rfl
        (hasQTypeM_weaken0 hVwf)
  have hval : HasQType (VecRefined l A n :: Γ) (.one :: zeroVec Γ.length) (refineVal (.var 0))
      (rename (· + 1) (ListBox A)) := by
    unfold VecRefined at hv0
    rw [rename_Refined] at hv0
    exact refineVal_typed hv0
  exact ⟨HasQTypeM.lam hVwf (hasQTypeM_weaken0 (listBox_wf hA)) hval, rfl⟩

private theorem subst0_rename_two (w t : Term) : subst0 w (rename (· + 2) t) = rename (· + 1) t := by
  rw [subst0, psubst_rename, rename_eq_psubst]
  exact psubst_ext t (fun _ => rfl)

/-- **Zero-Cost Enriching Coercion** `Π (xs :^1 ListBox A), VecRefined l A (len xs)`,
erasing to `λ x. x` by `rfl`. -/
def l2vParam (l : Nat) (A : Term) : Term :=
  .lam .one (ListBox A)
    (refineIntro (ListBox (rename (· + 1) A))
      (.eqTy natTy (.app .zero (lenList0 l (rename (· + 2) A)) (.var 0))
        (.app .zero (lenList0 l (rename (· + 2) A)) (.var 1)))
      (.var 0)
      (.refl (.app .zero (lenList0 l (rename (· + 1) A)) (.var 0))))

theorem l2vParam_typed_and_zero_cost {Γ : Ctx} {A : Term} {l : Nat}
    (hA : HasZeroType Γ A (.univ l)) :
    HasQType Γ (zeroVec Γ.length) (l2vParam l A)
      (.pi .one (ListBox A)
        (VecRefined l (rename (· + 1) A) (.app .zero (lenList0 l (rename (· + 1) A)) (.var 0)))) ∧
    erase (l2vParam l A) = .rLam (.rVar 0) := by
  have hLB := listBox_wf hA
  have hA1 : HasZeroType (ListBox A :: Γ) (rename (· + 1) A) (.univ l) := hasQTypeM_weaken0 hA
  have hA2 : HasZeroType (ListBox (rename (· + 1) A) :: ListBox A :: Γ) (rename (· + 2) A) (.univ l) := by
    simpa [HasZeroType, zeroVec, rename] using
      hasQTypeM_weaken_prefix [ListBox (rename (· + 1) A), ListBox A] hA
  have hLB1 := listBox_wf hA1
  have hlen2 := lenList0_typed hA2
  have hv0 : HasZeroType (ListBox (rename (· + 1) A) :: ListBox A :: Γ) (.var 0)
      (ListBox (rename (· + 2) A)) :=
    HasZeroType.varAt (Γ := ListBox (rename (· + 1) A) :: ListBox A :: Γ) (i := 0) rfl
      (by simp [ListBox, rename, rename_rename]) (listBox_wf hA2)
  have hv1 : HasZeroType (ListBox (rename (· + 1) A) :: ListBox A :: Γ) (.var 1)
      (ListBox (rename (· + 2) A)) :=
    HasZeroType.varAt (Γ := ListBox (rename (· + 1) A) :: ListBox A :: Γ) (i := 1) rfl
      (by simp [ListBox, rename]) (listBox_wf hA2)
  have hP : HasZeroType (ListBox (rename (· + 1) A) :: ListBox A :: Γ)
      (.eqTy natTy (.app .zero (lenList0 l (rename (· + 2) A)) (.var 0))
        (.app .zero (lenList0 l (rename (· + 2) A)) (.var 1))) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.natTy_wf (HasZeroType.app hlen2 hv0) (HasZeroType.app hlen2 hv1)
  have hw : HasQType (ListBox A :: Γ) (.one :: zeroVec Γ.length) (.var 0) (ListBox (rename (· + 1) A)) :=
    HasQType.varAt (Γ := ListBox A :: Γ) (i := 0) rfl rfl hLB1
  have hx : HasZeroType (ListBox A :: Γ) (.app .zero (lenList0 l (rename (· + 1) A)) (.var 0)) natTy :=
    HasZeroType.app (lenList0_typed hA1)
      (HasZeroType.varAt (Γ := ListBox A :: Γ) (i := 0) rfl rfl hLB1)
  have hsub : subst0 (.var 0)
      (.eqTy natTy (.app .zero (lenList0 l (rename (· + 2) A)) (.var 0))
        (.app .zero (lenList0 l (rename (· + 2) A)) (.var 1))) =
      .eqTy natTy (.app .zero (lenList0 l (rename (· + 1) A)) (.var 0))
        (.app .zero (lenList0 l (rename (· + 1) A)) (.var 0)) := by
    have e2 : psubst (consSub (.var 0) varSub) (rename (· + 2) A) = rename (· + 1) A :=
      subst0_rename_two (.var 0) A
    simp only [subst0, psubst, psubst_lenList0, e2, consSub, varSub]
  have hh : HasZeroType (ListBox A :: Γ) (.refl (.app .zero (lenList0 l (rename (· + 1) A)) (.var 0)))
      (subst0 (.var 0)
        (.eqTy natTy (.app .zero (lenList0 l (rename (· + 2) A)) (.var 0))
          (.app .zero (lenList0 l (rename (· + 2) A)) (.var 1)))) := by
    rw [hsub]
    exact HasQTypeM.refl HasQTypeM.natTy_wf hx
  have hintro := refineIntro_typed (σ := .one) hLB1 hP hw hh
  have hVeq : VecRefined l (rename (· + 1) A) (.app .zero (lenList0 l (rename (· + 1) A)) (.var 0)) =
      Refined (ListBox (rename (· + 1) A))
        (.eqTy natTy (.app .zero (lenList0 l (rename (· + 2) A)) (.var 0))
          (.app .zero (lenList0 l (rename (· + 2) A)) (.var 1))) := by
    simp only [VecRefined, rename, rename_lenList0, rename_rename]
  refine ⟨?_, rfl⟩
  rw [← hVeq] at hintro
  exact HasQTypeM.lam (σ := .one) (q := .one) hLB (VecRefined_wf hA1 hx) hintro

end DisplayedSelf.Core.Refinement
