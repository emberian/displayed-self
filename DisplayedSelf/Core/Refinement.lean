/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Checker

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
   - `ListBool := .box polyListBool`, linear `addNat`, linear `lenListBool`, and linear
     `appListBool : ListBool ⊸ ListBool ⊸ ListBool`.
   - `VecBool n := Refined ListBool (Eq natTy (lenListBool x) n)`.
   - Zero-cost forgetful coercion `v2l : VecBool n ⊸ ListBool` (`erase = λ x. x` by `rfl`).
   - Zero-cost enriching coercion `l2v : Π (xs :^1 ListBool), VecBool (lenListBool xs)`
     (`erase = λ x. x` by `rfl`).
   - Zero-cost dependent program reuse `appL2appV : VecBool n ⊸ VecBool m ⊸ VecBool (addNat n m)`
     lifting `appListBool` + erased length-homomorphism proof with identical runtime erasure.
   - Safe linear `vuncons : VecBool (succNat n) ⊸ boolTy ⊗^1 VecBool n` via `indBox` + `eqElim`
     large elimination (zero `absurd` needed), plus operational reduction witness on `[true, false]`.
-/

namespace DisplayedSelf.Core.Refinement

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.Checker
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
  exact HasQTypeM.isectIntro hA hSig hw (hsub_fib ▸ hpair) rfl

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
abbrev ListBool : Term := .box polyListBool

/-- Empty list `nilBool : ListBool`. -/
def nilBool : Term :=
  .roll polyListBool (.inl .unitTy (.sigma .one rawBoolTy ListBool) .star)

/-- Cons constructor `consBool b xs : ListBool` taking a `boolTy` element (unpacked via `ifBool`
into `rawBoolTy`, or direct raw cons `consRawBool`). -/
def consRawBool (rb xs : Term) : Term :=
  .roll polyListBool (.inr .unitTy (.sigma .one rawBoolTy ListBool)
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
  .lam .one natTy (foldBox polyNat T step (.var 0))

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
  .lam .one ListBool (foldBox polyListBool natTy step (.var 0))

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
  .lam .zero ListBool (foldBox polyListBool natTy step (.var 0))

/-- Linear list append `appListBool : ListBool ⊸ ListBool ⊸ ListBool` via `foldBox polyListBool`. -/
def appListBool : Term :=
  let T := Term.pi .one ListBool ListBool
  let Pair := Term.sigma .one rawBoolTy T
  let step := Term.lam .one (.sumTy .unitTy Pair)
    (.caseSum .one T .unitTy Pair (.var 0)
      (.unitElim T (.var 0) (.lam .one ListBool (.var 0)))
      (.letPair .one .one T (.var 0)
        (.lam .one ListBool (consRawBool (.var 2) (.app .one (.var 1) (.var 0))))))
  .lam .one ListBool (foldBox polyListBool T step (.var 0))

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
    HasZeroType.varAt rfl rfl HasQTypeM.box
  have happ : HasZeroType (ListBool :: Γ) (.app .zero lenListBool0 (.var 0)) natTy := by
    simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, zeroVec_length,
      addVec_zeroVec, subst0, psubst] using HasQTypeM.app (σ := .zero) hlen hv0
  have hn1 : HasZeroType (ListBool :: Γ) (rename (· + 1) n) natTy := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 hn
  exact Refined_wf HasQTypeM.box (HasQTypeM.eqTy HasQTypeM.natTy_wf happ hn1)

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
  exact ⟨HasQTypeM.lam hVwf HasQTypeM.box hval, rfl⟩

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
        HasQTypeM.app (σ := .zero) (hlen_wk (ListBool :: Γ₂)) (HasZeroType.varAt rfl rfl HasQTypeM.box)
    exact HasQTypeM.eqTy HasQTypeM.natTy_wf hlen_v0
      (by simpa [HasZeroType, zeroVec, rename_rename, Nat.add_assoc, rename] using weakenZ1 ListBool hn₂)
  have hPy_wf : HasZeroType (ListBool :: Γ₂)
      (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 3) m)) (.univ 0) := by
    have hlen_v0 : HasZeroType (ListBool :: Γ₂) (.app .zero lenListBool0 (.var 0)) natTy := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_zero, zeroVec_length,
        addVec_zeroVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hlen_wk (ListBool :: Γ₂)) (HasZeroType.varAt rfl rfl HasQTypeM.box)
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
        HasQTypeM.app (σ := .zero) (hlen_wk (ListBool :: Γ₂)) (HasZeroType.varAt rfl rfl HasQTypeM.box)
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
  have href := refineIntro_typed HasQTypeM.box hPres_wf hres (hsub_Pres.symm ▸ hstep2)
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

/-! ### 2.1 Safe Linear `vuncons` via `indBox` + `eqElim` Large Elimination (Zero `absurd`!) -/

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
  .indBox polyNat (.univ 0) unconsMotiveStep n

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
  .lam .one ListBool (foldBox polyListBool Out step (.var 0))

theorem unrollListBool_typed :
    HasQType [] [] unrollListBool
      (.pi .one ListBool (.sumTy .unitTy (.sigma .one rawBoolTy ListBool))) :=
  checkQType_sound (fuel := 80) (convFuel := 12) rfl

/-- Dependent linear elimination on an unrolled layer `r : Unit + (rawBoolTy ⊗^1 ListBool)` into
`unconsMotive (lenListBool0 @0 (repackRawList r))`:
- `inl ()` returns `.star : Unit ≡ unconsMotive 0`,
- `inr (rb, tl)` returns `(.roll polyBool rb, l2v tl) : boolTy ⊗^1 VecBool (lenListBool0 @0 tl) ≡ unconsMotive (succ (lenListBool0 @0 tl))`!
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
          (.roll polyBool (.var 1)) (.app .one l2v (.var 0)))))

theorem unconsUnrolled_typed :
    HasQType [] [] unconsUnrolled
      (.pi .one (.sumTy .unitTy (.sigma .one rawBoolTy ListBool))
        (unconsMotive (.app .zero lenListBool0 (repackRawList (.var 0))))) :=
  checkQType_sound (fuel := 120) (convFuel := 24) rfl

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
  have hstep0 : HasZeroType [] unconsMotiveStep (indBoxStepTy polyNat (.univ 0)) :=
    checkZeroType_sound (fuel := 100) (convFuel := 16) rfl
  have hstep : HasZeroType Γ unconsMotiveStep (indBoxStepTy polyNat (.univ 0)) := by
    have hw := hasQTypeM_weaken_prefix Γ hstep0
    simpa [HasZeroType, zeroVec, rename_closed _ hstep_cl,
      rename_closed _ (show scopedBelow 0 (indBoxStepTy polyNat (.univ 0)) = true from rfl)] using hw
  have hi := HasQTypeM.indBox (σ := .zero) (γ_s := zeroVec Γ.length) (zeroVec_length Γ.length)
    (HasQTypeM.univ 0) (by simpa [Mode.toGrade, Grade.mul, scaleVec_zero] using hstep) hn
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
    HasQTypeM.roll (P := polyNat) (HasQTypeM.inr HasQTypeM.unitTy HasQTypeM.natTy_wf hn)
  have hPxs_wf : HasZeroType [ListBool]
      (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (rename (· + 1) (succNat n))) (.univ 0) := by
    have hl0 : HasZeroType [ListBool] (.app .zero lenListBool0 (.var 0)) natTy := by
      simpa [HasZeroType, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0, psubst] using
        HasQTypeM.app (σ := .zero) (hlen_fn [ListBool]) (HasZeroType.varAt rfl rfl HasQTypeM.box)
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
        HasQTypeM.app (σ := .zero) (hlen_fn [ListBool]) (HasZeroType.varAt rfl rfl HasQTypeM.box)
    exact HasQTypeM.eqTy HasQTypeM.natTy_wf hl1 hl2
  let pf1Term := Term.eqElim ListBool
    (.eqTy natTy (.app .zero lenListBool0 (rename (· + 1) (repackRawList r)))
      (.app .zero lenListBool0 (.var 0)))
    (.refl (.app .zero lenListBool0 (repackRawList r)))
    (repackRawList r) (refineVal xs) hRepack
  have hpf1 : HasZeroType [] pf1Term
      (.eqTy natTy (.app .zero lenListBool0 (repackRawList r)) (.app .zero lenListBool0 (refineVal xs))) := by
    have he := HasQTypeM.eqElim (σ := .zero) HasQTypeM.box hC1_wf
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

/-- Concrete length-2 ornamented vector `[true, false] : VecBool 2`. -/
def vecTrueFalse : Term :=
  let xs := consRawBool (.inl .unitTy .unitTy .star)
    (consRawBool (.inr .unitTy .unitTy .star) nilBool)
  refineIntro ListBool (.eqTy natTy (.app .zero lenListBool0 (.var 0)) (natLit 2)) xs (.refl (natLit 2))

theorem vecTrueFalse_typed : HasQType [] [] vecTrueFalse (VecBool (natLit 2)) :=
  checkQType_sound (fuel := 120) (convFuel := 20) rfl

/-- **Live End-to-End `vuncons` Witness**:
`vuncons` on `[true, false] : VecBool 2` checks linearly at `boolTy ⊗^1 VecBool 1` and evaluates
its head to `trueB`, its tail's length to `1`, and its tail definitionally to `[false]`! -/
def vunconsTrueFalse : Term :=
  vunconsWithProof (natLit 1) vecTrueFalse (.refl (refineVal vecTrueFalse))

theorem vunconsTrueFalse_typed :
    HasQType [] [] vunconsTrueFalse (.sigma .one boolTy (VecBool (natLit 1))) := by
  refine vunconsWithProof_typed (HasQTypeM.natLit_typed 1) vecTrueFalse_typed ?_
  have hconv : Conv (repackRawList (.app .one unrollListBool (refineVal vecTrueFalse)))
      (refineVal vecTrueFalse) :=
    conv_of_cdIter (j := 30) (k := 1) rfl
  have hval : HasZeroType [] (refineVal vecTrueFalse) ListBool :=
    demote_to_zero (refineVal_typed vecTrueFalse_typed)
  have hrefl : HasZeroType [] (.refl (refineVal vecTrueFalse))
      (.eqTy ListBool (refineVal vecTrueFalse) (refineVal vecTrueFalse)) :=
    HasQTypeM.refl HasQTypeM.box hval
  have hrep_wf : HasZeroType [] (repackRawList (.app .one unrollListBool (refineVal vecTrueFalse))) ListBool :=
    repackRawList_typed (demote_to_zero (HasQTypeM.app unrollListBool_typed (refineVal_typed vecTrueFalse_typed)))
  exact HasQTypeM.conv hrefl (HasQTypeM.eqTy HasQTypeM.box hrep_wf hval)
    (Conv.map (fun h => ParRed.eqTy (.refl _) h (.refl _)) hconv.symm)

theorem vunconsTrueFalse_head_and_tail_steps :
    Steps (ifBool natTy (.letPair .one .one boolTy vunconsTrueFalse (.var 1)) (natLit 1) (natLit 0)) (natLit 1) ∧
    Conv (.letPair .one .one boolTy vunconsTrueFalse (.var 1)) trueB ∧
    Conv (.letPair .one .one ListBool vunconsTrueFalse (refineVal (.var 0)))
      (consRawBool (.inr .unitTy .unitTy .star) nilBool) ∧
    Conv (.app .one lenListBool (.letPair .one .one ListBool vunconsTrueFalse (refineVal (.var 0))))
      (natLit 1) := by
  have hhead_step : Steps (ifBool natTy (.letPair .one .one boolTy vunconsTrueFalse (.var 1)) (natLit 1) (natLit 0))
      (natLit 1) :=
    steps_of_runSteps (k := 260) rfl
  have hhead : Conv (.letPair .one .one boolTy vunconsTrueFalse (.var 1)) trueB :=
    conv_of_cdIter (j := 30) (k := 0) rfl
  have htail : Conv (.letPair .one .one ListBool vunconsTrueFalse (refineVal (.var 0)))
      (consRawBool (.inr .unitTy .unitTy .star) nilBool) :=
    conv_of_cdIter (j := 30) (k := 0) rfl
  have hlen1 : Conv (.app .one lenListBool (consRawBool (.inr .unitTy .unitTy .star) nilBool)) (natLit 1) :=
    conv_of_cdIter (j := 20) (k := 0) rfl
  have hlen : Conv (.app .one lenListBool (.letPair .one .one ListBool vunconsTrueFalse (refineVal (.var 0))))
      (natLit 1) :=
    (Conv.map (fun h => ParRed.appCong (.refl _) h) htail).trans hlen1
  exact ⟨hhead_step, hhead, htail, hlen⟩

end DisplayedSelf.Core.Refinement
