/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.EvalCheck

/-!
# Zero-Cost Dependent Intersections & Stump-Style Induction (`DisplayedSelf.Core.DependentIsect`)

This module develops Kopylov–Stump dependent intersections `ι (x : A), B(x)` inside unified
`λ_GDS`, establishing:

1. **Zero-Cost Self-Refinement (`isect_zero_cost_erasure`)**:
   Self-refined `SelfUnit` and `SelfTrueBool` witnesses erase to their underlying runtime values
   (`.rUnit` and `rTrue`) with `0` pair allocations and `0` runtime projection steps.
2. **Stump-Style Dependent Induction via `isect` (`stump_isect_induction`)**:
   Following Stump (*From Realizability to Induction via Dependent Intersection*, APAL 2018),
   we construct inductive Church numerals `IndCNat := ι (n : CNat), IndCNatFiber(n)` with
   constructors `indZero`, `indSucc` and dependent eliminator `indCNat`, proving:
   - Full QTT well-typedness of `indZero`, `indSucc`, and `indCNat` in `λ_GDS`.
   - Definitional erasure identity (`erase w = erase p` by `rfl`) on both `indZero` and `indSucc`,
     so `indZero`, `indSucc`, and `indCNat` erase to pure untyped λ-terms (`λ z s. z`,
     `λ x z s. s (x z s)`, and `λ z s x. x z s`) with zero runtime pair overhead.
   - Complete operational & definitional β-computation for **both** constructors, proved once in
     `PureSteps` and projected to both `Steps` and `Conv`, plus exact multi-step evaluation and
     erasure simulation (`indCNat_toNat_all`) into derived polynomial `natTy := box ppolyNat`.
-/

namespace DisplayedSelf.Core.DependentIsect

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

/-! ## 1. Self-Refined Base Types & Zero-Cost Erasure (`isect_zero_cost_erasure`) -/

/-- Self-refined unit type `SelfUnit := ι (x : Unit), Eq Unit x star`. -/
def SelfUnit : Term :=
  .isect .unitTy (.eqTy .unitTy (.var 0) .star)

/-- Canonical inhabitant `selfStar := [star | refl star] : SelfUnit`. -/
def selfStar : Term :=
  .isectIntro .unitTy (.eqTy .unitTy (.var 0) .star) .star (.refl .star)

/-- An erased equality certificate paired with the boolean's runtime representation. -/
def trueFiber (b : Term) : Term := .sigma .zero (.eqTy boolTy b trueB) boolTy

def SelfTrueBool : Term := .isect boolTy (trueFiber (.var 0))

/-- The fiber carries reflexivity of true, and shares the base's erasure. -/
def selfTrue : Term :=
  .isectIntro boolTy (trueFiber (.var 0)) trueB
    (.pair .zero (.eqTy boolTy trueB trueB) boolTy (.refl trueB) trueB)

theorem trueFiber_wf {Γ : Ctx} {b : Term} (hb : HasZeroType Γ b boolTy) :
    HasZeroType Γ (trueFiber b) (.univ 0) :=
  HasQTypeM.sigma (HasQTypeM.eqTy HasQTypeM.boolTy_wf hb HasQTypeM.trueB_typed) HasQTypeM.boolTy_wf

theorem selfTrueBool_wf (Γ : Ctx) : HasZeroType Γ SelfTrueBool (.univ 0) :=
  HasQTypeM.isect HasQTypeM.boolTy_wf (trueFiber_wf (HasZeroType.varAt rfl rfl HasQTypeM.boolTy_wf))

theorem selfTrue_typed : HasQType [] [] selfTrue SelfTrueBool :=
  HasQTypeM.isectIntro HasQTypeM.boolTy_wf (trueFiber_wf (HasZeroType.varAt rfl rfl HasQTypeM.boolTy_wf))
    HasQTypeM.trueB_typed (HasQTypeM.pair (σ := .one) (q := .zero)
      (HasQTypeM.eqTy HasQTypeM.boolTy_wf HasQTypeM.trueB_typed HasQTypeM.trueB_typed)
      HasQTypeM.boolTy_wf (HasQTypeM.refl HasQTypeM.boolTy_wf HasQTypeM.trueB_typed) HasQTypeM.trueB_typed) (RConv.refl _)

/-- Project the erased equality certificate out of a refined boolean. -/
def trueEvidence (t : Term) : Term :=
  .letPair .zero .one (rename (· + 1) (.eqTy boolTy (.isectBase t) trueB)) (.isectFiber t) (.var 1)

theorem trueEvidence_typed {σ Γ γ t} (ht : HasQTypeM σ Γ γ t SelfTrueBool) :
    HasZeroType Γ (trueEvidence t) (.eqTy boolTy (.isectBase t) trueB) := by
  let E := Term.eqTy boolTy (.isectBase t) trueB
  have hz := demote_to_zero ht
  have hw : HasZeroType Γ E (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.boolTy_wf (HasQTypeM.isectBase hz) HasQTypeM.trueB_typed
  have hf : HasZeroType Γ (.isectFiber t) (.sigma .zero E boolTy) := HasQTypeM.isectFiber hz
  have hbody : HasZeroType (boolTy :: E :: Γ) (.var 1) (rename (· + 2) E) :=
    HasZeroType.varAt (A₀ := E) rfl rfl (hasQTypeM_weaken_prefix [boolTy, E] hw)
  have h := HasQTypeM.letPair (σ := .zero) (q := .zero) (r := .one) (C := rename (· + 1) E)
    (γ_b := zeroVec Γ.length) (by decide) hw HasQTypeM.boolTy_wf (hasQTypeM_weaken0 hw) hf
    (by rw [pairMotive_const]; exact hbody)
  simpa only [trueEvidence, HasZeroType, Mode.toGrade, Grade.zero_mul, scaleVec_zero,
    zeroVec_length, addVec_zeroVec, subst0_rename_one] using h

/-- **Zero-Cost Dependent Intersection Erasure (`isect_zero_cost_erasure`)**:
Kopylov–Stump dependent intersections `ι (x : A), B(x)` inhabit self-refined types while erasing
both introductions and base/fiber projections to the underlying runtime value (`0` pair allocations,
`0` runtime projection steps). Meanwhile, `0`-graded `.sigma .zero` erases unboxed (`rfl`), whereas
runtime `.sigma .one` allocates `.rPair` when keeping both components at mode `1`. -/
theorem isect_zero_cost_erasure :
    HasQType [] [] selfStar SelfUnit ∧
    HasQType [] [] selfTrue SelfTrueBool ∧
    erase selfStar = erase .star ∧
    erase selfTrue = rTrue ∧
    erase (.isectBase selfTrue) = rTrue ∧
    erase (.isectFiber selfTrue) = rTrue ∧
    (erase (.pair .zero .unitTy (.eqTy .unitTy (.var 0) .star) .star (.refl .star)) = .rUnit ∧
     erase (.pair .one boolTy boolTy trueB trueB) = .rPair rTrue rTrue) ∧
    RSteps (erase (.isectBase selfStar)) (erase .star) ∧
    RSteps (erase (.isectFiber selfStar)) (erase (.refl .star)) := by
  have hv0_u : HasZeroType [.unitTy] (.var 0) .unitTy :=
    HasZeroType.varAt rfl rfl HasQTypeM.unitTy
  have hFibU : HasZeroType [.unitTy] (.eqTy .unitTy (.var 0) .star) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.unitTy hv0_u HasQTypeM.star
  have hSelfStar : HasQType [] [] selfStar SelfUnit :=
    HasQTypeM.isectIntro HasQTypeM.unitTy hFibU HasQTypeM.star
      (HasQTypeM.refl HasQTypeM.unitTy HasQTypeM.star) (RConv.refl _)
  exact ⟨hSelfStar, selfTrue_typed, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, RSteps.refl _, RSteps.refl _⟩

/-! ## 2. Stump-Style Dependent Induction via `isect` (`IndCNat`, `indZero`, `indSucc`, `indCNat`) -/

/-- Polymorphic Church numeral carrier `CNat := Π (X :^0 U₀), Π (z :^ω X), Π (s :^ω (X →_ω X)), X`
in `U₁`. -/
def CNat : Term :=
  .pi .zero (.univ 0)
    (.pi .omega (.var 0)
      (.pi .omega (.pi .omega (.var 1) (.var 2)) (.var 2)))

/-- Church zero `cZero := λ (X :^0 U₀) (z :^ω X) (s :^ω X →_ω X). z`. -/
def cZero : Term :=
  .lam .zero (.univ 0)
    (.lam .omega (.var 0)
      (.lam .omega (.pi .omega (.var 1) (.var 2)) (.var 1)))

/-- Church successor template `cSuccTm m := λ X z s. s (m X z s)` for `m` in the ambient context. -/
def cSuccTm (m : Term) : Term :=
  .lam .zero (.univ 0)
    (.lam .omega (.var 0)
      (.lam .omega (.pi .omega (.var 1) (.var 2))
        (.app .omega (.var 0)
          (.app .omega (.app .omega (.app .zero (rename (· + 3) m) (.var 2)) (.var 1)) (.var 0)))))

/-- Family of `U_l`-valued motives `CNat →_0 U_l`. -/
def cNatMotiveTy (l : Nat := 0) : Term :=
  .pi .zero CNat (.univ l)

/-- Dependent inductive step type `Π (m :^0 CNat), Π (ih :^ω P m), P (cSuccTm m)` in context
`[z : P cZero, P : CNat →_0 U_l, ...]`, where `P` is bound at de Bruijn index `1`. -/
def cNatStepTy : Term :=
  .pi .zero CNat
    (.pi .omega (.app .zero (.var 2) (.var 0))
      (.app .zero (.var 3) (cSuccTm (.var 1))))

/-- Instantiated step type `Π (m :^0 CNat), Π (ih :^ω P m), P (cSuccTm m)` for a concrete motive `P`. -/
def cNatStepTyOn (P : Term) : Term :=
  .pi .zero CNat
    (.pi .omega (.app .zero (rename (· + 1) P) (.var 0))
      (.app .zero (rename (· + 2) P) (cSuccTm (.var 1))))

/-- Dependent induction fiber `IndCNatFiber` over `n : CNat` (index `0`):
`Π (P :^0 CNat →_0 U_l), Π (z :^ω P cZero), Π (s :^ω cNatStepTy), P n`. -/
def IndCNatFiber (l : Nat := 0) : Term :=
  .pi .zero (cNatMotiveTy l)
    (.pi .omega (.app .zero (.var 0) cZero)
      (.pi .omega cNatStepTy
        (.app .zero (.var 2) (.var 3))))

/-- Stump (APAL 2018) inductive natural numbers `IndCNat := ι (n : CNat), IndCNatFiber(n)`. -/
def IndCNat (l : Nat := 0) : Term :=
  .isect CNat (IndCNatFiber l)

/-- Dependent induction proof witness for `cZero`, whose erasure equals `erase cZero` (`rfl`). -/
def pZero (l : Nat := 0) : Term :=
  .lam .zero (cNatMotiveTy l)
    (.lam .omega (.app .zero (.var 0) cZero)
      (.lam .omega cNatStepTy (.var 1)))

/-- Zero constructor of `IndCNat` (`erase indZero = erase cZero = λ z s. z`). -/
def indZero (l : Nat := 0) : Term :=
  .isectIntro CNat (IndCNatFiber l) cZero (pZero l)

/-- Successor constructor `indSucc : Π (x :^ω IndCNat), IndCNat` pairing `cSuccTm (.isectBase x)`
with its dependent induction step proof at zero runtime overhead (`erase w = erase p` by `rfl`). -/
def indSucc (l : Nat := 0) : Term :=
  let wSucc := cSuccTm (.isectBase (.var 0))
  let pSucc := Term.lam .zero (cNatMotiveTy l)
    (.lam .omega (.app .zero (.var 0) cZero)
      (.lam .omega cNatStepTy
        (.app .omega (.app .zero (.var 0) (.isectBase (.var 3)))
          (.app .omega (.app .omega (.app .zero (.isectFiber (.var 3)) (.var 2)) (.var 1)) (.var 0)))))
  .lam .omega (IndCNat l) (.isectIntro CNat (IndCNatFiber l) wSucc pSucc)

/-- Dependent induction principle `indCNat` over `IndCNat` projecting `.isectFiber x` at `0` cost:
`Π (P :^0 CNat →_0 U_l), Π (z :^ω P cZero), Π (s :^ω cNatStepTy), Π (x :^ω IndCNat), P (.isectBase x)`. -/
def indCNat (l : Nat := 0) : Term :=
  .lam .zero (cNatMotiveTy l)
    (.lam .omega (.app .zero (.var 0) cZero)
      (.lam .omega cNatStepTy
        (.lam .omega (IndCNat l)
          (.app .omega (.app .omega (.app .zero (.isectFiber (.var 0)) (.var 3)) (.var 2)) (.var 1)))))

@[simp] private theorem psubst_CNat (σ : Nat → Term) : psubst σ CNat = CNat := psubst_closed σ rfl

@[simp] private theorem rename_CNat (ξ : Nat → Nat) : rename ξ CNat = CNat := by
  rw [rename_eq_psubst, psubst_CNat]

@[simp] private theorem psubst_cZero (σ : Nat → Term) : psubst σ cZero = cZero := psubst_closed σ rfl

private theorem psubst_cSuccTm (σ : Nat → Term) (m : Term) :
    psubst σ (cSuccTm m) = cSuccTm (psubst σ m) := by
  dsimp only [cSuccTm]
  simp only [psubst, liftSub]
  rw [show psubst (liftSub (liftSub (liftSub σ))) (rename (· + 3) m) = _ from liftSubN_add 3 σ m]
  rfl

@[simp] private theorem psubst_IndCNat {l : Nat} (σ : Nat → Term) : psubst σ (IndCNat l) = (IndCNat l) := psubst_closed σ rfl

theorem CNat_wf (Γ : Ctx) : HasZeroType Γ CNat (.univ 1) := by
  let Γ₁ := Term.univ 0 :: Γ
  have hv0_1 : HasZeroType Γ₁ (.var 0) (.univ 0) :=
    HasZeroType.varAt rfl rfl (HasQTypeM.univ 0)
  let Γ₂ := Term.var 0 :: Γ₁
  have hv1_2 : HasZeroType Γ₂ (.var 1) (.univ 0) :=
    HasZeroType.varAt rfl rfl (HasQTypeM.univ 0)
  have hv2_3 : HasZeroType (.var 1 :: Γ₂) (.var 2) (.univ 0) :=
    HasZeroType.varAt rfl rfl (HasQTypeM.univ 0)
  have hDomS : HasZeroType Γ₂ (.pi .omega (.var 1) (.var 2)) (.univ 0) :=
    HasQTypeM.pi hv1_2 hv2_3
  have hv2_S : HasZeroType (.pi .omega (.var 1) (.var 2) :: Γ₂) (.var 2) (.univ 0) :=
    HasQTypeM.var (σ := .zero) (Γ := .pi .omega (.var 1) (.var 2) :: Γ₂) (i := 2) (A₀ := .univ 0)
      rfl (HasQTypeM.univ 0)
  exact HasQTypeM.pi (HasQTypeM.univ 0) (HasQTypeM.pi hv0_1 (HasQTypeM.pi hDomS hv2_S))

theorem cZero_typed : HasQType [] [] cZero CNat := by
  let DomS := Term.pi .omega (.var 1) (.var 2)
  obtain ⟨_, _, hX, hRest⟩ := pi_type_inv (CNat_wf [])
  obtain ⟨_, _, hz, hStep⟩ := pi_type_inv hRest
  obtain ⟨_, _, hs, hv2_S⟩ := pi_type_inv hStep
  have hz_var : HasQType [DomS, .var 0, .univ 0] [.zero, .one, .zero] (.var 1) (.var 2) :=
    HasQType.varAt (A₀ := .var 0) rfl rfl hv2_S
  have hz_om : HasQType [DomS, .var 0, .univ 0] [.omega, .omega, .zero] (.var 1) (.var 2) :=
    HasQTypeM.subUsage hz_var (by decide)
  exact HasQTypeM.lam hX hRest (HasQTypeM.lam hz hStep (HasQTypeM.lam hs hv2_S hz_om))

theorem cZero_zero_typed (Γ : Ctx) : HasZeroType Γ cZero CNat := by
  have hw := hasQTypeM_weaken_prefix Γ (demote_to_zero cZero_typed)
  simpa [HasZeroType, zeroVec, rename_closed _ (show scopedBelow 0 cZero = true from rfl)] using hw

theorem cSuccTm_typed {σ : Mode} {Γ : Ctx} {γ : Usage} {m : Term}
    (hlen : γ.length = Γ.length)
    (hm : HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ) m CNat) :
    HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ) (cSuccTm m) CNat := by
  let DomS := Term.pi .omega (.var 1) (.var 2)
  let Γ₁ := Term.univ 0 :: Γ
  let Γ₂ := Term.var 0 :: Γ₁
  let Γ₃ := DomS :: Γ₂
  obtain ⟨_, _, hX, hRest⟩ := pi_type_inv (CNat_wf Γ)
  obtain ⟨_, _, hz, hStep⟩ := pi_type_inv hRest
  obtain ⟨_, _, hDomS, hv2_S⟩ := pi_type_inv hStep
  let p := Grade.mul σ.toGrade .omega
  have hm3 : HasQTypeM σ Γ₃ (.zero :: .zero :: .zero :: scaleVec p γ) (rename (· + 3) m) CNat := by
    have hw := hasQTypeM_weaken_prefix [DomS, .var 0, .univ 0] hm
    simpa [Γ₃, Γ₂, Γ₁, zeroVec] using hw
  have hU : HasZeroType Γ₃ (.var 2) (.univ 0) :=
    HasZeroType.varAt (A₀ := .univ 0) rfl rfl (HasQTypeM.univ 0)
  have hv2_arg : HasQTypeM (σ.mul (Mode.ofGrade .zero)) Γ₃ (zeroVec Γ₃.length) (.var 2) (.univ 0) := by
    have hm0 : σ.mul (Mode.ofGrade .zero) = .zero := by cases σ <;> rfl
    rw [hm0]; exact hU
  have happX := HasQTypeM.app (q := .zero) hm3 hv2_arg
  have htyX : subst0 (.var 2) (.pi .omega (.var 0) (.pi .omega DomS (.var 2))) =
      .pi .omega (.var 2) (.pi .omega (.pi .omega (.var 3) (.var 4)) (.var 4)) := rfl
  simp only [Mode.toGrade, Grade.mul_zero, scaleVec_zero, zeroVec_length] at happX
  rw [htyX] at happX
  have hz_var : HasQTypeM (σ.mul (Mode.ofGrade .omega)) Γ₃
      (.zero :: (σ.mul (Mode.ofGrade .omega)).toGrade :: .zero :: zeroVec Γ.length)
      (.var 1) (.var 2) :=
    HasQTypeM.var (Γ := Γ₃) (i := 1) (A₀ := .var 0) rfl hv2_S
  have happZ := HasQTypeM.app (q := .omega) happX hz_var
  have htyZ : subst0 (.var 1) (.pi .omega (.pi .omega (.var 3) (.var 4)) (.var 4)) =
      .pi .omega (.pi .omega (.var 2) (.var 3)) (.var 3) := rfl
  rw [htyZ] at happZ
  have hDomS_shift : HasZeroType Γ₃ (.pi .omega (.var 2) (.var 3)) (.univ _) :=
    hasQTypeM_weaken0 hDomS
  have hs_var_arg : HasQTypeM (σ.mul (Mode.ofGrade .omega)) Γ₃
      ((σ.mul (Mode.ofGrade .omega)).toGrade :: .zero :: .zero :: zeroVec Γ.length)
      (.var 0) (.pi .omega (.var 2) (.var 3)) :=
    HasQTypeM.var (Γ := Γ₃) (i := 0) (A₀ := DomS) rfl hDomS_shift
  have happS := HasQTypeM.app (q := .omega) happZ hs_var_arg
  have htyS : subst0 (.var 0) (.var 3) = .var 2 := rfl
  rw [htyS] at happS
  have hs_var_fun : HasQTypeM σ Γ₃
      (σ.toGrade :: .zero :: .zero :: zeroVec Γ.length)
      (.var 0) (.pi .omega (.var 2) (.var 3)) :=
    HasQTypeM.var (Γ := Γ₃) (i := 0) (A₀ := DomS) rfl hDomS_shift
  have happOuter := HasQTypeM.app (q := .omega) hs_var_fun
    (by have hm_eq : σ.mul (Mode.ofGrade .omega) = σ := by cases σ <;> rfl
        rw [hm_eq]; exact happS)
  have htyOut : subst0 (.app .omega (.app .omega (.app .zero (rename (· + 3) m) (.var 2)) (.var 1)) (.var 0))
      (.var 3) = .var 2 := rfl
  rw [htyOut] at happOuter
  have hbody_ok : HasQTypeM σ Γ₃
      (p :: p :: Grade.mul σ.toGrade .zero :: scaleVec p γ)
      (.app .omega (.var 0)
        (.app .omega (.app .omega (.app .zero (rename (· + 3) m) (.var 2)) (.var 1)) (.var 0)))
      (.var 2) := by
    cases σ with
    | zero =>
      have hz0 := zero_mode_usage happOuter
      rw [hz0] at happOuter
      simpa [Γ₃, Γ₂, Γ₁, p, Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec, hlen] using happOuter
    | one =>
      simp only [Γ₃, Γ₂, Γ₁, p, Mode.toGrade, Mode.mul, Mode.ofGrade,
        Grade.mul, List.length_cons, scaleVec, addVec, Grade.add, zeroVec, scaleVec_zeroVec] at happOuter ⊢
      have htail : addVec (zeroVec Γ.length)
          (scaleVec .omega (addVec (addVec (addVec (scaleVec .omega γ) (zeroVec Γ.length))
            (zeroVec Γ.length)) (zeroVec Γ.length))) = scaleVec .omega γ := by
        have hlen_om : (scaleVec .omega γ).length = Γ.length := by simp [hlen]
        rw [← hlen_om, addVec_zero, addVec_zero, addVec_zero, scaleVec_mul]
        dsimp only [Grade.mul]; exact zero_addVec
      rw [htail] at happOuter; exact happOuter
  exact HasQTypeM.lam hX hRest (HasQTypeM.lam hz hStep (HasQTypeM.lam hDomS hv2_S hbody_ok))

theorem cNatMotiveTy_wf (l : Nat) (Γ : Ctx) : HasZeroType Γ (cNatMotiveTy l) (.univ (l + 1)) :=
  HasQTypeM.pi (CNat_wf Γ) (HasQTypeM.univ l)

theorem IndCNatFiber_wf {l : Nat} (Γ : Ctx) : HasZeroType (CNat :: Γ) (IndCNatFiber l) (.univ (l + 1)) := by
  let Γ₀ := CNat :: Γ
  let Γ₁ := cNatMotiveTy l :: Γ₀
  have hP1 : HasZeroType Γ₁ (.var 0) (cNatMotiveTy l) :=
    HasZeroType.varAt rfl rfl (cNatMotiveTy_wf l Γ₁)
  have hZTy : HasZeroType Γ₁ (.app .zero (.var 0) cZero) (.univ l) :=
    HasZeroType.app hP1 (cZero_zero_typed Γ₁)
  let Γ₂ := Term.app .zero (.var 0) cZero :: Γ₁
  let Γ₃ := CNat :: Γ₂
  have hP3 : HasZeroType Γ₃ (.var 2) (cNatMotiveTy l) :=
    HasZeroType.varAt rfl rfl (cNatMotiveTy_wf l Γ₃)
  have hm3 : HasZeroType Γ₃ (.var 0) CNat :=
    HasZeroType.varAt rfl rfl (CNat_wf Γ₃)
  have hPm : HasZeroType Γ₃ (.app .zero (.var 2) (.var 0)) (.univ l) :=
    HasZeroType.app hP3 hm3
  let Γ₄ := Term.app .zero (.var 2) (.var 0) :: Γ₃
  have hP4 : HasZeroType Γ₄ (.var 3) (cNatMotiveTy l) :=
    HasZeroType.varAt rfl rfl (cNatMotiveTy_wf l Γ₄)
  have hm4 : HasZeroType Γ₄ (.var 1) CNat :=
    HasZeroType.varAt rfl rfl (CNat_wf Γ₄)
  have hSm4 : HasZeroType Γ₄ (cSuccTm (.var 1)) CNat := by
    have h := cSuccTm_typed (σ := .zero) (γ := zeroVec Γ₄.length) (zeroVec_length _)
      (by simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length] using hm4)
    simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length] using h
  have hPSm : HasZeroType Γ₄ (.app .zero (.var 3) (cSuccTm (.var 1))) (.univ l) :=
    HasZeroType.app hP4 hSm4
  have hStepTy : HasZeroType Γ₂ cNatStepTy (.univ (uMax 1 (uMax l l))) :=
    HasQTypeM.pi (CNat_wf Γ₂) (HasQTypeM.pi hPm hPSm)
  let Γ_end := cNatStepTy :: Γ₂
  have hP_end : HasZeroType Γ_end (.var 2) (cNatMotiveTy l) :=
    HasZeroType.varAt rfl rfl (cNatMotiveTy_wf l Γ_end)
  have hn_end : HasZeroType Γ_end (.var 3) CNat :=
    HasZeroType.varAt rfl rfl (CNat_wf Γ_end)
  have hPn : HasZeroType Γ_end (.app .zero (.var 2) (.var 3)) (.univ l) :=
    HasZeroType.app hP_end hn_end
  have level : uMax (l + 1) (uMax l (uMax (uMax 1 (uMax l l)) l)) = l + 1 := by
    apply Nat.max_eq_left
    simp [uMax, Nat.max_le]
  rw [← level]
  exact HasQTypeM.pi (cNatMotiveTy_wf l Γ₀) (HasQTypeM.pi hZTy (HasQTypeM.pi hStepTy hPn))

theorem IndCNat_wf {l : Nat} (Γ : Ctx) : HasZeroType Γ (IndCNat l) (.univ (l + 1)) :=
  HasQTypeM.isect (CNat_wf Γ) (IndCNatFiber_wf (l := l) Γ)

/-! ## Unified Pure β-Reduction Laws (Single Proof Yields Both `Steps` & `Conv`) -/

private def indArgs (P z s x : Term) := consSub P (consSub z (consSub s (consSub x varSub)))

private theorem indCNat_app_pureSteps {l : Nat} (P z s x : Term) :
    PureSteps (.app .omega (.app .omega (.app .omega (.app .zero (indCNat l) P) z) s) x)
      (.app .omega (.app .omega (.app .zero (.isectFiber x) P) z) s) := by
  have h : PureSteps (.app .omega (.app .omega (.app .omega (.app .zero (indCNat l) (.var 0)) (.var 1)) (.var 2)) (.var 3))
      (.app .omega (.app .omega (.app .zero (.isectFiber (.var 3)) (.var 0)) (.var 1)) (.var 2)) :=
    pureSteps_of_pureRunSteps (k := 4) rfl
  exact h.psubst (indArgs P z s x)

private theorem indFiber_indZero_pureSteps {l : Nat} (P z s : Term) :
    PureSteps (.app .omega (.app .omega (.app .zero (.isectFiber (indZero l)) P) z) s) z := by
  have h : PureSteps (.app .omega (.app .omega (.app .zero (.isectFiber (indZero l)) (.var 0)) (.var 1)) (.var 2)) (.var 1) :=
    pureSteps_of_pureRunSteps (k := 4) rfl
  exact h.psubst (indArgs P z s .star)

private theorem indFiber_indSucc_pureSteps {l : Nat} (P z s n : Term) :
    PureSteps (.app .omega (.app .omega (.app .zero (.isectFiber (.app .omega (indSucc l) n)) P) z) s)
      (.app .omega (.app .zero s (.isectBase n))
        (.app .omega (.app .omega (.app .zero (.isectFiber n) P) z) s)) := by
  have h : PureSteps
      (.app .omega (.app .omega (.app .zero (.isectFiber (.app .omega (indSucc l) (.var 3))) (.var 0)) (.var 1)) (.var 2))
      (.app .omega (.app .zero (.var 2) (.isectBase (.var 3)))
        (.app .omega (.app .omega (.app .zero (.isectFiber (.var 3)) (.var 0)) (.var 1)) (.var 2))) :=
    pureSteps_of_pureRunSteps (k := 5) rfl
  exact h.psubst (indArgs P z s n)

/-- Base projection of successor computes in an arbitrary surrounding context. -/
theorem indSucc_base_steps {l : Nat} (n : Term) : Steps (.isectBase (.app .omega (indSucc l) n)) (cSuccTm (.isectBase n)) := by
  have h : PureSteps (.isectBase (.app .omega (indSucc l) (.var 0))) (cSuccTm (.isectBase (.var 0))) :=
    pureSteps_of_pureRunSteps (k := 2) rfl
  simpa only [psubst, psubst_cSuccTm, show psubst (consSub n varSub) (indSucc l) = (indSucc l) from psubst_closed _ rfl,
    consSub_zero] using pureSteps_to_steps (h.psubst (consSub n varSub))

/-- The zero β-law evaluates to the base case for arbitrary open arguments. -/
theorem indCNat_indZero_pureSteps {l : Nat} (P z s : Term) :
    PureSteps (.app .omega (.app .omega (.app .omega (.app .zero (indCNat l) P) z) s) (indZero l)) z :=
  (indCNat_app_pureSteps (l := l) P z s _).trans (indFiber_indZero_pureSteps (l := l) P z s)

theorem indCNat_indZero_steps {l : Nat} (P z s : Term) :
    Steps (.app .omega (.app .omega (.app .omega (.app .zero (indCNat l) P) z) s) (indZero l)) z :=
  pureSteps_to_steps (indCNat_indZero_pureSteps (l := l) P z s)

/-- Successor evaluates to the step applied to the predecessor and its induction witness. -/
theorem indCNat_indSucc_pureSteps {l : Nat} (P z s n : Term) :
    PureSteps (.app .omega (.app .omega (.app .omega (.app .zero (indCNat l) P) z) s) (.app .omega (indSucc l) n))
      (.app .omega (.app .zero s (.isectBase n))
        (.app .omega (.app .omega (.app .zero (.isectFiber n) P) z) s)) :=
  (indCNat_app_pureSteps (l := l) P z s _).trans (indFiber_indSucc_pureSteps (l := l) P z s n)

theorem indCNat_indSucc_steps {l : Nat} (P z s n : Term) :
    Steps (.app .omega (.app .omega (.app .omega (.app .zero (indCNat l) P) z) s) (.app .omega (indSucc l) n))
      (.app .omega (.app .zero s (.isectBase n))
        (.app .omega (.app .omega (.app .zero (.isectFiber n) P) z) s)) :=
  pureSteps_to_steps (indCNat_indSucc_pureSteps (l := l) P z s n)

/-- **Successor Definitional β-Computation Law (`indCNat_indSucc_conv`)**:
`indCNat P z s (indSucc n)` converts definitionally (`Conv`) to `s (n.base) (indCNat P z s n)`. -/
theorem indCNat_indSucc_conv {l : Nat} (P z s n : Term) :
    Conv (.app .omega (.app .omega (.app .omega (.app .zero (indCNat l) P) z) s) (.app .omega (indSucc l) n))
      (.app .omega (.app .zero s (.isectBase n))
        (.app .omega (.app .omega (.app .omega (.app .zero (indCNat l) P) z) s) n)) :=
  Conv.trans
    (pureSteps_to_conv (indCNat_indSucc_pureSteps (l := l) P z s n))
    (Conv.app_right _ (Conv.symm (pureSteps_to_conv (indCNat_app_pureSteps (l := l) P z s _))))

/-- **Concrete One-Step Successor Reduction (`indCNat_indSucc_indZero_conv`)**:
`indCNat P z s (indSucc indZero)` converts definitionally to `s cZero z`. -/
theorem indCNat_indSucc_indZero_conv {l : Nat} (P z s : Term) :
    Conv (.app .omega (.app .omega (.app .omega (.app .zero (indCNat l) P) z) s) (.app .omega (indSucc l) (indZero l)))
      (.app .omega (.app .zero s cZero) z) := by
  have hc1 := indCNat_indSucc_conv (l := l) P z s (indZero l)
  have hbase : Conv (.isectBase (indZero l)) cZero :=
    Conv.par (ParRed.isectBaseBeta (ParRed.refl cZero))
  have hc0 : Conv (.app .omega (.app .omega (.app .omega (.app .zero (indCNat l) P) z) s) (indZero l)) z :=
    pureSteps_to_conv (indCNat_indZero_pureSteps (l := l) P z s)
  exact Conv.trans hc1
    (Conv.trans (Conv.app_left (Conv.app_right s hbase) _) (Conv.app_right _ hc0))

/-- Church zero supplies its own dependent induction witness at motive level `l`. -/
theorem indZero_typed (l : Nat) : HasQType [] [] (indZero l) (IndCNat l) := by
  have hFib0 := qtt_type_subst_zero (IndCNatFiber_wf (l := l) []) (demote_to_zero cZero_typed)
  change HasZeroType [] (.pi .zero (cNatMotiveTy l) (.pi .omega (.app .zero (.var 0) cZero)
    (.pi .omega cNatStepTy (.app .zero (.var 2) cZero)))) _ at hFib0
  obtain ⟨_, _, hMot0, hRest1⟩ := pi_type_inv hFib0
  obtain ⟨_, _, hZTy0, hRest2⟩ := pi_type_inv hRest1
  obtain ⟨_, _, hStep0, hRet0⟩ := pi_type_inv hRest2
  have hz_in : HasQType [cNatStepTy, .app .zero (.var 0) cZero, cNatMotiveTy l]
      [.zero, .one, .zero] (.var 1) (.app .zero (.var 2) cZero) :=
    HasQTypeM.var (σ := .one) (Γ := [cNatStepTy, .app .zero (.var 0) cZero, cNatMotiveTy l])
      (i := 1) (A₀ := .app .zero (.var 0) cZero) rfl hRet0
  have hz_om : HasQType [cNatStepTy, .app .zero (.var 0) cZero, cNatMotiveTy l]
      [.omega, .omega, .zero] (.var 1) (.app .zero (.var 2) cZero) :=
    HasQTypeM.subUsage hz_in (by decide)
  have hp0 : HasQType [] [] (pZero l) (subst0 cZero (IndCNatFiber l)) := by
    exact HasQTypeM.lam hMot0 hRest1 (HasQTypeM.lam hZTy0 hRest2 (HasQTypeM.lam hStep0 hRet0 hz_om))
  exact HasQTypeM.isectIntro (CNat_wf []) (IndCNatFiber_wf (l := l) []) cZero_typed hp0 (RConv.refl _)

/-- Church successor transports the witness while preserving its erasure. -/
theorem indSucc_typed (l : Nat) : HasQType [] [] (indSucc l) (.pi .omega (IndCNat l) (IndCNat l)) := by
  let Γx := [IndCNat l]
  have hx_var : HasQType Γx [.one] (.var 0) (IndCNat l) :=
    HasQType.varAt (A₀ := IndCNat l) rfl rfl (IndCNat_wf (l := l) Γx)
  have hx_om : HasQType Γx [.omega] (.var 0) (IndCNat l) :=
    HasQTypeM.subUsage hx_var (by decide)
  have hbase_om : HasQType Γx (scaleVec (Grade.mul Mode.one.toGrade .omega) [.omega])
      (.isectBase (.var 0)) CNat := HasQTypeM.isectBase hx_om
  have hwSucc : HasQType Γx [.omega] (cSuccTm (.isectBase (.var 0))) CNat :=
    cSuccTm_typed rfl hbase_om
  have hFibS := qtt_type_subst_zero (IndCNatFiber_wf (l := l) Γx) (demote_to_zero hwSucc)
  change HasZeroType Γx (.pi .zero (cNatMotiveTy l) (.pi .omega (.app .zero (.var 0) cZero)
    (.pi .omega cNatStepTy (.app .zero (.var 2) (cSuccTm (.isectBase (.var 3))))))) _ at hFibS
  obtain ⟨_, _, hMotS, hRestS1⟩ := pi_type_inv hFibS
  obtain ⟨_, _, hZTyS, hRestS2⟩ := pi_type_inv hRestS1
  obtain ⟨_, _, hStepS, hRetS⟩ := pi_type_inv hRestS2
  let Γs := [cNatStepTy, .app .zero (.var 0) cZero, cNatMotiveTy l, IndCNat l]
  have hx_in_s : HasQType Γs [.zero, .zero, .zero, .one] (.var 3) (IndCNat l) :=
    HasQType.varAt (A₀ := IndCNat l) rfl rfl (IndCNat_wf (l := l) Γs)
  have hx0_in_s : HasZeroType Γs (.var 3) (IndCNat l) := demote_to_zero hx_in_s
  have hfib_x := HasQTypeM.isectFiber hx_in_s
  have hP_s : HasZeroType Γs (.var 2) (cNatMotiveTy l) :=
    HasZeroType.varAt rfl rfl (cNatMotiveTy_wf l Γs)
  have happ_fibP := HasQTypeM.app (q := .zero) hfib_x hP_s
  have hz_s : HasQType Γs [.zero, .one, .zero, .zero] (.var 1) (.app .zero (.var 2) cZero) :=
    HasQType.varAt (A₀ := .app .zero (.var 0) cZero) rfl rfl
      (hasQTypeM_weaken0 (hasQTypeM_weaken0 hZTyS))
  have happ_fibZ := HasQTypeM.app (q := .omega) happ_fibP hz_s
  have hs_s : HasQType Γs [.one, .zero, .zero, .zero] (.var 0) (rename (· + 1) cNatStepTy) :=
    HasQType.varAt (A₀ := cNatStepTy) rfl rfl (hasQTypeM_weaken0 hStepS)
  have happ_ih := HasQTypeM.app (q := .omega) happ_fibZ hs_s
  have happ_sm := HasQTypeM.app (q := .zero) hs_s (HasQTypeM.isectBase hx0_in_s)
  have happ_full := HasQTypeM.app (q := .omega) happ_sm happ_ih
  simp only [Mode.toGrade, scaleVec, Grade.mul] at happ_full
  have hpSucc := HasQTypeM.lam (σ := .one) (q := .zero) (γ := [.omega]) hMotS hRestS1
    (HasQTypeM.lam (q := .omega) hZTyS hRestS2 (HasQTypeM.lam (q := .omega) hStepS hRetS happ_full))
  exact HasQTypeM.lam (IndCNat_wf (l := l) []) (IndCNat_wf (l := l) Γx)
    (HasQTypeM.isectIntro (CNat_wf Γx) (IndCNatFiber_wf (l := l) Γx) hwSucc hpSucc (RConv.refl _))

/-- The base of the input indexes the motive in the result of dependent induction. -/
theorem indCNat_typed (l : Nat) : HasQType [] [] (indCNat l)
    (.pi .zero (cNatMotiveTy l)
      (.pi .omega (.app .zero (.var 0) cZero)
        (.pi .omega cNatStepTy
          (.pi .omega (IndCNat l) (.app .zero (.var 3) (.isectBase (.var 0))))))) := by
  let Γ₁ := [cNatMotiveTy l]
  have hP1 : HasZeroType Γ₁ (.var 0) (cNatMotiveTy l) :=
    HasZeroType.varAt rfl rfl (cNatMotiveTy_wf l Γ₁)
  have hZTy : HasZeroType Γ₁ (.app .zero (.var 0) cZero) (.univ l) :=
    HasZeroType.app hP1 (cZero_zero_typed Γ₁)
  have hFib0 := qtt_type_subst_zero (IndCNatFiber_wf (l := l) []) (demote_to_zero cZero_typed)
  obtain ⟨_, _, _, hR1⟩ := pi_type_inv hFib0
  obtain ⟨_, _, _, hR2⟩ := pi_type_inv hR1
  obtain ⟨_, _, hStepWf, _⟩ := pi_type_inv hR2
  let Γ₃ := [cNatStepTy, .app .zero (.var 0) cZero, cNatMotiveTy l]
  let Γ₄ := IndCNat l :: Γ₃
  have hx_var : HasQType Γ₄ [.one, .zero, .zero, .zero] (.var 0) (IndCNat l) :=
    HasQType.varAt (A₀ := IndCNat l) rfl rfl (IndCNat_wf (l := l) Γ₄)
  have hP4 : HasZeroType Γ₄ (.var 3) (cNatMotiveTy l) :=
    HasZeroType.varAt rfl rfl (cNatMotiveTy_wf l Γ₄)
  have hRetWf : HasZeroType Γ₄ (.app .zero (.var 3) (.isectBase (.var 0))) (.univ l) :=
    HasZeroType.app hP4 (HasQTypeM.isectBase (demote_to_zero hx_var))
  have hfib0 := HasQTypeM.isectFiber hx_var
  have happ1 := HasQTypeM.app (q := .zero) hfib0 hP4
  have hz4 : HasQType Γ₄ [.zero, .zero, .one, .zero] (.var 2) (.app .zero (.var 3) cZero) :=
    HasQType.varAt (A₀ := .app .zero (.var 0) cZero) rfl rfl
      (hasQTypeM_weaken0 (hasQTypeM_weaken0 (hasQTypeM_weaken0 hZTy)))
  have happ2 := HasQTypeM.app (q := .omega) happ1 hz4
  have hs4 : HasQType Γ₄ [.zero, .one, .zero, .zero] (.var 1) (rename (· + 2) cNatStepTy) :=
    HasQType.varAt (A₀ := cNatStepTy) rfl rfl
      (hasQTypeM_weaken0 (hasQTypeM_weaken0 hStepWf))
  have happ3 := HasQTypeM.app (q := .omega) happ2 hs4
  simp only [Mode.toGrade, scaleVec, Grade.mul] at happ3
  have happ3_om : HasQType Γ₄ [.omega, .omega, .omega, .zero]
      (.app .omega (.app .omega (.app .zero (.isectFiber (.var 0)) (.var 3)) (.var 2)) (.var 1))
      (.app .zero (.var 3) (.isectBase (.var 0))) :=
    HasQTypeM.subUsage happ3 (by change SubUsage [.one, .omega, .omega, .zero] _; decide)
  have hCod3 := HasQTypeM.pi (σ := .zero) (q := .omega) (IndCNat_wf (l := l) Γ₃) hRetWf
  have hCod2 := HasQTypeM.pi (σ := .zero) (q := .omega) hStepWf hCod3
  have hCod1 := HasQTypeM.pi (σ := .zero) (q := .omega) hZTy hCod2
  exact HasQTypeM.lam (cNatMotiveTy_wf l []) hCod1
    (HasQTypeM.lam hZTy hCod2 (HasQTypeM.lam hStepWf hCod3 (HasQTypeM.lam (IndCNat_wf (l := l) Γ₃) hRetWf happ3_om)))

/-- **Stump-Style Dependent Induction via Dependent Intersection (`stump_isect_induction`)**:
Constructs `IndCNat := ι (n : CNat), IndCNatFiber(n)` with constructors `indZero`, `indSucc`
and dependent induction principle `indCNat`, proving well-typedness, zero-cost erasure, and
complete operational & definitional β-computation for both constructors. -/
theorem stump_isect_induction (l : Nat := 0) :
    HasQType [] [] (indZero l) (IndCNat l) ∧
    HasQType [] [] (indSucc l) (.pi .omega (IndCNat l) (IndCNat l)) ∧
    HasQType [] [] (indCNat l)
      (.pi .zero (cNatMotiveTy l)
        (.pi .omega (.app .zero (.var 0) cZero)
          (.pi .omega cNatStepTy
            (.pi .omega (IndCNat l) (.app .zero (.var 3) (.isectBase (.var 0))))))) ∧
    erase (indZero l) = erase cZero ∧
    erase (indSucc l) =
      .rLam (.rLam (.rLam (.rApp (.rVar 0) (.rApp (.rApp (.rVar 2) (.rVar 1)) (.rVar 0))))) ∧
    erase (indCNat l) =
      .rLam (.rLam (.rLam (.rApp (.rApp (.rVar 0) (.rVar 2)) (.rVar 1)))) ∧
    (∀ (P z s : Term),
      Steps (.app .omega (.app .omega (.app .omega (.app .zero (indCNat l) P) z) s) (indZero l)) z) ∧
    (∀ (P z s n : Term),
      Steps (.app .omega (.app .omega (.app .omega (.app .zero (indCNat l) P) z) s) (.app .omega (indSucc l) n))
        (.app .omega (.app .zero s (.isectBase n))
          (.app .omega (.app .omega (.app .zero (.isectFiber n) P) z) s)) ∧
      Conv (.app .omega (.app .omega (.app .omega (.app .zero (indCNat l) P) z) s) (.app .omega (indSucc l) n))
        (.app .omega (.app .zero s (.isectBase n))
          (.app .omega (.app .omega (.app .omega (.app .zero (indCNat l) P) z) s) n))) :=
  ⟨indZero_typed l, indSucc_typed l, indCNat_typed l, rfl, rfl, rfl,
    indCNat_indZero_steps (l := l), fun P z s n =>
      ⟨indCNat_indSucc_steps (l := l) P z s n, indCNat_indSucc_conv (l := l) P z s n⟩⟩

/-! ## 3. Exact Multi-Step Evaluation & Erasure Simulation on `IndCNat` Numerals -/

/-- Canonical `IndCNat` numerals constructed via `indZero` and `indSucc`. -/
def indNatLit : Nat → Term
  | 0     => indZero
  | k + 1 => .app .omega indSucc (indNatLit k)

/-- CPS accumulator motive `λ (_ :^0 CNat). natTy →_ω natTy` (`U₀`-valued). -/
def indNatMotive : Term :=
  .lam .zero CNat (.pi .omega natTy natTy)

/-- CPS zero base case `λ (acc :^ω natTy). acc`. -/
def indToNatZero : Term :=
  .lam .omega natTy (.var 0)

/-- CPS successor step `λ (_ :^0 CNat) (ih :^ω natTy →_ω natTy) (acc :^ω natTy). ih (succNat acc)`. -/
def indToNatStep : Term :=
  .lam .zero CNat
    (.lam .omega (.pi .omega natTy natTy)
      (.lam .omega natTy (.app .omega (.var 1) (succNat (.var 0)))))

/-- Evaluates an `IndCNat` numeral into derived polynomial `natTy` via `indCNat` in CPS accumulator
style, reducing directly under WHNF `Steps` to `natLit k` without constructor congruence rules. -/
def indToNat (n : Term) : Term :=
  .app .omega
    (.app .omega (.app .omega (.app .omega (.app .zero indCNat indNatMotive) indToNatZero) indToNatStep) n)
    zeroNat

theorem indNatLit_typed (k : Nat) : HasQType [] [] (indNatLit k) IndCNat := by
  induction k with
  | zero => exact indZero_typed 0
  | succ k ih =>
    have happ := HasQTypeM.app (σ := .one) (indSucc_typed 0) ih
    simpa [HasQType, indNatLit, subst0, psubst_IndCNat, addVec, scaleVec] using happ

/-- The accumulator program accepts any closed inhabitant of the refined Church type. -/
theorem indToNat_typed_of {n : Term} (hn : HasQType [] [] n IndCNat) : HasQType [] [] (indToNat n) natTy := by
  let Endo := Term.pi .omega natTy natTy
  have hEndo : ∀ Δ, HasZeroType Δ Endo (.univ 0) :=
    fun _ => HasQTypeM.pi HasQTypeM.natTy_wf HasQTypeM.natTy_wf
  have hMot : HasZeroType [] indNatMotive cNatMotiveTy :=
    HasQTypeM.lam (CNat_wf []) (HasQTypeM.univ 0) (hEndo [CNat])
  have h0Conv : Conv Endo (.app .zero indNatMotive cZero) :=
    Conv.symm (Conv.par (ParRed.appBeta (ParRed.refl Endo) (ParRed.refl cZero)))
  have hZTyWf : HasZeroType [] (.app .zero indNatMotive cZero) (.univ 0) :=
    HasZeroType.app hMot (cZero_zero_typed [])
  have hzRaw : HasQType [] [] indToNatZero Endo := by
    have hv := HasQTypeM.var (σ := .one) (Γ := [natTy]) (i := 0) (A₀ := natTy) rfl HasQTypeM.natTy_wf
    exact HasQTypeM.lam HasQTypeM.natTy_wf HasQTypeM.natTy_wf
      (HasQTypeM.subUsage hv (by decide))
  have hz : HasQType [] [] indToNatZero (.app .zero indNatMotive cZero) :=
    HasQTypeM.conv hzRaw hZTyWf h0Conv
  have hApp2 : HasQType [] [] (.app .omega (.app .zero indCNat indNatMotive) indToNatZero)
      (.pi .omega (cNatStepTyOn indNatMotive)
        (.pi .omega IndCNat (.app .zero indNatMotive (.isectBase (.var 0))))) :=
    HasQTypeM.app (HasQTypeM.app (indCNat_typed 0) hMot) hz
  obtain ⟨_, hPi⟩ := qtt_type_regularity hApp2
  obtain ⟨_, _, hStepTyWf, _⟩ := pi_type_inv hPi
  -- Type `indToNatStep : cNatStepTyOn indNatMotive`
  let Γ_st := [natTy, Endo, CNat]
  have hih : HasQType Γ_st [.zero, .one, .zero] (.var 1) Endo :=
    HasQType.varAt (A₀ := Endo) rfl rfl (hEndo Γ_st)
  have hacc : HasQType Γ_st [.one, .zero, .zero] (.var 0) natTy :=
    HasQType.varAt (A₀ := natTy) rfl rfl HasQTypeM.natTy_wf
  have hbody_raw := HasQTypeM.app (σ := .one) hih (HasQTypeM.succNat_typed hacc)
  have hbody : HasQType Γ_st [.omega, .omega, .zero] (.app .omega (.var 1) (succNat (.var 0))) natTy :=
    HasQTypeM.subUsage hbody_raw (by decide)
  have hStepRaw : HasQType [] [] indToNatStep (.pi .zero CNat (.pi .omega Endo Endo)) :=
    HasQTypeM.lam (CNat_wf []) (HasQTypeM.pi (hEndo [CNat]) (hEndo [Endo, CNat]))
      (HasQTypeM.lam (hEndo [CNat]) (hEndo [Endo, CNat])
        (HasQTypeM.lam HasQTypeM.natTy_wf HasQTypeM.natTy_wf hbody))
  have hStepConv : Conv (.pi .zero CNat (.pi .omega Endo Endo)) (cNatStepTyOn indNatMotive) := by
    dsimp only [cNatStepTyOn, indNatMotive]
    simp only [rename, rename_CNat]
    exact Conv.symm (Conv.par (ParRed.pi (ParRed.refl CNat)
      (ParRed.pi (ParRed.appBeta (ParRed.refl Endo) (ParRed.var 0))
        (ParRed.appBeta (ParRed.refl Endo) (ParRed.refl _)))))
  have hStep : HasQType [] [] indToNatStep (cNatStepTyOn indNatMotive) :=
    HasQTypeM.conv hStepRaw hStepTyWf hStepConv
  have hApp4 : HasQType [] []
      (.app .omega (.app .omega (.app .omega (.app .zero indCNat indNatMotive) indToNatZero) indToNatStep) n)
      (.app .zero indNatMotive (.isectBase n)) :=
    HasQTypeM.app (HasQTypeM.app hApp2 hStep) hn
  have hFun : HasQType [] []
      (.app .omega (.app .omega (.app .omega (.app .zero indCNat indNatMotive) indToNatZero) indToNatStep)
        n) Endo :=
    HasQTypeM.conv hApp4 (hEndo []) (Conv.par (ParRed.appBeta (ParRed.refl Endo) (ParRed.refl _)))
  exact HasQTypeM.app hFun HasQTypeM.zeroNat_typed

theorem indToNat_typed (k : Nat) : HasQType [] [] (indToNat (indNatLit k)) natTy :=
  indToNat_typed_of (indNatLit_typed k)

private theorem indToNatStep_beta (n f x : Term) :
    PureSteps (.app .omega (.app .omega (.app .zero indToNatStep n) f) x) (.app .omega f (succNat x)) := by
  have h : PureSteps (.app .omega (.app .omega (.app .zero indToNatStep (.var 2)) (.var 1)) (.var 0))
      (.app .omega (.var 1) (succNat (.var 0))) := pureSteps_of_pureRunSteps (k := 3) rfl
  exact h.psubst (consSub x (consSub f (consSub n varSub)))

private theorem indFiber_toNat_pureSteps (k m : Nat) :
    PureSteps
      (.app .omega
        (.app .omega (.app .omega (.app .zero (.isectFiber (indNatLit k)) indNatMotive) indToNatZero)
          indToNatStep)
        (natLit m))
      (natLit (k + m)) := by
  induction k generalizing m with
  | zero =>
    refine (PureSteps.appFun (indFiber_indZero_pureSteps (l := 0) indNatMotive indToNatZero indToNatStep)).trans ?_
    rw [Nat.zero_add]
    exact (PureSteps.single (PureStep.appBeta (q := .omega)
      (A := natTy) (body := .var 0) (a := natLit m)))
  | succ k ih =>
    refine (PureSteps.appFun (indFiber_indSucc_pureSteps (l := 0) indNatMotive indToNatZero indToNatStep (indNatLit k))).trans ?_
    refine (indToNatStep_beta _ _ _).trans ?_
    rw [show k + 1 + m = k + (m + 1) by omega]
    exact ih (m + 1)

/-- **Exact Multi-Step Operational Evaluation & Erasure Simulation for Every `IndCNat` Numeral
(`indCNat_toNat_all`)**:
For every `k : Nat`, `indToNat (indNatLit k)` is well-typed of type `natTy`, reduces via WHNF
`Steps` directly to `natLit k`, and its erased untyped λ-term reduces via `RFullParSteps` to `rNat k`. -/
theorem indCNat_toNat_all (k : Nat) :
    HasQType [] [] (indToNat (indNatLit k)) natTy ∧
    Steps (indToNat (indNatLit k)) (natLit k) ∧
    RFullParSteps (erase (indToNat (indNatLit k))) (rNat k) := by
  have hty := indToNat_typed k
  have hp : PureSteps (indToNat (indNatLit k)) (natLit k) := by
    have h := PureSteps.trans (PureSteps.appFun (indCNat_app_pureSteps (l := 0) indNatMotive indToNatZero indToNatStep (indNatLit k)))
      (indFiber_toNat_pureSteps k 0)
    simpa [indToNat, natLit, Nat.add_zero] using h
  have hst := pureSteps_to_steps hp
  exact ⟨hty, hst, erasure_soundness hty hst⟩

end DisplayedSelf.Core.DependentIsect
