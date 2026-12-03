/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Reduction

/-!
# Quantitative + Lax-Partiality Dependent Typing (`DisplayedSelf.Core.Typing`)

This module mechanizes the mode-indexed Quantitative Type Theory judgment `HasQTypeM` (`Γ ; γ ⊢^σ t : A`)
for unified `λ_GDS` over a countable cumulative universe hierarchy `U₀ : U₁ : U₂ : ⋯`, together with
mode demotion (`demote_to_zero`), mode-uniform sub-usage (`SubUsageM`), type-formation and
canonical-value inversion lemmas, derived polynomial `Bool`/`Nat` typing constructors, and
conversion embedding of all non-`Comp` operational steps (`nonComp_step_to_conv`).
-/

namespace DisplayedSelf.Core

open DisplayedSelf.Core.Grades

/-! ## Quantitative + Lax-Partiality Typing (`HasQTypeM`) -/

/-- Mode-indexed Quantitative Type Theory judgement `Γ ; γ ⊢^σ t : A` (Atkey LICS 2018):
* At `σ = .zero` (`HasZeroType`), every derivable judgement has zero runtime usage
  `γ = zeroVec Γ.length` (`0 • Γ ⊢^0 t : A`).
* At `σ = .one` (`HasQType`), `γ` records exact linear (`1`), erased (`0`), and
  unrestricted (`ω`) runtime variable usage. -/
inductive HasQTypeM : Mode → Ctx → Usage → Term → Term → Prop where
  | var {σ : Mode} {Γ : Ctx} {i : Nat} {A₀ : Term} {l : Nat} :
      lookupCtx Γ i = some A₀ →
      HasQTypeM .zero Γ (zeroVec Γ.length) (rename (· + (i + 1)) A₀) (.univ l) →
      HasQTypeM σ Γ (unitVec Γ.length i σ.toGrade) (.var i) (rename (· + (i + 1)) A₀)
  | univ {σ : Mode} {Γ : Ctx} (l : Nat) :
      HasQTypeM σ Γ (zeroVec Γ.length) (.univ l) (.univ (l + 1))
  | pi {σ : Mode} {Γ : Ctx} {q : Grade} {A B : Term} {l₁ l₂ : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero (A :: Γ) (.zero :: zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM σ Γ (zeroVec Γ.length) (.pi q A B) (.univ (uMax l₁ l₂))
  | lam {σ : Mode} {Γ : Ctx} {γ : Usage} {q : Grade} {A B body : Term} {l₁ l₂ : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero (A :: Γ) (.zero :: zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM σ (A :: Γ) (Grade.mul σ.toGrade q :: γ) body B →
      HasQTypeM σ Γ γ (.lam q A body) (.pi q A B)
  | app {σ : Mode} {Γ : Ctx} {γ₁ γ₂ : Usage} {q : Grade} {A B f a : Term} :
      HasQTypeM σ Γ γ₁ f (.pi q A B) →
      HasQTypeM (σ.mul (Mode.ofGrade q)) Γ γ₂ a A →
      HasQTypeM σ Γ (addVec γ₁ (scaleVec (Grade.mul σ.toGrade q) γ₂)) (.app q f a) (subst0 a B)
  | sigma {σ : Mode} {Γ : Ctx} {q : Grade} {A B : Term} {l₁ l₂ : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero (A :: Γ) (.zero :: zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM σ Γ (zeroVec Γ.length) (.sigma q A B) (.univ (uMax l₁ l₂))
  | pair {σ : Mode} {Γ : Ctx} {γ₁ γ₂ : Usage} {q : Grade} {A B a b : Term} {l₁ l₂ : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero (A :: Γ) (.zero :: zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM (σ.mul (Mode.ofGrade q)) Γ γ₁ a A →
      HasQTypeM σ Γ γ₂ b (subst0 a B) →
      HasQTypeM σ Γ (addVec (scaleVec (Grade.mul σ.toGrade q) γ₁) γ₂)
        (.pair q A B a b) (.sigma q A B)
  | letPair {σ : Mode} {Γ : Ctx} {γ_s γ_b : Usage} {q r : Grade}
      {A B C scrut body : Term} {l₁ l₂ l₃ : Nat} :
      r ≠ .zero →
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero (A :: Γ) (.zero :: zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM .zero (.sigma q A B :: Γ) (.zero :: zeroVec Γ.length) C (.univ l₃) →
      HasQTypeM σ Γ γ_s scrut (.sigma q A B) →
      HasQTypeM σ (B :: A :: Γ)
        (Grade.mul σ.toGrade r :: Grade.mul (Grade.mul σ.toGrade r) q :: γ_b)
        body (pairMotive q A B C) →
      HasQTypeM σ Γ (addVec (scaleVec (Grade.mul σ.toGrade r) γ_s) γ_b)
        (.letPair q r C scrut body) (subst0 scrut C)
  | eqTy {σ : Mode} {Γ : Ctx} {A x y : Term} {l : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l) →
      HasQTypeM .zero Γ (zeroVec Γ.length) x A →
      HasQTypeM .zero Γ (zeroVec Γ.length) y A →
      HasQTypeM σ Γ (zeroVec Γ.length) (.eqTy A x y) (.univ l)
  | refl {σ : Mode} {Γ : Ctx} {A x : Term} {l : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l) →
      HasQTypeM .zero Γ (zeroVec Γ.length) x A →
      HasQTypeM σ Γ (zeroVec Γ.length) (.refl x) (.eqTy A x x)
  | eqElim {σ : Mode} {Γ : Ctx} {γ : Usage} {A C reflCase x y p : Term} {l₁ l₂ : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero (A :: Γ) (.zero :: zeroVec Γ.length) C (.univ l₂) →
      HasQTypeM σ Γ γ reflCase (subst0 x C) →
      HasQTypeM .zero Γ (zeroVec Γ.length) x A →
      HasQTypeM .zero Γ (zeroVec Γ.length) y A →
      HasQTypeM .zero Γ (zeroVec Γ.length) p (.eqTy A x y) →
      HasQTypeM σ Γ γ (.eqElim A C reflCase x y p) (subst0 y C)
  | emptyTy {σ : Mode} {Γ : Ctx} :
      HasQTypeM σ Γ (zeroVec Γ.length) .empty (.univ 0)
  | absurd {σ : Mode} {Γ : Ctx} {γ : Usage} {A e : Term} {l : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l) →
      HasQTypeM σ Γ γ e .empty →
      HasQTypeM σ Γ γ (.absurd A e) A
  | unitTy {σ : Mode} {Γ : Ctx} :
      HasQTypeM σ Γ (zeroVec Γ.length) .unitTy (.univ 0)
  | star {σ : Mode} {Γ : Ctx} :
      HasQTypeM σ Γ (zeroVec Γ.length) .star .unitTy
  | unitElim {σ : Mode} {Γ : Ctx} {γ_u γ_b : Usage} {C u body : Term} {l : Nat} :
      HasQTypeM .zero (.unitTy :: Γ) (.zero :: zeroVec Γ.length) C (.univ l) →
      HasQTypeM σ Γ γ_u u .unitTy →
      HasQTypeM σ Γ γ_b body (subst0 .star C) →
      HasQTypeM σ Γ (addVec γ_u γ_b) (.unitElim C u body) (subst0 u C)
  | sumTy {σ : Mode} {Γ : Ctx} {A B : Term} {l₁ l₂ : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero Γ (zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM σ Γ (zeroVec Γ.length) (.sumTy A B) (.univ (uMax l₁ l₂))
  | inl {σ : Mode} {Γ : Ctx} {γ : Usage} {A B a : Term} {l₁ l₂ : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero Γ (zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM σ Γ γ a A →
      HasQTypeM σ Γ γ (.inl A B a) (.sumTy A B)
  | inr {σ : Mode} {Γ : Ctx} {γ : Usage} {A B b : Term} {l₁ l₂ : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero Γ (zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM σ Γ γ b B →
      HasQTypeM σ Γ γ (.inr A B b) (.sumTy A B)
  | caseSum {σ : Mode} {Γ : Ctx} {γ_s γ_br : Usage} {r : Grade}
      {C A B scrut leftBody rightBody : Term} {l₁ l₂ l₃ : Nat} :
      r ≠ .zero →
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero Γ (zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM .zero (.sumTy A B :: Γ) (.zero :: zeroVec Γ.length) C (.univ l₃) →
      HasQTypeM σ Γ γ_s scrut (.sumTy A B) →
      HasQTypeM σ (A :: Γ) (Grade.mul σ.toGrade r :: γ_br) leftBody (inlMotive A B C) →
      HasQTypeM σ (B :: Γ) (Grade.mul σ.toGrade r :: γ_br) rightBody (inrMotive A B C) →
      HasQTypeM σ Γ (addVec (scaleVec (Grade.mul σ.toGrade r) γ_s) γ_br)
        (.caseSum r C A B scrut leftBody rightBody) (subst0 scrut C)
  | box {σ : Mode} {Γ : Ctx} {P : PPolyDesc} {Pa : Term} {l : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) Pa (.univ l) →
      HasQTypeM σ Γ (zeroVec Γ.length) (.box P Pa) (.univ l)
  | roll {σ : Mode} {Γ : Ctx} {γ : Usage} {P : PPolyDesc} {Pa arg : Term} {l : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) Pa (.univ l) →
      HasQTypeM σ Γ γ arg (interpPoly P Pa (.box P Pa)) →
      HasQTypeM σ Γ γ (.roll P Pa arg) (.box P Pa)
  | indBox {σ : Mode} {Γ : Ctx} {γ_s γ_n : Usage} {P : PPolyDesc}
      {Pa M step scrut : Term} {lp l : Nat} :
      γ_s.length = Γ.length →
      HasQTypeM .zero Γ (zeroVec Γ.length) Pa (.univ lp) →
      HasQTypeM .zero (.box P Pa :: Γ) (.zero :: zeroVec Γ.length) M (.univ l) →
      HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ_s) step (indBoxStepTy P Pa M) →
      HasQTypeM σ Γ γ_n scrut (.box P Pa) →
      HasQTypeM σ Γ (addVec (scaleVec (Grade.mul σ.toGrade .omega) γ_s) γ_n)
        (.indBox P Pa M step scrut) (subst0 scrut M)
  | nuBox {σ : Mode} {Γ : Ctx} {P : PPolyDesc} {Pa : Term} {l : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) Pa (.univ l) →
      HasQTypeM σ Γ (zeroVec Γ.length) (.nuBox P Pa) (.univ l)
  | unfoldNu {σ : Mode} {Γ : Ctx} {γ_c γ_s : Usage} {P : PPolyDesc} {Pa S coalg seed : Term}
      {lp l : Nat} :
      γ_c.length = Γ.length →
      HasQTypeM .zero Γ (zeroVec Γ.length) Pa (.univ lp) →
      HasQTypeM .zero Γ (zeroVec Γ.length) S (.univ l) →
      HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ_c) coalg
        (.pi .one S (rename (· + 1) (interpPoly P Pa S))) →
      HasQTypeM σ Γ γ_s seed S →
      HasQTypeM σ Γ (addVec (scaleVec (Grade.mul σ.toGrade .omega) γ_c) γ_s)
        (.unfoldNu P Pa S coalg seed) (.nuBox P Pa)
  | outNu {σ : Mode} {Γ : Ctx} {γ : Usage} {P : PPolyDesc} {Pa t : Term} {l : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) Pa (.univ l) →
      HasQTypeM σ Γ γ t (.nuBox P Pa) →
      HasQTypeM σ Γ γ (.outNu P Pa t) (interpPoly P Pa (.nuBox P Pa))
  | ibox {σ : Mode} {Γ : Ctx} {I : PPolyDesc} {D : IPolyDesc} {Pa idx : Term} {l : Nat} :
      wfIPolyDesc I [I] D = true →
      HasQTypeM .zero Γ (zeroVec Γ.length) Pa (.univ l) →
      HasQTypeM .zero Γ (zeroVec Γ.length) idx (.box I .unitTy) →
      HasQTypeM σ Γ (zeroVec Γ.length) (.ibox I D Pa idx) (.univ l)
  | iroll {σ : Mode} {Γ : Ctx} {γ : Usage} {I : PPolyDesc} {D : IPolyDesc} {Pa idx arg : Term}
      {l : Nat} :
      wfIPolyDesc I [I] D = true →
      HasQTypeM .zero Γ (zeroVec Γ.length) Pa (.univ l) →
      HasQTypeM .zero Γ (zeroVec Γ.length) idx (.box I .unitTy) →
      HasQTypeM σ Γ γ arg (interpIPoly I D D Pa [idx]) →
      HasQTypeM σ Γ γ (.iroll I D Pa idx arg) (.ibox I D Pa idx)
  | indIBox {σ : Mode} {Γ : Ctx} {γ_s γ_n : Usage} {I : PPolyDesc} {D : IPolyDesc}
      {Pa M step idx scrut : Term} {lp l : Nat} :
      γ_s.length = Γ.length →
      wfIPolyDesc I [I] D = true →
      HasQTypeM .zero Γ (zeroVec Γ.length) Pa (.univ lp) →
      HasQTypeM .zero (.ibox I D (rename (· + 1) Pa) (.var 0) :: .box I .unitTy :: Γ)
        (.zero :: .zero :: zeroVec Γ.length) M (.univ l) →
      HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ_s) step (indIBoxStepTy I D Pa M) →
      HasQTypeM .zero Γ (zeroVec Γ.length) idx (.box I .unitTy) →
      HasQTypeM σ Γ γ_n scrut (.ibox I D Pa idx) →
      HasQTypeM σ Γ (addVec (scaleVec (Grade.mul σ.toGrade .omega) γ_s) γ_n)
        (.indIBox I D Pa M step idx scrut) (subst2 idx scrut M)
  | isect {σ : Mode} {Γ : Ctx} {A B : Term} {l₁ l₂ : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero (A :: Γ) (.zero :: zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM σ Γ (zeroVec Γ.length) (.isect A B) (.univ (uMax l₁ l₂))
  | isectIntro {σ : Mode} {Γ : Ctx} {γ : Usage} {A B w p : Term} {l₁ l₂ : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero (A :: Γ) (.zero :: zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM σ Γ γ w A →
      HasQTypeM σ Γ γ p (subst0 w B) →
      RConv (erase w) (erase p) →
      HasQTypeM σ Γ γ (.isectIntro A B w p) (.isect A B)
  | isectBase {σ : Mode} {Γ : Ctx} {γ : Usage} {A B m : Term} :
      HasQTypeM σ Γ γ m (.isect A B) →
      HasQTypeM σ Γ γ (.isectBase m) A
  | isectFiber {σ : Mode} {Γ : Ctx} {γ : Usage} {A B m : Term} :
      HasQTypeM σ Γ γ m (.isect A B) →
      HasQTypeM σ Γ γ (.isectFiber m) (subst0 (.isectBase m) B)
  | compTy {σ : Mode} {Γ : Ctx} {A : Term} {l : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l) →
      HasQTypeM σ Γ (zeroVec Γ.length) (.comp A) (.univ l)
  | ret {σ : Mode} {Γ : Ctx} {γ : Usage} {A e : Term} {l : Nat} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l) →
      HasQTypeM σ Γ γ e A →
      HasQTypeM σ Γ γ (.ret e) (.comp A)
  | bindComp {σ : Mode} {Γ : Ctx} {γ_m γ_k : Usage} {q : Grade} {A B m k : Term} {l₁ l₂ : Nat} :
      q ≠ .zero →
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero Γ (zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM σ Γ γ_m m (.comp A) →
      HasQTypeM σ (A :: Γ) (Grade.mul σ.toGrade q :: γ_k) k (.comp (rename (· + 1) B)) →
      HasQTypeM σ Γ (addVec (scaleVec (Grade.mul σ.toGrade q) γ_m) γ_k)
        (.bindComp q m k) (.comp B)
  | fixComp {σ : Mode} {Γ : Ctx} {γ : Usage} {A body : Term} {l : Nat} :
      γ.length = Γ.length →
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l) →
      HasQTypeM σ (.comp A :: Γ)
        (Grade.mul σ.toGrade .omega :: scaleVec (Grade.mul σ.toGrade .omega) γ)
        body (.comp (rename (· + 1) A)) →
      HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ) (.fixComp A body) (.comp A)
  | subUsage {Γ : Ctx} {γ' γ : Usage} {t A : Term} :
      HasQTypeM .one Γ γ' t A →
      SubUsage γ' γ →
      HasQTypeM .one Γ γ t A
  | subType {σ : Mode} {Γ : Ctx} {γ : Usage} {t A B : Term} {l : Nat} :
      HasQTypeM σ Γ γ t A →
      HasQTypeM .zero Γ (zeroVec Γ.length) B (.univ l) →
      SubType A B →
      HasQTypeM σ Γ γ t B

/-- Runtime resource-tracked QTT typing judgement `Γ ; γ ⊢^1 t : A`. -/
abbrev HasQType (Γ : Ctx) (γ : Usage) (t A : Term) : Prop :=
  HasQTypeM .one Γ γ t A

/-- Compile-time / contemplative QTT typing judgement `0 • Γ ⊢^0 t : A`. -/
abbrev HasZeroType (Γ : Ctx) (t A : Term) : Prop :=
  HasQTypeM .zero Γ (zeroVec Γ.length) t A

/-- Well-formedness of `A` as a valid type in `Γ` at zero runtime usage
(`∃ l : Nat, 0 • Γ ⊢^0 A : U_l`). -/
def ValidType (Γ : Ctx) (A : Term) : Prop :=
  ∃ l : Nat, HasZeroType Γ A (.univ l)

/-! ## Cumulativity, Conversion, & Derived Polynomial `Bool`/`Nat` Typing Helpers -/

theorem HasQTypeM.conv {σ : Mode} {Γ : Ctx} {γ : Usage} {t A B : Term} {l : Nat}
    (ht : HasQTypeM σ Γ γ t A) (hB : HasZeroType Γ B (.univ l)) (hc : Conv A B) :
    HasQTypeM σ Γ γ t B :=
  HasQTypeM.subType ht hB (SubType.conv hc)

theorem HasQTypeM.cumul {σ : Mode} {Γ : Ctx} {γ : Usage} {A : Term} {l : Nat}
    (h : HasQTypeM σ Γ γ A (.univ l)) :
    HasQTypeM σ Γ γ A (.univ (l + 1)) :=
  HasQTypeM.subType h (HasQTypeM.univ (l + 1)) (SubType.univ (Nat.le_succ l))

theorem HasQTypeM.cumul_le {σ : Mode} {Γ : Ctx} {γ : Usage} {A : Term} {l₁ l₂ : Nat}
    (hle : l₁ ≤ l₂) (h : HasQTypeM σ Γ γ A (.univ l₁)) :
    HasQTypeM σ Γ γ A (.univ l₂) :=
  HasQTypeM.subType h (HasQTypeM.univ l₂) (SubType.univ hle)

theorem HasQTypeM.cumul_zero {σ : Mode} {Γ : Ctx} {γ : Usage} {A : Term} (l : Nat)
    (h : HasQTypeM σ Γ γ A (.univ 0)) :
    HasQTypeM σ Γ γ A (.univ l) :=
  HasQTypeM.cumul_le (Nat.zero_le l) h

theorem HasQTypeM.boolTy_wf {σ : Mode} {Γ : Ctx} :
    HasQTypeM σ Γ (zeroVec Γ.length) boolTy (.univ 0) :=
  HasQTypeM.box HasQTypeM.unitTy

theorem HasQTypeM.trueB_typed {σ : Mode} {Γ : Ctx} :
    HasQTypeM σ Γ (zeroVec Γ.length) trueB boolTy :=
  HasQTypeM.roll HasQTypeM.unitTy (HasQTypeM.inl HasQTypeM.unitTy HasQTypeM.unitTy HasQTypeM.star)

theorem HasQTypeM.falseB_typed {σ : Mode} {Γ : Ctx} :
    HasQTypeM σ Γ (zeroVec Γ.length) falseB boolTy :=
  HasQTypeM.roll HasQTypeM.unitTy (HasQTypeM.inr HasQTypeM.unitTy HasQTypeM.unitTy HasQTypeM.star)

theorem HasQTypeM.natTy_wf {σ : Mode} {Γ : Ctx} :
    HasQTypeM σ Γ (zeroVec Γ.length) natTy (.univ 0) :=
  HasQTypeM.box HasQTypeM.unitTy

theorem HasQTypeM.zeroNat_typed {σ : Mode} {Γ : Ctx} :
    HasQTypeM σ Γ (zeroVec Γ.length) zeroNat natTy :=
  HasQTypeM.roll HasQTypeM.unitTy (HasQTypeM.inl HasQTypeM.unitTy (HasQTypeM.box HasQTypeM.unitTy) HasQTypeM.star)

theorem HasQTypeM.succNat_typed {σ : Mode} {Γ : Ctx} {γ : Usage} {n : Term}
    (hn : HasQTypeM σ Γ γ n natTy) :
    HasQTypeM σ Γ γ (succNat n) natTy :=
  HasQTypeM.roll HasQTypeM.unitTy (HasQTypeM.inr HasQTypeM.unitTy (HasQTypeM.box HasQTypeM.unitTy) hn)

theorem HasQTypeM.natLit_typed {σ : Mode} {Γ : Ctx} (n : Nat) :
    HasQTypeM σ Γ (zeroVec Γ.length) (natLit n) natTy := by
  induction n with
  | zero => exact HasQTypeM.zeroNat_typed
  | succ n ih => exact HasQTypeM.succNat_typed ih

/-! ## Basic Structural Properties of `HasQTypeM` -/

@[simp] theorem addVec_zeroVec (n : Nat) : addVec (zeroVec n) (zeroVec n) = zeroVec n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeroVec, addVec, ih]

/-- Look up an erased variable at its weakened type. -/
theorem HasZeroType.varAt {Γ : Ctx} {i : Nat} {A₀ A : Term} {l : Nat}
    (hlk : lookupCtx Γ i = some A₀) (hren : rename (· + (i + 1)) A₀ = A)
    (hA : HasZeroType Γ A (.univ l)) : HasZeroType Γ (.var i) A := by
  subst A
  simpa only [HasZeroType, Mode.toGrade, unitVec_zero_eq_zeroVec] using
    HasQTypeM.var (σ := .zero) hlk hA

/-- Erased application has zero usage at every binder grade. -/
theorem HasZeroType.app {Γ : Ctx} {q : Grade} {f a A B : Term}
    (hf : HasZeroType Γ f (.pi q A B)) (ha : HasZeroType Γ a A) :
    HasZeroType Γ (.app q f a) (subst0 a B) := by
  simpa only [HasZeroType, Mode.toGrade, Grade.zero_mul, scaleVec_zero, zeroVec_length, addVec_zeroVec] using
    HasQTypeM.app (σ := .zero) hf ha

/-- Runtime variable lookup at an explicitly presented type and usage vector. -/
theorem HasQType.varAt {Γ : Ctx} {γ : Usage} {i : Nat} {A₀ A : Term} {l : Nat}
    (hlk : lookupCtx Γ i = some A₀) (hren : rename (· + (i + 1)) A₀ = A)
    (hA : HasZeroType Γ A (.univ l)) (hγ : γ = unitVec Γ.length i .one := by rfl) :
    HasQType Γ γ (.var i) A := by
  subst A γ
  exact HasQTypeM.var (σ := .one) hlk hA


theorem hasQTypeM_length {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (h : HasQTypeM σ Γ γ t A) : γ.length = Γ.length := by
  induction h with
  | var => exact unitVec_length _ _ _
  | univ _ | pi _ _ | sigma _ _ | eqTy _ _ _ | refl _ _ | emptyTy | unitTy | star | sumTy _ _
  | box | nuBox | ibox _ _ | isect _ _ | compTy _ =>
      exact zeroVec_length _
  | lam _ _ _ _ _ ihb =>
      simp only [List.length_cons, Nat.succ.injEq] at ihb
      exact ihb
  | @app σ' _ γ₁ γ₂ q _ _ _ _ _ _ ihf iha =>
      have hlen : γ₁.length = (scaleVec (Grade.mul σ'.toGrade q) γ₂).length := by simp [ihf, iha]
      exact (addVec_length hlen).trans ihf
  | @pair σ' _ γ₁ γ₂ q _ _ _ _ _ _ _ _ _ _ _ _ iha ihb =>
      have hlen : (scaleVec (Grade.mul σ'.toGrade q) γ₁).length = γ₂.length := by simp [iha, ihb]
      exact (addVec_length hlen).trans (by simp [iha])
  | @letPair σ' _ γ_s γ_b _ r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihs ihb =>
      simp only [List.length_cons, Nat.succ.injEq] at ihb
      have hlen : (scaleVec (Grade.mul σ'.toGrade r) γ_s).length = γ_b.length := by simp [ihs, ihb]
      exact (addVec_length hlen).trans (by simp [ihs])
  | eqElim _ _ _ _ _ _ _ _ ihr _ _ _ => exact ihr
  | absurd _ _ _ ihe => exact ihe
  | unitElim _ _ _ _ ihu ihb =>
      exact (addVec_length (ihu.trans ihb.symm)).trans ihu
  | inl _ _ _ _ _ iha => exact iha
  | inr _ _ _ _ _ ihb => exact ihb
  | @caseSum σ' _ γ_s γ_br r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihs ihl _ =>
      simp only [List.length_cons, Nat.succ.injEq] at ihl
      have hlen : (scaleVec (Grade.mul σ'.toGrade r) γ_s).length = γ_br.length := by simp [ihs, ihl]
      exact (addVec_length hlen).trans (by simp [ihs])
  | roll _ _ _ iha => exact iha
  | @indBox σ' _ γ_s γ_n _ _ _ _ _ _ _ hlen_s _ _ _ _ _ _ _ ihn =>
      have hlen : (scaleVec (Grade.mul σ'.toGrade .omega) γ_s).length = γ_n.length := by
        simp [hlen_s, ihn]
      exact (addVec_length hlen).trans (by simp [hlen_s])
  | @unfoldNu σ' _ γ_c γ_s _ _ _ _ _ _ _ hlen_c _ _ _ _ _ _ _ ihs =>
      have hlen : (scaleVec (Grade.mul σ'.toGrade .omega) γ_c).length = γ_s.length := by
        simp [hlen_c, ihs]
      exact (addVec_length hlen).trans (by simp [hlen_c])
  | outNu _ _ _ iht => exact iht
  | iroll _ _ _ _ _ _ iha => exact iha
  | @indIBox σ' _ γ_s γ_n _ _ _ _ _ _ _ _ _ hlen_s _ _ _ _ _ _ _ _ _ _ ihn =>
      have hlen : (scaleVec (Grade.mul σ'.toGrade .omega) γ_s).length = γ_n.length := by
        simp [hlen_s, ihn]
      exact (addVec_length hlen).trans (by simp [hlen_s])
  | isectIntro _ _ _ _ _ _ _ ihw _ => exact ihw
  | isectBase _ ihm => exact ihm
  | isectFiber _ ihm => exact ihm
  | ret _ _ _ ihe => exact ihe
  | @bindComp σ' _ γ_m γ_k q _ _ _ _ _ _ _ _ _ _ _ _ _ ihm ihk =>
      simp only [List.length_cons, Nat.succ.injEq] at ihk
      have hlen : (scaleVec (Grade.mul σ'.toGrade q) γ_m).length = γ_k.length := by simp [ihm, ihk]
      exact (addVec_length hlen).trans (by simp [ihm])
  | fixComp hlen _ _ _ _ => exact (scaleVec_length _ _).trans hlen
  | subUsage _ hsub ih => exact (subUsage_length hsub).symm.trans ih
  | subType _ _ _ iht _ => exact iht

/-- Every `Mode.zero` typing judgement necessarily has `γ = zeroVec Γ.length`. -/
theorem zero_mode_usage {Γ : Ctx} {γ : Usage} {t A : Term}
    (h : HasQTypeM .zero Γ γ t A) : γ = zeroVec Γ.length := by
  generalize hm : Mode.zero = m at h
  induction h with
  | var _ _ => subst hm; exact unitVec_zero_eq_zeroVec _ _
  | univ _ | pi _ _ | sigma _ _ | eqTy _ _ _ | refl _ _ | emptyTy | unitTy | star | sumTy _ _
  | box | nuBox | ibox _ _ | isect _ _ | compTy _ => rfl
  | lam _ _ _ _ _ ihb =>
      subst hm
      have hb := ihb rfl
      cases hb
      rfl
  | @app _ Δ γ₁ γ₂ _ _ _ _ _ _ ha ihf _ =>
      subst hm
      have hlen₂ := hasQTypeM_length ha
      rw [ihf rfl]
      simp [Mode.toGrade, Grade.mul, scaleVec_zero, hlen₂]
  | @pair _ Δ γ₁ γ₂ _ _ _ _ _ _ _ _ _ ha _ _ _ _ ihb =>
      subst hm
      have hlen₁ := hasQTypeM_length ha
      rw [ihb rfl]
      simp [Mode.toGrade, Grade.mul, scaleVec_zero, hlen₁]
  | @letPair _ Δ γ_s γ_b _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs _ _ _ _ _ ihb =>
      subst hm
      have hlen_s := hasQTypeM_length hs
      have hb := ihb rfl
      cases hb
      simp [Mode.toGrade, Grade.mul, scaleVec_zero, hlen_s]
  | eqElim _ _ _ _ _ _ _ _ ihr _ _ _ => exact ihr hm
  | absurd _ _ _ ihe => exact ihe hm
  | unitElim _ _ _ _ ihu ihb =>
      subst hm
      rw [ihu rfl, ihb rfl]
      simp
  | inl _ _ _ _ _ iha => exact iha hm
  | inr _ _ _ _ _ ihb => exact ihb hm
  | caseSum _ _ _ _ hs _ _ _ _ _ ihs ihl _ =>
      subst hm
      rw [ihs rfl]
      have hl := ihl rfl
      cases hl
      simp [Mode.toGrade, Grade.mul]
  | roll _ _ _ iha => exact iha hm
  | indBox hlen_s _ _ _ _ _ _ _ ihn =>
      subst hm
      rw [ihn rfl]
      simp [Mode.toGrade, Grade.mul, scaleVec_zero, hlen_s]
  | unfoldNu hlen_c _ _ _ _ _ _ _ ihs =>
      subst hm
      rw [ihs rfl]
      simp [Mode.toGrade, Grade.mul, scaleVec_zero, hlen_c]
  | outNu _ _ _ iht => exact iht hm
  | iroll _ _ _ _ _ _ iha => exact iha hm
  | indIBox hlen_s _ _ _ _ _ _ _ _ _ _ ihn =>
      subst hm
      rw [ihn rfl]
      simp [Mode.toGrade, Grade.mul, scaleVec_zero, hlen_s]
  | isectIntro _ _ _ _ _ _ _ ihw _ => exact ihw hm
  | isectBase _ ihm => exact ihm hm
  | isectFiber _ ihm => exact ihm hm
  | ret _ _ _ ihe => exact ihe hm
  | bindComp _ _ _ hm_t _ _ _ ihm ihk =>
      subst hm
      rw [ihm rfl]
      have hk := ihk rfl
      cases hk
      simp [Mode.toGrade, Grade.mul]
  | fixComp hlen _ _ _ _ =>
      subst hm
      simp [Mode.toGrade, Grade.mul, scaleVec_zero, hlen]
  | subUsage _ _ _ => cases hm
  | subType _ _ _ iht _ => exact iht hm

/-- **Mode Demotion (`0`-Scaling)**: any derivable typing `Γ ; γ ⊢^σ t : A` can also
be contemplated at compile-time with zero runtime usage `0 • Γ ⊢^0 t : A`. -/
theorem demote_to_zero {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (h : HasQTypeM σ Γ γ t A) : HasZeroType Γ t A := by
  induction h with
  | @var _ Δ idx _ _ hlk hA =>
      dsimp only [HasZeroType]
      rw [← unitVec_zero_eq_zeroVec Δ.length idx]
      exact HasQTypeM.var hlk hA
  | univ l => exact HasQTypeM.univ l
  | pi hA hB => exact HasQTypeM.pi hA hB
  | lam hA hB _ _ _ ihb => exact HasQTypeM.lam hA hB ihb
  | @app _ Δ _ _ q _ _ _ _ _ _ ihf iha =>
      have h0 : addVec (zeroVec Δ.length)
          (scaleVec (Grade.mul Mode.zero.toGrade q) (zeroVec Δ.length)) = zeroVec Δ.length := by
        simp
      dsimp only [HasZeroType] at ihf iha ⊢
      rw [← h0]
      exact HasQTypeM.app ihf iha
  | sigma hA hB => exact HasQTypeM.sigma hA hB
  | @pair _ Δ _ _ q _ _ _ _ _ _ hA hB _ _ _ _ iha ihb =>
      have h0 : addVec (scaleVec (Grade.mul Mode.zero.toGrade q) (zeroVec Δ.length))
          (zeroVec Δ.length) = zeroVec Δ.length := by simp
      dsimp only [HasZeroType] at iha ihb ⊢
      rw [← h0]
      exact HasQTypeM.pair hA hB iha ihb
  | @letPair _ Δ _ _ q r _ _ _ _ _ _ _ _ hr hA hB hC _ _ _ _ _ ihs ihb =>
      have h0 : addVec (scaleVec (Grade.mul Mode.zero.toGrade r) (zeroVec Δ.length))
          (zeroVec Δ.length) = zeroVec Δ.length := by simp
      dsimp only [HasZeroType] at ihs ihb ⊢
      rw [← h0]
      exact HasQTypeM.letPair hr hA hB hC ihs ihb
  | eqTy hA hx hy => exact HasQTypeM.eqTy hA hx hy
  | refl hA hx => exact HasQTypeM.refl hA hx
  | eqElim hA hC _ hx hy hp _ _ ihr _ _ _ => exact HasQTypeM.eqElim hA hC ihr hx hy hp
  | emptyTy => exact HasQTypeM.emptyTy
  | absurd hA _ _ ihe => exact HasQTypeM.absurd hA ihe
  | unitTy => exact HasQTypeM.unitTy
  | star => exact HasQTypeM.star
  | @unitElim _ Δ _ _ _ _ _ _ hC _ _ _ ihu ihb =>
      have h0 : addVec (zeroVec Δ.length) (zeroVec Δ.length) = zeroVec Δ.length := by simp
      dsimp only [HasZeroType] at ihu ihb ⊢
      rw [← h0]
      exact HasQTypeM.unitElim hC ihu ihb
  | sumTy hA hB => exact HasQTypeM.sumTy hA hB
  | inl hA hB _ _ _ iha => exact HasQTypeM.inl hA hB iha
  | inr hA hB _ _ _ ihb => exact HasQTypeM.inr hA hB ihb
  | @caseSum _ Δ _ _ r _ _ _ _ _ _ _ _ _ hr hA hB hC _ _ _ _ _ _ ihs ihl ihr =>
      have h0 : addVec (scaleVec (Grade.mul Mode.zero.toGrade r) (zeroVec Δ.length))
          (zeroVec Δ.length) = zeroVec Δ.length := by simp
      dsimp only [HasZeroType] at ihs ihl ihr ⊢
      rw [← h0]
      exact HasQTypeM.caseSum hr hA hB hC ihs ihl ihr
  | box hPa => exact HasQTypeM.box hPa
  | roll hPa _ _ iha => exact HasQTypeM.roll hPa iha
  | @indBox _ Δ _ _ P Pa M step _ _ _ _ hPa hM _ _ _ _ ihst ihs =>
      have hst' : HasQTypeM .zero Δ
          (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length)) step
          (indBoxStepTy P Pa M) := by
        simpa [Mode.toGrade, Grade.mul] using ihst
      have h0 : addVec (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length))
          (zeroVec Δ.length) = zeroVec Δ.length := by simp
      dsimp only [HasZeroType] at ihs ⊢
      rw [← h0]
      exact HasQTypeM.indBox (zeroVec_length _) hPa hM hst' ihs
  | nuBox hPa => exact HasQTypeM.nuBox hPa
  | @unfoldNu _ Δ _ _ P Pa S coalg _ _ _ _ hPa hS _ _ _ _ ihc ihs =>
      have hc' : HasQTypeM .zero Δ
          (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length)) coalg
          (.pi .one S (rename (· + 1) (interpPoly P Pa S))) := by
        simpa [Mode.toGrade, Grade.mul] using ihc
      have h0 : addVec (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length))
          (zeroVec Δ.length) = zeroVec Δ.length := by simp
      dsimp only [HasZeroType] at ihs ⊢
      rw [← h0]
      exact HasQTypeM.unfoldNu (zeroVec_length _) hPa hS hc' ihs
  | outNu hPa _ _ iht => exact HasQTypeM.outNu hPa iht
  | ibox hwf hPa hidx => exact HasQTypeM.ibox hwf hPa hidx
  | iroll hwf hPa hidx _ _ _ iha => exact HasQTypeM.iroll hwf hPa hidx iha
  | @indIBox _ Δ _ _ I D Pa M step idx _ _ _ _ hwf hPa hM _ hidx _ _ _ ihst _ ihs =>
      have hst' : HasQTypeM .zero Δ
          (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length)) step
          (indIBoxStepTy I D Pa M) := by
        simpa [Mode.toGrade, Grade.mul] using ihst
      have h0 : addVec (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length))
          (zeroVec Δ.length) = zeroVec Δ.length := by simp
      dsimp only [HasZeroType] at ihs ⊢
      rw [← h0]
      exact HasQTypeM.indIBox (zeroVec_length _) hwf hPa hM hst' hidx ihs
  | isect hA hB => exact HasQTypeM.isect hA hB
  | isectIntro hA hB _ _ her _ _ ihw ihp => exact HasQTypeM.isectIntro hA hB ihw ihp her
  | isectBase _ ihm => exact HasQTypeM.isectBase ihm
  | isectFiber _ ihm => exact HasQTypeM.isectFiber ihm
  | compTy hA => exact HasQTypeM.compTy hA
  | ret hA _ _ ihe => exact HasQTypeM.ret hA ihe
  | @bindComp _ Δ _ _ q _ _ _ _ _ _ hq hA hB _ _ _ _ ihm ihk =>
      have h0 : addVec (scaleVec (Grade.mul Mode.zero.toGrade q) (zeroVec Δ.length))
          (zeroVec Δ.length) = zeroVec Δ.length := by simp
      dsimp only [HasZeroType] at ihm ihk ⊢
      rw [← h0]
      exact HasQTypeM.bindComp hq hA hB ihm ihk
  | @fixComp _ Δ _ A body _ _ hA _ _ ihb =>
      dsimp only [HasZeroType] at ihb ⊢
      have hb' : HasQTypeM .zero (.comp A :: Δ)
          (Grade.mul Mode.zero.toGrade .omega ::
            scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length))
          body (.comp (rename (· + 1) A)) := by
        simpa [Mode.toGrade, Grade.mul, zeroVec] using ihb
      have heq : scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length) =
          zeroVec Δ.length := by simp
      rw [← heq]
      exact HasQTypeM.fixComp (zeroVec_length _) hA hb'
  | subUsage _ _ ih => exact ih
  | subType _ hB hsub iht _ => exact HasQTypeM.subType iht hB hsub

/-! ## Mode-Uniform Sub-Usage (`SubUsageM`) & Usage Splitting -/

/-- Mode-indexed sub-usage relation: propositional equality at `Mode.zero` (where all usage
vectors are `zeroVec`) and linear `SubUsage` at `Mode.one`. -/
def SubUsageM : Mode → Usage → Usage → Prop
  | .zero, γ₁, γ₂ => γ₁ = γ₂
  | .one,  γ₁, γ₂ => SubUsage γ₁ γ₂

theorem SubUsageM.refl : (σ : Mode) → (γ : Usage) → SubUsageM σ γ γ
  | .zero, _ => rfl
  | .one,  γ => subUsage_refl γ

theorem SubUsageM.trans : {σ : Mode} → {γ₁ γ₂ γ₃ : Usage} →
    SubUsageM σ γ₁ γ₂ → SubUsageM σ γ₂ γ₃ → SubUsageM σ γ₁ γ₃
  | .zero, _, _, _, h₁, h₂ => Eq.trans h₁ h₂
  | .one,  _, _, _, h₁, h₂ => subUsage_trans h₁ h₂

theorem SubUsageM.length : {σ : Mode} → {γ₁ γ₂ : Usage} → SubUsageM σ γ₁ γ₂ →
    γ₁.length = γ₂.length
  | .zero, _, _, h => by rw [h]
  | .one,  _, _, h => subUsage_length h

theorem HasQTypeM.subUsageM : {σ : Mode} → {Γ : Ctx} → {γ' γ : Usage} → {t A : Term} →
    HasQTypeM σ Γ γ' t A → SubUsageM σ γ' γ → HasQTypeM σ Γ γ t A
  | .zero, _, _, _, _, _, ht, hsub => hsub ▸ ht
  | .one,  _, _, _, _, _, ht, hsub => HasQTypeM.subUsage ht hsub

theorem addVec_subUsageM : {σ : Mode} → {γ₁ γ₁' γ₂ γ₂' : Usage} →
    SubUsageM σ γ₁ γ₁' → SubUsageM σ γ₂ γ₂' →
    SubUsageM σ (addVec γ₁ γ₂) (addVec γ₁' γ₂')
  | .zero, _, _, _, _, h₁, h₂ => by dsimp [SubUsageM] at *; rw [h₁, h₂]
  | .one,  _, _, _, _, h₁, h₂ => addVec_mono h₁ h₂

theorem scaleVec_subUsageM : {σ : Mode} → (q : Grade) → {γ₁ γ₂ : Usage} →
    SubUsageM σ γ₁ γ₂ → SubUsageM σ (scaleVec q γ₁) (scaleVec q γ₂)
  | .zero, q, _, _, h => congrArg (scaleVec q) h
  | .one,  q, _, _, h => scaleVec_mono (Grade.subGrade_refl q) h

theorem zeroVec_subUsage_omegaM : {σ : Mode} → (γ : Usage) →
    SubUsageM σ (zeroVec γ.length) (scaleVec (Grade.mul σ.toGrade .omega) γ)
  | .zero, γ => by simp [SubUsageM, Mode.toGrade, Grade.mul, scaleVec_zero]
  | .one,  γ => zeroVec_subUsage_omega_scale γ

theorem subUsageM_addVec_of_zero_left : {σ : Mode} → {γ_c : Usage} → (γ : Usage) →
    SubUsageM σ (zeroVec γ.length) γ_c → SubUsageM σ γ (addVec γ_c γ)
  | .zero, _, _, hc => by
    dsimp only [SubUsageM] at hc ⊢
    rw [← hc]
    exact zero_addVec.symm
  | .one, _, _, hc => subUsage_addVec_of_zero_sub hc

theorem splitUsageAt {n₁ n₂ : Nat} {γ : Usage} (h : γ.length = n₁ + n₂) :
    ∃ γ₁ γ₂, γ = γ₁ ++ γ₂ ∧ γ₁.length = n₁ ∧ γ₂.length = n₂ := by
  induction n₁ generalizing γ with
  | zero =>
    simp only [Nat.zero_add] at h
    exact ⟨[], γ, rfl, rfl, h⟩
  | succ n₁ ih =>
    cases γ with
    | nil =>
      rw [List.length_nil, Nat.succ_add] at h
      exact Nat.noConfusion h
    | cons g gs =>
      rw [List.length_cons, Nat.succ_add] at h
      obtain ⟨γ₁, γ₂, rfl, h₁, h₂⟩ := ih (Nat.succ.inj h)
      exact ⟨g :: γ₁, γ₂, rfl, congrArg Nat.succ h₁, h₂⟩

theorem append_inj_exact {α : Type} {xs₁ xs₂ ys₁ ys₂ : List α}
    (hlen : xs₁.length = ys₁.length) (heq : xs₁ ++ xs₂ = ys₁ ++ ys₂) :
    xs₁ = ys₁ ∧ xs₂ = ys₂ := by
  induction xs₁ generalizing ys₁ with
  | nil =>
    cases ys₁ with
    | nil => exact ⟨rfl, heq⟩
    | cons _ _ => cases hlen
  | cons _ _ ih =>
    cases ys₁ with
    | nil => cases hlen
    | cons _ _ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, heq₂⟩
      obtain ⟨h₁, h₂⟩ := ih hlen heq₂
      subst h₁
      exact ⟨rfl, h₂⟩

/-! ## Type-Formation & Canonical-Value Inversion Lemmas -/

theorem pi_type_inv {σ : Mode} {Γ : Ctx} {γ : Usage} {q : Grade} {A B T : Term}
    (h : HasQTypeM σ Γ γ (.pi q A B) T) :
    ∃ l₁ l₂ : Nat, HasZeroType Γ A (.univ l₁) ∧ HasZeroType (A :: Γ) B (.univ l₂) := by
  generalize ht : Term.pi q A B = tm at h
  induction h with
  | @pi _ _ _ _ _ l₁ l₂ hA hB =>
    injection ht with _ hAeq hBeq
    subst hAeq; subst hBeq
    exact ⟨l₁, l₂, hA, hB⟩
  | subUsage _ _ ih => exact ih ht
  | subType _ _ _ ih _ => exact ih ht
  | _ => cases ht

theorem sigma_type_inv {σ : Mode} {Γ : Ctx} {γ : Usage} {q : Grade} {A B T : Term}
    (h : HasQTypeM σ Γ γ (.sigma q A B) T) :
    ∃ l₁ l₂ : Nat, HasZeroType Γ A (.univ l₁) ∧ HasZeroType (A :: Γ) B (.univ l₂) := by
  generalize ht : Term.sigma q A B = tm at h
  induction h with
  | @sigma _ _ _ _ _ l₁ l₂ hA hB =>
    injection ht with _ hAeq hBeq
    subst hAeq; subst hBeq
    exact ⟨l₁, l₂, hA, hB⟩
  | subUsage _ _ ih => exact ih ht
  | subType _ _ _ ih _ => exact ih ht
  | _ => cases ht

theorem sumTy_type_inv {σ : Mode} {Γ : Ctx} {γ : Usage} {A B T : Term}
    (h : HasQTypeM σ Γ γ (.sumTy A B) T) :
    ∃ l₁ l₂ : Nat, HasZeroType Γ A (.univ l₁) ∧ HasZeroType Γ B (.univ l₂) := by
  generalize ht : Term.sumTy A B = tm at h
  induction h with
  | @sumTy _ _ _ _ l₁ l₂ hA hB =>
    injection ht with hAeq hBeq
    subst hAeq; subst hBeq
    exact ⟨l₁, l₂, hA, hB⟩
  | subUsage _ _ ih => exact ih ht
  | subType _ _ _ ih _ => exact ih ht
  | _ => cases ht

theorem isect_type_inv {σ : Mode} {Γ : Ctx} {γ : Usage} {A B T : Term}
    (h : HasQTypeM σ Γ γ (.isect A B) T) :
    ∃ l₁ l₂ : Nat, HasZeroType Γ A (.univ l₁) ∧ HasZeroType (A :: Γ) B (.univ l₂) := by
  generalize ht : Term.isect A B = tm at h
  induction h with
  | @isect _ _ _ _ l₁ l₂ hA hB =>
    injection ht with hAeq hBeq
    subst hAeq; subst hBeq
    exact ⟨l₁, l₂, hA, hB⟩
  | subUsage _ _ ih => exact ih ht
  | subType _ _ _ ih _ => exact ih ht
  | _ => cases ht

theorem comp_type_inv {σ : Mode} {Γ : Ctx} {γ : Usage} {A T : Term}
    (h : HasQTypeM σ Γ γ (.comp A) T) :
    ∃ l : Nat, HasZeroType Γ A (.univ l) := by
  generalize ht : Term.comp A = tm at h
  induction h with
  | @compTy _ _ _ l hA =>
    injection ht with hAeq
    subst hAeq
    exact ⟨l, hA⟩
  | subUsage _ _ ih => exact ih ht
  | subType _ _ _ ih _ => exact ih ht
  | _ => cases ht

theorem ibox_type_inv {σ : Mode} {Γ : Ctx} {γ : Usage} {I : PPolyDesc} {D : IPolyDesc}
    {Pa idx T : Term} (h : HasQTypeM σ Γ γ (.ibox I D Pa idx) T) :
    wfIPolyDesc I [I] D = true ∧ ValidType Γ Pa ∧ HasZeroType Γ idx (.box I .unitTy) := by
  generalize ht : Term.ibox I D Pa idx = tm at h
  induction h with
  | @ibox _ _ _ _ _ _ l hwf hPa hidx =>
    injection ht with hI hD hP hi
    subst hI; subst hD; subst hP; subst hi
    exact ⟨hwf, ⟨l, hPa⟩, hidx⟩
  | subUsage _ _ ih => exact ih ht
  | subType _ _ _ ih _ => exact ih ht
  | _ => cases ht

theorem box_type_inv {σ : Mode} {Γ : Ctx} {γ : Usage} {P : PPolyDesc} {Pa T : Term}
    (h : HasQTypeM σ Γ γ (.box P Pa) T) : ValidType Γ Pa := by
  generalize ht : Term.box P Pa = tm at h
  induction h with
  | @box _ _ _ _ l hPa =>
    injection ht with hP hA
    subst hP; subst hA
    exact ⟨l, hPa⟩
  | subUsage _ _ ih => exact ih ht
  | subType _ _ _ ih _ => exact ih ht
  | _ => cases ht

theorem nuBox_type_inv {σ : Mode} {Γ : Ctx} {γ : Usage} {P : PPolyDesc} {Pa T : Term}
    (h : HasQTypeM σ Γ γ (.nuBox P Pa) T) : ValidType Γ Pa := by
  generalize ht : Term.nuBox P Pa = tm at h
  induction h with
  | @nuBox _ _ _ _ l hPa =>
    injection ht with hP hA
    subst hP; subst hA
    exact ⟨l, hPa⟩
  | subUsage _ _ ih => exact ih ht
  | subType _ _ _ ih _ => exact ih ht
  | _ => cases ht

theorem lam_typing_invM {σ : Mode} {Γ : Ctx} {γ : Usage} {q : Grade} {A₀ body T : Term}
    (h : HasQTypeM σ Γ γ (.lam q A₀ body) T) :
    ∃ (γ' : Usage) (B₀ : Term) (l₁ l₂ : Nat),
      SubUsageM σ γ' γ ∧
      HasZeroType Γ A₀ (.univ l₁) ∧
      HasZeroType (A₀ :: Γ) B₀ (.univ l₂) ∧
      HasQTypeM σ (A₀ :: Γ) (Grade.mul σ.toGrade q :: γ') body B₀ ∧
      SubType (.pi q A₀ B₀) T := by
  generalize ht : Term.lam q A₀ body = tm at h
  induction h with
  | @lam σ' _ γ₀ _ Dom Cod _ l₁ l₂ hA hB hbody _ _ _ =>
    injection ht with hq hDom hbd
    subst hq; subst hDom; subst hbd
    exact ⟨γ₀, Cod, l₁, l₂, SubUsageM.refl σ' γ₀, hA, hB, hbody, SubType.refl _⟩
  | subUsage _ hsub ih =>
    obtain ⟨γ', B₀, l₁, l₂, hsub', hA, hB, hbody, hst⟩ := ih ht
    exact ⟨γ', B₀, l₁, l₂, SubUsageM.trans hsub' hsub, hA, hB, hbody, hst⟩
  | subType _ _ hst' ih _ =>
    obtain ⟨γ', B₀, l₁, l₂, hsub', hA, hB, hbody, hst⟩ := ih ht
    exact ⟨γ', B₀, l₁, l₂, hsub', hA, hB, hbody, SubType.trans hst hst'⟩
  | _ => cases ht

theorem lam_typing_inv {Γ : Ctx} {γ : Usage} {q : Grade} {A₀ body T : Term}
    (h : HasQType Γ γ (.lam q A₀ body) T) :
    ∃ (γ' : Usage) (B₀ : Term) (l₁ l₂ : Nat),
      SubUsage γ' γ ∧
      HasZeroType Γ A₀ (.univ l₁) ∧
      HasZeroType (A₀ :: Γ) B₀ (.univ l₂) ∧
      HasQType (A₀ :: Γ) (q :: γ') body B₀ ∧
      SubType (.pi q A₀ B₀) T := by
  obtain ⟨γ', B₀, l₁, l₂, hsub, hA, hB, hbody, hst⟩ := lam_typing_invM h
  simp only [Mode.toGrade, Grade.one_mul] at hbody
  exact ⟨γ', B₀, l₁, l₂, hsub, hA, hB, hbody, hst⟩

theorem pair_typing_invM {σ : Mode} {Γ : Ctx} {γ : Usage} {q : Grade} {A₀ B₀ a b T : Term}
    (h : HasQTypeM σ Γ γ (.pair q A₀ B₀ a b) T) :
    ∃ (γ₁ γ₂ : Usage) (l₁ l₂ : Nat),
      SubUsageM σ (addVec (scaleVec (Grade.mul σ.toGrade q) γ₁) γ₂) γ ∧
      HasZeroType Γ A₀ (.univ l₁) ∧
      HasZeroType (A₀ :: Γ) B₀ (.univ l₂) ∧
      HasQTypeM (σ.mul (Mode.ofGrade q)) Γ γ₁ a A₀ ∧
      HasQTypeM σ Γ γ₂ b (subst0 a B₀) ∧
      Conv (.sigma q A₀ B₀) T := by
  generalize ht : Term.pair q A₀ B₀ a b = tm at h
  induction h with
  | @pair σ' _ γ₁ γ₂ _ Dom Cod _ _ l₁ l₂ hA hB ha hb _ _ _ _ =>
    injection ht with hq hDom hCod hfst hsnd
    subst hq; subst hDom; subst hCod; subst hfst; subst hsnd
    exact ⟨γ₁, γ₂, l₁, l₂, SubUsageM.refl σ' _, hA, hB, ha, hb, Conv.refl _⟩
  | subUsage _ hsub ih =>
    obtain ⟨γ₁, γ₂, l₁, l₂, hsub', hA, hB, ha, hb, hconv⟩ := ih ht
    exact ⟨γ₁, γ₂, l₁, l₂, SubUsageM.trans hsub' hsub, hA, hB, ha, hb, hconv⟩
  | subType _ _ hst ih _ =>
    obtain ⟨γ₁, γ₂, l₁, l₂, hsub', hA, hB, ha, hb, hconv⟩ := ih ht
    exact ⟨γ₁, γ₂, l₁, l₂, hsub', hA, hB, ha, hb,
      (subType_rigid_left hst rfl rfl hconv.symm).symm⟩
  | _ => cases ht

theorem pair_typing_inv {Γ : Ctx} {γ : Usage} {q : Grade} {A₀ B₀ a b T : Term}
    (h : HasQType Γ γ (.pair q A₀ B₀ a b) T) :
    ∃ (γ₁ γ₂ : Usage) (l₁ l₂ : Nat),
      SubUsage (addVec (scaleVec q γ₁) γ₂) γ ∧
      HasZeroType Γ A₀ (.univ l₁) ∧
      HasZeroType (A₀ :: Γ) B₀ (.univ l₂) ∧
      HasQTypeM (Mode.ofGrade q) Γ γ₁ a A₀ ∧
      HasQType Γ γ₂ b (subst0 a B₀) ∧
      Conv (.sigma q A₀ B₀) T := by
  obtain ⟨γ₁, γ₂, l₁, l₂, hsub, hA, hB, ha, hb, hc⟩ := pair_typing_invM h
  simp only [Mode.toGrade, Grade.one_mul, Mode.mul_one_left] at hsub ha
  exact ⟨γ₁, γ₂, l₁, l₂, hsub, hA, hB, ha, hb, hc⟩

theorem star_typing_invM {σ : Mode} {Γ : Ctx} {γ : Usage} {T : Term}
    (h : HasQTypeM σ Γ γ .star T) :
    SubUsageM σ (zeroVec Γ.length) γ ∧ Conv .unitTy T := by
  generalize ht : Term.star = tm at h
  induction h with
  | @star σ' Δ => exact ⟨SubUsageM.refl σ' (zeroVec Δ.length), Conv.refl _⟩
  | subUsage _ hsub ih =>
    obtain ⟨hsub', hc⟩ := ih ht
    exact ⟨SubUsageM.trans hsub' hsub, hc⟩
  | subType _ _ hst ih _ =>
    obtain ⟨hsub', hc⟩ := ih ht
    exact ⟨hsub', (subType_rigid_left hst rfl rfl hc.symm).symm⟩
  | _ => cases ht

theorem inl_typing_invM {σ : Mode} {Γ : Ctx} {γ : Usage} {A₀ B₀ a T : Term}
    (h : HasQTypeM σ Γ γ (.inl A₀ B₀ a) T) :
    ∃ (γ_a : Usage) (l₁ l₂ : Nat),
      SubUsageM σ γ_a γ ∧
      HasZeroType Γ A₀ (.univ l₁) ∧
      HasZeroType Γ B₀ (.univ l₂) ∧
      HasQTypeM σ Γ γ_a a A₀ ∧
      Conv (.sumTy A₀ B₀) T := by
  generalize ht : Term.inl A₀ B₀ a = tm at h
  induction h with
  | @inl σ' _ γ_a _ _ _ l₁ l₂ hA hB ha _ _ _ =>
    injection ht with hAeq hBeq haeq
    subst hAeq; subst hBeq; subst haeq
    exact ⟨γ_a, l₁, l₂, SubUsageM.refl σ' γ_a, hA, hB, ha, Conv.refl _⟩
  | subUsage _ hsub ih =>
    obtain ⟨γ_a, l₁, l₂, hsub', hA, hB, ha, hc⟩ := ih ht
    exact ⟨γ_a, l₁, l₂, SubUsageM.trans hsub' hsub, hA, hB, ha, hc⟩
  | subType _ _ hst ih _ =>
    obtain ⟨γ_a, l₁, l₂, hsub', hA, hB, ha, hc⟩ := ih ht
    exact ⟨γ_a, l₁, l₂, hsub', hA, hB, ha, (subType_rigid_left hst rfl rfl hc.symm).symm⟩
  | _ => cases ht

theorem inr_typing_invM {σ : Mode} {Γ : Ctx} {γ : Usage} {A₀ B₀ b T : Term}
    (h : HasQTypeM σ Γ γ (.inr A₀ B₀ b) T) :
    ∃ (γ_b : Usage) (l₁ l₂ : Nat),
      SubUsageM σ γ_b γ ∧
      HasZeroType Γ A₀ (.univ l₁) ∧
      HasZeroType Γ B₀ (.univ l₂) ∧
      HasQTypeM σ Γ γ_b b B₀ ∧
      Conv (.sumTy A₀ B₀) T := by
  generalize ht : Term.inr A₀ B₀ b = tm at h
  induction h with
  | @inr σ' _ γ_b _ _ _ l₁ l₂ hA hB hb _ _ _ =>
    injection ht with hAeq hBeq hbeq
    subst hAeq; subst hBeq; subst hbeq
    exact ⟨γ_b, l₁, l₂, SubUsageM.refl σ' γ_b, hA, hB, hb, Conv.refl _⟩
  | subUsage _ hsub ih =>
    obtain ⟨γ_b, l₁, l₂, hsub', hA, hB, hb, hc⟩ := ih ht
    exact ⟨γ_b, l₁, l₂, SubUsageM.trans hsub' hsub, hA, hB, hb, hc⟩
  | subType _ _ hst ih _ =>
    obtain ⟨γ_b, l₁, l₂, hsub', hA, hB, hb, hc⟩ := ih ht
    exact ⟨γ_b, l₁, l₂, hsub', hA, hB, hb, (subType_rigid_left hst rfl rfl hc.symm).symm⟩
  | _ => cases ht

theorem refl_typing_invM {σ : Mode} {Γ : Ctx} {γ : Usage} {z T : Term}
    (h : HasQTypeM σ Γ γ (.refl z) T) :
    ∃ (A₀ : Term) (l : Nat),
      SubUsageM σ (zeroVec Γ.length) γ ∧
      HasZeroType Γ A₀ (.univ l) ∧
      HasZeroType Γ z A₀ ∧
      SubType (.eqTy A₀ z z) T := by
  generalize ht : Term.refl z = tm at h
  induction h with
  | @refl σ' Δ A₀ _ l hA hz _ _ =>
    injection ht with hzeq
    subst hzeq
    exact ⟨A₀, l, SubUsageM.refl σ' (zeroVec Δ.length), hA, hz, SubType.refl _⟩
  | subUsage _ hsub ih =>
    obtain ⟨A₀, l, hsub', hA, hz, hst⟩ := ih ht
    exact ⟨A₀, l, SubUsageM.trans hsub' hsub, hA, hz, hst⟩
  | subType _ _ hst' ih _ =>
    obtain ⟨A₀, l, hsub', hA, hz, hst⟩ := ih ht
    exact ⟨A₀, l, hsub', hA, hz, SubType.trans hst hst'⟩
  | _ => cases ht

theorem roll_typing_invM {σ : Mode} {Γ : Ctx} {γ : Usage} {P : PPolyDesc} {Pa v T : Term}
    (h : HasQTypeM σ Γ γ (.roll P Pa v) T) :
    ∃ γ_v : Usage,
      SubUsageM σ γ_v γ ∧
      ValidType Γ Pa ∧
      HasQTypeM σ Γ γ_v v (interpPoly P Pa (.box P Pa)) ∧
      Conv (.box P Pa) T := by
  generalize ht : Term.roll P Pa v = tm at h
  induction h with
  | @roll σ' _ γ_v _ _ _ l hPa hv _ _ =>
    injection ht with hPeq hAeq hveq
    subst hPeq; subst hAeq; subst hveq
    exact ⟨γ_v, SubUsageM.refl σ' γ_v, ⟨l, hPa⟩, hv, Conv.refl _⟩
  | subUsage _ hsub ih =>
    obtain ⟨γ_v, hsub', hPa, hv, hc⟩ := ih ht
    exact ⟨γ_v, SubUsageM.trans hsub' hsub, hPa, hv, hc⟩
  | subType _ _ hst ih _ =>
    obtain ⟨γ_v, hsub', hPa, hv, hc⟩ := ih ht
    exact ⟨γ_v, hsub', hPa, hv, (subType_rigid_left hst rfl rfl hc.symm).symm⟩
  | _ => cases ht

theorem unfoldNu_typing_invM {σ : Mode} {Γ : Ctx} {γ : Usage} {P : PPolyDesc}
    {Pa S coalg seed T : Term}
    (h : HasQTypeM σ Γ γ (.unfoldNu P Pa S coalg seed) T) :
    ∃ (γ_c γ_s : Usage) (l : Nat),
      γ_c.length = Γ.length ∧
      SubUsageM σ (addVec (scaleVec (Grade.mul σ.toGrade .omega) γ_c) γ_s) γ ∧
      ValidType Γ Pa ∧
      HasZeroType Γ S (.univ l) ∧
      HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ_c) coalg
        (.pi .one S (rename (· + 1) (interpPoly P Pa S))) ∧
      HasQTypeM σ Γ γ_s seed S ∧
      Conv (.nuBox P Pa) T := by
  generalize ht : Term.unfoldNu P Pa S coalg seed = tm at h
  induction h with
  | @unfoldNu σ' _ γ_c γ_s _ _ _ _ _ lp l hlen hPa hS hc hs _ _ _ _ =>
    injection ht with hP hA hS' hc' hs'
    subst hP; subst hA; subst hS'; subst hc'; subst hs'
    exact ⟨γ_c, γ_s, l, hlen, SubUsageM.refl σ' _, ⟨lp, hPa⟩, hS, hc, hs, Conv.refl _⟩
  | subUsage _ hsub ih =>
    obtain ⟨γ_c, γ_s, l, hlen, hsub', hPa, hS, hc, hs, hconv⟩ := ih ht
    exact ⟨γ_c, γ_s, l, hlen, SubUsageM.trans hsub' hsub, hPa, hS, hc, hs, hconv⟩
  | subType _ _ hst ih _ =>
    obtain ⟨γ_c, γ_s, l, hlen, hsub', hPa, hS, hc, hs, hconv⟩ := ih ht
    exact ⟨γ_c, γ_s, l, hlen, hsub', hPa, hS, hc, hs,
      (subType_rigid_left hst rfl rfl hconv.symm).symm⟩
  | _ => cases ht

theorem iroll_typing_invM {σ : Mode} {Γ : Ctx} {γ : Usage}
    {I : PPolyDesc} {D : IPolyDesc} {Pa idx arg T : Term}
    (h : HasQTypeM σ Γ γ (.iroll I D Pa idx arg) T) :
    ∃ γ_a : Usage,
      SubUsageM σ γ_a γ ∧
      wfIPolyDesc I [I] D = true ∧
      ValidType Γ Pa ∧
      HasZeroType Γ idx (.box I .unitTy) ∧
      HasQTypeM σ Γ γ_a arg (interpIPoly I D D Pa [idx]) ∧
      Conv (.ibox I D Pa idx) T := by
  generalize ht : Term.iroll I D Pa idx arg = tm at h
  induction h with
  | @iroll σ' _ γ_a _ _ _ _ _ l hwf hPa hidx ha _ _ _ =>
    injection ht with hI hD hA hi ha'
    subst hI; subst hD; subst hA; subst hi; subst ha'
    exact ⟨γ_a, SubUsageM.refl σ' γ_a, hwf, ⟨l, hPa⟩, hidx, ha, Conv.refl _⟩
  | subUsage _ hsub ih =>
    obtain ⟨γ_a, hsub', hwf, hPa, hidx, ha, hc⟩ := ih ht
    exact ⟨γ_a, SubUsageM.trans hsub' hsub, hwf, hPa, hidx, ha, hc⟩
  | subType _ _ hst ih _ =>
    obtain ⟨γ_a, hsub', hwf, hPa, hidx, ha, hc⟩ := ih ht
    exact ⟨γ_a, hsub', hwf, hPa, hidx, ha, (subType_rigid_left hst rfl rfl hc.symm).symm⟩
  | _ => cases ht

theorem isectIntro_typing_invM {σ : Mode} {Γ : Ctx} {γ : Usage} {A₀ B₀ w p T : Term}
    (h : HasQTypeM σ Γ γ (.isectIntro A₀ B₀ w p) T) :
    ∃ (γ' : Usage) (l₁ l₂ : Nat),
      SubUsageM σ γ' γ ∧
      HasZeroType Γ A₀ (.univ l₁) ∧
      HasZeroType (A₀ :: Γ) B₀ (.univ l₂) ∧
      HasQTypeM σ Γ γ' w A₀ ∧
      HasQTypeM σ Γ γ' p (subst0 w B₀) ∧
      RConv (erase w) (erase p) ∧
      Conv (.isect A₀ B₀) T := by
  generalize ht : Term.isectIntro A₀ B₀ w p = tm at h
  induction h with
  | @isectIntro σ' _ γ₀ _ _ _ _ l₁ l₂ hA hB hw hp her _ _ _ _ =>
    injection ht with hAeq hBeq hweq hpeq
    subst hAeq; subst hBeq; subst hweq; subst hpeq
    exact ⟨γ₀, l₁, l₂, SubUsageM.refl σ' γ₀, hA, hB, hw, hp, her, Conv.refl _⟩
  | subUsage _ hsub ih =>
    obtain ⟨γ', l₁, l₂, hsub', hA, hB, hw, hp, her, hc⟩ := ih ht
    exact ⟨γ', l₁, l₂, SubUsageM.trans hsub' hsub, hA, hB, hw, hp, her, hc⟩
  | subType _ _ hst ih _ =>
    obtain ⟨γ', l₁, l₂, hsub', hA, hB, hw, hp, her, hc⟩ := ih ht
    exact ⟨γ', l₁, l₂, hsub', hA, hB, hw, hp, her, (subType_rigid_left hst rfl rfl hc.symm).symm⟩
  | _ => cases ht

theorem ret_typing_invM {σ : Mode} {Γ : Ctx} {γ : Usage} {v T : Term}
    (h : HasQTypeM σ Γ γ (.ret v) T) :
    ∃ (γ_v : Usage) (A₀ : Term),
      SubUsageM σ γ_v γ ∧ HasQTypeM σ Γ γ_v v A₀ ∧ SubType (.comp A₀) T := by
  generalize ht : Term.ret v = tm at h
  induction h with
  | @ret σ' _ γ_v A₀ _ _ _ he _ _ =>
    injection ht with hveq
    subst hveq
    exact ⟨γ_v, A₀, SubUsageM.refl σ' γ_v, he, SubType.refl _⟩
  | subUsage _ hsub ih =>
    obtain ⟨γ_v, A₀, hsub', hv, hst⟩ := ih ht
    exact ⟨γ_v, A₀, SubUsageM.trans hsub' hsub, hv, hst⟩
  | subType _ _ hst' ih _ =>
    obtain ⟨γ_v, A₀, hsub', hv, hst⟩ := ih ht
    exact ⟨γ_v, A₀, hsub', hv, SubType.trans hst hst'⟩
  | _ => cases ht

theorem ret_typing_inv {Γ : Ctx} {γ : Usage} {v T : Term}
    (h : HasQType Γ γ (.ret v) T) :
    ∃ (γ_v : Usage) (A₀ : Term),
      SubUsage γ_v γ ∧ HasQType Γ γ_v v A₀ ∧ SubType (.comp A₀) T :=
  ret_typing_invM h

theorem fixComp_typing_invM {σ : Mode} {Γ : Ctx} {γ : Usage} {A body T : Term}
    (h : HasQTypeM σ Γ γ (.fixComp A body) T) :
    ∃ γ₀ : Usage, γ₀.length = Γ.length ∧
      SubUsageM σ (scaleVec (Grade.mul σ.toGrade .omega) γ₀) γ ∧
      SubType (.comp A) T := by
  generalize ht : Term.fixComp A body = tm at h
  induction h with
  | @fixComp σ' _ γ₀ _ _ _ hlen _ _ _ _ =>
    injection ht with hAeq hbeq
    subst hAeq; subst hbeq
    exact ⟨γ₀, hlen, SubUsageM.refl σ' _, SubType.refl _⟩
  | subUsage _ hsub ih =>
    obtain ⟨γ₀, hlen, hsub', hst⟩ := ih ht
    exact ⟨γ₀, hlen, SubUsageM.trans hsub' hsub, hst⟩
  | subType _ _ hst' ih _ =>
    obtain ⟨γ₀, hlen, hsub', hst⟩ := ih ht
    exact ⟨γ₀, hlen, hsub', SubType.trans hst hst'⟩
  | _ => cases ht

theorem fixComp_typing_inv {Γ : Ctx} {γ : Usage} {A body T : Term}
    (h : HasQType Γ γ (.fixComp A body) T) :
    ∃ γ₀ : Usage, γ₀.length = Γ.length ∧ SubUsage (scaleVec .omega γ₀) γ := by
  obtain ⟨γ₀, hlen, hsub, _⟩ := fixComp_typing_invM h
  simp only [Mode.toGrade, Grade.one_mul] at hsub
  exact ⟨γ₀, hlen, hsub⟩

/-! ## Conversion Embedding of Pure / Non-`Comp` Operational Steps -/

/-- Every operational step `Step t t'` on a well-typed term `t : T` whose type `T` is not
convertible to `.comp _` embeds directly into parallel reduction `ParRed t t'`, because
`Step.fixUnfold`, `Step.retCong`, and `Step.bindLeft` only ever apply at type `.comp _`. -/
theorem nonComp_step_to_parRed {σ : Mode} {Γ : Ctx} {γ : Usage} {t t' T : Term}
    (ht : HasQTypeM σ Γ γ t T) (hnc : ∀ D, ¬ Conv T (.comp D)) (hs : Step t t') :
    ParRed t t' := by
  induction ht generalizing t' with
  | var | univ | pi | lam | sigma | pair
  | eqTy | refl | emptyTy | unitTy | star | sumTy | inl | inr
  | box | roll | nuBox | unfoldNu | ibox | iroll | isect | isectIntro
  | compTy => cases hs
  | ret => exact absurd (Conv.refl _) (hnc _)
  | bindComp => exact absurd (Conv.refl _) (hnc _)
  | fixComp => exact absurd (Conv.refl _) (hnc _)
  | subUsage _ _ ih => exact ih hnc hs
  | subType _ _ hsub ih _ =>
    exact ih (fun D hc => by
      obtain ⟨D', hTeq, _⟩ := subType_from_comp hsub hc
      exact hnc D' hTeq) hs
  | app _ _ ihf _ =>
    cases hs with
    | appFun hfs =>
      exact ParRed.appCong
        (ihf (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hfs)
        (ParRed.refl _)
    | appBeta => exact ParRed.appBeta (ParRed.refl _) (ParRed.refl _)
  | letPair _ _ _ _ _ _ _ _ _ ihs _ =>
    cases hs with
    | letPairScrut hss =>
      exact ParRed.letPairCong (ParRed.refl _)
        (ihs (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hss)
        (ParRed.refl _)
    | letPairBeta =>
      exact ParRed.letPairBeta (ParRed.refl _) (ParRed.refl _) (ParRed.refl _)
  | eqElim _ _ _ _ _ _ _ _ _ _ _ ihp =>
    cases hs with
    | eqElimScrut hps =>
      exact ParRed.eqElimCong (ParRed.refl _) (ParRed.refl _) (ParRed.refl _)
        (ParRed.refl _) (ParRed.refl _)
        (ihp (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hps)
    | eqElimBeta => exact ParRed.eqElimBeta (ParRed.refl _)
  | absurd _ _ _ ihe =>
    cases hs with
    | absurdScrut hes =>
      exact ParRed.absurdCong (ParRed.refl _)
        (ihe (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hes)
  | unitElim _ _ _ _ ihu _ =>
    cases hs with
    | unitElimScrut hus =>
      exact ParRed.unitElimCong (ParRed.refl _)
        (ihu (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hus)
        (ParRed.refl _)
    | unitElimBeta => exact ParRed.unitElimBeta (ParRed.refl _)
  | caseSum _ _ _ _ _ _ _ _ _ _ ihs _ _ =>
    cases hs with
    | caseSumScrut hss =>
      exact ParRed.caseSumCong (ParRed.refl _) (ParRed.refl _) (ParRed.refl _)
        (ihs (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hss)
        (ParRed.refl _) (ParRed.refl _)
    | caseSumInl => exact ParRed.caseSumInl (ParRed.refl _) (ParRed.refl _)
    | caseSumInr => exact ParRed.caseSumInr (ParRed.refl _) (ParRed.refl _)
  | indBox _ _ _ _ _ _ _ _ ihs =>
    cases hs with
    | indBoxScrut hss =>
      exact ParRed.indBoxCong (ParRed.refl _) (ParRed.refl _) (ParRed.refl _)
        (ihs (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hss)
    | indBoxBeta =>
      exact ParRed.indBoxBeta (ParRed.refl _) (ParRed.refl _) (ParRed.refl _) (ParRed.refl _)
  | outNu _ _ _ iht =>
    cases hs with
    | outNuScrut hts =>
      exact ParRed.outNuCong (ParRed.refl _)
        (iht (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hts)
    | outNuBeta =>
      exact ParRed.outNuBeta (ParRed.refl _) (ParRed.refl _) (ParRed.refl _) (ParRed.refl _)
  | indIBox _ _ _ _ _ _ _ _ _ _ _ ihs =>
    cases hs with
    | indIBoxScrut hss =>
      exact ParRed.indIBoxCong (ParRed.refl _) (ParRed.refl _) (ParRed.refl _) (ParRed.refl _)
        (ihs (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hss)
    | indIBoxBeta =>
      exact ParRed.indIBoxBeta (ParRed.refl _) (ParRed.refl _) (ParRed.refl _) (ParRed.refl _)
        (ParRed.refl _)
  | isectBase _ ihm =>
    cases hs with
    | isectBaseCong hms =>
      exact ParRed.isectBaseCong
        (ihm (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hms)
    | isectBaseBeta => exact ParRed.isectBaseBeta (ParRed.refl _)
  | isectFiber _ ihm =>
    cases hs with
    | isectFiberCong hms =>
      exact ParRed.isectFiberCong
        (ihm (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hms)
    | isectFiberBeta => exact ParRed.isectFiberBeta (ParRed.refl _)

theorem nonComp_step_to_conv {σ : Mode} {Γ : Ctx} {γ : Usage} {t t' T : Term}
    (ht : HasQTypeM σ Γ γ t T) (hnc : ∀ D, ¬ Conv T (.comp D)) (hs : Step t t') :
    Conv t t' :=
  Conv.par (nonComp_step_to_parRed ht hnc hs)

end DisplayedSelf.Core
