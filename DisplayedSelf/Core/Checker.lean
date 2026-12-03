/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.FunctorialBox

/-!
# Verified Executable Bidirectional QTT Typechecker (`DisplayedSelf.Core.Checker`)

This module implements a fuel-bounded, kernel-verified bidirectional Quantitative Type Theory
typechecker for unified `λ_GDS` over the countable cumulative universe hierarchy `U₀ : U₁ : U₂ : ⋯`,
covering all 40 core `Term` constructors, mode-indexed resource tracking (`Mode.zero` contemplative
vs. `Mode.one` linear/unrestricted), join-semilattice branch/intersection usage unification,
`ω`-scaled recursion/induction context promotion, cumulative universes, WHNF type normalization,
and Takahashi complete-development conversion checking.

## Main Definitions & Soundness Theorems
1. **Conversion, WHNF, & Resource Semilattice Helpers**:
   * `convCheck` / `convCheck_sound`: decidable conversion check via `cdIter` (`Conv A B`).
   * `whnfCheck` / `whnfCheck_conv` / `hasQTypeM_whnfCheck`: pure WHNF normalization preserving
     `HasQTypeM` via `qtt_type_regularity` and `subject_reductionM_steps`.
   * `subGradeBool`, `subUsageBool`, `subGradeMBool`, `joinGrade`, `joinUsage`, `joinUsageM`:
     decidable sub-usage checks and exact least upper bounds in `{0, 1, ω}`.
2. **Executable Bidirectional QTT Checker**:
   * `inferTypeM (fuel convFuel : Nat) (σ : Mode) (Γ : Ctx) (t : Term) : Option (Usage × Term)`
   * `checkTypeM (fuel convFuel : Nat) (σ : Mode) (Γ : Ctx) (t A : Term) : Option Usage`
   * `checkTypeOfUniv (fuel convFuel : Nat) (Γ : Ctx) (A : Term) : Option Nat`
   * `checkQType` / `checkZeroType`: boolean top-level checkers for `HasQType` and `HasZeroType`.
3. **Machine-Checked Soundness**:
   * `inferTypeM_sound`, `checkTypeM_sound`, `checkTypeOfUniv_sound`, `checkQType_sound`,
     `checkZeroType_sound`.
4. **Reflected Verification Suite (`rfl`)**:
   * One-line kernel-reflected typing proofs (`checkQType_sound rfl`) for `selfStar`, `selfTrue`,
     `indZero`, `indSucc`, `indCNat`, `polyId`, `zeroSigmaPkg`, `zeroSigmaUnpack`,
     `dupBox ppolyNat`, `directBoxZeroNeOne`, and `omegaFixLoop`.
   * One-line kernel-reflected rejection witnesses (`= false` by `rfl`) for linear duplication,
     linear discard, linear capture inside `fixComp`, and mismatched `isectIntro` erasures.
-/

namespace DisplayedSelf.Core.Checker

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.DependentIsect
open DisplayedSelf.Core.FunctorialBox

/-! ## 1. Fast Structural Boolean Equality Helpers (Zero Proof-Term Overhead in Kernel `rfl`) -/

/-- Structural boolean equality on `Grade`. -/
def gradeEq : Grade → Grade → Bool
  | .zero,  .zero  => true
  | .one,   .one   => true
  | .omega, .omega => true
  | _,      _      => false

theorem gradeEq_sound {g₁ g₂ : Grade} (h : gradeEq g₁ g₂ = true) : g₁ = g₂ := by
  cases g₁ <;> cases g₂ <;> first | rfl | cases h

/-- Boolean non-zero test on `Grade`. -/
def gradeNeZero : Grade → Bool
  | .zero => false
  | .one | .omega => true

theorem gradeNeZero_sound {g : Grade} (h : gradeNeZero g = true) : g ≠ .zero := by
  cases g <;> intro heq
  · cases h
  · cases heq
  · cases heq

/-- Structural boolean equality on `PPolyDesc`. -/
def polyDescEq : PPolyDesc → PPolyDesc → Bool
  | .void,       .void       => true
  | .unit,       .unit       => true
  | .param,      .param      => true
  | .recVar,     .recVar     => true
  | .sum P₁ P₂,  .sum Q₁ Q₂  => polyDescEq P₁ Q₁ && polyDescEq P₂ Q₂
  | .prod P₁ P₂, .prod Q₁ Q₂ => polyDescEq P₁ Q₁ && polyDescEq P₂ Q₂
  | _,           _           => false

theorem polyDescEq_sound {P Q : PPolyDesc} (h : polyDescEq P Q = true) : P = Q := by
  induction P generalizing Q <;> cases Q <;> try exact absurd h Bool.false_ne_true
  all_goals first
    | rfl
    | (simp only [polyDescEq, Bool.and_eq_true] at h; cases h; congr 1 <;> solve_by_elim)

/-- Structural boolean equality on `Term` avoiding kernel `DecidableEq` proof-term construction. -/
def termEq : Term → Term → Bool
  | .var i, .var j => Nat.beq i j
  | .univ l₁, .univ l₂ => Nat.beq l₁ l₂
  | .pi q₁ A₁ B₁, .pi q₂ A₂ B₂ =>
      gradeEq q₁ q₂ && termEq A₁ A₂ && termEq B₁ B₂
  | .lam q₁ A₁ b₁, .lam q₂ A₂ b₂ =>
      gradeEq q₁ q₂ && termEq A₁ A₂ && termEq b₁ b₂
  | .app q₁ f₁ a₁, .app q₂ f₂ a₂ =>
      gradeEq q₁ q₂ && termEq f₁ f₂ && termEq a₁ a₂
  | .sigma q₁ A₁ B₁, .sigma q₂ A₂ B₂ =>
      gradeEq q₁ q₂ && termEq A₁ A₂ && termEq B₁ B₂
  | .pair q₁ A₁ B₁ a₁ b₁, .pair q₂ A₂ B₂ a₂ b₂ =>
      gradeEq q₁ q₂ && termEq A₁ A₂ && termEq B₁ B₂ && termEq a₁ a₂ && termEq b₁ b₂
  | .letPair q₁ r₁ C₁ s₁ b₁, .letPair q₂ r₂ C₂ s₂ b₂ =>
      gradeEq q₁ q₂ && gradeEq r₁ r₂ && termEq C₁ C₂ && termEq s₁ s₂ && termEq b₁ b₂
  | .eqTy A₁ x₁ y₁, .eqTy A₂ x₂ y₂ =>
      termEq A₁ A₂ && termEq x₁ x₂ && termEq y₁ y₂
  | .refl x₁, .refl x₂ => termEq x₁ x₂
  | .eqElim A₁ C₁ r₁ x₁ y₁ p₁, .eqElim A₂ C₂ r₂ x₂ y₂ p₂ =>
      termEq A₁ A₂ && termEq C₁ C₂ && termEq r₁ r₂ &&
      termEq x₁ x₂ && termEq y₁ y₂ && termEq p₁ p₂
  | .empty, .empty => true
  | .absurd A₁ e₁, .absurd A₂ e₂ => termEq A₁ A₂ && termEq e₁ e₂
  | .unitTy, .unitTy => true
  | .star, .star => true
  | .unitElim C₁ u₁ b₁, .unitElim C₂ u₂ b₂ =>
      termEq C₁ C₂ && termEq u₁ u₂ && termEq b₁ b₂
  | .sumTy A₁ B₁, .sumTy A₂ B₂ => termEq A₁ A₂ && termEq B₁ B₂
  | .inl A₁ B₁ a₁, .inl A₂ B₂ a₂ =>
      termEq A₁ A₂ && termEq B₁ B₂ && termEq a₁ a₂
  | .inr A₁ B₁ b₁, .inr A₂ B₂ b₂ =>
      termEq A₁ A₂ && termEq B₁ B₂ && termEq b₁ b₂
  | .caseSum r₁ C₁ A₁ B₁ s₁ l₁ b₁, .caseSum r₂ C₂ A₂ B₂ s₂ l₂ b₂ =>
      gradeEq r₁ r₂ && termEq C₁ C₂ && termEq A₁ A₂ && termEq B₁ B₂ &&
      termEq s₁ s₂ && termEq l₁ l₂ && termEq b₁ b₂
  | .box P₁ Pa₁, .box P₂ Pa₂ => polyDescEq P₁ P₂ && termEq Pa₁ Pa₂
  | .roll P₁ Pa₁ a₁, .roll P₂ Pa₂ a₂ => polyDescEq P₁ P₂ && termEq Pa₁ Pa₂ && termEq a₁ a₂
  | .indBox P₁ Pa₁ M₁ st₁ s₁, .indBox P₂ Pa₂ M₂ st₂ s₂ =>
      polyDescEq P₁ P₂ && termEq Pa₁ Pa₂ && termEq M₁ M₂ && termEq st₁ st₂ && termEq s₁ s₂
  | .nuBox P₁ Pa₁, .nuBox P₂ Pa₂ => polyDescEq P₁ P₂ && termEq Pa₁ Pa₂
  | .unfoldNu P₁ Pa₁ S₁ c₁ s₁, .unfoldNu P₂ Pa₂ S₂ c₂ s₂ =>
      polyDescEq P₁ P₂ && termEq Pa₁ Pa₂ && termEq S₁ S₂ && termEq c₁ c₂ && termEq s₁ s₂
  | .outNu P₁ Pa₁ t₁, .outNu P₂ Pa₂ t₂ => polyDescEq P₁ P₂ && termEq Pa₁ Pa₂ && termEq t₁ t₂
  | .ibox I₁ D₁ Pa₁ i₁, .ibox I₂ D₂ Pa₂ i₂ =>
      polyDescEq I₁ I₂ && decide (D₁ = D₂) && termEq Pa₁ Pa₂ && termEq i₁ i₂
  | .iroll I₁ D₁ Pa₁ i₁ a₁, .iroll I₂ D₂ Pa₂ i₂ a₂ =>
      polyDescEq I₁ I₂ && decide (D₁ = D₂) && termEq Pa₁ Pa₂ && termEq i₁ i₂ && termEq a₁ a₂
  | .indIBox I₁ D₁ Pa₁ M₁ st₁ i₁ s₁, .indIBox I₂ D₂ Pa₂ M₂ st₂ i₂ s₂ =>
      polyDescEq I₁ I₂ && decide (D₁ = D₂) && termEq Pa₁ Pa₂ && termEq M₁ M₂ &&
      termEq st₁ st₂ && termEq i₁ i₂ && termEq s₁ s₂
  | .isect A₁ B₁, .isect A₂ B₂ => termEq A₁ A₂ && termEq B₁ B₂
  | .isectIntro A₁ B₁ w₁ p₁, .isectIntro A₂ B₂ w₂ p₂ =>
      termEq A₁ A₂ && termEq B₁ B₂ && termEq w₁ w₂ && termEq p₁ p₂
  | .isectBase m₁, .isectBase m₂ => termEq m₁ m₂
  | .isectFiber m₁, .isectFiber m₂ => termEq m₁ m₂
  | .comp A₁, .comp A₂ => termEq A₁ A₂
  | .ret e₁, .ret e₂ => termEq e₁ e₂
  | .bindComp q₁ m₁ k₁, .bindComp q₂ m₂ k₂ =>
      gradeEq q₁ q₂ && termEq m₁ m₂ && termEq k₁ k₂
  | .fixComp A₁ b₁, .fixComp A₂ b₂ => termEq A₁ A₂ && termEq b₁ b₂
  | _, _ => false

theorem termEq_sound {t₁ t₂ : Term} (h : termEq t₁ t₂ = true) : t₁ = t₂ := by
  induction t₁ generalizing t₂ <;> cases t₂ <;> try exact absurd h Bool.false_ne_true
  all_goals
    simp only [termEq, Bool.and_eq_true] at h
    repeat (cases ‹_ ∧ _›)
    first
      | rfl
      | (congr 1 <;> first
          | exact Nat.eq_of_beq_eq_true ‹_›
          | exact gradeEq_sound ‹_›
          | exact polyDescEq_sound ‹_›
          | exact of_decide_eq_true ‹_›
          | solve_by_elim)

/-- Structural boolean equality on `Usage`. -/
def usageEq : Usage → Usage → Bool
  | [], [] => true
  | g₁ :: γ₁, g₂ :: γ₂ => gradeEq g₁ g₂ && usageEq γ₁ γ₂
  | _, _ => false

theorem usageEq_sound {γ₁ γ₂ : Usage} (h : usageEq γ₁ γ₂ = true) : γ₁ = γ₂ := by
  induction γ₁ generalizing γ₂ with
  | nil => cases γ₂ <;> first | rfl | cases h
  | cons g₁ gs₁ ih =>
    cases γ₂ with
    | nil => cases h
    | cons g₂ gs₂ =>
      simp only [usageEq, Bool.and_eq_true] at h
      rw [gradeEq_sound h.1, ih h.2]

/-! ## 2. Decidable Conversion, WHNF Normalization, & Usage Lattice Helpers -/

/-- Fuel-bounded conversion check via iterated Takahashi complete development (`cdIter`). -/
def convCheck (fuel : Nat) (A B : Term) : Bool :=
  termEq (cdIter fuel A) (cdIter fuel B)

/-- Soundness of `convCheck`: equal `cdIter` developments imply `Conv A B`. -/
theorem convCheck_sound {fuel : Nat} {A B : Term}
    (h : convCheck fuel A B = true) : Conv A B :=
  conv_of_cdIter (termEq_sound h)

/-- Structural cumulative subtype test, exact on `ParRed`-normal forms: universe levels are
compared by `≤`, `Π` codomains, `Comp` payloads and `Eq` ambient types covariantly, and every
other position by syntactic equality. -/
def subTypeNf : Term → Term → Bool
  | .univ l₁, .univ l₂ => Nat.ble l₁ l₂
  | .pi q₁ A₁ B₁, .pi q₂ A₂ B₂ => gradeEq q₁ q₂ && termEq A₁ A₂ && subTypeNf B₁ B₂
  | .comp A, .comp B => subTypeNf A B
  | .eqTy A x₁ y₁, .eqTy B x₂ y₂ => subTypeNf A B && termEq x₁ x₂ && termEq y₁ y₂
  | A, B => termEq A B

theorem subTypeNf_sound {A B : Term} (h : subTypeNf A B = true) : SubType A B := by
  fun_induction subTypeNf A B with
  | case1 l₁ l₂ => exact SubType.univ (Nat.le_of_ble_eq_true h)
  | case2 q₁ A₁ B₁ q₂ A₂ B₂ ih =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hq, hA⟩, hB⟩ := h
    cases gradeEq_sound hq
    cases termEq_sound hA
    exact SubType.pi (Conv.refl _) (ih hB)
  | case3 A B ih => exact SubType.comp (ih h)
  | case4 A x₁ y₁ B x₂ y₂ ih =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hA, hx⟩, hy⟩ := h
    cases termEq_sound hx
    cases termEq_sound hy
    exact SubType.eqTy (ih hA) (Conv.refl _) (Conv.refl _)
  | case5 A B _ _ _ _ =>
    cases termEq_sound h
    exact SubType.refl _

/-- Fuel-bounded subtype check: `subTypeNf` on the iterated complete developments. -/
def subTypeCheck (fuel : Nat) (A B : Term) : Bool :=
  subTypeNf (cdIter fuel A) (cdIter fuel B)

theorem subTypeCheck_sound {fuel : Nat} {A B : Term}
    (h : subTypeCheck fuel A B = true) : SubType A B :=
  SubType.trans (SubType.conv (parSteps_to_conv (parSteps_cdIter fuel A)))
    (SubType.trans (subTypeNf_sound h)
      (SubType.conv (parSteps_to_conv (parSteps_cdIter fuel B)).symm))

/-- Fuel-bounded erased conversion check via iterated erased complete development. -/
def rConvCheck (fuel : Nat) (r₁ r₂ : RTerm) : Bool :=
  decide (rCdIter fuel r₁ = rCdIter fuel r₂)

theorem rConvCheck_sound {fuel : Nat} {r₁ r₂ : RTerm}
    (h : rConvCheck fuel r₁ r₂ = true) : RConv r₁ r₂ :=
  rConv_of_rCdIter (of_decide_eq_true h)

/-- Fuel-bounded weak head normal form reducer (`pureRunSteps`) for normalizing types to head forms. -/
def whnfCheck (fuel : Nat) (t : Term) : Term :=
  pureRunSteps fuel t

theorem whnfCheck_steps (fuel : Nat) (t : Term) : Steps t (whnfCheck fuel t) :=
  steps_of_pureRunSteps rfl

theorem whnfCheck_conv (fuel : Nat) (t : Term) : Conv t (whnfCheck fuel t) :=
  conv_of_pureRunSteps rfl

/-- Any well-typed judgement `Γ ; γ ⊢^σ t : T` transports directly to `whnfCheck fuel T`,
since `T` is a valid `0`-mode type (`qtt_type_regularity`) preserved by `Steps`
(`subject_reductionM_steps`) and convertible via `whnfCheck_conv`. -/
theorem hasQTypeM_whnfCheck (fuel : Nat) {σ : Mode} {Γ : Ctx} {γ : Usage} {t T : Term}
    (ht : HasQTypeM σ Γ γ t T) :
    HasQTypeM σ Γ γ t (whnfCheck fuel T) := by
  obtain ⟨_, hT⟩ := qtt_type_regularity ht
  exact HasQTypeM.conv ht
    (subject_reductionM_steps hT (whnfCheck_steps fuel T))
    (whnfCheck_conv fuel T)

/-- Decidable check for `Grade.SubGrade`. -/
abbrev subGradeBool : Grade → Grade → Bool :=
  Grade.subGradeBool

theorem subGradeBool_sound {g₁ g₂ : Grade} (h : subGradeBool g₁ g₂ = true) :
    Grade.SubGrade g₁ g₂ :=
  (Grade.subGradeBool_iff g₁ g₂).mp h

/-- Decidable pointwise check for `SubUsage`. -/
def subUsageBool : Usage → Usage → Bool
  | [], [] => true
  | g₁ :: γ₁, g₂ :: γ₂ => subGradeBool g₁ g₂ && subUsageBool γ₁ γ₂
  | _, _ => false

theorem subUsageBool_sound {γ₁ γ₂ : Usage} (h : subUsageBool γ₁ γ₂ = true) :
    SubUsage γ₁ γ₂ := by
  induction γ₁ generalizing γ₂ with
  | nil =>
    cases γ₂ with
    | nil => exact SubUsage.nil
    | cons _ _ => cases h
  | cons g₁ gs₁ ih =>
    cases γ₂ with
    | nil => cases h
    | cons g₂ gs₂ =>
      simp only [subUsageBool, Bool.and_eq_true] at h
      exact SubUsage.cons (subGradeBool_sound h.1) (ih h.2)

/-- Mode-indexed binder-grade compatibility check (`=` at `Mode.zero`, `SubGrade` at `Mode.one`). -/
def subGradeMBool : Mode → Grade → Grade → Bool
  | .zero, g₁, g₂ => gradeEq g₁ g₂
  | .one,  g₁, g₂ => subGradeBool g₁ g₂

theorem cons_subUsageM {σ : Mode} {g₁ g₂ : Grade} {γ₁ γ₂ : Usage}
    (hg : subGradeMBool σ g₁ g₂ = true) (hγ : SubUsageM σ γ₁ γ₂) :
    SubUsageM σ (g₁ :: γ₁) (g₂ :: γ₂) := by
  cases σ with
  | zero =>
    dsimp only [SubUsageM] at hγ ⊢
    rw [gradeEq_sound hg, hγ]
  | one =>
    exact SubUsage.cons (subGradeBool_sound hg) hγ

/-- Exact least upper bound in `(Grade, SubGrade)`: `0 ⊔ 0 = 0`, `1 ⊔ 1 = 1`, and `ω` otherwise. -/
def joinGrade : Grade → Grade → Grade
  | .zero, .zero => .zero
  | .one,  .one  => .one
  | _,     _     => .omega

theorem subGrade_join_left (g₁ g₂ : Grade) : Grade.SubGrade g₁ (joinGrade g₁ g₂) := by
  cases g₁ <;> cases g₂ <;> first
    | exact Grade.SubGrade.zero_refl
    | exact Grade.SubGrade.one_refl
    | exact Grade.SubGrade.zero_omega
    | exact Grade.SubGrade.one_omega
    | exact Grade.SubGrade.omega_refl

theorem subGrade_join_right (g₁ g₂ : Grade) : Grade.SubGrade g₂ (joinGrade g₁ g₂) := by
  cases g₁ <;> cases g₂ <;> first
    | exact Grade.SubGrade.zero_refl
    | exact Grade.SubGrade.one_refl
    | exact Grade.SubGrade.zero_omega
    | exact Grade.SubGrade.one_omega
    | exact Grade.SubGrade.omega_refl

/-- Pointwise join of equal-length usage vectors. -/
def joinUsage : Usage → Usage → Option Usage
  | [], [] => some []
  | g₁ :: γ₁, g₂ :: γ₂ => (joinUsage γ₁ γ₂).map (joinGrade g₁ g₂ :: ·)
  | _, _ => none

theorem joinUsage_sound {γ₁ γ₂ γ : Usage} (h : joinUsage γ₁ γ₂ = some γ) :
    SubUsage γ₁ γ ∧ SubUsage γ₂ γ := by
  induction γ₁ generalizing γ₂ γ with
  | nil =>
    cases γ₂ with
    | nil => cases h; exact ⟨SubUsage.nil, SubUsage.nil⟩
    | cons _ _ => cases h
  | cons g₁ gs₁ ih =>
    cases γ₂ with
    | nil => cases h
    | cons g₂ gs₂ =>
      obtain ⟨gs, hgs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h₁, h₂⟩ := ih hgs
      exact ⟨SubUsage.cons (subGrade_join_left g₁ g₂) h₁,
             SubUsage.cons (subGrade_join_right g₁ g₂) h₂⟩

/-- Mode-indexed usage join unifying branch and intersection witnesses. -/
def joinUsageM : Mode → Usage → Usage → Option Usage
  | .zero, γ₁, γ₂ => if usageEq γ₁ γ₂ then some γ₁ else none
  | .one,  γ₁, γ₂ => joinUsage γ₁ γ₂

theorem joinUsageM_sound {σ : Mode} {γ₁ γ₂ γ : Usage}
    (h : joinUsageM σ γ₁ γ₂ = some γ) :
    SubUsageM σ γ₁ γ ∧ SubUsageM σ γ₂ γ := by
  cases σ with
  | zero =>
    dsimp only [joinUsageM] at h
    cases heq : usageEq γ₁ γ₂ with
    | false => rw [heq] at h; cases h
    | true =>
      rw [heq] at h
      injection h with h
      subst h
      exact ⟨rfl, (usageEq_sound heq).symm⟩
  | one => exact joinUsage_sound h

/-- Every usage vector `γ` is bounded above by `scaleVec .omega γ` (`0 ⊑ 0`, `1 ⊑ ω`, `ω ⊑ ω`). -/
theorem subUsage_scale_omega (γ : Usage) : SubUsage γ (scaleVec .omega γ) := by
  induction γ with
  | nil => exact SubUsage.nil
  | cons g gs ih =>
    have hg : Grade.SubGrade g (Grade.mul .omega g) := by
      cases g
      · exact Grade.SubGrade.zero_refl
      · exact Grade.SubGrade.one_omega
      · exact Grade.SubGrade.omega_refl
    exact SubUsage.cons hg ih

theorem subUsageM_scale_omega_of_typing {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (ht : HasQTypeM σ Γ γ t A) :
    SubUsageM σ γ (scaleVec (Grade.mul σ.toGrade .omega) γ) := by
  cases σ with
  | zero =>
    dsimp only [SubUsageM, Mode.toGrade, Grade.mul]
    rw [zero_mode_usage ht, scaleVec_zeroVec]
  | one =>
    exact subUsage_scale_omega γ

theorem subUsageM_scale_omega_tail {σ : Mode} {W : Term} {Γ : Ctx}
    {g : Grade} {γ : Usage} {t A : Term}
    (ht : HasQTypeM σ (W :: Γ) (g :: γ) t A) :
    SubUsageM σ γ (scaleVec (Grade.mul σ.toGrade .omega) γ) := by
  cases σ with
  | zero =>
    have hz := zero_mode_usage ht
    injection hz with _ htail
    dsimp only [SubUsageM, Mode.toGrade, Grade.mul]
    rw [htail, scaleVec_zeroVec]
  | one =>
    exact subUsage_scale_omega γ

/-! ## 3. De Bruijn Variable Unshifting (`unshiftAt`) for Non-Dependent `bindComp` Inference -/

/-- Partial inverse of `shiftRen c`: fails if index `c` is referenced, decrements indices `> c`. -/
def unshiftVar : Nat → Nat → Option Nat
  | 0, 0         => none
  | 0, j + 1     => some j
  | _ + 1, 0     => some 0
  | c + 1, j + 1 => (unshiftVar c j).map (· + 1)

theorem unshiftVar_sound {c i k : Nat} (h : unshiftVar c i = some k) :
    shiftRen c k = i := by
  induction c generalizing i k with
  | zero =>
    cases i with
    | zero => cases h
    | succ j => injection h with h; subst h; rfl
  | succ c ih =>
    cases i with
    | zero => injection h with h; subst h; rfl
    | succ j =>
      obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [← liftRen_shiftRen]
      exact congrArg (· + 1) (ih hk₀)

/-- Partial inverse of `shiftAt c`: succeeds iff de Bruijn variable `c` is not free, returning
the unshifted term `t` satisfying `shiftAt c t = t'`. -/
def unshiftAt (c : Nat) : Term → Option Term
  | .var i => (unshiftVar c i).map Term.var
  | .univ l => some (.univ l)
  | .pi q A B =>
      match unshiftAt c A, unshiftAt (c + 1) B with
      | some A', some B' => some (.pi q A' B')
      | _, _ => none
  | .lam q A b =>
      match unshiftAt c A, unshiftAt (c + 1) b with
      | some A', some b' => some (.lam q A' b')
      | _, _ => none
  | .app q f a =>
      match unshiftAt c f, unshiftAt c a with
      | some f', some a' => some (.app q f' a')
      | _, _ => none
  | .sigma q A B =>
      match unshiftAt c A, unshiftAt (c + 1) B with
      | some A', some B' => some (.sigma q A' B')
      | _, _ => none
  | .pair q A B a b =>
      match unshiftAt c A, unshiftAt (c + 1) B, unshiftAt c a, unshiftAt c b with
      | some A', some B', some a', some b' => some (.pair q A' B' a' b')
      | _, _, _, _ => none
  | .letPair q r C s b =>
      match unshiftAt (c + 1) C, unshiftAt c s, unshiftAt (c + 2) b with
      | some C', some s', some b' => some (.letPair q r C' s' b')
      | _, _, _ => none
  | .eqTy A x y =>
      match unshiftAt c A, unshiftAt c x, unshiftAt c y with
      | some A', some x', some y' => some (.eqTy A' x' y')
      | _, _, _ => none
  | .refl x => (unshiftAt c x).map Term.refl
  | .eqElim A C r x y p =>
      match unshiftAt c A, unshiftAt (c + 1) C, unshiftAt c r,
            unshiftAt c x, unshiftAt c y, unshiftAt c p with
      | some A', some C', some r', some x', some y', some p' =>
          some (.eqElim A' C' r' x' y' p')
      | _, _, _, _, _, _ => none
  | .empty => some .empty
  | .absurd A e =>
      match unshiftAt c A, unshiftAt c e with
      | some A', some e' => some (.absurd A' e')
      | _, _ => none
  | .unitTy => some .unitTy
  | .star => some .star
  | .unitElim C u b =>
      match unshiftAt (c + 1) C, unshiftAt c u, unshiftAt c b with
      | some C', some u', some b' => some (.unitElim C' u' b')
      | _, _, _ => none
  | .sumTy A B =>
      match unshiftAt c A, unshiftAt c B with
      | some A', some B' => some (.sumTy A' B')
      | _, _ => none
  | .inl A B a =>
      match unshiftAt c A, unshiftAt c B, unshiftAt c a with
      | some A', some B', some a' => some (.inl A' B' a')
      | _, _, _ => none
  | .inr A B b =>
      match unshiftAt c A, unshiftAt c B, unshiftAt c b with
      | some A', some B', some b' => some (.inr A' B' b')
      | _, _, _ => none
  | .caseSum r C A B s l b =>
      match unshiftAt (c + 1) C, unshiftAt c A, unshiftAt c B,
            unshiftAt c s, unshiftAt (c + 1) l, unshiftAt (c + 1) b with
      | some C', some A', some B', some s', some l', some b' =>
          some (.caseSum r C' A' B' s' l' b')
      | _, _, _, _, _, _ => none
  | .box P Pa => (unshiftAt c Pa).map (Term.box P)
  | .roll P Pa a =>
      match unshiftAt c Pa, unshiftAt c a with
      | some Pa', some a' => some (.roll P Pa' a')
      | _, _ => none
  | .indBox P Pa M st s =>
      match unshiftAt c Pa, unshiftAt (c + 1) M, unshiftAt c st, unshiftAt c s with
      | some Pa', some M', some st', some s' => some (.indBox P Pa' M' st' s')
      | _, _, _, _ => none
  | .nuBox P Pa => (unshiftAt c Pa).map (Term.nuBox P)
  | .unfoldNu P Pa S co s =>
      match unshiftAt c Pa, unshiftAt c S, unshiftAt c co, unshiftAt c s with
      | some Pa', some S', some co', some s' => some (.unfoldNu P Pa' S' co' s')
      | _, _, _, _ => none
  | .outNu P Pa t =>
      match unshiftAt c Pa, unshiftAt c t with
      | some Pa', some t' => some (.outNu P Pa' t')
      | _, _ => none
  | .ibox I D Pa idx =>
      match unshiftAt c Pa, unshiftAt c idx with
      | some Pa', some idx' => some (.ibox I D Pa' idx')
      | _, _ => none
  | .iroll I D Pa idx arg =>
      match unshiftAt c Pa, unshiftAt c idx, unshiftAt c arg with
      | some Pa', some idx', some arg' => some (.iroll I D Pa' idx' arg')
      | _, _, _ => none
  | .indIBox I D Pa M st idx s =>
      match unshiftAt c Pa, unshiftAt (c + 2) M, unshiftAt c st, unshiftAt c idx,
            unshiftAt c s with
      | some Pa', some M', some st', some idx', some s' =>
          some (.indIBox I D Pa' M' st' idx' s')
      | _, _, _, _, _ => none
  | .isect A B =>
      match unshiftAt c A, unshiftAt (c + 1) B with
      | some A', some B' => some (.isect A' B')
      | _, _ => none
  | .isectIntro A B w p =>
      match unshiftAt c A, unshiftAt (c + 1) B, unshiftAt c w, unshiftAt c p with
      | some A', some B', some w', some p' => some (.isectIntro A' B' w' p')
      | _, _, _, _ => none
  | .isectBase m => (unshiftAt c m).map Term.isectBase
  | .isectFiber m => (unshiftAt c m).map Term.isectFiber
  | .comp A => (unshiftAt c A).map Term.comp
  | .ret e => (unshiftAt c e).map Term.ret
  | .bindComp q m k =>
      match unshiftAt c m, unshiftAt (c + 1) k with
      | some m', some k' => some (.bindComp q m' k')
      | _, _ => none
  | .fixComp A b =>
      match unshiftAt c A, unshiftAt (c + 1) b with
      | some A', some b' => some (.fixComp A' b')
      | _, _ => none

theorem unshiftAt_sound {c : Nat} {t' t : Term} (h : unshiftAt c t' = some t) :
    shiftAt c t = t' := by
  induction t' generalizing c t with
  | var i =>
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    exact congrArg Term.var (unshiftVar_sound hk)
  | _ =>
    dsimp only [unshiftAt] at h
    first
    | (obtain ⟨_, h₀, rfl⟩ := Option.map_eq_some_iff.mp h
       dsimp only [shiftAt]; simp only [rename, shiftAt_def]; congr 1; solve_by_elim)
    | (try split at h) <;> cases h <;> (
        dsimp only [shiftAt]
        simp only [rename, shiftAt_liftRen, shiftAt_liftRen2, shiftAt_def]
        try (congr 1 <;> solve_by_elim))

theorem unshift0_sound {t' t : Term} (h : unshiftAt 0 t' = some t) :
    rename (· + 1) t = t' :=
  (rename_ext t (fun _ => rfl)).trans (unshiftAt_sound h)

/-! ## 4. Well-Formed Contexts (`WfCtx`) & Fuel-Bounded Bidirectional QTT Engine -/

/-- Context well-formedness invariant: every entry in `Γ` is a valid `0`-mode type in its tail. -/
inductive WfCtx : Ctx → Prop where
  | nil : WfCtx []
  | cons {A : Term} {Γ : Ctx} {l : Nat} :
      WfCtx Γ → HasZeroType Γ A (.univ l) → WfCtx (A :: Γ)

/-- Under `WfCtx Γ`, looking up de Bruijn variable `i` yields a valid `0`-mode type in `Γ`
immediately without recursive re-checking. -/
theorem wfCtx_lookup {Γ : Ctx} (hΓ : WfCtx Γ) {i : Nat} {A₀ : Term}
    (hlk : lookupCtx Γ i = some A₀) :
    ∃ l : Nat, HasZeroType Γ (rename (· + (i + 1)) A₀) (.univ l) := by
  induction hΓ generalizing i with
  | nil => cases hlk
  | @cons W Δ lW _ hW ih =>
    cases i with
    | zero =>
      injection hlk with hlk
      subst hlk
      exact ⟨lW, hasQTypeM_weaken0 (W := W) hW⟩
    | succ j =>
      obtain ⟨l, hA₀⟩ := ih hlk
      have hw := hasQTypeM_weaken0 (W := W) hA₀
      rw [rename_rename] at hw
      have hren : rename (fun m => m + (j + 1) + 1) A₀ = rename (· + (j + 2)) A₀ :=
        rename_ext A₀ (fun m => Nat.add_assoc m (j + 1) 1)
      rw [hren] at hw
      exact ⟨l, hw⟩

/-- Paired inference and checking operations at a given structural fuel depth. -/
structure CheckerOps where
  infer : Mode → Ctx → Term → Option (Usage × Term)
  check : Mode → Ctx → Term → Term → Option Usage

/-- Checks `0 • Γ ⊢^0 A : U_l` and returns `l` using `ops`. -/
def checkUnivWith (ops : CheckerOps) (convFuel : Nat) (Γ : Ctx) (A : Term) : Option Nat :=
  match ops.infer .zero Γ A with
  | some (_, T) =>
      match whnfCheck convFuel T with
      | .univ l => some l
      | _ => none
  | none => none

/-- Single structural fuel step of algorithmic QTT type inference across all 40 `Term` formers. -/
def inferStep (ops : CheckerOps) (convFuel : Nat) (σ : Mode) (Γ : Ctx) :
    Term → Option (Usage × Term)
  | .var i =>
      match lookupCtx Γ i with
      | some A₀ => some (unitVec Γ.length i σ.toGrade, rename (· + (i + 1)) A₀)
      | none => none
  | .univ l =>
      some (zeroVec Γ.length, .univ (l + 1))
  | .pi _ A B =>
      match checkUnivWith ops convFuel Γ A with
      | some l₁ =>
          match checkUnivWith ops convFuel (A :: Γ) B with
          | some l₂ => some (zeroVec Γ.length, .univ (uMax l₁ l₂))
          | none => none
      | none => none
  | .lam q A body =>
      match checkUnivWith ops convFuel Γ A with
      | some _ =>
          match ops.infer σ (A :: Γ) body with
          | some (g :: γ, B) =>
              if subGradeMBool σ g (Grade.mul σ.toGrade q) then
                some (γ, .pi q A B)
              else none
          | _ => none
      | none => none
  | .app q f a =>
      match ops.infer σ Γ f with
      | some (γ₁, T_f) =>
          match whnfCheck convFuel T_f with
          | .pi q' A B =>
              if gradeEq q' q then
                match ops.check (σ.mul (Mode.ofGrade q)) Γ a A with
                | some γ₂ =>
                    some (addVec γ₁ (scaleVec (Grade.mul σ.toGrade q) γ₂), subst0 a B)
                | none => none
              else none
          | _ => none
      | none => none
  | .sigma _ A B =>
      match checkUnivWith ops convFuel Γ A with
      | some l₁ =>
          match checkUnivWith ops convFuel (A :: Γ) B with
          | some l₂ => some (zeroVec Γ.length, .univ (uMax l₁ l₂))
          | none => none
      | none => none
  | .pair q A B a b =>
      match checkUnivWith ops convFuel Γ A with
      | some _ =>
          match checkUnivWith ops convFuel (A :: Γ) B with
          | some _ =>
              match ops.check (σ.mul (Mode.ofGrade q)) Γ a A with
              | some γ₁ =>
                  match ops.check σ Γ b (subst0 a B) with
                  | some γ₂ =>
                      some (addVec (scaleVec (Grade.mul σ.toGrade q) γ₁) γ₂, .sigma q A B)
                  | none => none
              | none => none
          | none => none
      | none => none
  | .letPair q r C scrut body =>
      if gradeNeZero r then
        match ops.infer σ Γ scrut with
        | some (γ_s, T_s) =>
            match whnfCheck convFuel T_s with
            | .sigma q' A B =>
                if gradeEq q' q then
                  match checkUnivWith ops convFuel (.sigma q A B :: Γ) C with
                  | some _ =>
                      match ops.check σ (B :: A :: Γ) body (pairMotive q A B C) with
                      | some (g_b :: g_a :: γ_b) =>
                          let r_eff := Grade.mul σ.toGrade r
                          if subGradeMBool σ g_b r_eff &&
                             subGradeMBool σ g_a (Grade.mul r_eff q) then
                            some (addVec (scaleVec r_eff γ_s) γ_b, subst0 scrut C)
                          else none
                      | _ => none
                  | none => none
                else none
            | _ => none
        | none => none
      else none
  | .eqTy A x y =>
      match checkUnivWith ops convFuel Γ A with
      | some l =>
          match ops.check .zero Γ x A, ops.check .zero Γ y A with
          | some _, some _ => some (zeroVec Γ.length, .univ l)
          | _, _ => none
      | none => none
  | .refl x =>
      match ops.infer .zero Γ x with
      | some (_, A) => some (zeroVec Γ.length, .eqTy A x x)
      | none => none
  | .eqElim A C reflCase x y p =>
      match checkUnivWith ops convFuel Γ A with
      | some _ =>
          match checkUnivWith ops convFuel (A :: Γ) C with
          | some _ =>
              match ops.check .zero Γ x A, ops.check .zero Γ y A,
                    ops.check .zero Γ p (.eqTy A x y),
                    ops.check σ Γ reflCase (subst0 x C) with
              | some _, some _, some _, some γ => some (γ, subst0 y C)
              | _, _, _, _ => none
          | none => none
      | none => none
  | .empty =>
      some (zeroVec Γ.length, .univ 0)
  | .absurd A e =>
      match checkUnivWith ops convFuel Γ A, ops.check σ Γ e .empty with
      | some _, some γ => some (γ, A)
      | _, _ => none
  | .unitTy =>
      some (zeroVec Γ.length, .univ 0)
  | .star =>
      some (zeroVec Γ.length, .unitTy)
  | .unitElim C u body =>
      match checkUnivWith ops convFuel (.unitTy :: Γ) C,
            ops.check σ Γ u .unitTy,
            ops.check σ Γ body (subst0 .star C) with
      | some _, some γ_u, some γ_b => some (addVec γ_u γ_b, subst0 u C)
      | _, _, _ => none
  | .sumTy A B =>
      match checkUnivWith ops convFuel Γ A, checkUnivWith ops convFuel Γ B with
      | some l₁, some l₂ => some (zeroVec Γ.length, .univ (uMax l₁ l₂))
      | _, _ => none
  | .inl A B a =>
      match checkUnivWith ops convFuel Γ A, checkUnivWith ops convFuel Γ B,
            ops.check σ Γ a A with
      | some _, some _, some γ => some (γ, .sumTy A B)
      | _, _, _ => none
  | .inr A B b =>
      match checkUnivWith ops convFuel Γ A, checkUnivWith ops convFuel Γ B,
            ops.check σ Γ b B with
      | some _, some _, some γ => some (γ, .sumTy A B)
      | _, _, _ => none
  | .caseSum r C A B scrut leftBody rightBody =>
      if gradeNeZero r then
        match checkUnivWith ops convFuel Γ A, checkUnivWith ops convFuel Γ B with
        | some _, some _ =>
            match checkUnivWith ops convFuel (.sumTy A B :: Γ) C,
                  ops.check σ Γ scrut (.sumTy A B),
                  ops.check σ (A :: Γ) leftBody (inlMotive A B C),
                  ops.check σ (B :: Γ) rightBody (inrMotive A B C) with
            | some _, some γ_s, some (g_l :: γ_l), some (g_r :: γ_r) =>
                let r_eff := Grade.mul σ.toGrade r
                if subGradeMBool σ g_l r_eff && subGradeMBool σ g_r r_eff then
                  match joinUsageM σ γ_l γ_r with
                  | some γ_br => some (addVec (scaleVec r_eff γ_s) γ_br, subst0 scrut C)
                  | none => none
                else none
            | _, _, _, _ => none
        | _, _ => none
      else none
  | .box _ Pa =>
      match checkUnivWith ops convFuel Γ Pa with
      | some l => some (zeroVec Γ.length, .univ l)
      | none => none
  | .roll P Pa arg =>
      match checkUnivWith ops convFuel Γ Pa,
            ops.check σ Γ arg (interpPoly P Pa (.box P Pa)) with
      | some _, some γ => some (γ, .box P Pa)
      | _, _ => none
  | .indBox P Pa M step scrut =>
      match checkUnivWith ops convFuel Γ Pa,
            checkUnivWith ops convFuel (.box P Pa :: Γ) M,
            ops.check σ Γ step (indBoxStepTy P Pa M),
            ops.check σ Γ scrut (.box P Pa) with
      | some _, some _, some γ_s, some γ_n =>
          let γ_om := scaleVec (Grade.mul σ.toGrade .omega) γ_s
          some (addVec γ_om γ_n, subst0 scrut M)
      | _, _, _, _ => none
  | .nuBox _ Pa =>
      match checkUnivWith ops convFuel Γ Pa with
      | some l => some (zeroVec Γ.length, .univ l)
      | none => none
  | .unfoldNu P Pa S coalg seed =>
      match checkUnivWith ops convFuel Γ Pa,
            checkUnivWith ops convFuel Γ S,
            ops.check σ Γ coalg (.pi .one S (rename (· + 1) (interpPoly P Pa S))),
            ops.check σ Γ seed S with
      | some _, some _, some γ_c, some γ_s =>
          some (addVec (scaleVec (Grade.mul σ.toGrade .omega) γ_c) γ_s, .nuBox P Pa)
      | _, _, _, _ => none
  | .outNu P Pa t =>
      match checkUnivWith ops convFuel Γ Pa, ops.check σ Γ t (.nuBox P Pa) with
      | some _, some γ => some (γ, interpPoly P Pa (.nuBox P Pa))
      | _, _ => none
  | .ibox I D Pa idx =>
      if wfIPolyDesc I [I] D then
        match checkUnivWith ops convFuel Γ Pa, ops.check .zero Γ idx (.box I .unitTy) with
        | some l, some _ => some (zeroVec Γ.length, .univ l)
        | _, _ => none
      else none
  | .iroll I D Pa idx arg =>
      if wfIPolyDesc I [I] D then
        match checkUnivWith ops convFuel Γ Pa,
              ops.check .zero Γ idx (.box I .unitTy),
              ops.check σ Γ arg (interpIPoly I D D Pa [idx]) with
        | some _, some _, some γ => some (γ, .ibox I D Pa idx)
        | _, _, _ => none
      else none
  | .indIBox I D Pa M step idx scrut =>
      if wfIPolyDesc I [I] D then
        match checkUnivWith ops convFuel Γ Pa,
              checkUnivWith ops convFuel
                (.ibox I D (rename (· + 1) Pa) (.var 0) :: .box I .unitTy :: Γ) M,
              ops.check σ Γ step (indIBoxStepTy I D Pa M),
              ops.check .zero Γ idx (.box I .unitTy),
              ops.check σ Γ scrut (.ibox I D Pa idx) with
        | some _, some _, some γ_s, some _, some γ_n =>
            let γ_om := scaleVec (Grade.mul σ.toGrade .omega) γ_s
            some (addVec γ_om γ_n, subst2 idx scrut M)
        | _, _, _, _, _ => none
      else none
  | .isect A B =>
      match checkUnivWith ops convFuel Γ A with
      | some l₁ =>
          match checkUnivWith ops convFuel (A :: Γ) B with
          | some l₂ => some (zeroVec Γ.length, .univ (uMax l₁ l₂))
          | none => none
      | none => none
  | .isectIntro A B w p =>
      if rConvCheck convFuel (erase w) (erase p) then
        match checkUnivWith ops convFuel Γ A with
        | some _ =>
            match checkUnivWith ops convFuel (A :: Γ) B,
                  ops.check σ Γ w A,
                  ops.check σ Γ p (subst0 w B) with
            | some _, some γ_w, some γ_p =>
                match joinUsageM σ γ_w γ_p with
                | some γ => some (γ, .isect A B)
                | none => none
            | _, _, _ => none
        | none => none
      else none
  | .isectBase m =>
      match ops.infer σ Γ m with
      | some (γ, T_m) =>
          match whnfCheck convFuel T_m with
          | .isect A _ => some (γ, A)
          | _ => none
      | none => none
  | .isectFiber m =>
      match ops.infer σ Γ m with
      | some (γ, T_m) =>
          match whnfCheck convFuel T_m with
          | .isect _ B => some (γ, subst0 (.isectBase m) B)
          | _ => none
      | none => none
  | .comp A =>
      match checkUnivWith ops convFuel Γ A with
      | some l => some (zeroVec Γ.length, .univ l)
      | none => none
  | .ret e =>
      match ops.infer σ Γ e with
      | some (γ, A) => some (γ, .comp A)
      | none => none
  | .bindComp q m k =>
      if gradeNeZero q then
        match ops.infer σ Γ m with
        | some (γ_m, T_m) =>
            match whnfCheck convFuel T_m with
            | .comp A =>
                match ops.infer σ (A :: Γ) k with
                | some (g_k :: γ_k, T_k) =>
                    let q_eff := Grade.mul σ.toGrade q
                    if subGradeMBool σ g_k q_eff then
                      match whnfCheck convFuel T_k with
                      | .comp B_sh =>
                          match unshiftAt 0 (cdIter convFuel B_sh) with
                          | some B =>
                              match checkUnivWith ops convFuel Γ B with
                              | some _ =>
                                  some (addVec (scaleVec q_eff γ_m) γ_k, .comp B)
                              | none => none
                          | none => none
                      | _ => none
                    else none
                | _ => none
            | _ => none
        | none => none
      else none
  | .fixComp A body =>
      match checkUnivWith ops convFuel Γ A,
            ops.check σ (.comp A :: Γ) body (.comp (rename (· + 1) A)) with
      | some _, some (g_self :: γ_tail) =>
          let om_eff := Grade.mul σ.toGrade .omega
          if subGradeMBool σ g_self om_eff then
            some (scaleVec om_eff γ_tail, .comp A)
          else none
      | _, _ => none

/-- Fallback from checking `t : Target` to inference followed by the cumulative subtype check.
`Target` is presupposed to be a valid type. -/
def inferAndConvert (ops : CheckerOps) (convFuel : Nat) (σ : Mode) (Γ : Ctx)
    (t Target : Term) : Option Usage :=
  match ops.infer σ Γ t with
  | some (γ, T) =>
      if termEq T Target || subTypeCheck convFuel T Target then some γ else none
  | none => none

/-- Single structural fuel step of bidirectional QTT type checking against a valid type `Target`,
head-normalized before it is matched against the introduction form `t`. -/
def checkStep (ops : CheckerOps) (convFuel : Nat) (σ : Mode) (Γ : Ctx)
    (t Target : Term) : Option Usage :=
  match t with
  | .lam q A body =>
      match whnfCheck convFuel Target with
      | .pi q' Dom Cod =>
          if gradeEq q' q && convCheck convFuel A Dom then
            match checkUnivWith ops convFuel Γ A with
            | some _ =>
                match ops.check σ (A :: Γ) body Cod with
                | some (g :: γ) =>
                    if subGradeMBool σ g (Grade.mul σ.toGrade q) then some γ else none
                | _ => none
            | none => none
          else
            inferAndConvert ops convFuel σ Γ (.lam q A body) Target
      | _ => inferAndConvert ops convFuel σ Γ (.lam q A body) Target
  | .refl x =>
      match whnfCheck convFuel Target with
      | .eqTy A lhs rhs =>
          if convCheck convFuel x lhs && convCheck convFuel x rhs then
            match ops.check .zero Γ x A with
            | some _ => some (zeroVec Γ.length)
            | none => none
          else
            inferAndConvert ops convFuel σ Γ (.refl x) Target
      | _ => inferAndConvert ops convFuel σ Γ (.refl x) Target
  | .ret e =>
      match whnfCheck convFuel Target with
      | .comp A => ops.check σ Γ e A
      | _ => inferAndConvert ops convFuel σ Γ (.ret e) Target
  | .bindComp q m k =>
      match whnfCheck convFuel Target with
      | .comp B =>
          if gradeNeZero q then
            match ops.infer σ Γ m with
            | some (γ_m, T_m) =>
                match whnfCheck convFuel T_m with
                | .comp A =>
                    match ops.check σ (A :: Γ) k (.comp (rename (· + 1) B)) with
                    | some (g_k :: γ_k) =>
                        let q_eff := Grade.mul σ.toGrade q
                        if subGradeMBool σ g_k q_eff then
                          some (addVec (scaleVec q_eff γ_m) γ_k)
                        else none
                    | _ => none
                | _ => none
            | none => none
          else none
      | _ => inferAndConvert ops convFuel σ Γ (.bindComp q m k) Target
  | _ =>
      inferAndConvert ops convFuel σ Γ t Target

/-- Primitive `Nat`-recursive bidirectional QTT checker engine (free of `WellFounded.fix`). -/
def checkerAt : Nat → Nat → CheckerOps
  | 0, _ => ⟨fun _ _ _ => none, fun _ _ _ _ => none⟩
  | fuel + 1, convFuel =>
      let prev := checkerAt fuel convFuel
      ⟨inferStep prev convFuel, checkStep prev convFuel⟩

/-- Executable check for `WfCtx Γ`. -/
def checkWfCtxWith (ops : CheckerOps) (convFuel : Nat) : Ctx → Bool
  | [] => true
  | A :: Γ => checkWfCtxWith ops convFuel Γ && (checkUnivWith ops convFuel Γ A).isSome

/-- Fuel-bounded algorithmic QTT type synthesis (`Γ ; γ ⊢^σ t ⇒ A`). -/
def inferTypeM (fuel convFuel : Nat) (σ : Mode) (Γ : Ctx) (t : Term) : Option (Usage × Term) :=
  let ops := checkerAt fuel convFuel
  if checkWfCtxWith ops convFuel Γ then ops.infer σ Γ t else none

/-- Fuel-bounded algorithmic bidirectional QTT type checking (`Γ ; γ ⊢^σ t ⇐ A`). -/
def checkTypeM (fuel convFuel : Nat) (σ : Mode) (Γ : Ctx) (t A : Term) : Option Usage :=
  let ops := checkerAt fuel convFuel
  if checkWfCtxWith ops convFuel Γ then
    match checkUnivWith ops convFuel Γ A with
    | some _ => ops.check σ Γ t A
    | none => none
  else none

/-- Fuel-bounded universe check (`0 • Γ ⊢^0 A : U_l`, returning `some l`). -/
def checkTypeOfUniv (fuel convFuel : Nat) (Γ : Ctx) (A : Term) : Option Nat :=
  let ops := checkerAt fuel convFuel
  if checkWfCtxWith ops convFuel Γ then checkUnivWith ops convFuel Γ A else none

/-- Boolean QTT checker at runtime mode `Mode.one` (`HasQType Γ γ t A`). -/
def checkQType (fuel convFuel : Nat) (Γ : Ctx) (γ : Usage) (t A : Term) : Bool :=
  match checkTypeM fuel convFuel .one Γ t A with
  | some γ' => subUsageBool γ' γ
  | none    => false

/-- Boolean QTT checker at contemplative mode `Mode.zero` (`HasZeroType Γ t A`). -/
def checkZeroType (fuel convFuel : Nat) (Γ : Ctx) (t A : Term) : Bool :=
  (checkTypeM fuel convFuel .zero Γ t A).isSome

/-! ## 5. Machine-Checked Soundness Theorems -/

/-! ### Validity of the types the checker checks against -/

theorem eqTy_type_inv {σ : Mode} {Γ : Ctx} {γ : Usage} {A x y T : Term}
    (h : HasQTypeM σ Γ γ (.eqTy A x y) T) :
    ∃ l : Nat, HasZeroType Γ A (.univ l) ∧ HasZeroType Γ x A ∧ HasZeroType Γ y A := by
  generalize ht : Term.eqTy A x y = tm at h
  induction h with
  | @eqTy _ _ _ _ _ l hA hx hy =>
    injection ht with hAeq hxeq hyeq
    subst hAeq; subst hxeq; subst hyeq
    exact ⟨l, hA, hx, hy⟩
  | subUsage _ _ ih => exact ih ht
  | subType _ _ _ ih _ => exact ih ht
  | _ => cases ht

/-- A type valid over a binder of type `Dom` stays valid over a convertible binder type `A`. -/
theorem ctxConv_type {Γ : Ctx} {A Dom Cod : Term} {l l₁ l₂ : Nat}
    (hCod : HasZeroType (Dom :: Γ) Cod (.univ l)) (hA : HasZeroType Γ A (.univ l₁))
    (hDom : HasZeroType Γ Dom (.univ l₂)) (hc : Conv A Dom) :
    HasZeroType (A :: Γ) Cod (.univ l) := by
  have hw : HasZeroType (rename (· + 1) Dom :: A :: Γ) (rename (liftRen (· + 1)) Cod) (.univ l) :=
    hasQTypeM_weaken_under1 (W := A) (q := .zero) (γ := zeroVec Γ.length) hCod
  have hv : HasZeroType (A :: Γ) (.var 0) (rename (· + 1) Dom) :=
    HasQTypeM.conv (HasZeroType.varAt rfl rfl (hasQTypeM_weaken0 hA)) (hasQTypeM_weaken0 hDom)
      (hc.rename _)
  have h := qtt_subst0_zero hw hv
  have hid : subst0 (.var 0) (rename (liftRen (· + 1)) Cod) = Cod := by
    rw [subst0, psubst_rename]
    have hσ : ∀ i, consSub (Term.var 0) varSub (liftRen (· + 1) i) = varSub i :=
      fun i => by cases i <;> rfl
    exact (psubst_ext Cod hσ).trans (psubst_varSub Cod)
  rwa [hid] at h

theorem pairMotive_wf {Γ : Ctx} {q : Grade} {A B C : Term} {l₁ l₂ l : Nat}
    (hA : HasZeroType Γ A (.univ l₁)) (hB : HasZeroType (A :: Γ) B (.univ l₂))
    (hC : HasZeroType (.sigma q A B :: Γ) C (.univ l)) :
    HasZeroType (B :: A :: Γ) (pairMotive q A B C) (.univ l) := by
  have hw : HasZeroType (rename (· + 2) (.sigma q A B) :: B :: A :: Γ)
      (rename (liftRen (· + 2)) C) (.univ l) :=
    hasQTypeM_weaken_under1_prefix (q := .zero) (γ := zeroVec Γ.length) [B, A] hC
  have hA' : HasZeroType (B :: A :: Γ) (rename (· + 2) A) (.univ l₁) :=
    hasQTypeM_weaken_prefix [B, A] hA
  have hB' : HasZeroType (rename (· + 2) A :: B :: A :: Γ) (rename (liftRen (· + 2)) B)
      (.univ l₂) :=
    hasQTypeM_weaken_under1_prefix (q := .zero) (γ := zeroVec Γ.length) [B, A] hB
  have h1 : HasZeroType (B :: A :: Γ) (.var 1) (rename (· + 2) A) :=
    HasZeroType.varAt rfl rfl hA'
  have hBw : HasZeroType (B :: A :: Γ) (rename (· + 1) B) (.univ l₂) := hasQTypeM_weaken0 hB
  have heq : rename (· + 1) B = subst0 (.var 1) (rename (liftRen (· + 2)) B) := by
    rw [subst0, psubst_rename, rename_eq_psubst]
    exact psubst_ext B (fun | 0 => rfl | _ + 1 => rfl)
  have h0 : HasZeroType (B :: A :: Γ) (.var 0) (subst0 (.var 1) (rename (liftRen (· + 2)) B)) :=
    HasZeroType.varAt rfl heq (heq ▸ hBw)
  have hp : HasZeroType (B :: A :: Γ)
      (.pair q (rename (· + 2) A) (rename (liftRen (· + 2)) B) (.var 1) (.var 0))
      (rename (· + 2) (.sigma q A B)) := by
    have := HasQTypeM.pair (σ := .zero) (q := q) hA' hB' h1 h0
    simpa only [HasZeroType, Mode.toGrade, Grade.zero_mul, scaleVec_zero, zeroVec_length,
      addVec_zeroVec, rename] using this
  have h := qtt_subst0_zero hw hp
  have hid : subst0 (.pair q (rename (· + 2) A) (rename (liftRen (· + 2)) B) (.var 1) (.var 0))
      (rename (liftRen (· + 2)) C) = pairMotive q A B C := by
    rw [subst0, psubst_rename]
    exact psubst_ext C (fun | 0 => rfl | _ + 1 => rfl)
  rwa [hid] at h

theorem inlMotive_wf {Γ : Ctx} {A B C : Term} {l₁ l₂ l : Nat}
    (hA : HasZeroType Γ A (.univ l₁)) (hB : HasZeroType Γ B (.univ l₂))
    (hC : HasZeroType (.sumTy A B :: Γ) C (.univ l)) :
    HasZeroType (A :: Γ) (inlMotive A B C) (.univ l) := by
  have hw : HasZeroType (rename (· + 1) (.sumTy A B) :: A :: Γ)
      (rename (liftRen (· + 1)) C) (.univ l) :=
    hasQTypeM_weaken_under1 (W := A) (q := .zero) (γ := zeroVec Γ.length) hC
  have hp : HasZeroType (A :: Γ) (.inl (rename (· + 1) A) (rename (· + 1) B) (.var 0))
      (rename (· + 1) (.sumTy A B)) :=
    HasQTypeM.inl (hasQTypeM_weaken0 hA) (hasQTypeM_weaken0 hB)
      (HasZeroType.varAt rfl rfl (hasQTypeM_weaken0 hA))
  have h := qtt_subst0_zero hw hp
  have hid : subst0 (.inl (rename (· + 1) A) (rename (· + 1) B) (.var 0))
      (rename (liftRen (· + 1)) C) = inlMotive A B C := by
    rw [subst0, psubst_rename]
    exact psubst_ext C (fun | 0 => rfl | _ + 1 => rfl)
  rwa [hid] at h

theorem inrMotive_wf {Γ : Ctx} {A B C : Term} {l₁ l₂ l : Nat}
    (hA : HasZeroType Γ A (.univ l₁)) (hB : HasZeroType Γ B (.univ l₂))
    (hC : HasZeroType (.sumTy A B :: Γ) C (.univ l)) :
    HasZeroType (B :: Γ) (inrMotive A B C) (.univ l) := by
  have hw : HasZeroType (rename (· + 1) (.sumTy A B) :: B :: Γ)
      (rename (liftRen (· + 1)) C) (.univ l) :=
    hasQTypeM_weaken_under1 (W := B) (q := .zero) (γ := zeroVec Γ.length) hC
  have hp : HasZeroType (B :: Γ) (.inr (rename (· + 1) A) (rename (· + 1) B) (.var 0))
      (rename (· + 1) (.sumTy A B)) :=
    HasQTypeM.inr (hasQTypeM_weaken0 hA) (hasQTypeM_weaken0 hB)
      (HasZeroType.varAt rfl rfl (hasQTypeM_weaken0 hB))
  have h := qtt_subst0_zero hw hp
  have hid : subst0 (.inr (rename (· + 1) A) (rename (· + 1) B) (.var 0))
      (rename (liftRen (· + 1)) C) = inrMotive A B C := by
    rw [subst0, psubst_rename]
    exact psubst_ext C (fun | 0 => rfl | _ + 1 => rfl)
  rwa [hid] at h

/-- Index types `box I Unit` are valid. -/
theorem boxUnit_wf {Γ : Ctx} {I : PPolyDesc} : HasZeroType Γ (.box I .unitTy) (.univ 0) :=
  HasQTypeM.box HasQTypeM.unitTy

/-- The generic indexed family `ibox I D Pa (var 0)` over a fresh index variable is valid. -/
theorem iboxVar_wf {Γ : Ctx} {I : PPolyDesc} {D : IPolyDesc} {Pa : Term} {l : Nat}
    (hwf : wfIPolyDesc I [I] D = true) (hPa : HasZeroType Γ Pa (.univ l)) :
    HasZeroType (.box I .unitTy :: Γ) (.ibox I D (rename (· + 1) Pa) (.var 0)) (.univ l) :=
  HasQTypeM.ibox hwf (hasQTypeM_weaken0 hPa) (HasZeroType.varAt rfl rfl boxUnit_wf)

/-- The coalgebra type `S ⊸ F_P(Pa, S)` of `unfoldNu` is valid. -/
theorem unfoldCoalgTy_wf {Γ : Ctx} (P : PPolyDesc) {Pa S : Term} {lp l : Nat}
    (hPa : HasZeroType Γ Pa (.univ lp)) (hS : HasZeroType Γ S (.univ l)) :
    HasZeroType Γ (.pi .one S (rename (· + 1) (interpPoly P Pa S)))
      (.univ (uMax l (uMax lp l))) :=
  HasQTypeM.pi hS (hasQTypeM_weaken0 (interpPoly_wf_level P
    (HasQTypeM.cumul_le (Nat.le_max_left lp l) hPa)
    (HasQTypeM.cumul_le (Nat.le_max_right lp l) hS)))

/-- The head normal form of a valid type is a valid type at the same level. -/
theorem hasZeroType_whnfCheck (fuel : Nat) {Γ : Ctx} {T : Term} {l : Nat}
    (hT : HasZeroType Γ T (.univ l)) : HasZeroType Γ (whnfCheck fuel T) (.univ l) :=
  subject_reductionM_steps hT (whnfCheck_steps fuel T)

/-- Soundness predicate for a `CheckerOps` table under well-formed contexts `WfCtx`. Checking
presupposes that the type checked against is valid. -/
def OpsSound (ops : CheckerOps) : Prop :=
  (∀ {σ : Mode} {Γ : Ctx} {t : Term} {γ : Usage} {A : Term},
    WfCtx Γ → ops.infer σ Γ t = some (γ, A) → HasQTypeM σ Γ γ t A) ∧
  (∀ {σ : Mode} {Γ : Ctx} {t A : Term} {γ : Usage} {l : Nat},
    WfCtx Γ → HasZeroType Γ A (.univ l) → ops.check σ Γ t A = some γ → HasQTypeM σ Γ γ t A)

/-- Repeatedly splits `match`/`if` guards in `h : ... = some _`, closing every `none = some _`
branch immediately and unpacking `some (a, b) = some (γ, Out)` or `some a = some γ`. -/
local macro "unroll_some" h:ident : tactic =>
  `(tactic| (
    repeat (
      try dsimp only at $h:ident
      split at $h:ident <;> try (cases $h:ident; done))
    try (simp only [Option.some.injEq, Prod.mk.injEq] at $h:ident)
    try (cases $h:ident; try subst_vars)))

theorem checkUnivWith_sound {ops : CheckerOps} (hops : OpsSound ops) {convFuel : Nat}
    {Γ : Ctx} {A : Term} {l : Nat}
    (hΓ : WfCtx Γ) (hu : checkUnivWith ops convFuel Γ A = some l) :
    HasZeroType Γ A (.univ l) := by
  dsimp only [checkUnivWith] at hu
  unroll_some hu
  have hA₀ := hasQTypeM_whnfCheck convFuel (hops.1 hΓ ‹_›)
  rw [‹whnfCheck convFuel _ = .univ l›] at hA₀
  rwa [zero_mode_usage hA₀] at hA₀

private theorem zero_checked {ops : CheckerOps} (hops : OpsSound ops)
    {Γ : Ctx} {t A : Term} {γ : Usage} {l : Nat}
    (hΓ : WfCtx Γ) (hA : HasZeroType Γ A (.univ l)) (hc : ops.check .zero Γ t A = some γ) :
    HasZeroType Γ t A := by
  have ht := hops.2 hΓ hA hc
  rwa [zero_mode_usage ht] at ht

theorem inferStep_sound {ops : CheckerOps} (hops : OpsSound ops) (convFuel : Nat)
    {σ : Mode} {Γ : Ctx} {t : Term} {γ : Usage} {Out : Term}
    (hΓ : WfCtx Γ) (h : inferStep ops convFuel σ Γ t = some (γ, Out)) :
    HasQTypeM σ Γ γ t Out := by
  cases t with
  | var i =>
    dsimp only [inferStep] at h; unroll_some h
    obtain ⟨_, hA⟩ := wfCtx_lookup hΓ ‹_›
    exact HasQTypeM.var ‹_› hA
  | univ l =>
    dsimp only [inferStep] at h; unroll_some h; exact HasQTypeM.univ l
  | pi q A B =>
    dsimp only [inferStep] at h; unroll_some h
    have hA := checkUnivWith_sound hops hΓ ‹_›
    exact HasQTypeM.pi hA (checkUnivWith_sound hops (.cons hΓ hA) ‹_›)
  | lam q A body =>
    dsimp only [inferStep] at h; unroll_some h
    have hA := checkUnivWith_sound hops hΓ ‹_›
    have hbody := hops.1 (.cons hΓ hA) ‹_›
    obtain ⟨_, hB⟩ := qtt_type_regularity hbody
    exact HasQTypeM.lam hA hB (HasQTypeM.subUsageM hbody (cons_subUsageM ‹_› (SubUsageM.refl σ _)))
  | app q f a =>
    dsimp only [inferStep] at h; unroll_some h
    have hf := hasQTypeM_whnfCheck convFuel (hops.1 hΓ ‹_›)
    have hq := gradeEq_sound ‹gradeEq _ q = true›
    rw [‹whnfCheck convFuel _ = .pi _ _ _›, hq] at hf
    obtain ⟨_, hPi⟩ := qtt_type_regularity hf
    obtain ⟨_, _, hA, _⟩ := pi_type_inv hPi
    exact HasQTypeM.app hf (hops.2 hΓ hA ‹_›)
  | sigma q A B =>
    dsimp only [inferStep] at h; unroll_some h
    have hA := checkUnivWith_sound hops hΓ ‹_›
    exact HasQTypeM.sigma hA (checkUnivWith_sound hops (.cons hΓ hA) ‹_›)
  | pair q A B a b =>
    dsimp only [inferStep] at h; unroll_some h
    have hA := checkUnivWith_sound hops hΓ ‹_›
    have hB := checkUnivWith_sound hops (.cons hΓ hA) ‹_›
    have ha := hops.2 hΓ hA ‹ops.check _ Γ a A = some _›
    exact HasQTypeM.pair hA hB ha
      (hops.2 hΓ (qtt_type_subst_zero hB ha) ‹ops.check σ Γ b _ = some _›)
  | letPair q r C scrut body =>
    dsimp only [inferStep] at h; unroll_some h
    have hs := hasQTypeM_whnfCheck convFuel (hops.1 hΓ ‹_›)
    have hq := gradeEq_sound ‹gradeEq _ q = true›
    rw [‹whnfCheck convFuel _ = .sigma _ _ _›, hq] at hs
    obtain ⟨_, hSig⟩ := qtt_type_regularity hs
    obtain ⟨_, _, hA, hB⟩ := sigma_type_inv hSig
    have hC := checkUnivWith_sound hops (.cons hΓ (.sigma hA hB)) ‹_›
    have hbody := hops.2 (.cons (.cons hΓ hA) hB) (pairMotive_wf hA hB hC) ‹_›
    have hgb_ga := Bool.and_eq_true _ _ |>.mp ‹(_ && _) = true›
    exact HasQTypeM.letPair (gradeNeZero_sound ‹_›) hA hB hC hs
      (HasQTypeM.subUsageM hbody (cons_subUsageM hgb_ga.1 (cons_subUsageM hgb_ga.2 (SubUsageM.refl σ _))))
  | eqTy A x y =>
    dsimp only [inferStep] at h; unroll_some h
    have hA := checkUnivWith_sound hops hΓ ‹_›
    exact HasQTypeM.eqTy hA
      (zero_checked hops hΓ hA ‹ops.check .zero Γ x A = some _›)
      (zero_checked hops hΓ hA ‹ops.check .zero Γ y A = some _›)
  | refl x =>
    dsimp only [inferStep] at h; unroll_some h
    have hx₀ := hops.1 hΓ ‹_›
    rw [zero_mode_usage hx₀] at hx₀
    obtain ⟨_, hA⟩ := qtt_type_regularity hx₀
    exact HasQTypeM.refl hA hx₀
  | eqElim A C reflCase x y p =>
    dsimp only [inferStep] at h; unroll_some h
    have hA := checkUnivWith_sound hops hΓ ‹_›
    have hC := checkUnivWith_sound hops (.cons hΓ hA) ‹_›
    have hx := zero_checked hops hΓ hA ‹ops.check .zero Γ x A = some _›
    have hy := zero_checked hops hΓ hA ‹ops.check .zero Γ y A = some _›
    exact HasQTypeM.eqElim hA hC
      (hops.2 hΓ (qtt_type_subst_zero hC hx) ‹ops.check σ Γ reflCase _ = some _›) hx hy
      (zero_checked hops hΓ (HasQTypeM.eqTy hA hx hy) ‹ops.check .zero Γ p _ = some _›)
  | empty =>
    dsimp only [inferStep] at h; unroll_some h; exact HasQTypeM.emptyTy
  | absurd A e =>
    dsimp only [inferStep] at h; unroll_some h
    exact HasQTypeM.absurd (checkUnivWith_sound hops hΓ ‹_›)
      (hops.2 hΓ (HasQTypeM.emptyTy (σ := .zero)) ‹_›)
  | unitTy =>
    dsimp only [inferStep] at h; unroll_some h; exact HasQTypeM.unitTy
  | star =>
    dsimp only [inferStep] at h; unroll_some h; exact HasQTypeM.star
  | unitElim C u body =>
    dsimp only [inferStep] at h; unroll_some h
    have hC := checkUnivWith_sound hops (.cons hΓ HasQTypeM.unitTy) ‹_›
    exact HasQTypeM.unitElim hC
      (hops.2 hΓ (HasQTypeM.unitTy (σ := .zero)) ‹ops.check σ Γ u _ = some _›)
      (hops.2 hΓ (qtt_type_subst_zero hC (HasQTypeM.star (σ := .zero)))
        ‹ops.check σ Γ body _ = some _›)
  | sumTy A B =>
    dsimp only [inferStep] at h; unroll_some h
    exact HasQTypeM.sumTy (checkUnivWith_sound hops hΓ ‹_›) (checkUnivWith_sound hops hΓ ‹_›)
  | inl A B a =>
    dsimp only [inferStep] at h; unroll_some h
    have hA := checkUnivWith_sound hops hΓ ‹checkUnivWith ops convFuel Γ A = some _›
    exact HasQTypeM.inl hA (checkUnivWith_sound hops hΓ ‹checkUnivWith ops convFuel Γ B = some _›)
      (hops.2 hΓ hA ‹_›)
  | inr A B b =>
    dsimp only [inferStep] at h; unroll_some h
    have hB := checkUnivWith_sound hops hΓ ‹checkUnivWith ops convFuel Γ B = some _›
    exact HasQTypeM.inr (checkUnivWith_sound hops hΓ ‹checkUnivWith ops convFuel Γ A = some _›) hB
      (hops.2 hΓ hB ‹_›)
  | caseSum r C A B scrut leftBody rightBody =>
    dsimp only [inferStep] at h; unroll_some h
    have hA := checkUnivWith_sound hops hΓ ‹checkUnivWith ops convFuel Γ A = some _›
    have hB := checkUnivWith_sound hops hΓ ‹checkUnivWith ops convFuel Γ B = some _›
    have hC := checkUnivWith_sound hops (.cons hΓ (.sumTy hA hB)) ‹_›
    have hgl_gr := Bool.and_eq_true _ _ |>.mp ‹(_ && _) = true›
    obtain ⟨hsub_l, hsub_r⟩ := joinUsageM_sound ‹_›
    exact HasQTypeM.caseSum (gradeNeZero_sound ‹_›) hA hB hC
      (hops.2 hΓ (HasQTypeM.sumTy (σ := .zero) hA hB) ‹ops.check σ Γ scrut _ = some _›)
      (HasQTypeM.subUsageM
        (hops.2 (.cons hΓ hA) (inlMotive_wf hA hB hC) ‹ops.check σ (A :: Γ) leftBody _ = some _›)
        (cons_subUsageM hgl_gr.1 hsub_l))
      (HasQTypeM.subUsageM
        (hops.2 (.cons hΓ hB) (inrMotive_wf hA hB hC) ‹ops.check σ (B :: Γ) rightBody _ = some _›)
        (cons_subUsageM hgl_gr.2 hsub_r))
  | box P Pa =>
    dsimp only [inferStep] at h; unroll_some h
    exact HasQTypeM.box (checkUnivWith_sound hops hΓ ‹_›)
  | roll P Pa arg =>
    dsimp only [inferStep] at h; unroll_some h
    have hPa := checkUnivWith_sound hops hΓ ‹_›
    exact HasQTypeM.roll hPa
      (hops.2 hΓ (interpPoly_wf_level P hPa (HasQTypeM.box (σ := .zero) hPa)) ‹_›)
  | indBox P Pa M step scrut =>
    dsimp only [inferStep] at h; unroll_some h
    have hPa := checkUnivWith_sound hops hΓ ‹checkUnivWith ops convFuel Γ Pa = some _›
    have hBox := HasQTypeM.box (σ := .zero) (P := P) hPa
    have hM := checkUnivWith_sound hops (.cons hΓ hBox)
      ‹checkUnivWith ops convFuel (_ :: Γ) M = some _›
    have hstep := hops.2 hΓ (indBoxStepTy_wf hPa hM) ‹ops.check σ Γ step _ = some _›
    exact HasQTypeM.indBox (hasQTypeM_length hstep) hPa hM
      (HasQTypeM.subUsageM hstep (subUsageM_scale_omega_of_typing hstep))
      (hops.2 hΓ hBox ‹ops.check σ Γ scrut _ = some _›)
  | nuBox P Pa =>
    dsimp only [inferStep] at h; unroll_some h
    exact HasQTypeM.nuBox (checkUnivWith_sound hops hΓ ‹_›)
  | unfoldNu P Pa S coalg seed =>
    dsimp only [inferStep] at h; unroll_some h
    have hPa := checkUnivWith_sound hops hΓ ‹checkUnivWith ops convFuel Γ Pa = some _›
    have hS := checkUnivWith_sound hops hΓ ‹checkUnivWith ops convFuel Γ S = some _›
    have hc := hops.2 hΓ (unfoldCoalgTy_wf P hPa hS) ‹ops.check σ Γ coalg _ = some _›
    exact HasQTypeM.unfoldNu (hasQTypeM_length hc) hPa hS
      (HasQTypeM.subUsageM hc (subUsageM_scale_omega_of_typing hc))
      (hops.2 hΓ hS ‹ops.check σ Γ seed _ = some _›)
  | outNu P Pa t =>
    dsimp only [inferStep] at h; unroll_some h
    have hPa := checkUnivWith_sound hops hΓ ‹_›
    exact HasQTypeM.outNu hPa (hops.2 hΓ (HasQTypeM.nuBox (σ := .zero) hPa) ‹_›)
  | ibox I D Pa idx =>
    dsimp only [inferStep] at h; unroll_some h
    exact HasQTypeM.ibox ‹_› (checkUnivWith_sound hops hΓ ‹_›)
      (zero_checked hops hΓ boxUnit_wf ‹_›)
  | iroll I D Pa idx arg =>
    dsimp only [inferStep] at h; unroll_some h
    have hwf : wfIPolyDesc I [I] D = true := ‹_›
    have hPa := checkUnivWith_sound hops hΓ ‹_›
    have hidx := zero_checked hops hΓ boxUnit_wf ‹ops.check .zero Γ idx _ = some _›
    exact HasQTypeM.iroll hwf hPa hidx
      (hops.2 hΓ (interpIPoly_wf_level hwf hwf hPa (EnvTyped.singleton hidx))
        ‹ops.check σ Γ arg _ = some _›)
  | indIBox I D Pa M step idx scrut =>
    dsimp only [inferStep] at h; unroll_some h
    have hwf : wfIPolyDesc I [I] D = true := ‹_›
    have hPa := checkUnivWith_sound hops hΓ ‹checkUnivWith ops convFuel Γ Pa = some _›
    have hM := checkUnivWith_sound hops (.cons (.cons hΓ boxUnit_wf) (iboxVar_wf hwf hPa))
      ‹checkUnivWith ops convFuel (_ :: _ :: Γ) M = some _›
    have hidx := zero_checked hops hΓ boxUnit_wf ‹ops.check .zero Γ idx _ = some _›
    have hstep := hops.2 hΓ (indIBoxStepTy_wf hwf hPa hM) ‹ops.check σ Γ step _ = some _›
    exact HasQTypeM.indIBox (hasQTypeM_length hstep) hwf hPa hM
      (HasQTypeM.subUsageM hstep (subUsageM_scale_omega_of_typing hstep)) hidx
      (hops.2 hΓ (HasQTypeM.ibox (σ := .zero) hwf hPa hidx) ‹ops.check σ Γ scrut _ = some _›)
  | isect A B =>
    dsimp only [inferStep] at h; unroll_some h
    have hA := checkUnivWith_sound hops hΓ ‹_›
    exact HasQTypeM.isect hA (checkUnivWith_sound hops (.cons hΓ hA) ‹_›)
  | isectIntro A B w p =>
    dsimp only [inferStep] at h; unroll_some h
    have hA := checkUnivWith_sound hops hΓ ‹_›
    have hB := checkUnivWith_sound hops (.cons hΓ hA) ‹_›
    obtain ⟨hsub_w, hsub_p⟩ := joinUsageM_sound ‹_›
    have hw := hops.2 hΓ hA ‹ops.check σ Γ w A = some _›
    exact HasQTypeM.isectIntro hA hB
      (HasQTypeM.subUsageM hw hsub_w)
      (HasQTypeM.subUsageM
        (hops.2 hΓ (qtt_type_subst_zero hB hw) ‹ops.check σ Γ p _ = some _›) hsub_p)
      (rConvCheck_sound ‹_›)
  | isectBase m =>
    dsimp only [inferStep] at h; unroll_some h
    have hm := hasQTypeM_whnfCheck convFuel (hops.1 hΓ ‹_›)
    rw [‹whnfCheck convFuel _ = .isect _ _›] at hm
    exact HasQTypeM.isectBase hm
  | isectFiber m =>
    dsimp only [inferStep] at h; unroll_some h
    have hm := hasQTypeM_whnfCheck convFuel (hops.1 hΓ ‹_›)
    rw [‹whnfCheck convFuel _ = .isect _ _›] at hm
    exact HasQTypeM.isectFiber hm
  | comp A =>
    dsimp only [inferStep] at h; unroll_some h
    exact HasQTypeM.compTy (checkUnivWith_sound hops hΓ ‹_›)
  | ret e =>
    dsimp only [inferStep] at h; unroll_some h
    have he := hops.1 hΓ ‹_›
    obtain ⟨_, hA⟩ := qtt_type_regularity he
    exact HasQTypeM.ret hA he
  | bindComp q m k =>
    dsimp only [inferStep] at h; unroll_some h
    have hm := hasQTypeM_whnfCheck convFuel (hops.1 hΓ ‹ops.infer σ Γ m = some _›)
    rw [‹whnfCheck convFuel _ = .comp _›] at hm
    obtain ⟨_, hCompA⟩ := qtt_type_regularity hm
    obtain ⟨_, hA⟩ := comp_type_inv hCompA
    have hk := hasQTypeM_whnfCheck convFuel (hops.1 (.cons hΓ hA) ‹ops.infer σ (_ :: Γ) k = some _›)
    have hBsh := unshift0_sound ‹unshiftAt 0 _ = some _›
    have hB := checkUnivWith_sound hops hΓ ‹_›
    rw [‹whnfCheck convFuel _ = .comp _›] at hk
    have hk' := HasQTypeM.conv hk (HasQTypeM.compTy (hasQTypeM_weaken0 hB))
      (hBsh ▸ Conv.map ParRed.comp (parSteps_to_conv (parSteps_cdIter convFuel _)))
    exact HasQTypeM.bindComp (gradeNeZero_sound ‹_›) hA hB hm
      (HasQTypeM.subUsageM hk' (cons_subUsageM ‹_› (SubUsageM.refl σ _)))
  | fixComp A body =>
    dsimp only [inferStep] at h; unroll_some h
    have hA := checkUnivWith_sound hops hΓ ‹_›
    have hbody := hops.2 (.cons hΓ (.compTy hA)) (HasQTypeM.compTy (hasQTypeM_weaken0 hA)) ‹_›
    have hlen := hasQTypeM_length hbody
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    exact HasQTypeM.fixComp hlen hA
      (HasQTypeM.subUsageM hbody (cons_subUsageM ‹_› (subUsageM_scale_omega_tail hbody)))

theorem inferAndConvert_sound {ops : CheckerOps} (hops : OpsSound ops) (convFuel : Nat)
    {σ : Mode} {Γ : Ctx} {t Target : Term} {γ : Usage} {l : Nat}
    (hΓ : WfCtx Γ) (hT : HasZeroType Γ Target (.univ l))
    (h : inferAndConvert ops convFuel σ Γ t Target = some γ) :
    HasQTypeM σ Γ γ t Target := by
  dsimp only [inferAndConvert] at h
  unroll_some h
  have ht := hops.1 hΓ ‹_›
  rcases Bool.or_eq_true _ _ |>.mp ‹(_ || _) = true› with he | hs
  · rwa [termEq_sound he] at ht
  · exact HasQTypeM.subType ht hT (subTypeCheck_sound hs)

theorem checkStep_sound {ops : CheckerOps} (hops : OpsSound ops) (convFuel : Nat)
    {σ : Mode} {Γ : Ctx} {t Target : Term} {γ : Usage} {l : Nat}
    (hΓ : WfCtx Γ) (hT : HasZeroType Γ Target (.univ l))
    (h : checkStep ops convFuel σ Γ t Target = some γ) :
    HasQTypeM σ Γ γ t Target := by
  have hW := hasZeroType_whnfCheck convFuel hT
  have hcW := whnfCheck_conv convFuel Target
  dsimp only [checkStep] at h
  split at h
  · split at h
    · rename_i hwh
      rw [hwh] at hW hcW
      obtain ⟨_, _, hDom, hCod⟩ := pi_type_inv hW
      split at h
      · simp only [Bool.and_eq_true] at ‹(_ && _) = true›
        obtain ⟨hq, hDomc⟩ := ‹_ ∧ _›
        cases gradeEq_sound hq
        have hc := convCheck_sound hDomc
        unroll_some h
        have hA := checkUnivWith_sound hops hΓ ‹_›
        have hCod' := ctxConv_type hCod hA hDom hc
        have hbody := hops.2 (.cons hΓ hA) hCod' ‹_›
        exact HasQTypeM.conv
          (HasQTypeM.lam hA hCod'
            (HasQTypeM.subUsageM hbody (cons_subUsageM ‹_› (SubUsageM.refl σ _))))
          hT ((Conv.map (fun hp => ParRed.pi hp (ParRed.refl _)) hc).trans hcW.symm)
      · exact inferAndConvert_sound hops convFuel hΓ hT h
    · exact inferAndConvert_sound hops convFuel hΓ hT h
  · split at h
    · rename_i hwh
      rw [hwh] at hW hcW
      obtain ⟨_, hA, _, _⟩ := eqTy_type_inv hW
      split at h
      · simp only [Bool.and_eq_true] at ‹(_ && _) = true›
        obtain ⟨hl, hr⟩ := ‹_ ∧ _›
        have hcl := convCheck_sound hl
        have hcr := convCheck_sound hr
        unroll_some h
        have hx := zero_checked hops hΓ hA ‹_›
        exact HasQTypeM.conv (HasQTypeM.refl hA hx) hT
          (((Conv.map (fun hp => ParRed.eqTy (ParRed.refl _) hp (ParRed.refl _)) hcl).trans
            (Conv.map (fun hp => ParRed.eqTy (ParRed.refl _) (ParRed.refl _) hp) hcr)).trans
            hcW.symm)
      · exact inferAndConvert_sound hops convFuel hΓ hT h
    · exact inferAndConvert_sound hops convFuel hΓ hT h
  · split at h
    · rename_i hwh
      rw [hwh] at hW hcW
      obtain ⟨_, hA⟩ := comp_type_inv hW
      exact HasQTypeM.conv (HasQTypeM.ret hA (hops.2 hΓ hA h)) hT hcW.symm
    · exact inferAndConvert_sound hops convFuel hΓ hT h
  · split at h
    · rename_i hwh
      rw [hwh] at hW hcW
      obtain ⟨_, hB⟩ := comp_type_inv hW
      unroll_some h
      have hm := hasQTypeM_whnfCheck convFuel (hops.1 hΓ ‹_›)
      rw [‹whnfCheck convFuel _ = .comp _›] at hm
      obtain ⟨_, hCompA⟩ := qtt_type_regularity hm
      obtain ⟨_, hA⟩ := comp_type_inv hCompA
      exact HasQTypeM.conv
        (HasQTypeM.bindComp (gradeNeZero_sound ‹_›) hA hB hm
          (HasQTypeM.subUsageM
            (hops.2 (.cons hΓ hA) (HasQTypeM.compTy (hasQTypeM_weaken0 hB)) ‹_›)
            (cons_subUsageM ‹_› (SubUsageM.refl σ _))))
        hT hcW.symm
    · exact inferAndConvert_sound hops convFuel hΓ hT h
  · exact inferAndConvert_sound hops convFuel hΓ hT h

theorem checkerAt_sound (fuel convFuel : Nat) :
    OpsSound (checkerAt fuel convFuel) := by
  induction fuel with
  | zero =>
    exact ⟨fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | succ fuel ih =>
    exact ⟨fun hΓ h => inferStep_sound ih convFuel hΓ h,
           fun hΓ hT h => checkStep_sound ih convFuel hΓ hT h⟩

theorem checkWfCtxWith_sound {ops : CheckerOps} (hops : OpsSound ops) {convFuel : Nat}
    {Γ : Ctx} (h : checkWfCtxWith ops convFuel Γ = true) : WfCtx Γ := by
  induction Γ with
  | nil => exact WfCtx.nil
  | cons A Δ ih =>
    simp only [checkWfCtxWith, Bool.and_eq_true] at h
    have hΔ := ih h.1
    cases hA : checkUnivWith ops convFuel Δ A with
    | none => rw [hA] at h; cases h.2
    | some _ => exact WfCtx.cons hΔ (checkUnivWith_sound hops hΔ hA)

/-- **Soundness of Algorithmic QTT Type Inference (`inferTypeM_sound`)**:
Whenever `inferTypeM` synthesizes `(γ, A)`, `Γ ; γ ⊢^σ t : A` holds in `HasQTypeM`. -/
theorem inferTypeM_sound {fuel convFuel : Nat} {σ : Mode} {Γ : Ctx} {t : Term}
    {γ : Usage} {A : Term}
    (h : inferTypeM fuel convFuel σ Γ t = some (γ, A)) :
    HasQTypeM σ Γ γ t A := by
  dsimp only [inferTypeM] at h
  have hops := checkerAt_sound fuel convFuel
  cases hwf : checkWfCtxWith (checkerAt fuel convFuel) convFuel Γ with
  | false => rw [hwf] at h; cases h
  | true =>
    rw [hwf] at h
    exact hops.1 (checkWfCtxWith_sound hops hwf) h

/-- **Soundness of Algorithmic Bidirectional QTT Type Checking (`checkTypeM_sound`)**:
Whenever `checkTypeM` returns `some γ`, `Γ ; γ ⊢^σ t : A` holds in `HasQTypeM`. -/
theorem checkTypeM_sound {fuel convFuel : Nat} {σ : Mode} {Γ : Ctx} {t A : Term}
    {γ : Usage}
    (h : checkTypeM fuel convFuel σ Γ t A = some γ) :
    HasQTypeM σ Γ γ t A := by
  dsimp only [checkTypeM] at h
  have hops := checkerAt_sound fuel convFuel
  cases hwf : checkWfCtxWith (checkerAt fuel convFuel) convFuel Γ with
  | false => rw [hwf] at h; cases h
  | true =>
    rw [hwf] at h
    have hΓ := checkWfCtxWith_sound hops hwf
    simp only [↓reduceIte] at h
    split at h
    · exact hops.2 hΓ (checkUnivWith_sound hops hΓ ‹_›) h
    · cases h

/-- **Soundness of Algorithmic Universe Checking (`checkTypeOfUniv_sound`)**:
Whenever `checkTypeOfUniv` returns `some l`, `0 • Γ ⊢^0 A : U_l` holds. -/
theorem checkTypeOfUniv_sound {fuel convFuel : Nat} {Γ : Ctx} {A : Term} {l : Nat}
    (h : checkTypeOfUniv fuel convFuel Γ A = some l) :
    HasZeroType Γ A (.univ l) := by
  dsimp only [checkTypeOfUniv] at h
  have hops := checkerAt_sound fuel convFuel
  cases hwf : checkWfCtxWith (checkerAt fuel convFuel) convFuel Γ with
  | false => rw [hwf] at h; cases h
  | true =>
    rw [hwf] at h
    exact checkUnivWith_sound hops (checkWfCtxWith_sound hops hwf) h

/-- **Soundness of Runtime QTT Type Checking (`checkQType_sound`)**:
If `checkQType fuel convFuel Γ γ t A = true` (dischargeable by `rfl`), then `HasQType Γ γ t A`. -/
theorem checkQType_sound {fuel convFuel : Nat} {Γ : Ctx} {γ : Usage} {t A : Term}
    (h : checkQType fuel convFuel Γ γ t A = true) :
    HasQType Γ γ t A := by
  dsimp only [checkQType] at h
  cases hc : checkTypeM fuel convFuel .one Γ t A with
  | none => rw [hc] at h; cases h
  | some γ' =>
    rw [hc] at h
    exact HasQTypeM.subUsage (checkTypeM_sound hc) (subUsageBool_sound h)

/-- **Soundness of Zero-Mode Contemplative QTT Type Checking (`checkZeroType_sound`)**:
If `checkZeroType fuel convFuel Γ t A = true` (dischargeable by `rfl`), then `HasZeroType Γ t A`. -/
theorem checkZeroType_sound {fuel convFuel : Nat} {Γ : Ctx} {t A : Term}
    (h : checkZeroType fuel convFuel Γ t A = true) :
    HasZeroType Γ t A := by
  dsimp only [checkZeroType] at h
  cases hc : checkTypeM fuel convFuel .zero Γ t A with
  | none => rw [hc] at h; cases h
  | some _ =>
    have ht := checkTypeM_sound hc
    rwa [zero_mode_usage ht] at ht

/-! ## 6. Live Executable Verification Suite (1-Line `rfl` Proof-by-Reflection) -/

/-- Default structural fuel budget for the reflected verification suite. -/
abbrev stdFuel : Nat := 40

/-- Default complete-development conversion fuel budget for the reflected verification suite. -/
abbrev stdConvFuel : Nat := 8

/-- Polymorphic linear identity `λ (X :^0 U₀) (x :^1 X). x`. -/
def polyId : Term :=
  .lam .zero (.univ 0) (.lam .one (.var 0) (.var 0))

/-- Unrestricted general-recursive `Comp` computation capturing an `ω`-graded parameter inside
`fixComp` and sequencing with `bindComp`. -/
def omegaFixLoop : Term :=
  .lam .omega natTy
    (.fixComp natTy
      (.bindComp .omega (.var 0) (.ret (.var 2))))

/-! ### 6.1 Positive Typing Witnesses (Proved in 1 Line via `checkQType_sound rfl`) -/

/-- Reflected QTT typing of `selfStar : SelfUnit`. -/
theorem reflected_selfStar :
    HasQType [] [] selfStar SelfUnit :=
  checkQType_sound (fuel := stdFuel) (convFuel := stdConvFuel) rfl

/-- Reflected QTT typing of `selfTrue : SelfTrueBool`. -/
theorem reflected_selfTrue :
    HasQType [] [] selfTrue SelfTrueBool :=
  checkQType_sound (fuel := stdFuel) (convFuel := stdConvFuel) rfl

/-- Reflected QTT typing of Stump's dependent-intersection zero `indZero : IndCNat`. -/
theorem reflected_indZero :
    HasQType [] [] indZero IndCNat :=
  checkQType_sound (fuel := stdFuel) (convFuel := stdConvFuel) rfl

/-- Reflected QTT typing of Stump's dependent-intersection successor `indSucc : IndCNat →_ω IndCNat`. -/
theorem reflected_indSucc :
    HasQType [] [] indSucc (.pi .omega IndCNat IndCNat) :=
  checkQType_sound (fuel := stdFuel) (convFuel := stdConvFuel) rfl

/-- Reflected QTT typing of Stump's dependent induction principle `indCNat`. -/
theorem reflected_indCNat :
    HasQType [] [] indCNat
      (.pi .zero cNatMotiveTy
        (.pi .omega (.app .zero (.var 0) cZero)
          (.pi .omega cNatStepTy
            (.pi .omega IndCNat (.app .zero (.var 3) (.isectBase (.var 0))))))) :=
  checkQType_sound (fuel := stdFuel) (convFuel := stdConvFuel) rfl

/-- Reflected QTT typing of polymorphic linear identity `polyId : Π (X :^0 U₀), X ⊸ X`. -/
theorem reflected_polyId :
    HasQType [] [] polyId (.pi .zero (.univ 0) (.pi .one (.var 0) (.var 1))) :=
  checkQType_sound (fuel := stdFuel) (convFuel := stdConvFuel) rfl

/-- Reflected QTT typing of unboxed `0`-graded existential package `zeroSigmaPkg : Σ (X :^0 U₀), X`. -/
theorem reflected_zeroSigmaPkg :
    HasQType [] [] zeroSigmaPkg (.sigma .zero (.univ 0) (.var 0)) :=
  checkQType_sound (fuel := stdFuel) (convFuel := stdConvFuel) rfl

/-- Reflected QTT typing of `zeroSigmaUnpack : natTy` (`letPair .zero` unpacking). -/
theorem reflected_zeroSigmaUnpack :
    HasQType [] [] zeroSigmaUnpack natTy :=
  checkQType_sound (fuel := stdFuel) (convFuel := stdConvFuel) rfl

/-- Reflected QTT typing of catamorphic linear duplication `dupBox ppolyNat : box ppolyNat ⊸ box ppolyNat ⊗^1 box ppolyNat`. -/
theorem reflected_dupBox_polyNat :
    HasQType [] [] (dupBox ppolyNat)
      (.pi .one (.box ppolyNat .unitTy) (.sigma .one (.box ppolyNat .unitTy) (.box ppolyNat .unitTy))) :=
  checkQType_sound (fuel := stdFuel) (convFuel := stdConvFuel) rfl

/-- Reflected QTT typing of direct `indBox` large-elimination discrimination `directBoxZeroNeOne`
(`boxNatLit 0 ≠ boxNatLit 1`), discharging the `U₀`-motive conversions automatically via `convCheck`. -/
theorem reflected_directBoxZeroNeOne :
    HasQType [] [] directBoxZeroNeOne
      (.pi .omega (.eqTy (.box ppolyNat .unitTy) (boxNatLit 0) (boxNatLit 1)) .empty) :=
  checkQType_sound (fuel := stdFuel) (convFuel := stdConvFuel) rfl

/-- Reflected QTT typing of `omegaFixLoop : Π (n :^ω natTy), Comp natTy` exercising `comp`,
`ret`, `bindComp`, and `fixComp` with `ω`-graded parameter capture. -/
theorem reflected_omegaFixLoop :
    HasQType [] [] omegaFixLoop (.pi .omega natTy (.comp natTy)) :=
  checkQType_sound (fuel := stdFuel) (convFuel := stdConvFuel) rfl

/-- Reflected `0`-mode universe formation check for `IndCNat : U₁`. -/
theorem reflected_IndCNat_wf :
    HasZeroType [] IndCNat (.univ 1) :=
  checkZeroType_sound (fuel := stdFuel) (convFuel := stdConvFuel) rfl

/-! ### 6.2 Negative Rejection Witnesses (Proved in 1 Line via `rfl`) -/

/-- Ill-resourced linear duplication `λ (X :^0 U₀) (x :^1 X). (x, x)` (`1 + 1 = ω ⋢ 1`). -/
def illLinearDup : Term :=
  .lam .zero (.univ 0) (.lam .one (.var 0) (.pair .one (.var 1) (.var 2) (.var 0) (.var 0)))

/-- Ill-resourced linear discard `λ (X :^0 U₀) (x :^1 X). star` (`0 ⋢ 1`). -/
def illLinearDiscard : Term :=
  .lam .zero (.univ 0) (.lam .one (.var 0) .star)

/-- Ill-resourced linear capture inside general recursion `fixComp` (`ω · 1 = ω ⋢ 1`). -/
def illLinearFixCapture : Term :=
  .lam .one natTy
    (.fixComp natTy
      (.bindComp .omega (.var 0) (.ret (.var 2))))

/-- Ill-formed dependent intersection introduction `[trueB | falseB]` with mismatched erasures
(`erase trueB = rTrue ≠ rFalse = erase falseB`). -/
def illMismatchedIsect : Term :=
  .isectIntro boolTy boolTy trueB falseB

/-- Unrestricted `.omega` twin of `illLinearDup` confirming the rejection above is strictly
due to linear grade `.one` rather than fuel or syntax. -/
def omegaDup : Term :=
  .lam .zero (.univ 0) (.lam .omega (.var 0) (.pair .one (.var 1) (.var 2) (.var 0) (.var 0)))

/-- Unrestricted `.omega` twin of `illLinearDiscard`. -/
def omegaDiscard : Term :=
  .lam .zero (.univ 0) (.lam .omega (.var 0) .star)

/-- The checker rejects linear duplication `λ (X :^0 U₀) (x :^1 X). (x, x)` while accepting its
unrestricted `.omega` twin `omegaDup` at the exact same fuel. -/
theorem reject_linear_duplication :
    checkQType stdFuel stdConvFuel [] [] illLinearDup
      (.pi .zero (.univ 0) (.pi .one (.var 0) (.sigma .one (.var 1) (.var 2)))) = false ∧
    HasQType [] [] omegaDup
      (.pi .zero (.univ 0) (.pi .omega (.var 0) (.sigma .one (.var 1) (.var 2)))) :=
  ⟨rfl, checkQType_sound (fuel := stdFuel) (convFuel := stdConvFuel) rfl⟩

/-- The checker rejects linear discard `λ (X :^0 U₀) (x :^1 X). star` while accepting its
unrestricted `.omega` twin `omegaDiscard` at the exact same fuel. -/
theorem reject_linear_discard :
    checkQType stdFuel stdConvFuel [] [] illLinearDiscard
      (.pi .zero (.univ 0) (.pi .one (.var 0) .unitTy)) = false ∧
    HasQType [] [] omegaDiscard
      (.pi .zero (.univ 0) (.pi .omega (.var 0) .unitTy)) :=
  ⟨rfl, checkQType_sound (fuel := stdFuel) (convFuel := stdConvFuel) rfl⟩

/-- The checker rejects linear `1`-custody capture inside `fixComp` (whereas changing the binder
from `.one` to `.omega` is `omegaFixLoop`, which succeeds at the exact same fuel). -/
theorem reject_linear_fixComp_capture :
    checkQType stdFuel stdConvFuel [] [] illLinearFixCapture
      (.pi .one natTy (.comp natTy)) = false :=
  rfl

/-- The checker also rejects open-context linear `[natTy] ; [.one]` capture inside `fixComp`. -/
theorem reject_open_linear_fixComp_capture :
    checkQType stdFuel stdConvFuel [natTy] [.one]
      (.fixComp natTy (.ret (.var 1))) (.comp natTy) = false :=
  rfl

/-- The checker rejects `isectIntro` when `erase w ≠ erase p` (`erase trueB ≠ erase falseB`). -/
theorem reject_mismatched_isectIntro :
    checkQType stdFuel stdConvFuel [] [] illMismatchedIsect
      (.isect boolTy boolTy) = false :=
  rfl

end DisplayedSelf.Core.Checker
