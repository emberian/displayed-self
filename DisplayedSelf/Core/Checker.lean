/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.FunctorialBox

/-!
# Verified Executable Bidirectional QTT Typechecker (`DisplayedSelf.Core.Checker`)

This module implements a fuel-bounded, kernel-verified bidirectional Quantitative Type Theory
typechecker for unified `λ_GDS` over the countable cumulative universe hierarchy `U₀ : U₁ : U₂ : ⋯`,
covering all 31 core `Term` constructors, mode-indexed resource tracking (`Mode.zero` contemplative
vs. `Mode.one` linear/unrestricted), join-semilattice branch/intersection usage unification,
`ω`-scaled recursion/induction context promotion, cumulative universes, WHNF type normalization,
and Takahashi complete-development conversion checking.

## Main Definitions & Soundness Theorems
1. **Conversion, WHNF, & Resource Semilattice Helpers**:
   * `convCheck` / `convCheck_sound`: decidable conversion check via `cdIter` (`Conv A B`).
   * `whnfCheck` / `whnfCheck_conv` / `hasQTypeM_whnfCheck`: pure WHNF normalization preserving
     `HasQTypeM` via `qtt_type_regularity` and `subject_reductionM_steps`.
   * `subGradeBool`, `subUsageBool`, `subUsageMBool`, `joinGrade`, `joinUsage`, `joinUsageM`:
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
     `dupBox polyNat`, `directBoxZeroNeOne`, and `omegaFixLoop`.
   * One-line kernel-reflected rejection witnesses (`= false` by `rfl`) for linear duplication,
     linear discard, linear capture inside `fixComp`, and mismatched `isectIntro` erasures.
-/

namespace DisplayedSelf.Core.Checker

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.DependentIsect
open DisplayedSelf.Core.FunctorialBox
open DisplayedSelf.Functorial.Dilemma (PolyDesc polyUnit polyBool polyNat)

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

/-- Structural boolean equality on `PolyDesc`. -/
def polyDescEq : PolyDesc → PolyDesc → Bool
  | .void,       .void       => true
  | .unit,       .unit       => true
  | .recVar,     .recVar     => true
  | .sum P₁ P₂,  .sum Q₁ Q₂  => polyDescEq P₁ Q₁ && polyDescEq P₂ Q₂
  | .prod P₁ P₂, .prod Q₁ Q₂ => polyDescEq P₁ Q₁ && polyDescEq P₂ Q₂
  | _,           _           => false

theorem polyDescEq_sound {P Q : PolyDesc} (h : polyDescEq P Q = true) : P = Q := by
  induction P generalizing Q with
  | void => cases Q <;> first | rfl | cases h
  | unit => cases Q <;> first | rfl | cases h
  | recVar => cases Q <;> first | rfl | cases h
  | sum P₁ P₂ ih₁ ih₂ =>
    cases Q with
    | sum Q₁ Q₂ =>
      simp only [polyDescEq, Bool.and_eq_true] at h
      rw [ih₁ h.1, ih₂ h.2]
    | _ => cases h
  | prod P₁ P₂ ih₁ ih₂ =>
    cases Q with
    | prod Q₁ Q₂ =>
      simp only [polyDescEq, Bool.and_eq_true] at h
      rw [ih₁ h.1, ih₂ h.2]
    | _ => cases h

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
  | .box P₁, .box P₂ => polyDescEq P₁ P₂
  | .roll P₁ a₁, .roll P₂ a₂ => polyDescEq P₁ P₂ && termEq a₁ a₂
  | .indBox P₁ M₁ st₁ s₁, .indBox P₂ M₂ st₂ s₂ =>
      polyDescEq P₁ P₂ && termEq M₁ M₂ && termEq st₁ st₂ && termEq s₁ s₂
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
  induction t₁ generalizing t₂ with
  | var i =>
    cases t₂ with
    | var j => exact congrArg Term.var (Nat.eq_of_beq_eq_true h)
    | _ => cases h
  | univ l₁ =>
    cases t₂ with
    | univ l₂ => exact congrArg Term.univ (Nat.eq_of_beq_eq_true h)
    | _ => cases h
  | pi q₁ A₁ B₁ ihA ihB =>
    cases t₂ with
    | pi q₂ A₂ B₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [gradeEq_sound h.1.1, ihA h.1.2, ihB h.2]
    | _ => cases h
  | lam q₁ A₁ b₁ ihA ihb =>
    cases t₂ with
    | lam q₂ A₂ b₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [gradeEq_sound h.1.1, ihA h.1.2, ihb h.2]
    | _ => cases h
  | app q₁ f₁ a₁ ihf iha =>
    cases t₂ with
    | app q₂ f₂ a₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [gradeEq_sound h.1.1, ihf h.1.2, iha h.2]
    | _ => cases h
  | sigma q₁ A₁ B₁ ihA ihB =>
    cases t₂ with
    | sigma q₂ A₂ B₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [gradeEq_sound h.1.1, ihA h.1.2, ihB h.2]
    | _ => cases h
  | pair q₁ A₁ B₁ a₁ b₁ ihA ihB iha ihb =>
    cases t₂ with
    | pair q₂ A₂ B₂ a₂ b₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [gradeEq_sound h.1.1.1.1, ihA h.1.1.1.2, ihB h.1.1.2, iha h.1.2, ihb h.2]
    | _ => cases h
  | letPair q₁ r₁ C₁ s₁ b₁ ihC ihs ihb =>
    cases t₂ with
    | letPair q₂ r₂ C₂ s₂ b₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [gradeEq_sound h.1.1.1.1, gradeEq_sound h.1.1.1.2, ihC h.1.1.2, ihs h.1.2, ihb h.2]
    | _ => cases h
  | eqTy A₁ x₁ y₁ ihA ihx ihy =>
    cases t₂ with
    | eqTy A₂ x₂ y₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [ihA h.1.1, ihx h.1.2, ihy h.2]
    | _ => cases h
  | refl x₁ ihx =>
    cases t₂ with
    | refl x₂ => exact congrArg Term.refl (ihx h)
    | _ => cases h
  | eqElim A₁ C₁ r₁ x₁ y₁ p₁ ihA ihC ihr ihx ihy ihp =>
    cases t₂ with
    | eqElim A₂ C₂ r₂ x₂ y₂ p₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [ihA h.1.1.1.1.1, ihC h.1.1.1.1.2, ihr h.1.1.1.2, ihx h.1.1.2, ihy h.1.2, ihp h.2]
    | _ => cases h
  | empty => cases t₂ <;> first | rfl | cases h
  | absurd A₁ e₁ ihA ihe =>
    cases t₂ with
    | absurd A₂ e₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [ihA h.1, ihe h.2]
    | _ => cases h
  | unitTy => cases t₂ <;> first | rfl | cases h
  | star => cases t₂ <;> first | rfl | cases h
  | unitElim C₁ u₁ b₁ ihC ihu ihb =>
    cases t₂ with
    | unitElim C₂ u₂ b₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [ihC h.1.1, ihu h.1.2, ihb h.2]
    | _ => cases h
  | sumTy A₁ B₁ ihA ihB =>
    cases t₂ with
    | sumTy A₂ B₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [ihA h.1, ihB h.2]
    | _ => cases h
  | inl A₁ B₁ a₁ ihA ihB iha =>
    cases t₂ with
    | inl A₂ B₂ a₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [ihA h.1.1, ihB h.1.2, iha h.2]
    | _ => cases h
  | inr A₁ B₁ b₁ ihA ihB ihb =>
    cases t₂ with
    | inr A₂ B₂ b₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [ihA h.1.1, ihB h.1.2, ihb h.2]
    | _ => cases h
  | caseSum r₁ C₁ A₁ B₁ s₁ l₁ b₁ ihC ihA ihB ihs ihl ihb =>
    cases t₂ with
    | caseSum r₂ C₂ A₂ B₂ s₂ l₂ b₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [gradeEq_sound h.1.1.1.1.1.1, ihC h.1.1.1.1.1.2, ihA h.1.1.1.1.2,
        ihB h.1.1.1.2, ihs h.1.1.2, ihl h.1.2, ihb h.2]
    | _ => cases h
  | box P₁ =>
    cases t₂ with
    | box P₂ => exact congrArg Term.box (polyDescEq_sound h)
    | _ => cases h
  | roll P₁ a₁ iha =>
    cases t₂ with
    | roll P₂ a₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [polyDescEq_sound h.1, iha h.2]
    | _ => cases h
  | indBox P₁ M₁ st₁ s₁ ihM ihst ihs =>
    cases t₂ with
    | indBox P₂ M₂ st₂ s₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [polyDescEq_sound h.1.1.1, ihM h.1.1.2, ihst h.1.2, ihs h.2]
    | _ => cases h
  | isect A₁ B₁ ihA ihB =>
    cases t₂ with
    | isect A₂ B₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [ihA h.1, ihB h.2]
    | _ => cases h
  | isectIntro A₁ B₁ w₁ p₁ ihA ihB ihw ihp =>
    cases t₂ with
    | isectIntro A₂ B₂ w₂ p₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [ihA h.1.1.1, ihB h.1.1.2, ihw h.1.2, ihp h.2]
    | _ => cases h
  | isectBase m₁ ihm =>
    cases t₂ with
    | isectBase m₂ => exact congrArg Term.isectBase (ihm h)
    | _ => cases h
  | isectFiber m₁ ihm =>
    cases t₂ with
    | isectFiber m₂ => exact congrArg Term.isectFiber (ihm h)
    | _ => cases h
  | comp A₁ ihA =>
    cases t₂ with
    | comp A₂ => exact congrArg Term.comp (ihA h)
    | _ => cases h
  | ret e₁ ihe =>
    cases t₂ with
    | ret e₂ => exact congrArg Term.ret (ihe h)
    | _ => cases h
  | bindComp q₁ m₁ k₁ ihm ihk =>
    cases t₂ with
    | bindComp q₂ m₂ k₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [gradeEq_sound h.1.1, ihm h.1.2, ihk h.2]
    | _ => cases h
  | fixComp A₁ b₁ ihA ihb =>
    cases t₂ with
    | fixComp A₂ b₂ =>
      simp only [termEq, Bool.and_eq_true] at h
      rw [ihA h.1, ihb h.2]
    | _ => cases h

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

theorem subUsageBool_iff (γ₁ γ₂ : Usage) : subUsageBool γ₁ γ₂ = true ↔ SubUsage γ₁ γ₂ := by
  constructor
  · exact subUsageBool_sound
  · intro h
    induction h with
    | nil => rfl
    | cons hg _ ih =>
      simp only [subUsageBool, Bool.and_eq_true]
      exact ⟨(Grade.subGradeBool_iff _ _).mpr hg, ih⟩

/-- Mode-indexed decidable sub-usage check (`=` at `Mode.zero`, `SubUsage` at `Mode.one`). -/
def subUsageMBool : Mode → Usage → Usage → Bool
  | .zero, γ₁, γ₂ => usageEq γ₁ γ₂
  | .one,  γ₁, γ₂ => subUsageBool γ₁ γ₂

theorem subUsageMBool_sound {σ : Mode} {γ₁ γ₂ : Usage}
    (h : subUsageMBool σ γ₁ γ₂ = true) : SubUsageM σ γ₁ γ₂ := by
  cases σ with
  | zero => exact usageEq_sound h
  | one  => exact subUsageBool_sound h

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

theorem joinGrade_lub {g₁ g₂ g : Grade}
    (h₁ : Grade.SubGrade g₁ g) (h₂ : Grade.SubGrade g₂ g) :
    Grade.SubGrade (joinGrade g₁ g₂) g := by
  cases h₁ <;> cases h₂ <;> first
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
  | .box P => some (.box P)
  | .roll P a => (unshiftAt c a).map (Term.roll P)
  | .indBox P M st s =>
      match unshiftAt (c + 1) M, unshiftAt c st, unshiftAt c s with
      | some M', some st', some s' => some (.indBox P M' st' s')
      | _, _, _ => none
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
  | univ _ => injection h with h; subst h; rfl
  | pi q A B ihA ihB =>
    dsimp only [unshiftAt] at h
    cases hA : unshiftAt c A <;> rw [hA] at h
    · cases h
    · cases hB : unshiftAt (c + 1) B <;> rw [hB] at h
      · cases h
      · injection h with h; subst h
        dsimp only [shiftAt]
        simp only [rename, shiftAt_liftRen, shiftAt_def, ihA hA, ihB hB]
  | lam q A b ihA ihb =>
    dsimp only [unshiftAt] at h
    cases hA : unshiftAt c A <;> rw [hA] at h
    · cases h
    · cases hb : unshiftAt (c + 1) b <;> rw [hb] at h
      · cases h
      · injection h with h; subst h
        dsimp only [shiftAt]
        simp only [rename, shiftAt_liftRen, shiftAt_def, ihA hA, ihb hb]
  | app q f a ihf iha =>
    dsimp only [unshiftAt] at h
    cases hf : unshiftAt c f <;> rw [hf] at h
    · cases h
    · cases ha : unshiftAt c a <;> rw [ha] at h
      · cases h
      · injection h with h; subst h
        dsimp only [shiftAt]
        simp only [rename, shiftAt_def, ihf hf, iha ha]
  | sigma q A B ihA ihB =>
    dsimp only [unshiftAt] at h
    cases hA : unshiftAt c A <;> rw [hA] at h
    · cases h
    · cases hB : unshiftAt (c + 1) B <;> rw [hB] at h
      · cases h
      · injection h with h; subst h
        dsimp only [shiftAt]
        simp only [rename, shiftAt_liftRen, shiftAt_def, ihA hA, ihB hB]
  | pair q A B a b ihA ihB iha ihb =>
    dsimp only [unshiftAt] at h
    cases hA : unshiftAt c A <;> rw [hA] at h
    · cases h
    · cases hB : unshiftAt (c + 1) B <;> rw [hB] at h
      · cases h
      · cases ha : unshiftAt c a <;> rw [ha] at h
        · cases h
        · cases hb : unshiftAt c b <;> rw [hb] at h
          · cases h
          · injection h with h; subst h
            dsimp only [shiftAt]
            simp only [rename, shiftAt_liftRen, shiftAt_def, ihA hA, ihB hB, iha ha, ihb hb]
  | letPair q r C s b ihC ihs ihb =>
    dsimp only [unshiftAt] at h
    cases hC : unshiftAt (c + 1) C <;> rw [hC] at h
    · cases h
    · cases hs : unshiftAt c s <;> rw [hs] at h
      · cases h
      · cases hb : unshiftAt (c + 2) b <;> rw [hb] at h
        · cases h
        · injection h with h; subst h
          dsimp only [shiftAt]
          simp only [rename, shiftAt_liftRen, shiftAt_liftRen2, shiftAt_def,
            ihC hC, ihs hs, ihb hb]
  | eqTy A x y ihA ihx ihy =>
    dsimp only [unshiftAt] at h
    cases hA : unshiftAt c A <;> rw [hA] at h
    · cases h
    · cases hx : unshiftAt c x <;> rw [hx] at h
      · cases h
      · cases hy : unshiftAt c y <;> rw [hy] at h
        · cases h
        · injection h with h; subst h
          dsimp only [shiftAt]
          simp only [rename, shiftAt_def, ihA hA, ihx hx, ihy hy]
  | refl x ihx =>
    obtain ⟨x₀, hx₀, rfl⟩ := Option.map_eq_some_iff.mp h
    exact congrArg Term.refl (ihx hx₀)
  | eqElim A C r x y p ihA ihC ihr ihx ihy ihp =>
    dsimp only [unshiftAt] at h
    cases hA : unshiftAt c A <;> rw [hA] at h
    · cases h
    · cases hC : unshiftAt (c + 1) C <;> rw [hC] at h
      · cases h
      · cases hr : unshiftAt c r <;> rw [hr] at h
        · cases h
        · cases hx : unshiftAt c x <;> rw [hx] at h
          · cases h
          · cases hy : unshiftAt c y <;> rw [hy] at h
            · cases h
            · cases hp : unshiftAt c p <;> rw [hp] at h
              · cases h
              · injection h with h; subst h
                dsimp only [shiftAt]
                simp only [rename, shiftAt_liftRen, shiftAt_def,
                  ihA hA, ihC hC, ihr hr, ihx hx, ihy hy, ihp hp]
  | empty => injection h with h; subst h; rfl
  | absurd A e ihA ihe =>
    dsimp only [unshiftAt] at h
    cases hA : unshiftAt c A <;> rw [hA] at h
    · cases h
    · cases he : unshiftAt c e <;> rw [he] at h
      · cases h
      · injection h with h; subst h
        dsimp only [shiftAt]
        simp only [rename, shiftAt_def, ihA hA, ihe he]
  | unitTy => injection h with h; subst h; rfl
  | star => injection h with h; subst h; rfl
  | unitElim C u b ihC ihu ihb =>
    dsimp only [unshiftAt] at h
    cases hC : unshiftAt (c + 1) C <;> rw [hC] at h
    · cases h
    · cases hu : unshiftAt c u <;> rw [hu] at h
      · cases h
      · cases hb : unshiftAt c b <;> rw [hb] at h
        · cases h
        · injection h with h; subst h
          dsimp only [shiftAt]
          simp only [rename, shiftAt_liftRen, shiftAt_def, ihC hC, ihu hu, ihb hb]
  | sumTy A B ihA ihB =>
    dsimp only [unshiftAt] at h
    cases hA : unshiftAt c A <;> rw [hA] at h
    · cases h
    · cases hB : unshiftAt c B <;> rw [hB] at h
      · cases h
      · injection h with h; subst h
        dsimp only [shiftAt]
        simp only [rename, shiftAt_def, ihA hA, ihB hB]
  | inl A B a ihA ihB iha =>
    dsimp only [unshiftAt] at h
    cases hA : unshiftAt c A <;> rw [hA] at h
    · cases h
    · cases hB : unshiftAt c B <;> rw [hB] at h
      · cases h
      · cases ha : unshiftAt c a <;> rw [ha] at h
        · cases h
        · injection h with h; subst h
          dsimp only [shiftAt]
          simp only [rename, shiftAt_def, ihA hA, ihB hB, iha ha]
  | inr A B b ihA ihB ihb =>
    dsimp only [unshiftAt] at h
    cases hA : unshiftAt c A <;> rw [hA] at h
    · cases h
    · cases hB : unshiftAt c B <;> rw [hB] at h
      · cases h
      · cases hb : unshiftAt c b <;> rw [hb] at h
        · cases h
        · injection h with h; subst h
          dsimp only [shiftAt]
          simp only [rename, shiftAt_def, ihA hA, ihB hB, ihb hb]
  | caseSum r C A B s l b ihC ihA ihB ihs ihl ihb =>
    dsimp only [unshiftAt] at h
    cases hC : unshiftAt (c + 1) C <;> rw [hC] at h
    · cases h
    · cases hA : unshiftAt c A <;> rw [hA] at h
      · cases h
      · cases hB : unshiftAt c B <;> rw [hB] at h
        · cases h
        · cases hs : unshiftAt c s <;> rw [hs] at h
          · cases h
          · cases hl : unshiftAt (c + 1) l <;> rw [hl] at h
            · cases h
            · cases hb : unshiftAt (c + 1) b <;> rw [hb] at h
              · cases h
              · injection h with h; subst h
                dsimp only [shiftAt]
                simp only [rename, shiftAt_liftRen, shiftAt_def,
                  ihC hC, ihA hA, ihB hB, ihs hs, ihl hl, ihb hb]
  | box _ => injection h with h; subst h; rfl
  | roll P a iha =>
    obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.mp h
    exact congrArg (Term.roll P) (iha ha₀)
  | indBox P M st s ihM ihst ihs =>
    dsimp only [unshiftAt] at h
    cases hM : unshiftAt (c + 1) M <;> rw [hM] at h
    · cases h
    · cases hst : unshiftAt c st <;> rw [hst] at h
      · cases h
      · cases hs : unshiftAt c s <;> rw [hs] at h
        · cases h
        · injection h with h; subst h
          dsimp only [shiftAt]
          simp only [rename, shiftAt_liftRen, shiftAt_def, ihM hM, ihst hst, ihs hs]
  | isect A B ihA ihB =>
    dsimp only [unshiftAt] at h
    cases hA : unshiftAt c A <;> rw [hA] at h
    · cases h
    · cases hB : unshiftAt (c + 1) B <;> rw [hB] at h
      · cases h
      · injection h with h; subst h
        dsimp only [shiftAt]
        simp only [rename, shiftAt_liftRen, shiftAt_def, ihA hA, ihB hB]
  | isectIntro A B w p ihA ihB ihw ihp =>
    dsimp only [unshiftAt] at h
    cases hA : unshiftAt c A <;> rw [hA] at h
    · cases h
    · cases hB : unshiftAt (c + 1) B <;> rw [hB] at h
      · cases h
      · cases hw : unshiftAt c w <;> rw [hw] at h
        · cases h
        · cases hp : unshiftAt c p <;> rw [hp] at h
          · cases h
          · injection h with h; subst h
            dsimp only [shiftAt]
            simp only [rename, shiftAt_liftRen, shiftAt_def, ihA hA, ihB hB, ihw hw, ihp hp]
  | isectBase m ihm =>
    obtain ⟨m₀, hm₀, rfl⟩ := Option.map_eq_some_iff.mp h
    exact congrArg Term.isectBase (ihm hm₀)
  | isectFiber m ihm =>
    obtain ⟨m₀, hm₀, rfl⟩ := Option.map_eq_some_iff.mp h
    exact congrArg Term.isectFiber (ihm hm₀)
  | comp A ihA =>
    obtain ⟨A₀, hA₀, rfl⟩ := Option.map_eq_some_iff.mp h
    exact congrArg Term.comp (ihA hA₀)
  | ret e ihe =>
    obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp h
    exact congrArg Term.ret (ihe he₀)
  | bindComp q m k ihm ihk =>
    dsimp only [unshiftAt] at h
    cases hm : unshiftAt c m <;> rw [hm] at h
    · cases h
    · cases hk : unshiftAt (c + 1) k <;> rw [hk] at h
      · cases h
      · injection h with h; subst h
        dsimp only [shiftAt]
        simp only [rename, shiftAt_liftRen, shiftAt_def, ihm hm, ihk hk]
  | fixComp A b ihA ihb =>
    dsimp only [unshiftAt] at h
    cases hA : unshiftAt c A <;> rw [hA] at h
    · cases h
    · cases hb : unshiftAt (c + 1) b <;> rw [hb] at h
      · cases h
      · injection h with h; subst h
        dsimp only [shiftAt]
        simp only [rename, shiftAt_liftRen, shiftAt_def, ihA hA, ihb hb]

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

/-- Single structural fuel step of algorithmic QTT type inference across all 31 `Term` formers. -/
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
  | .box _ =>
      some (zeroVec Γ.length, .univ 0)
  | .roll P arg =>
      match ops.check σ Γ arg (interpPoly P (.box P)) with
      | some γ => some (γ, .box P)
      | none => none
  | .indBox P M step scrut =>
      match checkUnivWith ops convFuel (.box P :: Γ) M,
            ops.check σ Γ step (indBoxStepTy P M),
            ops.check σ Γ scrut (.box P) with
      | some _, some γ_s, some γ_n =>
          let γ_om := scaleVec (Grade.mul σ.toGrade .omega) γ_s
          some (addVec γ_om γ_n, subst0 scrut M)
      | _, _, _ => none
  | .isect A B =>
      match checkUnivWith ops convFuel Γ A with
      | some l₁ =>
          match checkUnivWith ops convFuel (A :: Γ) B with
          | some l₂ => some (zeroVec Γ.length, .univ (uMax l₁ l₂))
          | none => none
      | none => none
  | .isectIntro A B w p =>
      if decide (erase w = erase p) then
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
                          match unshiftAt 0 B_sh with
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

/-- Fallback from checking `t : Target` to inference + syntactic/cumulative/conversion matching. -/
def inferAndConvert (ops : CheckerOps) (convFuel : Nat) (σ : Mode) (Γ : Ctx)
    (t Target : Term) : Option Usage :=
  match ops.infer σ Γ t with
  | some (γ, T) =>
      if termEq T Target then
        some γ
      else
        match T, Target with
        | .univ l₁, .univ l₂ =>
            if Nat.ble l₁ l₂ then some γ else none
        | _, _ =>
            match whnfCheck convFuel T, whnfCheck convFuel Target with
            | .univ l₁, .univ l₂ =>
                if Nat.ble l₁ l₂ then
                  match checkUnivWith ops convFuel Γ Target with
                  | some _ => some γ
                  | none => none
                else none
            | _, _ =>
                if convCheck convFuel T Target then
                  match checkUnivWith ops convFuel Γ Target with
                  | some _ => some γ
                  | none => none
                else none
  | none => none

/-- Single structural fuel step of bidirectional QTT type checking. -/
def checkStep (ops : CheckerOps) (convFuel : Nat) (σ : Mode) (Γ : Ctx)
    (t Target : Term) : Option Usage :=
  match t, Target with
  | .lam q A body, .pi q' Dom Cod =>
      if gradeEq q' q && termEq A Dom then
        match checkUnivWith ops convFuel Γ A with
        | some _ =>
            match ops.check σ (A :: Γ) body Cod with
            | some (g :: γ) =>
                if subGradeMBool σ g (Grade.mul σ.toGrade q) then some γ else none
            | _ => none
        | none => none
      else
        inferAndConvert ops convFuel σ Γ (.lam q A body) (.pi q' Dom Cod)
  | .refl x, .eqTy A lhs rhs =>
      if termEq x lhs && termEq x rhs then
        match checkUnivWith ops convFuel Γ A, ops.check .zero Γ x A with
        | some _, some _ => some (zeroVec Γ.length)
        | _, _ => none
      else
        inferAndConvert ops convFuel σ Γ (.refl x) (.eqTy A lhs rhs)
  | .ret e, .comp A =>
      match checkUnivWith ops convFuel Γ A, ops.check σ Γ e A with
      | some _, some γ => some γ
      | _, _ => none
  | .bindComp q m k, .comp B =>
      if gradeNeZero q then
        match checkUnivWith ops convFuel Γ B, ops.infer σ Γ m with
        | some _, some (γ_m, T_m) =>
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
        | _, _ => none
      else none
  | _, _ =>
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
  if checkWfCtxWith ops convFuel Γ then ops.check σ Γ t A else none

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

/-- Soundness predicate for a `CheckerOps` table under well-formed contexts `WfCtx`. -/
def OpsSound (ops : CheckerOps) : Prop :=
  (∀ {σ : Mode} {Γ : Ctx} {t : Term} {γ : Usage} {A : Term},
    WfCtx Γ → ops.infer σ Γ t = some (γ, A) → HasQTypeM σ Γ γ t A) ∧
  (∀ {σ : Mode} {Γ : Ctx} {t A : Term} {γ : Usage},
    WfCtx Γ → ops.check σ Γ t A = some γ → HasQTypeM σ Γ γ t A)

private theorem checkUnivWith_sound {ops : CheckerOps} (hops : OpsSound ops) {convFuel : Nat}
    {Γ : Ctx} {A : Term} {l : Nat}
    (hΓ : WfCtx Γ) (hu : checkUnivWith ops convFuel Γ A = some l) :
    HasZeroType Γ A (.univ l) := by
  dsimp only [checkUnivWith] at hu
  cases hinf : ops.infer .zero Γ A with
  | none => rw [hinf] at hu; cases hu
  | some p =>
    rcases p with ⟨γ, T⟩
    rw [hinf] at hu
    dsimp only at hu
    have hA₀ := hasQTypeM_whnfCheck convFuel (hops.1 hΓ hinf)
    cases hw : whnfCheck convFuel T <;> rw [hw] at hu hA₀ <;> try (cases hu; done)
    injection hu with hl
    subst hl
    rwa [zero_mode_usage hA₀] at hA₀

private theorem zero_checked {ops : CheckerOps} (hops : OpsSound ops)
    {Γ : Ctx} {t A : Term} {γ : Usage}
    (hΓ : WfCtx Γ) (hc : ops.check .zero Γ t A = some γ) :
    HasZeroType Γ t A := by
  have ht := hops.2 hΓ hc
  rwa [zero_mode_usage ht] at ht

private theorem inferStep_sound {ops : CheckerOps} (hops : OpsSound ops) (convFuel : Nat)
    {σ : Mode} {Γ : Ctx} {t : Term} {γ : Usage} {Out : Term}
    (hΓ : WfCtx Γ) (h : inferStep ops convFuel σ Γ t = some (γ, Out)) :
    HasQTypeM σ Γ γ t Out := by
  cases t with
  | var i =>
    dsimp only [inferStep] at h
    cases hlk : lookupCtx Γ i with
    | none => rw [hlk] at h; cases h
    | some A₀ =>
      rw [hlk] at h
      injection h with hEq
      injection hEq with hγ hOut
      subst hγ; subst hOut
      obtain ⟨_, hA⟩ := wfCtx_lookup hΓ hlk
      exact HasQTypeM.var hlk hA
  | univ l =>
    injection h with hEq
    injection hEq with hγ hOut
    subst hγ; subst hOut
    exact HasQTypeM.univ l
  | pi q A B =>
    dsimp only [inferStep] at h
    cases hA_opt : checkUnivWith ops convFuel Γ A with
    | none => rw [hA_opt] at h; cases h
    | some l₁ =>
      rw [hA_opt] at h
      have hA := checkUnivWith_sound hops hΓ hA_opt
      cases hB_opt : checkUnivWith ops convFuel (A :: Γ) B with
      | none => rw [hB_opt] at h; cases h
      | some l₂ =>
        rw [hB_opt] at h
        injection h with hEq
        injection hEq with hγ hOut
        subst hγ; subst hOut
        exact HasQTypeM.pi hA (checkUnivWith_sound hops (WfCtx.cons hΓ hA) hB_opt)
  | lam q A body =>
    dsimp only [inferStep] at h
    cases hA_opt : checkUnivWith ops convFuel Γ A with
    | none => rw [hA_opt] at h; cases h
    | some _ =>
      rw [hA_opt] at h
      have hA := checkUnivWith_sound hops hΓ hA_opt
      cases hb_opt : ops.infer σ (A :: Γ) body with
      | none => rw [hb_opt] at h; cases h
      | some p =>
        rcases p with ⟨γ_full, B⟩
        rw [hb_opt] at h
        cases γ_full with
        | nil => cases h
        | cons g γ_tail =>
          dsimp only at h
          cases hg : subGradeMBool σ g (Grade.mul σ.toGrade q) with
          | false => rw [hg] at h; cases h
          | true =>
            rw [hg] at h
            injection h with hEq
            injection hEq with hγ hOut
            subst hγ; subst hOut
            have hbody := hops.1 (WfCtx.cons hΓ hA) hb_opt
            obtain ⟨_, hB⟩ := qtt_type_regularity hbody
            exact HasQTypeM.lam hA hB
              (HasQTypeM.subUsageM hbody (cons_subUsageM hg (SubUsageM.refl σ γ_tail)))
  | app q f a =>
    dsimp only [inferStep] at h
    cases hf_opt : ops.infer σ Γ f with
    | none => rw [hf_opt] at h; cases h
    | some p =>
      rcases p with ⟨γ₁, T_f⟩
      rw [hf_opt] at h
      dsimp only at h
      have hf_whnf := hasQTypeM_whnfCheck convFuel (hops.1 hΓ hf_opt)
      cases hw : whnfCheck convFuel T_f <;> rw [hw] at h hf_whnf <;> try (cases h; done)
      next q' A B =>
        dsimp only at h
        cases hq : gradeEq q' q with
        | false => rw [hq] at h; cases h
        | true =>
          rw [hq] at h
          rw [gradeEq_sound hq] at hf_whnf
          cases ha_opt : ops.check (σ.mul (Mode.ofGrade q)) Γ a A with
          | none => rw [ha_opt] at h; cases h
          | some γ₂ =>
            rw [ha_opt] at h
            injection h with hEq
            injection hEq with hγ hOut
            subst hγ; subst hOut
            exact HasQTypeM.app hf_whnf (hops.2 hΓ ha_opt)
  | sigma q A B =>
    dsimp only [inferStep] at h
    cases hA_opt : checkUnivWith ops convFuel Γ A with
    | none => rw [hA_opt] at h; cases h
    | some l₁ =>
      rw [hA_opt] at h
      have hA := checkUnivWith_sound hops hΓ hA_opt
      cases hB_opt : checkUnivWith ops convFuel (A :: Γ) B with
      | none => rw [hB_opt] at h; cases h
      | some l₂ =>
        rw [hB_opt] at h
        injection h with hEq
        injection hEq with hγ hOut
        subst hγ; subst hOut
        exact HasQTypeM.sigma hA (checkUnivWith_sound hops (WfCtx.cons hΓ hA) hB_opt)
  | pair q A B a b =>
    dsimp only [inferStep] at h
    cases hA_opt : checkUnivWith ops convFuel Γ A with
    | none => rw [hA_opt] at h; cases h
    | some _ =>
      rw [hA_opt] at h
      have hA := checkUnivWith_sound hops hΓ hA_opt
      cases hB_opt : checkUnivWith ops convFuel (A :: Γ) B with
      | none => rw [hB_opt] at h; cases h
      | some _ =>
        rw [hB_opt] at h
        have hB := checkUnivWith_sound hops (WfCtx.cons hΓ hA) hB_opt
        cases ha_opt : ops.check (σ.mul (Mode.ofGrade q)) Γ a A with
        | none => rw [ha_opt] at h; cases h
        | some γ₁ =>
          rw [ha_opt] at h
          cases hb_opt : ops.check σ Γ b (subst0 a B) with
          | none => rw [hb_opt] at h; cases h
          | some γ₂ =>
            rw [hb_opt] at h
            injection h with hEq
            injection hEq with hγ hOut
            subst hγ; subst hOut
            exact HasQTypeM.pair hA hB (hops.2 hΓ ha_opt) (hops.2 hΓ hb_opt)
  | letPair q r C scrut body =>
    dsimp only [inferStep] at h
    cases hr : gradeNeZero r with
    | false => rw [hr] at h; cases h
    | true =>
      rw [hr] at h
      simp only [ite_true] at h
      cases hs_opt : ops.infer σ Γ scrut with
      | none => rw [hs_opt] at h; cases h
      | some p =>
        rcases p with ⟨γ_s, T_s⟩
        rw [hs_opt] at h
        dsimp only at h
        have hs_whnf := hasQTypeM_whnfCheck convFuel (hops.1 hΓ hs_opt)
        cases hw : whnfCheck convFuel T_s <;> rw [hw] at h hs_whnf <;> try (cases h; done)
        next q' A B =>
          dsimp only at h
          cases hq : gradeEq q' q with
          | false => rw [hq] at h; cases h
          | true =>
            rw [hq] at h
            simp only [ite_true] at h
            rw [gradeEq_sound hq] at hs_whnf
            obtain ⟨_, hSig⟩ := qtt_type_regularity hs_whnf
            obtain ⟨_, _, hA, hB⟩ := sigma_type_inv hSig
            cases hC_opt : checkUnivWith ops convFuel (.sigma q A B :: Γ) C with
            | none => rw [hC_opt] at h; cases h
            | some _ =>
              rw [hC_opt] at h
              have hC := checkUnivWith_sound hops
                (WfCtx.cons hΓ (HasQTypeM.sigma hA hB)) hC_opt
              cases hb_opt : ops.check σ (B :: A :: Γ) body (pairMotive q A B C) with
              | none => rw [hb_opt] at h; cases h
              | some γ_full =>
                rw [hb_opt] at h
                cases γ_full with
                | nil => cases h
                | cons g_b rest =>
                  cases rest with
                  | nil => cases h
                  | cons g_a γ_b =>
                    dsimp only at h
                    cases hgb : subGradeMBool σ g_b (Grade.mul σ.toGrade r) with
                    | false => rw [hgb] at h; cases h
                    | true =>
                      rw [hgb] at h
                      cases hga : subGradeMBool σ g_a (Grade.mul (Grade.mul σ.toGrade r) q) with
                      | false => rw [hga] at h; cases h
                      | true =>
                        rw [hga] at h
                        simp only [Bool.true_and] at h
                        injection h with hEq
                        injection hEq with hγ hOut
                        subst hγ; subst hOut
                        have hbody := hops.2 (WfCtx.cons (WfCtx.cons hΓ hA) hB) hb_opt
                        have hsub := cons_subUsageM hgb
                          (cons_subUsageM hga (SubUsageM.refl σ γ_b))
                        exact HasQTypeM.letPair (gradeNeZero_sound hr) hA hB hC hs_whnf
                          (HasQTypeM.subUsageM hbody hsub)
  | eqTy A x y =>
    dsimp only [inferStep] at h
    cases hA_opt : checkUnivWith ops convFuel Γ A with
    | none => rw [hA_opt] at h; cases h
    | some l =>
      rw [hA_opt] at h
      have hA := checkUnivWith_sound hops hΓ hA_opt
      cases hx_opt : ops.check .zero Γ x A <;> rw [hx_opt] at h
      · cases h
      · cases hy_opt : ops.check .zero Γ y A <;> rw [hy_opt] at h
        · cases h
        · injection h with hEq
          injection hEq with hγ hOut
          subst hγ; subst hOut
          exact HasQTypeM.eqTy hA (zero_checked hops hΓ hx_opt) (zero_checked hops hΓ hy_opt)
  | refl x =>
    dsimp only [inferStep] at h
    cases hx_opt : ops.infer .zero Γ x with
    | none => rw [hx_opt] at h; cases h
    | some p =>
      rcases p with ⟨γ_x, A⟩
      rw [hx_opt] at h
      injection h with hEq
      injection hEq with hγ hOut
      subst hγ; subst hOut
      have hx₀ := hops.1 hΓ hx_opt
      rw [zero_mode_usage hx₀] at hx₀
      obtain ⟨_, hA⟩ := qtt_type_regularity hx₀
      exact HasQTypeM.refl hA hx₀
  | eqElim A C reflCase x y p =>
    dsimp only [inferStep] at h
    cases hA_opt : checkUnivWith ops convFuel Γ A with
    | none => rw [hA_opt] at h; cases h
    | some _ =>
      rw [hA_opt] at h
      have hA := checkUnivWith_sound hops hΓ hA_opt
      cases hC_opt : checkUnivWith ops convFuel (A :: Γ) C with
      | none => rw [hC_opt] at h; cases h
      | some _ =>
        rw [hC_opt] at h
        have hC := checkUnivWith_sound hops (WfCtx.cons hΓ hA) hC_opt
        cases hx_opt : ops.check .zero Γ x A <;> rw [hx_opt] at h
        · cases h
        · cases hy_opt : ops.check .zero Γ y A <;> rw [hy_opt] at h
          · cases h
          · cases hp_opt : ops.check .zero Γ p (.eqTy A x y) <;> rw [hp_opt] at h
            · cases h
            · cases hr_opt : ops.check σ Γ reflCase (subst0 x C) <;> rw [hr_opt] at h
              · cases h
              · injection h with hEq
                injection hEq with hγ hOut
                subst hγ; subst hOut
                exact HasQTypeM.eqElim hA hC (hops.2 hΓ hr_opt)
                  (zero_checked hops hΓ hx_opt)
                  (zero_checked hops hΓ hy_opt)
                  (zero_checked hops hΓ hp_opt)
  | empty =>
    injection h with hEq
    injection hEq with hγ hOut
    subst hγ; subst hOut
    exact HasQTypeM.emptyTy
  | absurd A e =>
    dsimp only [inferStep] at h
    cases hA_opt : checkUnivWith ops convFuel Γ A <;> rw [hA_opt] at h
    · cases h
    · cases he_opt : ops.check σ Γ e .empty <;> rw [he_opt] at h
      · cases h
      · injection h with hEq
        injection hEq with hγ hOut
        subst hγ; subst hOut
        exact HasQTypeM.absurd (checkUnivWith_sound hops hΓ hA_opt) (hops.2 hΓ he_opt)
  | unitTy =>
    injection h with hEq
    injection hEq with hγ hOut
    subst hγ; subst hOut
    exact HasQTypeM.unitTy
  | star =>
    injection h with hEq
    injection hEq with hγ hOut
    subst hγ; subst hOut
    exact HasQTypeM.star
  | unitElim C u body =>
    dsimp only [inferStep] at h
    cases hC_opt : checkUnivWith ops convFuel (.unitTy :: Γ) C <;> rw [hC_opt] at h
    · cases h
    · cases hu_opt : ops.check σ Γ u .unitTy <;> rw [hu_opt] at h
      · cases h
      · cases hb_opt : ops.check σ Γ body (subst0 .star C) <;> rw [hb_opt] at h
        · cases h
        · injection h with hEq
          injection hEq with hγ hOut
          subst hγ; subst hOut
          have hC := checkUnivWith_sound hops (WfCtx.cons hΓ HasQTypeM.unitTy) hC_opt
          exact HasQTypeM.unitElim hC (hops.2 hΓ hu_opt) (hops.2 hΓ hb_opt)
  | sumTy A B =>
    dsimp only [inferStep] at h
    cases hA_opt : checkUnivWith ops convFuel Γ A <;> rw [hA_opt] at h
    · cases h
    · cases hB_opt : checkUnivWith ops convFuel Γ B <;> rw [hB_opt] at h
      · cases h
      · injection h with hEq
        injection hEq with hγ hOut
        subst hγ; subst hOut
        exact HasQTypeM.sumTy (checkUnivWith_sound hops hΓ hA_opt)
          (checkUnivWith_sound hops hΓ hB_opt)
  | inl A B a =>
    dsimp only [inferStep] at h
    cases hA_opt : checkUnivWith ops convFuel Γ A <;> rw [hA_opt] at h
    · cases h
    · cases hB_opt : checkUnivWith ops convFuel Γ B <;> rw [hB_opt] at h
      · cases h
      · cases ha_opt : ops.check σ Γ a A <;> rw [ha_opt] at h
        · cases h
        · injection h with hEq
          injection hEq with hγ hOut
          subst hγ; subst hOut
          exact HasQTypeM.inl (checkUnivWith_sound hops hΓ hA_opt)
            (checkUnivWith_sound hops hΓ hB_opt) (hops.2 hΓ ha_opt)
  | inr A B b =>
    dsimp only [inferStep] at h
    cases hA_opt : checkUnivWith ops convFuel Γ A <;> rw [hA_opt] at h
    · cases h
    · cases hB_opt : checkUnivWith ops convFuel Γ B <;> rw [hB_opt] at h
      · cases h
      · cases hb_opt : ops.check σ Γ b B <;> rw [hb_opt] at h
        · cases h
        · injection h with hEq
          injection hEq with hγ hOut
          subst hγ; subst hOut
          exact HasQTypeM.inr (checkUnivWith_sound hops hΓ hA_opt)
            (checkUnivWith_sound hops hΓ hB_opt) (hops.2 hΓ hb_opt)
  | caseSum r C A B scrut leftBody rightBody =>
    dsimp only [inferStep] at h
    cases hr : gradeNeZero r with
    | false => rw [hr] at h; cases h
    | true =>
      rw [hr] at h
      simp only [ite_true] at h
      cases hA_opt : checkUnivWith ops convFuel Γ A <;> rw [hA_opt] at h
      · cases h
      · cases hB_opt : checkUnivWith ops convFuel Γ B <;> rw [hB_opt] at h
        · cases h
        · dsimp only at h
          have hA := checkUnivWith_sound hops hΓ hA_opt
          have hB := checkUnivWith_sound hops hΓ hB_opt
          cases hC_opt : checkUnivWith ops convFuel (.sumTy A B :: Γ) C <;> rw [hC_opt] at h
          · cases h
          · cases hs_opt : ops.check σ Γ scrut (.sumTy A B) <;> rw [hs_opt] at h
            · cases h
            · cases hl_opt : ops.check σ (A :: Γ) leftBody (inlMotive A B C) <;> rw [hl_opt] at h
              · cases h
              · next γ_l_full =>
                cases γ_l_full with
                | nil => cases h
                | cons g_l γ_l =>
                  cases hr_opt : ops.check σ (B :: Γ) rightBody (inrMotive A B C) <;> rw [hr_opt] at h
                  · cases h
                  · next γ_r_full =>
                    cases γ_r_full with
                    | nil => cases h
                    | cons g_r γ_r =>
                      dsimp only at h
                      cases hgl : subGradeMBool σ g_l (Grade.mul σ.toGrade r) with
                      | false => rw [hgl] at h; cases h
                      | true =>
                        rw [hgl] at h
                        cases hgr : subGradeMBool σ g_r (Grade.mul σ.toGrade r) with
                        | false => rw [hgr] at h; cases h
                        | true =>
                          rw [hgr] at h
                          simp only [Bool.true_and] at h
                          cases hjoin : joinUsageM σ γ_l γ_r with
                          | none => rw [hjoin] at h; cases h
                          | some γ_br =>
                            rw [hjoin] at h
                            injection h with hEq
                            injection hEq with hγ hOut
                            subst hγ; subst hOut
                            have hC := checkUnivWith_sound hops
                              (WfCtx.cons hΓ (HasQTypeM.sumTy hA hB)) hC_opt
                            have hl := hops.2 (WfCtx.cons hΓ hA) hl_opt
                            have hrb := hops.2 (WfCtx.cons hΓ hB) hr_opt
                            obtain ⟨hsub_l, hsub_r⟩ := joinUsageM_sound hjoin
                            exact HasQTypeM.caseSum (gradeNeZero_sound hr) hA hB hC
                              (hops.2 hΓ hs_opt)
                              (HasQTypeM.subUsageM hl (cons_subUsageM hgl hsub_l))
                              (HasQTypeM.subUsageM hrb (cons_subUsageM hgr hsub_r))
  | box P =>
    injection h with hEq
    injection hEq with hγ hOut
    subst hγ; subst hOut
    exact HasQTypeM.box
  | roll P arg =>
    dsimp only [inferStep] at h
    cases ha_opt : ops.check σ Γ arg (interpPoly P (.box P)) with
    | none => rw [ha_opt] at h; cases h
    | some γ_a =>
      rw [ha_opt] at h
      injection h with hEq
      injection hEq with hγ hOut
      subst hγ; subst hOut
      exact HasQTypeM.roll (hops.2 hΓ ha_opt)
  | indBox P M step scrut =>
    dsimp only [inferStep] at h
    cases hM_opt : checkUnivWith ops convFuel (.box P :: Γ) M <;> rw [hM_opt] at h
    · cases h
    · cases hst_opt : ops.check σ Γ step (indBoxStepTy P M) <;> rw [hst_opt] at h
      · cases h
      · cases hs_opt : ops.check σ Γ scrut (.box P) <;> rw [hs_opt] at h
        · cases h
        · injection h with hEq
          injection hEq with hγ hOut
          subst hγ; subst hOut
          have hM := checkUnivWith_sound hops (WfCtx.cons hΓ HasQTypeM.box) hM_opt
          have hstep := hops.2 hΓ hst_opt
          have hscrut := hops.2 hΓ hs_opt
          exact HasQTypeM.indBox (hasQTypeM_length hstep) hM
            (HasQTypeM.subUsageM hstep (subUsageM_scale_omega_of_typing hstep)) hscrut
  | isect A B =>
    dsimp only [inferStep] at h
    cases hA_opt : checkUnivWith ops convFuel Γ A with
    | none => rw [hA_opt] at h; cases h
    | some l₁ =>
      rw [hA_opt] at h
      have hA := checkUnivWith_sound hops hΓ hA_opt
      cases hB_opt : checkUnivWith ops convFuel (A :: Γ) B with
      | none => rw [hB_opt] at h; cases h
      | some l₂ =>
        rw [hB_opt] at h
        injection h with hEq
        injection hEq with hγ hOut
        subst hγ; subst hOut
        exact HasQTypeM.isect hA (checkUnivWith_sound hops (WfCtx.cons hΓ hA) hB_opt)
  | isectIntro A B w p =>
    dsimp only [inferStep] at h
    cases her_b : decide (erase w = erase p) with
    | false => rw [her_b] at h; cases h
    | true =>
      rw [her_b] at h
      simp only [ite_true] at h
      cases hA_opt : checkUnivWith ops convFuel Γ A with
      | none => rw [hA_opt] at h; cases h
      | some _ =>
        rw [hA_opt] at h
        dsimp only at h
        have hA := checkUnivWith_sound hops hΓ hA_opt
        cases hB_opt : checkUnivWith ops convFuel (A :: Γ) B <;> rw [hB_opt] at h
        · cases h
        · cases hw_opt : ops.check σ Γ w A <;> rw [hw_opt] at h
          · cases h
          · cases hp_opt : ops.check σ Γ p (subst0 w B) <;> rw [hp_opt] at h
            · cases h
            · next γ_w γ_p =>
              dsimp only at h
              cases hjoin : joinUsageM σ γ_w γ_p with
              | none => rw [hjoin] at h; cases h
              | some γ_j =>
                rw [hjoin] at h
                injection h with hEq
                injection hEq with hγ hOut
                subst hγ; subst hOut
                have hB := checkUnivWith_sound hops (WfCtx.cons hΓ hA) hB_opt
                obtain ⟨hsub_w, hsub_p⟩ := joinUsageM_sound hjoin
                exact HasQTypeM.isectIntro hA hB
                  (HasQTypeM.subUsageM (hops.2 hΓ hw_opt) hsub_w)
                  (HasQTypeM.subUsageM (hops.2 hΓ hp_opt) hsub_p)
                  (of_decide_eq_true her_b)
  | isectBase m =>
    dsimp only [inferStep] at h
    cases hm_opt : ops.infer σ Γ m with
    | none => rw [hm_opt] at h; cases h
    | some p =>
      rcases p with ⟨γ_m, T_m⟩
      rw [hm_opt] at h
      dsimp only at h
      have hm_whnf := hasQTypeM_whnfCheck convFuel (hops.1 hΓ hm_opt)
      cases hw : whnfCheck convFuel T_m <;> rw [hw] at h hm_whnf <;> try (cases h; done)
      injection h with hEq
      injection hEq with hγ hOut
      subst hγ; subst hOut
      exact HasQTypeM.isectBase hm_whnf
  | isectFiber m =>
    dsimp only [inferStep] at h
    cases hm_opt : ops.infer σ Γ m with
    | none => rw [hm_opt] at h; cases h
    | some p =>
      rcases p with ⟨γ_m, T_m⟩
      rw [hm_opt] at h
      dsimp only at h
      have hm_whnf := hasQTypeM_whnfCheck convFuel (hops.1 hΓ hm_opt)
      cases hw : whnfCheck convFuel T_m <;> rw [hw] at h hm_whnf <;> try (cases h; done)
      injection h with hEq
      injection hEq with hγ hOut
      subst hγ; subst hOut
      exact HasQTypeM.isectFiber hm_whnf
  | comp A =>
    dsimp only [inferStep] at h
    cases hA_opt : checkUnivWith ops convFuel Γ A with
    | none => rw [hA_opt] at h; cases h
    | some l =>
      rw [hA_opt] at h
      injection h with hEq
      injection hEq with hγ hOut
      subst hγ; subst hOut
      exact HasQTypeM.compTy (checkUnivWith_sound hops hΓ hA_opt)
  | ret e =>
    dsimp only [inferStep] at h
    cases he_opt : ops.infer σ Γ e with
    | none => rw [he_opt] at h; cases h
    | some p =>
      rcases p with ⟨γ_e, A⟩
      rw [he_opt] at h
      injection h with hEq
      injection hEq with hγ hOut
      subst hγ; subst hOut
      have he := hops.1 hΓ he_opt
      obtain ⟨_, hA⟩ := qtt_type_regularity he
      exact HasQTypeM.ret hA he
  | bindComp q m k =>
    dsimp only [inferStep] at h
    cases hq : gradeNeZero q with
    | false => rw [hq] at h; cases h
    | true =>
      rw [hq] at h
      simp only [ite_true] at h
      cases hm_opt : ops.infer σ Γ m with
      | none => rw [hm_opt] at h; cases h
      | some p =>
        rcases p with ⟨γ_m, T_m⟩
        rw [hm_opt] at h
        dsimp only at h
        have hm_whnf := hasQTypeM_whnfCheck convFuel (hops.1 hΓ hm_opt)
        cases hwm : whnfCheck convFuel T_m <;> rw [hwm] at h hm_whnf <;> try (cases h; done)
        next A =>
          dsimp only at h
          obtain ⟨_, hCompA⟩ := qtt_type_regularity hm_whnf
          obtain ⟨_, hA⟩ := comp_type_inv hCompA
          cases hk_opt : ops.infer σ (A :: Γ) k with
          | none => rw [hk_opt] at h; cases h
          | some pk =>
            rcases pk with ⟨γ_k_full, T_k⟩
            rw [hk_opt] at h
            cases γ_k_full with
            | nil => cases h
            | cons g_k γ_k =>
              dsimp only at h
              cases hgk : subGradeMBool σ g_k (Grade.mul σ.toGrade q) with
              | false => rw [hgk] at h; cases h
              | true =>
                rw [hgk] at h
                simp only [ite_true] at h
                have hk_whnf := hasQTypeM_whnfCheck convFuel
                  (hops.1 (WfCtx.cons hΓ hA) hk_opt)
                cases hwk : whnfCheck convFuel T_k <;> rw [hwk] at h hk_whnf <;> try (cases h; done)
                next B_sh =>
                  dsimp only at h
                  cases hunsh : unshiftAt 0 B_sh with
                  | none => rw [hunsh] at h; cases h
                  | some B =>
                    rw [hunsh] at h
                    dsimp only at h
                    cases hB_opt : checkUnivWith ops convFuel Γ B with
                    | none => rw [hB_opt] at h; cases h
                    | some _ =>
                      rw [hB_opt] at h
                      injection h with hEq
                      injection hEq with hγ hOut
                      subst hγ; subst hOut
                      rw [← unshift0_sound hunsh] at hk_whnf
                      have hB := checkUnivWith_sound hops hΓ hB_opt
                      exact HasQTypeM.bindComp (gradeNeZero_sound hq) hA hB hm_whnf
                        (HasQTypeM.subUsageM hk_whnf
                          (cons_subUsageM hgk (SubUsageM.refl σ γ_k)))
  | fixComp A body =>
    dsimp only [inferStep] at h
    cases hA_opt : checkUnivWith ops convFuel Γ A <;> rw [hA_opt] at h
    · cases h
    · have hA := checkUnivWith_sound hops hΓ hA_opt
      cases hb_opt : ops.check σ (.comp A :: Γ) body (.comp (rename (· + 1) A)) <;>
        rw [hb_opt] at h
      · cases h
      · next γ_full =>
        cases γ_full with
        | nil => cases h
        | cons g_self γ_tail =>
          dsimp only at h
          cases hgs : subGradeMBool σ g_self (Grade.mul σ.toGrade .omega) with
          | false => rw [hgs] at h; cases h
          | true =>
            rw [hgs] at h
            injection h with hEq
            injection hEq with hγ hOut
            subst hγ; subst hOut
            have hbody := hops.2 (WfCtx.cons hΓ (HasQTypeM.compTy hA)) hb_opt
            have hlen_full := hasQTypeM_length hbody
            simp only [List.length_cons, Nat.succ.injEq] at hlen_full
            have hsub := cons_subUsageM hgs (subUsageM_scale_omega_tail hbody)
            exact HasQTypeM.fixComp hlen_full hA (HasQTypeM.subUsageM hbody hsub)

private theorem inferAndConvert_sound {ops : CheckerOps} (hops : OpsSound ops) (convFuel : Nat)
    {σ : Mode} {Γ : Ctx} {t Target : Term} {γ : Usage}
    (hΓ : WfCtx Γ) (h : inferAndConvert ops convFuel σ Γ t Target = some γ) :
    HasQTypeM σ Γ γ t Target := by
  dsimp only [inferAndConvert] at h
  cases hinf : ops.infer σ Γ t with
  | none => rw [hinf] at h; cases h
  | some p =>
    rcases p with ⟨γ₀, T⟩
    rw [hinf] at h
    dsimp only at h
    have ht := hops.1 hΓ hinf
    cases heq : termEq T Target with
    | true =>
      rw [heq] at h
      injection h with hγ
      subst hγ
      rwa [termEq_sound heq] at ht
    | false =>
      rw [heq] at h
      simp only [Bool.false_eq_true, ite_false] at h
      have hRest : ∀ (hrem :
          (match whnfCheck convFuel T, whnfCheck convFuel Target with
           | .univ l₁, .univ l₂ =>
               if Nat.ble l₁ l₂ then
                 match checkUnivWith ops convFuel Γ Target with
                 | some _ => some γ₀
                 | none => none
               else none
           | _, _ =>
               if convCheck convFuel T Target then
                 match checkUnivWith ops convFuel Γ Target with
                 | some _ => some γ₀
                 | none => none
               else none) = some γ),
          HasQTypeM σ Γ γ t Target := by
        intro hrem
        have hconv_branch : ∀ (hc :
            (if convCheck convFuel T Target then
               match checkUnivWith ops convFuel Γ Target with
               | some _ => some γ₀
               | none => none
             else none) = some γ),
            HasQTypeM σ Γ γ t Target := by
          intro hc
          cases hcc : convCheck convFuel T Target with
          | false => rw [hcc] at hc; cases hc
          | true =>
            rw [hcc] at hc
            cases hTgt : checkUnivWith ops convFuel Γ Target with
            | none => rw [hTgt] at hc; cases hc
            | some _ =>
              rw [hTgt] at hc
              injection hc with hγ
              subst hγ
              exact HasQTypeM.conv ht (checkUnivWith_sound hops hΓ hTgt) (convCheck_sound hcc)
        cases hwT : whnfCheck convFuel T <;> rw [hwT] at hrem
        case univ l₁ =>
          cases hwTgt : whnfCheck convFuel Target <;> rw [hwTgt] at hrem
          case univ l₂ =>
            dsimp only at hrem
            cases hle : Nat.ble l₁ l₂ with
            | false => rw [hle] at hrem; cases hrem
            | true =>
              rw [hle] at hrem
              cases hTgt : checkUnivWith ops convFuel Γ Target with
              | none => rw [hTgt] at hrem; cases hrem
              | some _ =>
                rw [hTgt] at hrem
                injection hrem with hγ
                subst hγ
                have ht_u1 : HasQTypeM σ Γ γ₀ t (.univ l₁) := by
                  have hw := hasQTypeM_whnfCheck convFuel ht
                  rwa [hwT] at hw
                have ht_u2 := HasQTypeM.cumul_le (Nat.le_of_ble_eq_true hle) ht_u1
                have hc_tgt : Conv (.univ l₂) Target := by
                  rw [← hwTgt]
                  exact Conv.symm (whnfCheck_conv convFuel Target)
                exact HasQTypeM.conv ht_u2 (checkUnivWith_sound hops hΓ hTgt) hc_tgt
          all_goals exact hconv_branch hrem
        all_goals exact hconv_branch hrem
      cases T with
      | univ l₁ =>
        cases Target with
        | univ l₂ =>
          dsimp only at h
          cases hle : Nat.ble l₁ l₂ with
          | false => rw [hle] at h; cases h
          | true =>
            rw [hle] at h
            injection h with hγ
            subst hγ
            exact HasQTypeM.cumul_le (Nat.le_of_ble_eq_true hle) ht
        | _ => exact hRest h
      | _ => exact hRest h

private theorem checkStep_sound {ops : CheckerOps} (hops : OpsSound ops) (convFuel : Nat)
    {σ : Mode} {Γ : Ctx} {t Target : Term} {γ : Usage}
    (hΓ : WfCtx Γ) (h : checkStep ops convFuel σ Γ t Target = some γ) :
    HasQTypeM σ Γ γ t Target := by
  cases t with
  | lam q A body =>
    cases Target with
    | pi q' Dom Cod =>
      dsimp only [checkStep] at h
      cases hcond : (gradeEq q' q && termEq A Dom) with
      | false =>
        rw [hcond] at h
        exact inferAndConvert_sound hops convFuel hΓ h
      | true =>
        rw [hcond] at h
        simp only [ite_true] at h
        simp only [Bool.and_eq_true] at hcond
        have hq := gradeEq_sound hcond.1
        have hDom := termEq_sound hcond.2
        subst hq; subst hDom
        cases hA_opt : checkUnivWith ops convFuel Γ A with
        | none => rw [hA_opt] at h; cases h
        | some _ =>
          rw [hA_opt] at h
          have hA := checkUnivWith_sound hops hΓ hA_opt
          cases hb_opt : ops.check σ (A :: Γ) body Cod with
          | none => rw [hb_opt] at h; cases h
          | some γ_full =>
            rw [hb_opt] at h
            cases γ_full with
            | nil => cases h
            | cons g γ_tail =>
              dsimp only at h
              cases hg : subGradeMBool σ g (Grade.mul σ.toGrade q') with
              | false => rw [hg] at h; cases h
              | true =>
                rw [hg] at h
                injection h with hγ
                subst hγ
                have hbody := hops.2 (WfCtx.cons hΓ hA) hb_opt
                obtain ⟨_, hCod⟩ := qtt_type_regularity hbody
                exact HasQTypeM.lam hA hCod
                  (HasQTypeM.subUsageM hbody (cons_subUsageM hg (SubUsageM.refl σ γ_tail)))
    | _ => exact inferAndConvert_sound hops convFuel hΓ h
  | refl x =>
    cases Target with
    | eqTy A lhs rhs =>
      dsimp only [checkStep] at h
      cases hcond : (termEq x lhs && termEq x rhs) with
      | false =>
        rw [hcond] at h
        exact inferAndConvert_sound hops convFuel hΓ h
      | true =>
        rw [hcond] at h
        simp only [Bool.and_eq_true] at hcond
        have hl := termEq_sound hcond.1
        have hr := termEq_sound hcond.2
        subst hl; subst hr
        cases hA_opt : checkUnivWith ops convFuel Γ A <;> rw [hA_opt] at h
        · cases h
        · cases hx_opt : ops.check .zero Γ x A <;> rw [hx_opt] at h
          · cases h
          · injection h with hγ
            subst hγ
            exact HasQTypeM.refl (checkUnivWith_sound hops hΓ hA_opt)
              (zero_checked hops hΓ hx_opt)
    | _ => exact inferAndConvert_sound hops convFuel hΓ h
  | ret e =>
    cases Target with
    | comp A =>
      dsimp only [checkStep] at h
      cases hA_opt : checkUnivWith ops convFuel Γ A <;> rw [hA_opt] at h
      · cases h
      · cases he_opt : ops.check σ Γ e A <;> rw [he_opt] at h
        · cases h
        · injection h with hγ
          subst hγ
          exact HasQTypeM.ret (checkUnivWith_sound hops hΓ hA_opt) (hops.2 hΓ he_opt)
    | _ => exact inferAndConvert_sound hops convFuel hΓ h
  | bindComp q m k =>
    cases Target with
    | comp B =>
      dsimp only [checkStep] at h
      cases hq : gradeNeZero q with
      | false => rw [hq] at h; cases h
      | true =>
        rw [hq] at h
        simp only [ite_true] at h
        cases hB_opt : checkUnivWith ops convFuel Γ B <;> rw [hB_opt] at h
        · cases h
        · cases hm_opt : ops.infer σ Γ m <;> rw [hm_opt] at h
          · cases h
          · next p =>
            rcases p with ⟨γ_m, T_m⟩
            dsimp only at h
            have hm_whnf := hasQTypeM_whnfCheck convFuel (hops.1 hΓ hm_opt)
            cases hwm : whnfCheck convFuel T_m <;> rw [hwm] at h hm_whnf <;> try (cases h; done)
            next A =>
              dsimp only at h
              obtain ⟨_, hCompA⟩ := qtt_type_regularity hm_whnf
              obtain ⟨_, hA⟩ := comp_type_inv hCompA
              cases hk_opt : ops.check σ (A :: Γ) k (.comp (rename (· + 1) B)) <;>
                rw [hk_opt] at h
              · cases h
              · next γ_k_full =>
                cases γ_k_full with
                | nil => cases h
                | cons g_k γ_k =>
                  dsimp only at h
                  cases hgk : subGradeMBool σ g_k (Grade.mul σ.toGrade q) with
                  | false => rw [hgk] at h; cases h
                  | true =>
                    rw [hgk] at h
                    injection h with hγ
                    subst hγ
                    have hB := checkUnivWith_sound hops hΓ hB_opt
                    have hk := hops.2 (WfCtx.cons hΓ hA) hk_opt
                    exact HasQTypeM.bindComp (gradeNeZero_sound hq) hA hB hm_whnf
                      (HasQTypeM.subUsageM hk
                        (cons_subUsageM hgk (SubUsageM.refl σ γ_k)))
    | _ => exact inferAndConvert_sound hops convFuel hΓ h
  | _ => exact inferAndConvert_sound hops convFuel hΓ h

private theorem checkerAt_sound (fuel convFuel : Nat) :
    OpsSound (checkerAt fuel convFuel) := by
  induction fuel with
  | zero =>
    exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | succ fuel ih =>
    exact ⟨fun hΓ h => inferStep_sound ih convFuel hΓ h,
           fun hΓ h => checkStep_sound ih convFuel hΓ h⟩

private theorem checkWfCtxWith_sound {ops : CheckerOps} (hops : OpsSound ops) {convFuel : Nat}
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
    exact hops.2 (checkWfCtxWith_sound hops hwf) h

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

/-- Reflected QTT typing of catamorphic linear duplication `dupBox polyNat : box polyNat ⊸ box polyNat ⊗^1 box polyNat`. -/
theorem reflected_dupBox_polyNat :
    HasQType [] [] (dupBox polyNat)
      (.pi .one (.box polyNat) (.sigma .one (.box polyNat) (.box polyNat))) :=
  checkQType_sound (fuel := stdFuel) (convFuel := stdConvFuel) rfl

/-- Reflected QTT typing of direct `indBox` large-elimination discrimination `directBoxZeroNeOne`
(`boxNatLit 0 ≠ boxNatLit 1`), discharging the `U₀`-motive conversions automatically via `convCheck`. -/
theorem reflected_directBoxZeroNeOne :
    HasQType [] [] directBoxZeroNeOne
      (.pi .omega (.eqTy (.box polyNat) (boxNatLit 0) (boxNatLit 1)) .empty) :=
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
