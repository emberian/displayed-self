/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Checker

/-!
# Completeness of the Bidirectional QTT Checker (`DisplayedSelf.Core.CheckerComplete`)

Every derivable judgement whose subject respects the checker's bidirectional discipline is
accepted by the fueled checker of `DisplayedSelf.Core.Checker` for all sufficiently large fuels,
with a usage below the derived one and a type below the derived one.

## Main results
* `subTypeNf_iff`: `subTypeNf` decides `SubType` between `ParRed`-normal forms.
* `complete_aux`: the invariant proved by induction on `HasQTypeM`, stable under replacing the
  context by a well-formed pointwise subtype (`CtxSub`), which is what lets binders whose type
  the checker reads off an inferred type (`letPair`, `bindComp`) go through.
* `infer_complete`, `check_complete`: completeness of the checker engine `checkerAt`.
* `inferTypeM_complete`, `checkQType_complete`: completeness of the top-level entry points,
  which additionally re-check the context (and the type checked against).

## Side conditions
* `RNormalizingIsect t`: erasures compared by `isectIntro` are syntactically equal or weakly normalizing
  (`syntacticIsect` is the decidable special case).
* `ModeOk t false` / `ModeOk t true`: `bindComp` occurs only in checked positions; its result
  type is not determined by its subterms.
* `NormHyps`: weak normalization of well-typed terms under `ParRed`, and head normalization of
  valid types to canonical type formers. `NormHyps.ofInterface` builds it from an
  open-normalization interface over a boolean normal-form test.
-/

namespace DisplayedSelf.Core.CheckerComplete

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.Checker

/-! ## 1. Normal forms and convergence of iterated complete development -/

/-- `ParRed`-normal terms. -/
def Normal (t : Term) : Prop := ∀ t', ParRed t t' → t' = t

/-- Weak normalization under `ParRed`. -/
def WNorm (t : Term) : Prop := ∃ nf, ParSteps t nf ∧ Normal nf

theorem Normal.parSteps {n u : Term} (hn : Normal n) (h : ParSteps n u) : u = n := by
  induction h with
  | refl _ => rfl
  | step hp _ ih =>
    have := hn _ hp
    subst this
    exact ih hn

theorem Normal.completeDev {n : Term} (hn : Normal n) : completeDev n = n :=
  hn _ (parRed_triangle (ParRed.refl n))

theorem Normal.cdIter {n : Term} (hn : Normal n) (k : Nat) : cdIter k n = n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show Core.cdIter k (Core.completeDev n) = n
    rw [hn.completeDev, ih]

theorem completeDev_mono {a b : Term} (h : ParRed a b) :
    ParRed (completeDev a) (completeDev b) :=
  parRed_triangle (parRed_triangle h)

theorem cdIter_mono (k : Nat) {a b : Term} (h : ParRed a b) :
    ParRed (cdIter k a) (cdIter k b) := by
  induction k generalizing a b with
  | zero => exact h
  | succ k ih => exact ih (completeDev_mono h)

theorem cdIter_eventually {t n : Term} (hs : ParSteps t n) (hn : Normal n) :
    ∃ k, ∀ j, k ≤ j → cdIter j t = n := by
  induction hs with
  | refl _ => exact ⟨0, fun j _ => hn.cdIter j⟩
  | @step t₁ t₂ t₃ hp _ ih =>
    obtain ⟨k, hk⟩ := ih hn
    refine ⟨k + 1, fun j hj => ?_⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h1 := cdIter_mono j' (parRed_triangle hp)
    rw [hk j' (by omega)] at h1
    exact hn _ h1

theorem conv_normal_eq {a b : Term} (hc : Conv a b) (ha : Normal a) (hb : Normal b) : a = b := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence hc
  rw [← ha.parSteps h₁, hb.parSteps h₂]

theorem normal_conv_typeHead {N H : Term} {tag : TypeHeadTag} (hN : Normal N)
    (hc : Conv N H) (hH : typeHead? H = some tag) : typeHead? N = some tag := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence hc
  have := parSteps_preserves_typeHead h₂ hH
  rwa [hN.parSteps h₁] at this

theorem gradeEq_refl (g : Grade) : gradeEq g g = true := by cases g <;> rfl

theorem polyDescEq_refl (P : PPolyDesc) : polyDescEq P P = true := by
  induction P <;> simp [polyDescEq, *]

theorem termEq_refl (t : Term) : termEq t t = true := by
  induction t <;> simp [termEq, gradeEq_refl, polyDescEq_refl, *]

theorem convCheck_eventually {A B : Term} (hc : Conv A B) (hA : WNorm A) (hB : WNorm B) :
    ∃ k, ∀ c, k ≤ c → convCheck c A B = true := by
  obtain ⟨nA, hsA, hnA⟩ := hA
  obtain ⟨nB, hsB, hnB⟩ := hB
  have heq : nA = nB :=
    conv_normal_eq ((parSteps_to_conv hsA).symm.trans (hc.trans (parSteps_to_conv hsB))) hnA hnB
  obtain ⟨k₁, h₁⟩ := cdIter_eventually hsA hnA
  obtain ⟨k₂, h₂⟩ := cdIter_eventually hsB hnB
  refine ⟨max k₁ k₂, fun c hc => ?_⟩
  rw [convCheck, h₁ c (by omega), h₂ c (by omega), heq]
  exact termEq_refl _

/-! ## 2. Head shapes -/

theorem typeHead_univ_eq {A : Term} {l : Nat} (h : typeHead? A = some (.univ l)) :
    A = .univ l := by
  cases A <;> simp [typeHead?] at h
  subst h; rfl

theorem typeHead_pi_eq {A : Term} {q : Grade} (h : typeHead? A = some (.pi q)) :
    ∃ A₁ B₁, A = .pi q A₁ B₁ := by
  cases A <;> simp [typeHead?] at h
  subst h; exact ⟨_, _, rfl⟩

theorem typeHead_sigma_eq {A : Term} {q : Grade} (h : typeHead? A = some (.sigma q)) :
    ∃ A₁ B₁, A = .sigma q A₁ B₁ := by
  cases A <;> simp [typeHead?] at h
  subst h; exact ⟨_, _, rfl⟩

theorem typeHead_comp_eq {A : Term} (h : typeHead? A = some .comp) : ∃ A₁, A = .comp A₁ := by
  cases A <;> simp [typeHead?] at h
  exact ⟨_, rfl⟩

theorem typeHead_eqTy_eq {A : Term} (h : typeHead? A = some .eqTy) :
    ∃ A₁ x y, A = .eqTy A₁ x y := by
  cases A <;> simp [typeHead?] at h
  exact ⟨_, _, _, rfl⟩

theorem typeHead_isect_eq {A : Term} (h : typeHead? A = some .isect) :
    ∃ A₁ B₁, A = .isect A₁ B₁ := by
  cases A <;> simp [typeHead?] at h
  exact ⟨_, _, rfl⟩

/-! ## 3. Subtyping: inversion to a `Π`, and exactness of `subTypeNf` on normal forms -/

theorem subType_to_pi {A B : Term} {q : Grade} {A₂ B₂ : Term}
    (hsub : SubType A B) (hc : Conv B (.pi q A₂ B₂)) :
    ∃ A₁ B₁, Conv A (.pi q A₁ B₁) ∧ Conv A₁ A₂ ∧ SubType B₁ B₂ := by
  induction hsub generalizing A₂ B₂ with
  | conv h => exact ⟨A₂, B₂, h.trans hc, Conv.refl _, SubType.refl _⟩
  | univ _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | @pi q' A₁' A₂' B₁' B₂' hA hB =>
    obtain ⟨rfl, hAeq, hBeq⟩ := pi_inj hc
    exact ⟨A₁', B₁', Conv.refl _, hA.trans hAeq, SubType.trans hB (SubType.conv hBeq)⟩
  | comp _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | eqTy _ _ _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨Am, Bm, hcm, hA₂, hB₂⟩ := ih₂ hc
    obtain ⟨A₁, B₁, hc₁, hA₁, hB₁⟩ := ih₁ hcm
    exact ⟨A₁, B₁, hc₁, hA₁.trans hA₂, SubType.trans hB₁ hB₂⟩

/-- A type convertible to no flexible (`U`, `Π`, `Comp`, `Eq`) head has only convertible
supertypes. -/
theorem subType_conv_of_nonflex {A B : Term} (hsub : SubType A B)
    (hnf : ∀ H tag, typeHead? H = some tag → tag.isRigid = false → ¬ Conv A H) : Conv A B := by
  induction hsub with
  | conv h => exact h
  | univ _ => exact absurd (Conv.refl _) (hnf _ _ rfl rfl)
  | pi _ _ => exact absurd (Conv.refl _) (hnf _ _ rfl rfl)
  | comp _ => exact absurd (Conv.refl _) (hnf _ _ rfl rfl)
  | eqTy _ _ _ => exact absurd (Conv.refl _) (hnf _ _ rfl rfl)
  | trans _ _ ih₁ ih₂ =>
    have h₁ := ih₁ hnf
    exact h₁.trans (ih₂ (fun H tag hH hr hc => hnf H tag hH hr (h₁.trans hc)))

theorem Normal.pi_inv {q : Grade} {A B : Term} (h : Normal (.pi q A B)) : Normal A ∧ Normal B :=
  ⟨fun A' hA => by injection h _ (ParRed.pi hA (ParRed.refl B)),
   fun B' hB => by injection h _ (ParRed.pi (ParRed.refl A) hB)⟩

theorem Normal.comp_inv {A : Term} (h : Normal (.comp A)) : Normal A :=
  fun A' hA => by injection h _ (ParRed.comp hA)

theorem Normal.eqTy_inv {A x y : Term} (h : Normal (.eqTy A x y)) :
    Normal A ∧ Normal x ∧ Normal y :=
  ⟨fun A' hA => by injection h _ (ParRed.eqTy hA (ParRed.refl x) (ParRed.refl y)),
   fun x' hx => by injection h _ (ParRed.eqTy (ParRed.refl A) hx (ParRed.refl y)),
   fun y' hy => by injection h _ (ParRed.eqTy (ParRed.refl A) (ParRed.refl x) hy)⟩

/-- Between normal forms, subtyping is equality or relates two types with the same flexible head. -/
theorem subType_normal_shape {A B : Term} (h : SubType A B) (hA : Normal A) (hB : Normal B) :
    A = B ∨ (∃ l₁ l₂, A = .univ l₁ ∧ B = .univ l₂) ∨
    (∃ q₁ A₁ B₁ q₂ A₂ B₂, A = .pi q₁ A₁ B₁ ∧ B = .pi q₂ A₂ B₂) ∨
    (∃ A₁ B₁, A = .comp A₁ ∧ B = .comp B₁) ∨
    (∃ A₁ x₁ y₁ A₂ x₂ y₂, A = .eqTy A₁ x₁ y₁ ∧ B = .eqTy A₂ x₂ y₂) := by
  have hrigid : (∀ tag, typeHead? A = some tag → tag.isRigid = true) → A = B := fun hr =>
    conv_normal_eq (subType_conv_of_nonflex h (fun H tag hH hflex hc => by
      have := hr tag (normal_conv_typeHead hA hc hH)
      rw [hflex] at this; cases this)) hA hB
  cases hta : typeHead? A with
  | none => exact Or.inl (hrigid (fun tag ht => by rw [hta] at ht; cases ht))
  | some tag =>
    cases tag with
    | univ l₁ =>
      have hAe := typeHead_univ_eq hta
      subst hAe
      obtain ⟨l₂, hc, _⟩ := subType_from_univ h (Conv.refl _)
      exact Or.inr (Or.inl ⟨l₁, l₂, rfl, typeHead_univ_eq (normal_conv_typeHead hB hc rfl)⟩)
    | pi q =>
      obtain ⟨A₁, B₁, rfl⟩ := typeHead_pi_eq hta
      obtain ⟨A₂, B₂, hc, _, _⟩ := subType_from_pi h (Conv.refl _)
      obtain ⟨A₂', B₂', hBe⟩ := typeHead_pi_eq (normal_conv_typeHead hB hc rfl)
      exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl, hBe⟩))
    | comp =>
      obtain ⟨A₁, rfl⟩ := typeHead_comp_eq hta
      obtain ⟨A₂, hc, _⟩ := subType_from_comp h (Conv.refl _)
      obtain ⟨A₂', hBe⟩ := typeHead_comp_eq (normal_conv_typeHead hB hc rfl)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, hBe⟩)))
    | eqTy =>
      obtain ⟨A₁, x₁, y₁, rfl⟩ := typeHead_eqTy_eq hta
      obtain ⟨A₂, x₂, y₂, hc, _, _, _⟩ := subType_from_eqTy h (Conv.refl _)
      obtain ⟨A₂', x₂', y₂', hBe⟩ := typeHead_eqTy_eq (normal_conv_typeHead hB hc rfl)
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, rfl, hBe⟩)))
    | sigma _ | empty | unitTy | sumTy | box _ | nuBox _ | ibox _ _ | isect =>
      exact Or.inl (hrigid (fun tag ht => by rw [hta] at ht; cases ht; rfl))

/-- `subTypeNf` decides `SubType` between normal forms (converse of `subTypeNf_sound`). -/
theorem subTypeNf_complete {A B : Term} (h : SubType A B) (hA : Normal A) (hB : Normal B) :
    subTypeNf A B = true := by
  fun_induction subTypeNf A B with
  | case1 l₁ l₂ => exact Nat.ble_eq_true_of_le (subType_univ_inv h)
  | case2 q₁ A₁ B₁ q₂ A₂ B₂ ih =>
    obtain ⟨rfl, hAc, hBs⟩ := subType_pi_inv h
    obtain ⟨hA₁, hB₁⟩ := hA.pi_inv
    obtain ⟨hA₂, hB₂⟩ := hB.pi_inv
    rw [conv_normal_eq hAc hA₁ hA₂, gradeEq_refl, termEq_refl, ih hBs hB₁ hB₂]
    rfl
  | case3 A B ih => exact ih (subType_comp_inv h) hA.comp_inv hB.comp_inv
  | case4 A x₁ y₁ B x₂ y₂ ih =>
    obtain ⟨hAs, hxc, hyc⟩ := subType_eqTy_inv h
    obtain ⟨hA₁, hx₁, hy₁⟩ := hA.eqTy_inv
    obtain ⟨hA₂, hx₂, hy₂⟩ := hB.eqTy_inv
    rw [conv_normal_eq hxc hx₁ hx₂, conv_normal_eq hyc hy₁ hy₂, termEq_refl, termEq_refl,
      ih hAs hA₁ hA₂]
    rfl
  | case5 A B h₁ h₂ h₃ h₄ =>
    rcases subType_normal_shape h hA hB with rfl | ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl⟩ |
      ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl⟩
    · exact termEq_refl _
    · exact absurd rfl (h₁ _ _ rfl)
    · exact absurd rfl (h₂ _ _ _ _ _ _ rfl)
    · exact absurd rfl (h₃ _ _ rfl)
    · exact absurd rfl (h₄ _ _ _ _ _ _ rfl)

/-- `subTypeNf` characterizes `SubType` between normal forms. -/
theorem subTypeNf_iff {A B : Term} (hA : Normal A) (hB : Normal B) :
    subTypeNf A B = true ↔ SubType A B :=
  ⟨subTypeNf_sound, fun h => subTypeNf_complete h hA hB⟩

theorem subTypeCheck_eventually {A B : Term} (hs : SubType A B) (hA : WNorm A) (hB : WNorm B) :
    ∃ k, ∀ c, k ≤ c → subTypeCheck c A B = true := by
  obtain ⟨nA, hsA, hnA⟩ := hA
  obtain ⟨nB, hsB, hnB⟩ := hB
  have hsub : SubType nA nB :=
    SubType.trans (SubType.conv (parSteps_to_conv hsA).symm)
      (SubType.trans hs (SubType.conv (parSteps_to_conv hsB)))
  obtain ⟨k₁, h₁⟩ := cdIter_eventually hsA hnA
  obtain ⟨k₂, h₂⟩ := cdIter_eventually hsB hnB
  refine ⟨max k₁ k₂, fun c hc => ?_⟩
  rw [subTypeCheck, h₁ c (by omega), h₂ c (by omega)]
  exact subTypeNf_complete hsub hnA hnB

/-! ## 4. Erased normal forms and `rConvCheck` -/

/-- `RParRed`-normal erased terms. -/
def RNormal (r : RTerm) : Prop := ∀ r', RParRed r r' → r' = r

/-- Weak normalization of erased terms under `RParRed`. -/
def RWNorm (r : RTerm) : Prop := ∃ nf, RParSteps r nf ∧ RNormal nf

theorem RNormal.rParSteps {n u : RTerm} (hn : RNormal n) (h : RParSteps n u) : u = n := by
  induction h with
  | refl _ => rfl
  | step hp _ ih =>
    have := hn _ hp
    subst this
    exact ih hn

theorem RNormal.rCdIter {n : RTerm} (hn : RNormal n) (k : Nat) : rCdIter k n = n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show Core.rCdIter k (rCompleteDev n) = n
    rw [hn _ (rParRed_triangle (RParRed.refl n)), ih]

theorem rCdIter_mono (k : Nat) {a b : RTerm} (h : RParRed a b) :
    RParRed (rCdIter k a) (rCdIter k b) := by
  induction k generalizing a b with
  | zero => exact h
  | succ k ih => exact ih (rParRed_triangle (rParRed_triangle h))

theorem rCdIter_eventually {r n : RTerm} (hs : RParSteps r n) (hn : RNormal n) :
    ∃ k, ∀ j, k ≤ j → rCdIter j r = n := by
  induction hs with
  | refl _ => exact ⟨0, fun j _ => hn.rCdIter j⟩
  | @step r₁ r₂ r₃ hp _ ih =>
    obtain ⟨k, hk⟩ := ih hn
    refine ⟨k + 1, fun j hj => ?_⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h1 := rCdIter_mono j' (rParRed_triangle hp)
    rw [hk j' (by omega)] at h1
    exact hn _ h1

theorem rConvCheck_eventually {r₁ r₂ : RTerm} (hc : RConv r₁ r₂) (h₁ : RWNorm r₁)
    (h₂ : RWNorm r₂) : ∃ k, ∀ c, k ≤ c → rConvCheck c r₁ r₂ = true := by
  obtain ⟨n₁, hs₁, hn₁⟩ := h₁
  obtain ⟨n₂, hs₂, hn₂⟩ := h₂
  have heq : n₁ = n₂ := by
    obtain ⟨u, hu₁, hu₂⟩ := rConv_confluence
      ((rParSteps_to_rConv hs₁).symm.trans (hc.trans (rParSteps_to_rConv hs₂)))
    rw [← hn₁.rParSteps hu₁, hn₂.rParSteps hu₂]
  obtain ⟨k₁, e₁⟩ := rCdIter_eventually hs₁ hn₁
  obtain ⟨k₂, e₂⟩ := rCdIter_eventually hs₂ hn₂
  refine ⟨max k₁ k₂, fun c hc => ?_⟩
  rw [rConvCheck, e₁ c (by omega), e₂ c (by omega), heq]
  exact decide_eq_true rfl

/-! ## 5. Stability of head normal forms -/

theorem pureStepOpt_typeHead {H : Term} {tag : TypeHeadTag} (h : typeHead? H = some tag) :
    pureStepOpt H = none := by
  cases H <;> simp [typeHead?] at h <;> rfl

theorem pureRunSteps_stuck {t : Term} (h : pureStepOpt t = none) (k : Nat) :
    pureRunSteps k t = t := by
  cases k <;> simp [pureRunSteps, h]

theorem pureRunSteps_add (n k : Nat) (t : Term) :
    pureRunSteps (n + k) t = pureRunSteps k (pureRunSteps n t) := by
  induction n generalizing t with
  | zero => simp [pureRunSteps]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [pureRunSteps]
    cases h : pureStepOpt t with
    | none => simp [pureRunSteps_stuck h]
    | some t' => simp [ih]

theorem whnfCheck_stable {T : Term} {n : Nat} {tag : TypeHeadTag}
    (h : typeHead? (pureRunSteps n T) = some tag) {m : Nat} (hm : n ≤ m) :
    whnfCheck m T = pureRunSteps n T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [whnfCheck, pureRunSteps_add, pureRunSteps_stuck (pureStepOpt_typeHead h)]

/-! ## 6. Completeness of the usage-side tests -/

theorem gradeNeZero_complete {g : Grade} (h : g ≠ .zero) : gradeNeZero g = true := by
  cases g
  · exact absurd rfl h
  · rfl
  · rfl

theorem usageEq_refl (γ : Usage) : usageEq γ γ = true := by
  induction γ with
  | nil => rfl
  | cons g gs ih => simp [usageEq, gradeEq_refl, ih]

theorem subUsageBool_complete {γ₁ γ₂ : Usage} (h : SubUsage γ₁ γ₂) :
    subUsageBool γ₁ γ₂ = true := by
  induction h with
  | nil => rfl
  | cons hg _ ih => simp [subUsageBool, (Grade.subGradeBool_iff _ _).mpr hg, ih]

theorem subUsageM_cons_inv {σ : Mode} {γ : Usage} {g₂ : Grade} {γ₂ : Usage}
    (h : SubUsageM σ γ (g₂ :: γ₂)) :
    ∃ g₁ γ₁, γ = g₁ :: γ₁ ∧ subGradeMBool σ g₁ g₂ = true ∧ SubUsageM σ γ₁ γ₂ := by
  cases σ with
  | zero => exact ⟨g₂, γ₂, h, gradeEq_refl _, rfl⟩
  | one =>
    have h' : SubUsage γ (g₂ :: γ₂) := h
    cases h' with
    | cons hg ht => exact ⟨_, _, rfl, (Grade.subGradeBool_iff _ _).mpr hg, ht⟩

theorem joinGrade_lub {g₁ g₂ g : Grade} (h₁ : Grade.SubGrade g₁ g) (h₂ : Grade.SubGrade g₂ g) :
    Grade.SubGrade (joinGrade g₁ g₂) g := by
  cases h₁ <;> cases h₂ <;> first
    | exact Grade.SubGrade.zero_refl
    | exact Grade.SubGrade.one_refl
    | exact Grade.SubGrade.zero_omega
    | exact Grade.SubGrade.one_omega
    | exact Grade.SubGrade.omega_refl

theorem joinUsage_lub {γ₁ γ₂ γ : Usage} (h₁ : SubUsage γ₁ γ) (h₂ : SubUsage γ₂ γ) :
    ∃ γj, joinUsage γ₁ γ₂ = some γj ∧ SubUsage γj γ := by
  induction h₁ generalizing γ₂ with
  | nil => cases h₂; exact ⟨[], rfl, SubUsage.nil⟩
  | cons hg _ ih =>
    cases h₂ with
    | cons hg₂ ht₂ =>
      obtain ⟨γj, hj, hsub⟩ := ih ht₂
      exact ⟨_, by simp [joinUsage, hj], SubUsage.cons (joinGrade_lub hg hg₂) hsub⟩

theorem joinUsageM_complete {σ : Mode} {γ₁ γ₂ γ : Usage}
    (h₁ : SubUsageM σ γ₁ γ) (h₂ : SubUsageM σ γ₂ γ) :
    ∃ γj, joinUsageM σ γ₁ γ₂ = some γj ∧ SubUsageM σ γj γ := by
  cases σ with
  | zero =>
    have e₁ : γ₁ = γ := h₁
    have e₂ : γ₂ = γ := h₂
    rw [e₁, e₂]
    exact ⟨γ, by simp [joinUsageM, usageEq_refl], rfl⟩
  | one => exact joinUsage_lub h₁ h₂

theorem scaleVec_idem {q : Grade} (hq : Grade.mul q q = q) (γ : Usage) :
    scaleVec q (scaleVec q γ) = scaleVec q γ := by
  induction γ with
  | nil => rfl
  | cons g gs ih => simp only [scaleVec, ih, ← Grade.mul_assoc, hq]

/-- Rescaling by `σ·ω` is monotone below an already `σ·ω`-scaled bound. -/
theorem scale_omega_subUsageM {σ : Mode} {γm γ : Usage}
    (h : SubUsageM σ γm (scaleVec (Grade.mul σ.toGrade .omega) γ)) :
    SubUsageM σ (scaleVec (Grade.mul σ.toGrade .omega) γm)
      (scaleVec (Grade.mul σ.toGrade .omega) γ) := by
  cases σ with
  | zero =>
    have e : γm = scaleVec (Grade.mul Mode.zero.toGrade .omega) γ := h
    subst e
    exact scaleVec_idem rfl γ
  | one =>
    have h' : SubUsage γm (scaleVec .omega γ) := h
    have := scaleVec_mono (Grade.subGrade_refl .omega) h'
    rw [scaleVec_idem rfl] at this
    exact this

/-- Scaling an argument usage derived at mode `σ·q` by `σ·q` is monotone at mode `σ`. -/
theorem scaleVec_subUsageM_arg {σ : Mode} {q : Grade} {γ₁ γ₂ : Usage}
    (h : SubUsageM (σ.mul (Mode.ofGrade q)) γ₁ γ₂) :
    SubUsageM σ (scaleVec (Grade.mul σ.toGrade q) γ₁) (scaleVec (Grade.mul σ.toGrade q) γ₂) := by
  cases σ <;> cases q
  case one.one => exact scaleVec_mono (Grade.subGrade_refl _) h
  case one.omega => exact scaleVec_mono (Grade.subGrade_refl _) h
  all_goals
    have e : γ₁ = γ₂ := h
    subst e
    exact SubUsageM.refl _ _

/-! ## 7. Eventual success -/

/-- `P fuel convFuel` holds for all sufficiently large fuels. -/
def Ev (P : Nat → Nat → Prop) : Prop := ∃ F C, ∀ f c, F ≤ f → C ≤ c → P f c

theorem Ev.and {P Q : Nat → Nat → Prop} (hp : Ev P) (hq : Ev Q) :
    Ev (fun f c => P f c ∧ Q f c) := by
  obtain ⟨F₁, C₁, h₁⟩ := hp
  obtain ⟨F₂, C₂, h₂⟩ := hq
  exact ⟨max F₁ F₂, max C₁ C₂, fun f c hf hc =>
    ⟨h₁ f c (by omega) (by omega), h₂ f c (by omega) (by omega)⟩⟩

theorem Ev.mono {P Q : Nat → Nat → Prop} (hp : Ev P) (h : ∀ f c, P f c → Q f c) : Ev Q := by
  obtain ⟨F, C, hp⟩ := hp
  exact ⟨F, C, fun f c hf hc => h f c (hp f c hf hc)⟩

/-- One more unit of structural fuel. -/
theorem Ev.step {P Q : Nat → Nat → Prop} (hp : Ev P) (h : ∀ f c, P f c → Q (f + 1) c) :
    Ev Q := by
  obtain ⟨F, C, hp⟩ := hp
  refine ⟨F + 1, C, fun f c hf hc => ?_⟩
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  exact h f' c (hp f' c (by omega) hc)

theorem Ev.ofConv {Q : Nat → Prop} (h : ∃ C, ∀ c, C ≤ c → Q c) : Ev (fun _ c => Q c) := by
  obtain ⟨C, h⟩ := h
  exact ⟨0, C, fun _ c _ hc => h c hc⟩

theorem Ev.const {p : Prop} (h : p) : Ev (fun _ _ => p) := ⟨0, 0, fun _ _ _ _ => h⟩

/-- Inference of `t` eventually returns `(γ, T)`. -/
def InfersEv (σ : Mode) (Γ : Ctx) (t : Term) (γ : Usage) (T : Term) : Prop :=
  Ev (fun f c => (checkerAt f c).infer σ Γ t = some (γ, T))

/-- Checking `t` against `A` eventually returns `γ`. -/
def ChecksEv (σ : Mode) (Γ : Ctx) (t A : Term) (γ : Usage) : Prop :=
  Ev (fun f c => (checkerAt f c).check σ Γ t A = some γ)

/-- The universe check of `A` eventually returns level `l`. -/
def UnivEv (Γ : Ctx) (A : Term) (l : Nat) : Prop :=
  Ev (fun f c => checkUnivWith (checkerAt f c) c Γ A = some l)

theorem InfersEv.sound {σ : Mode} {Γ : Ctx} {t : Term} {γ : Usage} {T : Term}
    (h : InfersEv σ Γ t γ T) (hΓ : WfCtx Γ) : HasQTypeM σ Γ γ t T := by
  obtain ⟨F, C, h⟩ := h
  exact (checkerAt_sound F C).1 hΓ (h F C (Nat.le_refl _) (Nat.le_refl _))

theorem ChecksEv.sound {σ : Mode} {Γ : Ctx} {t A : Term} {γ : Usage} {l : Nat}
    (h : ChecksEv σ Γ t A γ) (hΓ : WfCtx Γ) (hA : HasZeroType Γ A (.univ l)) :
    HasQTypeM σ Γ γ t A := by
  obtain ⟨F, C, h⟩ := h
  exact (checkerAt_sound F C).2 hΓ hA (h F C (Nat.le_refl _) (Nat.le_refl _))

theorem ChecksEv.sound_zero {Γ : Ctx} {t A : Term} {γ : Usage} {l : Nat}
    (h : ChecksEv .zero Γ t A γ) (hΓ : WfCtx Γ) (hA : HasZeroType Γ A (.univ l)) :
    HasZeroType Γ t A := by
  have ht := h.sound hΓ hA
  rwa [zero_mode_usage ht] at ht

theorem UnivEv.sound {Γ : Ctx} {A : Term} {l : Nat} (h : UnivEv Γ A l) (hΓ : WfCtx Γ) :
    HasZeroType Γ A (.univ l) := by
  obtain ⟨F, C, h⟩ := h
  exact checkUnivWith_sound (checkerAt_sound F C) hΓ (h F C (Nat.le_refl _) (Nat.le_refl _))

/-! ## 8. Side conditions on the subject -/

/-- Every `isectIntro _ _ w p` subterm has `erase w = erase p` syntactically, or both erasures
weakly normalizing under `RParRed`. Holds trivially for `isectIntro`-free terms. In the equal case
the fuel-bounded erased conversion check succeeds at every fuel, with no normalization needed. -/
def RNormalizingIsect : Term → Prop
  | .var _ => True
  | .univ _ => True
  | .pi _ A B => RNormalizingIsect A ∧ RNormalizingIsect B
  | .lam _ A body => RNormalizingIsect A ∧ RNormalizingIsect body
  | .app _ f a => RNormalizingIsect f ∧ RNormalizingIsect a
  | .sigma _ A B => RNormalizingIsect A ∧ RNormalizingIsect B
  | .pair _ A B a b =>
      RNormalizingIsect A ∧ RNormalizingIsect B ∧ RNormalizingIsect a ∧ RNormalizingIsect b
  | .letPair _ _ C s body => RNormalizingIsect C ∧ RNormalizingIsect s ∧ RNormalizingIsect body
  | .eqTy A x y => RNormalizingIsect A ∧ RNormalizingIsect x ∧ RNormalizingIsect y
  | .refl x => RNormalizingIsect x
  | .eqElim A C r x y p =>
      RNormalizingIsect A ∧ RNormalizingIsect C ∧ RNormalizingIsect r ∧ RNormalizingIsect x ∧
      RNormalizingIsect y ∧ RNormalizingIsect p
  | .empty => True
  | .absurd A e => RNormalizingIsect A ∧ RNormalizingIsect e
  | .unitTy => True
  | .star => True
  | .unitElim C u body => RNormalizingIsect C ∧ RNormalizingIsect u ∧ RNormalizingIsect body
  | .sumTy A B => RNormalizingIsect A ∧ RNormalizingIsect B
  | .inl A B a => RNormalizingIsect A ∧ RNormalizingIsect B ∧ RNormalizingIsect a
  | .inr A B b => RNormalizingIsect A ∧ RNormalizingIsect B ∧ RNormalizingIsect b
  | .caseSum _ C A B s l b =>
      RNormalizingIsect C ∧ RNormalizingIsect A ∧ RNormalizingIsect B ∧ RNormalizingIsect s ∧
      RNormalizingIsect l ∧ RNormalizingIsect b
  | .box _ Pa => RNormalizingIsect Pa
  | .roll _ Pa arg => RNormalizingIsect Pa ∧ RNormalizingIsect arg
  | .indBox _ Pa M step s =>
      RNormalizingIsect Pa ∧ RNormalizingIsect M ∧ RNormalizingIsect step ∧ RNormalizingIsect s
  | .nuBox _ Pa => RNormalizingIsect Pa
  | .unfoldNu _ Pa S co s =>
      RNormalizingIsect Pa ∧ RNormalizingIsect S ∧ RNormalizingIsect co ∧ RNormalizingIsect s
  | .outNu _ Pa t => RNormalizingIsect Pa ∧ RNormalizingIsect t
  | .ibox _ _ Pa idx => RNormalizingIsect Pa ∧ RNormalizingIsect idx
  | .iroll _ _ Pa idx arg =>
      RNormalizingIsect Pa ∧ RNormalizingIsect idx ∧ RNormalizingIsect arg
  | .indIBox _ _ Pa M step idx s =>
      RNormalizingIsect Pa ∧ RNormalizingIsect M ∧ RNormalizingIsect step ∧
      RNormalizingIsect idx ∧ RNormalizingIsect s
  | .isect A B => RNormalizingIsect A ∧ RNormalizingIsect B
  | .isectIntro A B w p =>
      RNormalizingIsect A ∧ RNormalizingIsect B ∧ RNormalizingIsect w ∧ RNormalizingIsect p ∧
      (erase w = erase p ∨ (RWNorm (erase w) ∧ RWNorm (erase p)))
  | .isectBase m => RNormalizingIsect m
  | .isectFiber m => RNormalizingIsect m
  | .comp A => RNormalizingIsect A
  | .ret e => RNormalizingIsect e
  | .bindComp _ m k => RNormalizingIsect m ∧ RNormalizingIsect k
  | .fixComp A body => RNormalizingIsect A ∧ RNormalizingIsect body

/-- Decidable sufficient condition for `RNormalizingIsect`: every `isectIntro _ _ w p` subterm
has `erase w = erase p` syntactically. It holds by `decide` on every `isectIntro`-free term and on
the `Refined`, `VecRefined`, `SelfTrueBool` and `WhereStatic` programs. -/
def syntacticIsect : Term → Bool
  | .var _ => true
  | .univ _ => true
  | .pi _ A B => syntacticIsect A && syntacticIsect B
  | .lam _ A body => syntacticIsect A && syntacticIsect body
  | .app _ f a => syntacticIsect f && syntacticIsect a
  | .sigma _ A B => syntacticIsect A && syntacticIsect B
  | .pair _ A B a b =>
      syntacticIsect A && syntacticIsect B && syntacticIsect a && syntacticIsect b
  | .letPair _ _ C s body => syntacticIsect C && syntacticIsect s && syntacticIsect body
  | .eqTy A x y => syntacticIsect A && syntacticIsect x && syntacticIsect y
  | .refl x => syntacticIsect x
  | .eqElim A C r x y p =>
      syntacticIsect A && syntacticIsect C && syntacticIsect r && syntacticIsect x &&
      syntacticIsect y && syntacticIsect p
  | .empty => true
  | .absurd A e => syntacticIsect A && syntacticIsect e
  | .unitTy => true
  | .star => true
  | .unitElim C u body => syntacticIsect C && syntacticIsect u && syntacticIsect body
  | .sumTy A B => syntacticIsect A && syntacticIsect B
  | .inl A B a => syntacticIsect A && syntacticIsect B && syntacticIsect a
  | .inr A B b => syntacticIsect A && syntacticIsect B && syntacticIsect b
  | .caseSum _ C A B s l b =>
      syntacticIsect C && syntacticIsect A && syntacticIsect B && syntacticIsect s &&
      syntacticIsect l && syntacticIsect b
  | .box _ Pa => syntacticIsect Pa
  | .roll _ Pa arg => syntacticIsect Pa && syntacticIsect arg
  | .indBox _ Pa M step s =>
      syntacticIsect Pa && syntacticIsect M && syntacticIsect step && syntacticIsect s
  | .nuBox _ Pa => syntacticIsect Pa
  | .unfoldNu _ Pa S co s =>
      syntacticIsect Pa && syntacticIsect S && syntacticIsect co && syntacticIsect s
  | .outNu _ Pa t => syntacticIsect Pa && syntacticIsect t
  | .ibox _ _ Pa idx => syntacticIsect Pa && syntacticIsect idx
  | .iroll _ _ Pa idx arg =>
      syntacticIsect Pa && syntacticIsect idx && syntacticIsect arg
  | .indIBox _ _ Pa M step idx s =>
      syntacticIsect Pa && syntacticIsect M && syntacticIsect step &&
      syntacticIsect idx && syntacticIsect s
  | .isect A B => syntacticIsect A && syntacticIsect B
  | .isectIntro A B w p =>
      syntacticIsect A && syntacticIsect B && syntacticIsect w && syntacticIsect p &&
      decide (erase w = erase p)
  | .isectBase m => syntacticIsect m
  | .isectFiber m => syntacticIsect m
  | .comp A => syntacticIsect A
  | .ret e => syntacticIsect e
  | .bindComp _ m k => syntacticIsect m && syntacticIsect k
  | .fixComp A body => syntacticIsect A && syntacticIsect body

theorem rNormalizingIsect_of_syntacticIsect : ∀ t : Term, syntacticIsect t = true → RNormalizingIsect t := by
  intro t
  induction t <;> simp_all [syntacticIsect, RNormalizingIsect]

/-- The bidirectional discipline the checker implements: `ModeOk t false` says `t` is in the
synthesizing fragment, `ModeOk t true` the checkable one. The two differ only at `bindComp`,
whose result type is not determined by its subterms: it must occur in a checked position
(possibly under `lam`, `refl` or `ret` in checked position). -/
def ModeOk : Term → Bool → Prop
  | .var _, _ => True
  | .univ _, _ => True
  | .pi _ A B, _ => ModeOk A false ∧ ModeOk B false
  | .lam _ A body, c => ModeOk A false ∧ ModeOk body c
  | .app _ f a, _ => ModeOk f false ∧ ModeOk a true
  | .sigma _ A B, _ => ModeOk A false ∧ ModeOk B false
  | .pair _ A B a b, _ => ModeOk A false ∧ ModeOk B false ∧ ModeOk a true ∧ ModeOk b true
  | .letPair _ _ C s body, _ => ModeOk C false ∧ ModeOk s false ∧ ModeOk body true
  | .eqTy A x y, _ => ModeOk A false ∧ ModeOk x true ∧ ModeOk y true
  | .refl x, c => ModeOk x c
  | .eqElim A C r x y p, _ =>
      ModeOk A false ∧ ModeOk C false ∧ ModeOk r true ∧ ModeOk x true ∧ ModeOk y true ∧
      ModeOk p true
  | .empty, _ => True
  | .absurd A e, _ => ModeOk A false ∧ ModeOk e true
  | .unitTy, _ => True
  | .star, _ => True
  | .unitElim C u body, _ => ModeOk C false ∧ ModeOk u true ∧ ModeOk body true
  | .sumTy A B, _ => ModeOk A false ∧ ModeOk B false
  | .inl A B a, _ => ModeOk A false ∧ ModeOk B false ∧ ModeOk a true
  | .inr A B b, _ => ModeOk A false ∧ ModeOk B false ∧ ModeOk b true
  | .caseSum _ C A B s l b, _ =>
      ModeOk C false ∧ ModeOk A false ∧ ModeOk B false ∧ ModeOk s true ∧ ModeOk l true ∧
      ModeOk b true
  | .box _ Pa, _ => ModeOk Pa false
  | .roll _ Pa arg, _ => ModeOk Pa false ∧ ModeOk arg true
  | .indBox _ Pa M step s, _ =>
      ModeOk Pa false ∧ ModeOk M false ∧ ModeOk step true ∧ ModeOk s true
  | .nuBox _ Pa, _ => ModeOk Pa false
  | .unfoldNu _ Pa S co s, _ =>
      ModeOk Pa false ∧ ModeOk S false ∧ ModeOk co true ∧ ModeOk s true
  | .outNu _ Pa t, _ => ModeOk Pa false ∧ ModeOk t true
  | .ibox _ _ Pa idx, _ => ModeOk Pa false ∧ ModeOk idx true
  | .iroll _ _ Pa idx arg, _ => ModeOk Pa false ∧ ModeOk idx true ∧ ModeOk arg true
  | .indIBox _ _ Pa M step idx s, _ =>
      ModeOk Pa false ∧ ModeOk M false ∧ ModeOk step true ∧ ModeOk idx true ∧ ModeOk s true
  | .isect A B, _ => ModeOk A false ∧ ModeOk B false
  | .isectIntro A B w p, _ => ModeOk A false ∧ ModeOk B false ∧ ModeOk w true ∧ ModeOk p true
  | .isectBase m, _ => ModeOk m false
  | .isectFiber m, _ => ModeOk m false
  | .comp A, _ => ModeOk A false
  | .ret e, c => ModeOk e c
  | .bindComp _ m k, c => c = true ∧ ModeOk m false ∧ ModeOk k true
  | .fixComp A body, _ => ModeOk A false ∧ ModeOk body true

/-- The synthesizing fragment is contained in the checkable one. -/
theorem ModeOk.toCheck {t : Term} (h : ModeOk t false) : ModeOk t true := by
  induction t with
  | lam _ _ _ _ ihb => exact ⟨h.1, ihb h.2⟩
  | refl _ ih => exact ih h
  | ret _ ih => exact ih h
  | bindComp _ _ _ _ _ => exact absurd h.1 (by decide)
  | _ => exact h

/-! ## 9. Context subtyping -/

/-- Pointwise subtyping of contexts. -/
inductive CtxSub : Ctx → Ctx → Prop where
  | nil : CtxSub [] []
  | cons {A' A : Term} {Γ' Γ : Ctx} : CtxSub Γ' Γ → SubType A' A → CtxSub (A' :: Γ') (A :: Γ)

theorem CtxSub.refl : (Γ : Ctx) → CtxSub Γ Γ
  | [] => .nil
  | A :: Γ => .cons (CtxSub.refl Γ) (SubType.refl A)

theorem CtxSub.length {Γ' Γ : Ctx} (h : CtxSub Γ' Γ) : Γ'.length = Γ.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem CtxSub.lookup {Γ' Γ : Ctx} (h : CtxSub Γ' Γ) {i : Nat} {A₀ : Term}
    (hlk : lookupCtx Γ i = some A₀) :
    ∃ A₀', lookupCtx Γ' i = some A₀' ∧ SubType A₀' A₀ := by
  induction h generalizing i with
  | nil => cases hlk
  | cons _ hs ih =>
    cases i with
    | zero => injection hlk with hlk; subst hlk; exact ⟨_, rfl, hs⟩
    | succ j => exact ih hlk

/-! ## 10. The completeness invariant -/

/-- Inference of `t` eventually succeeds in `Γ'` below the declarative usage and type. -/
def Infer (σ : Mode) (Γ' : Ctx) (t : Term) (γ : Usage) (A : Term) : Prop :=
  ∃ γm Tm, InfersEv σ Γ' t γm Tm ∧ SubUsageM σ γm γ ∧ SubType Tm A

/-- Checking `t` against every valid supertype of `A` eventually succeeds in `Γ'` below the
declarative usage. -/
def Check (σ : Mode) (Γ' : Ctx) (t : Term) (γ : Usage) (A : Term) : Prop :=
  ∀ A' l, HasZeroType Γ' A' (.univ l) → SubType A A' →
    ∃ γm, ChecksEv σ Γ' t A' γm ∧ SubUsageM σ γm γ

/-- Completeness for one judgement, stable under replacing the context by a well-formed
pointwise subtype. -/
def Compl (σ : Mode) (Γ : Ctx) (γ : Usage) (t A : Term) : Prop :=
  WfCtx Γ → ∀ Γ', CtxSub Γ' Γ → WfCtx Γ' → RNormalizingIsect t →
    (ModeOk t false → Infer σ Γ' t γ A) ∧ (ModeOk t true → Check σ Γ' t γ A)

theorem Compl.inf {σ : Mode} {Γ Γ' : Ctx} {γ : Usage} {t A : Term} (h : Compl σ Γ γ t A)
    (hΓ : WfCtx Γ) (hsub : CtxSub Γ' Γ) (hΓ' : WfCtx Γ') (hrn : RNormalizingIsect t)
    (hm : ModeOk t false) :
    ∃ γm Tm, InfersEv σ Γ' t γm Tm ∧ SubUsageM σ γm γ ∧ SubType Tm A ∧
      HasQTypeM σ Γ' γm t Tm ∧ ∃ lT, HasZeroType Γ' Tm (.univ lT) := by
  obtain ⟨γm, Tm, hi, hu, hs⟩ := (h hΓ Γ' hsub hΓ' hrn).1 hm
  have ht := hi.sound hΓ'
  obtain ⟨lT, hT⟩ := qtt_type_regularity ht
  exact ⟨γm, Tm, hi, hu, hs, ht, lT, hT⟩

theorem Compl.chk {σ : Mode} {Γ Γ' : Ctx} {γ : Usage} {t A A' : Term} {l : Nat}
    (h : Compl σ Γ γ t A)
    (hΓ : WfCtx Γ) (hsub : CtxSub Γ' Γ) (hΓ' : WfCtx Γ') (hrn : RNormalizingIsect t)
    (hm : ModeOk t true) (hA' : HasZeroType Γ' A' (.univ l)) (hst : SubType A A') :
    ∃ γm, ChecksEv σ Γ' t A' γm ∧ SubUsageM σ γm γ ∧ HasQTypeM σ Γ' γm t A' := by
  obtain ⟨γm, hc, hu⟩ := (h hΓ Γ' hsub hΓ' hrn).2 hm A' l hA' hst
  exact ⟨γm, hc, hu, hc.sound hΓ' hA'⟩

theorem uMax_mono {a a' b b' : Nat} (ha : a' ≤ a) (hb : b' ≤ b) : uMax a' b' ≤ uMax a b :=
  Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.le_max_left _ _), Nat.le_trans hb (Nat.le_max_right _ _)⟩

theorem infer_succ (f c : Nat) (σ : Mode) (Γ : Ctx) (t : Term) :
    (checkerAt (f + 1) c).infer σ Γ t = inferStep (checkerAt f c) c σ Γ t := rfl

theorem check_succ (f c : Nat) (σ : Mode) (Γ : Ctx) (t A : Term) :
    (checkerAt (f + 1) c).check σ Γ t A = checkStep (checkerAt f c) c σ Γ t A := rfl

theorem infer_const {σ : Mode} {Γ' : Ctx} {t : Term} {γ : Usage} {T : Term}
    (h : ∀ f c, (checkerAt (f + 1) c).infer σ Γ' t = some (γ, T)) : InfersEv σ Γ' t γ T :=
  (Ev.const trivial).step (fun f c _ => h f c)

theorem pairMotive_eq_subst0 (q : Grade) (A B C : Term) :
    pairMotive q A B C =
      subst0 (.pair q (rename (· + 2) A) (rename (liftRen (· + 2)) B) (.var 1) (.var 0))
        (rename (liftRen (· + 2)) C) := by
  rw [subst0, psubst_rename]
  exact psubst_ext C (fun | 0 => rfl | _ + 1 => rfl)

theorem pairMotive_conv {q : Grade} {A A₁ B B₁ : Term} (C : Term)
    (hA : Conv A A₁) (hB : Conv B B₁) :
    Conv (pairMotive q A B C) (pairMotive q A₁ B₁ C) := by
  rw [pairMotive_eq_subst0, pairMotive_eq_subst0]
  exact Conv.subst0 (Conv.pair_types (hA.rename _) (hB.rename _)) (Conv.refl _)

theorem conv_sigma {q : Grade} {A A₁ B B₁ : Term} (hA : Conv A A₁) (hB : Conv B B₁) :
    Conv (.sigma q A B) (.sigma q A₁ B₁) :=
  (Conv.map (fun h => ParRed.sigma h (.refl _)) hA).trans
    (Conv.map (fun h => ParRed.sigma (.refl _) h) hB)

/-! ## 11. Completeness, relative to normalization -/

/-- The two reduction-theoretic facts completeness depends on. -/
structure NormHyps : Prop where
  /-- Well-typed terms are weakly normalizing under `ParRed`. -/
  wn : ∀ {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term},
    WfCtx Γ → HasQTypeM σ Γ γ t A → WNorm t
  /-- A valid type that reduces to a canonical type former reaches that head by weak head
  reduction. -/
  whnf : ∀ {Γ : Ctx} {T H : Term} {l : Nat} {tag : TypeHeadTag},
    WfCtx Γ → HasZeroType Γ T (.univ l) → ParSteps T H → typeHead? H = some tag →
    ∃ n, typeHead? (pureRunSteps n T) = some tag

section Completeness

variable (N : NormHyps)
include N

theorem whnf_ev {Γ : Ctx} {T H : Term} {l : Nat} {tag : TypeHeadTag} (hΓ : WfCtx Γ)
    (hT : HasZeroType Γ T (.univ l)) (hc : Conv T H) (hH : typeHead? H = some tag) :
    ∃ W, typeHead? W = some tag ∧ Conv W H ∧ HasZeroType Γ W (.univ l) ∧
      Ev (fun _ c => whnfCheck c T = W) := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence hc
  obtain ⟨n, hn⟩ := N.whnf hΓ hT h₁ (parSteps_preserves_typeHead h₂ hH)
  exact ⟨pureRunSteps n T, hn, (whnfCheck_conv n T).symm.trans hc, hasZeroType_whnfCheck n hT,
    Ev.ofConv ⟨n, fun c hc => whnfCheck_stable hn hc⟩⟩

theorem whnf_to_pi {Γ : Ctx} {T : Term} {l : Nat} {q : Grade} {A B : Term} (hΓ : WfCtx Γ)
    (hT : HasZeroType Γ T (.univ l)) (hs : SubType T (.pi q A B)) :
    ∃ A₁ B₁ l₁, Ev (fun _ c => whnfCheck c T = .pi q A₁ B₁) ∧ Conv A₁ A ∧ SubType B₁ B ∧
      HasZeroType Γ A₁ (.univ l₁) := by
  obtain ⟨A₀, B₀, hc, hA, hB⟩ := subType_to_pi hs (Conv.refl _)
  obtain ⟨W, hW, hcW, hWv, hev⟩ := whnf_ev N hΓ hT hc rfl
  obtain ⟨A₁, B₁, rfl⟩ := typeHead_pi_eq hW
  obtain ⟨_, hA₁, hB₁⟩ := pi_inj hcW
  obtain ⟨l₁, _, vA₁, _⟩ := pi_type_inv hWv
  exact ⟨A₁, B₁, l₁, hev, hA₁.trans hA, SubType.trans (SubType.conv hB₁) hB, vA₁⟩

theorem whnf_from_pi {Γ : Ctx} {A' : Term} {l : Nat} {q : Grade} {A B : Term} (hΓ : WfCtx Γ)
    (hT : HasZeroType Γ A' (.univ l)) (hs : SubType (.pi q A B) A') :
    ∃ Dom Cod l₁ l₂, Ev (fun _ c => whnfCheck c A' = .pi q Dom Cod) ∧ Conv A Dom ∧
      SubType B Cod ∧ HasZeroType Γ Dom (.univ l₁) ∧ HasZeroType (Dom :: Γ) Cod (.univ l₂) := by
  obtain ⟨A₀, B₀, hc, hA, hB⟩ := subType_from_pi hs (Conv.refl _)
  obtain ⟨W, hW, hcW, hWv, hev⟩ := whnf_ev N hΓ hT hc rfl
  obtain ⟨Dom, Cod, rfl⟩ := typeHead_pi_eq hW
  obtain ⟨_, hD, hC⟩ := pi_inj hcW
  obtain ⟨l₁, l₂, vD, vC⟩ := pi_type_inv hWv
  exact ⟨Dom, Cod, l₁, l₂, hev, hA.trans hD.symm, SubType.trans hB (SubType.conv hC.symm),
    vD, vC⟩

theorem whnf_sigma {Γ : Ctx} {T : Term} {l : Nat} {q : Grade} {A B : Term} (hΓ : WfCtx Γ)
    (hT : HasZeroType Γ T (.univ l)) (hs : SubType T (.sigma q A B)) :
    ∃ A₁ B₁ l₁ l₂, Ev (fun _ c => whnfCheck c T = .sigma q A₁ B₁) ∧ Conv A₁ A ∧ Conv B₁ B ∧
      HasZeroType Γ A₁ (.univ l₁) ∧ HasZeroType (A₁ :: Γ) B₁ (.univ l₂) := by
  have hc : Conv T (.sigma q A B) := subType_rigid_right hs rfl rfl (Conv.refl _)
  obtain ⟨W, hW, hcW, hWv, hev⟩ := whnf_ev N hΓ hT hc rfl
  obtain ⟨A₁, B₁, rfl⟩ := typeHead_sigma_eq hW
  obtain ⟨_, hA₁, hB₁⟩ := sigma_inj hcW
  obtain ⟨l₁, l₂, vA, vB⟩ := sigma_type_inv hWv
  exact ⟨A₁, B₁, l₁, l₂, hev, hA₁, hB₁, vA, vB⟩

theorem whnf_isect {Γ : Ctx} {T : Term} {l : Nat} {A B : Term} (hΓ : WfCtx Γ)
    (hT : HasZeroType Γ T (.univ l)) (hs : SubType T (.isect A B)) :
    ∃ A₁ B₁, Ev (fun _ c => whnfCheck c T = .isect A₁ B₁) ∧ Conv A₁ A ∧ Conv B₁ B := by
  have hc : Conv T (.isect A B) := subType_rigid_right hs rfl rfl (Conv.refl _)
  obtain ⟨W, hW, hcW, _, hev⟩ := whnf_ev N hΓ hT hc rfl
  obtain ⟨A₁, B₁, rfl⟩ := typeHead_isect_eq hW
  obtain ⟨hA₁, hB₁⟩ := isect_inj hcW
  exact ⟨A₁, B₁, hev, hA₁, hB₁⟩

theorem whnf_to_comp {Γ : Ctx} {T : Term} {l : Nat} {A : Term} (hΓ : WfCtx Γ)
    (hT : HasZeroType Γ T (.univ l)) (hs : SubType T (.comp A)) :
    ∃ A₁ l₁, Ev (fun _ c => whnfCheck c T = .comp A₁) ∧ SubType A₁ A ∧
      HasZeroType Γ A₁ (.univ l₁) := by
  obtain ⟨A₀, hc, hA⟩ := subType_to_comp hs (Conv.refl _)
  obtain ⟨W, hW, hcW, hWv, hev⟩ := whnf_ev N hΓ hT hc rfl
  obtain ⟨A₁, rfl⟩ := typeHead_comp_eq hW
  obtain ⟨l₁, vA⟩ := comp_type_inv hWv
  exact ⟨A₁, l₁, hev, SubType.trans (SubType.conv (comp_inj hcW)) hA, vA⟩

theorem whnf_from_comp {Γ : Ctx} {A' : Term} {l : Nat} {A : Term} (hΓ : WfCtx Γ)
    (hT : HasZeroType Γ A' (.univ l)) (hs : SubType (.comp A) A') :
    ∃ A₂ l₂, Ev (fun _ c => whnfCheck c A' = .comp A₂) ∧ SubType A A₂ ∧
      HasZeroType Γ A₂ (.univ l₂) := by
  obtain ⟨A₀, hc, hA⟩ := subType_from_comp hs (Conv.refl _)
  obtain ⟨W, hW, hcW, hWv, hev⟩ := whnf_ev N hΓ hT hc rfl
  obtain ⟨A₂, rfl⟩ := typeHead_comp_eq hW
  obtain ⟨l₂, vA⟩ := comp_type_inv hWv
  exact ⟨A₂, l₂, hev, SubType.trans hA (SubType.conv (comp_inj hcW).symm), vA⟩

theorem whnf_from_eqTy {Γ : Ctx} {A' : Term} {l : Nat} {A x y : Term} (hΓ : WfCtx Γ)
    (hT : HasZeroType Γ A' (.univ l)) (hs : SubType (.eqTy A x y) A') :
    ∃ A₂ lhs rhs l₂, Ev (fun _ c => whnfCheck c A' = .eqTy A₂ lhs rhs) ∧ SubType A A₂ ∧
      Conv x lhs ∧ Conv y rhs ∧ HasZeroType Γ A₂ (.univ l₂) ∧ HasZeroType Γ lhs A₂ ∧
      HasZeroType Γ rhs A₂ := by
  obtain ⟨A₀, x₀, y₀, hc, hA, hx, hy⟩ := subType_from_eqTy hs (Conv.refl _)
  obtain ⟨W, hW, hcW, hWv, hev⟩ := whnf_ev N hΓ hT hc rfl
  obtain ⟨A₂, lhs, rhs, rfl⟩ := typeHead_eqTy_eq hW
  obtain ⟨hA₂, hl, hr⟩ := eqTy_inj hcW
  obtain ⟨l₂, vA, vl, vr⟩ := eqTy_type_inv hWv
  exact ⟨A₂, lhs, rhs, l₂, hev, SubType.trans hA (SubType.conv hA₂.symm), hx.trans hl.symm,
    hy.trans hr.symm, vA, vl, vr⟩

theorem univEv_of_infer {Γ : Ctx} {A : Term} {γ : Usage} {l : Nat} (hΓ : WfCtx Γ)
    (h : Infer .zero Γ A γ (.univ l)) :
    ∃ l', UnivEv Γ A l' ∧ l' ≤ l ∧ HasZeroType Γ A (.univ l') := by
  obtain ⟨γm, Tm, hi, _, hs⟩ := h
  obtain ⟨lT, hTm⟩ := qtt_type_regularity (hi.sound hΓ)
  obtain ⟨l', hc, hle⟩ := subType_to_univ hs (Conv.refl _)
  obtain ⟨W, hW, _, _, hev⟩ := whnf_ev N hΓ hTm hc rfl
  cases typeHead_univ_eq hW
  have hu : UnivEv Γ A l' :=
    (hi.and hev).mono (fun f c ⟨e₁, e₂⟩ => by simp only [checkUnivWith, e₁, e₂])
  exact ⟨l', hu, hle, hu.sound hΓ⟩

theorem Compl.univ {Γ Γ' : Ctx} {γ : Usage} {A : Term} {l : Nat}
    (h : Compl .zero Γ γ A (.univ l))
    (hΓ : WfCtx Γ) (hsub : CtxSub Γ' Γ) (hΓ' : WfCtx Γ') (hrn : RNormalizingIsect A)
    (hm : ModeOk A false) :
    ∃ l', UnivEv Γ' A l' ∧ l' ≤ l ∧ HasZeroType Γ' A (.univ l') :=
  univEv_of_infer N hΓ' ((h hΓ Γ' hsub hΓ' hrn).1 hm)

/-- A synthesizing term is checkable against every valid supertype of its synthesized type,
whenever checking it is inference followed by the subtype test. -/
theorem check_of_infer {σ : Mode} {Γ' : Ctx} {t : Term} {γ : Usage} {A : Term}
    (hΓ' : WfCtx Γ')
    (hgen : ∀ f c Target, (checkerAt (f + 1) c).check σ Γ' t Target =
      inferAndConvert (checkerAt f c) c σ Γ' t Target)
    (h : Infer σ Γ' t γ A) : Check σ Γ' t γ A := by
  intro A' l hA' hsub
  obtain ⟨γm, Tm, hi, hu, hs⟩ := h
  obtain ⟨_, hTm⟩ := qtt_type_regularity (hi.sound hΓ')
  have hev := Ev.ofConv
    (subTypeCheck_eventually (hs.trans hsub) (N.wn hΓ' hTm) (N.wn hΓ' hA'))
  refine ⟨γm, (hi.and hev).step (fun f c ⟨e₁, e₂⟩ => ?_), hu⟩
  rw [hgen]
  simp only [inferAndConvert, e₁, e₂, Bool.or_true, ↓reduceIte]

theorem mk_generic {σ : Mode} {Γ' : Ctx} {t : Term} {γ : Usage} {A : Term}
    (hΓ' : WfCtx Γ') (hmode : ModeOk t true → ModeOk t false)
    (hgen : ∀ f c Target, (checkerAt (f + 1) c).check σ Γ' t Target =
      inferAndConvert (checkerAt f c) c σ Γ' t Target)
    (h : ModeOk t false → Infer σ Γ' t γ A) :
    (ModeOk t false → Infer σ Γ' t γ A) ∧ (ModeOk t true → Check σ Γ' t γ A) :=
  ⟨h, fun hm => check_of_infer N hΓ' hgen (h (hmode hm))⟩

end Completeness

section Main

variable (N : NormHyps)
include N

open Lean.Parser.Tactic in
/-- Unfold one fuel step of inference and rewrite with the recorded sub-results. -/
local syntax "ev_infer" "[" (simpStar <|> simpErase <|> simpLemma),* "]" : tactic

open Lean.Parser.Tactic in
/-- Unfold one fuel step of checking and rewrite with the recorded sub-results. -/
local syntax "ev_check" "[" (simpStar <|> simpErase <|> simpLemma),* "]" : tactic

local macro_rules
  | `(tactic| ev_infer [$ts,*]) =>
    `(tactic| (rw [infer_succ]; simp only [inferStep, gradeEq_refl, polyDescEq_refl, ↓reduceIte,
        Bool.and_self, $ts,*]))

local macro_rules
  | `(tactic| ev_check [$ts,*]) =>
    `(tactic| (rw [check_succ]; simp only [checkStep, gradeEq_refl, ↓reduceIte,
        Bool.and_self, $ts,*]))

/-- **Completeness invariant for every derivation.** -/
theorem complete_aux {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (ht : HasQTypeM σ Γ γ t A) : Compl σ Γ γ t A := by
  induction ht with
  | @var σ Γ i A₀ l hlk hA ihA =>
    intro _ Γ' hsub hΓ' _
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun _ => ?_)
    obtain ⟨A₀', hlk', hs⟩ := hsub.lookup hlk
    refine ⟨unitVec Γ.length i σ.toGrade, rename (· + (i + 1)) A₀', infer_const (fun f c => ?_),
      SubUsageM.refl _ _, hs.rename _⟩
    ev_infer [hlk', hsub.length]
  | @univ σ Γ l =>
    intro _ Γ' hsub hΓ' _
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun _ => ?_)
    refine ⟨zeroVec Γ.length, .univ (l + 1), infer_const (fun f c => ?_), SubUsageM.refl _ _,
      SubType.refl _⟩
    ev_infer [hsub.length]
  | @pi σ Γ q A B l₁ l₂ hA hB ihA ihB =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rA, rB⟩ := hrn
    obtain ⟨mA, mB⟩ := hm
    obtain ⟨l₁', uA, le₁, vA⟩ := ihA.univ N hΓ hsub hΓ' rA mA
    obtain ⟨l₂', uB, le₂, vB⟩ :=
      ihB.univ N (.cons hΓ hA) (.cons hsub (.refl _)) (.cons hΓ' vA) rB mB
    refine ⟨zeroVec Γ.length, .univ (uMax l₁' l₂'), (uA.and uB).step (fun f c ⟨e₁, e₂⟩ => ?_),
      SubUsageM.refl _ _, SubType.univ (uMax_mono le₁ le₂)⟩
    ev_infer [e₁, e₂, hsub.length]
  | @lam σ Γ γ q A B body l₁ l₂ hA hB hbody ihA ihB ihbody =>
    intro hΓ Γ' hsub hΓ' hrn
    obtain ⟨rA, rb⟩ := hrn
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨mA, mb⟩ := hm
      obtain ⟨l₁', uA, _, vA⟩ := ihA.univ N hΓ hsub hΓ' rA mA
      obtain ⟨γb, Tb, ib, ub, sb, _, _, _⟩ :=
        ihbody.inf (.cons hΓ hA) (.cons hsub (.refl _)) (.cons hΓ' vA) rb mb
      obtain ⟨g, γ', rfl, hg, hγ'⟩ := subUsageM_cons_inv ub
      refine ⟨γ', .pi q A Tb, (uA.and ib).step (fun f c ⟨e₁, e₂⟩ => ?_), hγ',
        SubType.pi (Conv.refl _) sb⟩
      ev_infer [e₁, e₂, hg]
    · obtain ⟨mA, mb⟩ := hm
      intro A' l hA' hst
      obtain ⟨l₁', uA, _, vA⟩ := ihA.univ N hΓ hsub hΓ' rA mA
      obtain ⟨Dom, Cod, lD, lC, hev, hcD, hsC, vD, vC⟩ := whnf_from_pi N hΓ' hA' hst
      have hconv := Ev.ofConv (convCheck_eventually hcD (N.wn hΓ' vA) (N.wn hΓ' vD))
      obtain ⟨γb, cb, ub, _⟩ :=
        ihbody.chk (.cons hΓ hA) (.cons hsub (.refl _)) (.cons hΓ' vA) rb mb
          (ctxConv_type vC vA vD hcD) hsC
      obtain ⟨g, γ', rfl, hg, hγ'⟩ := subUsageM_cons_inv ub
      refine ⟨γ', (hev.and (hconv.and (uA.and cb))).step (fun f c ⟨e₀, e₁, e₂, e₃⟩ => ?_), hγ'⟩
      ev_check [e₀, e₁, e₂, e₃, hg]
  | @app σ Γ γ₁ γ₂ q A B f a hf ha ihf iha =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rf, ra⟩ := hrn
    obtain ⟨mf, ma⟩ := hm
    obtain ⟨γf, Tf, i_f, uf, sf, _, lT, vT⟩ := ihf.inf hΓ hsub hΓ' rf mf
    obtain ⟨A₁, B₁, l₁, hev, hcA, hsB, vA₁⟩ := whnf_to_pi N hΓ' vT sf
    obtain ⟨γa, ca, ua, _⟩ := iha.chk hΓ hsub hΓ' ra ma vA₁ (SubType.conv hcA.symm)
    refine ⟨addVec γf (scaleVec (Grade.mul σ.toGrade q) γa), subst0 a B₁,
      (i_f.and (hev.and ca)).step (fun f' c ⟨e₁, e₂, e₃⟩ => ?_),
      addVec_subUsageM uf (scaleVec_subUsageM_arg ua), SubType.subst0 (Conv.refl a) hsB⟩
    ev_infer [e₁, e₂, e₃]
  | @sigma σ Γ q A B l₁ l₂ hA hB ihA ihB =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rA, rB⟩ := hrn
    obtain ⟨mA, mB⟩ := hm
    obtain ⟨l₁', uA, le₁, vA⟩ := ihA.univ N hΓ hsub hΓ' rA mA
    obtain ⟨l₂', uB, le₂, vB⟩ :=
      ihB.univ N (.cons hΓ hA) (.cons hsub (.refl _)) (.cons hΓ' vA) rB mB
    refine ⟨zeroVec Γ.length, .univ (uMax l₁' l₂'), (uA.and uB).step (fun f c ⟨e₁, e₂⟩ => ?_),
      SubUsageM.refl _ _, SubType.univ (uMax_mono le₁ le₂)⟩
    ev_infer [e₁, e₂, hsub.length]
  | @pair σ Γ γ₁ γ₂ q A B a b l₁ l₂ hA hB ha hb ihA ihB iha ihb =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rA, rB, ra, rb⟩ := hrn
    obtain ⟨mA, mB, ma, mb⟩ := hm
    obtain ⟨_, uA, _, vA⟩ := ihA.univ N hΓ hsub hΓ' rA mA
    obtain ⟨_, uB, _, vB⟩ := ihB.univ N (.cons hΓ hA) (.cons hsub (.refl _)) (.cons hΓ' vA) rB mB
    obtain ⟨γa, ca, ua, ta⟩ := iha.chk hΓ hsub hΓ' ra ma vA (.refl _)
    obtain ⟨γb, cb, ub, _⟩ := ihb.chk hΓ hsub hΓ' rb mb (qtt_type_subst_zero vB ta) (.refl _)
    refine ⟨addVec (scaleVec (Grade.mul σ.toGrade q) γa) γb, .sigma q A B,
      (uA.and (uB.and (ca.and cb))).step (fun f c ⟨e₁, e₂, e₃, e₄⟩ => ?_),
      addVec_subUsageM (scaleVec_subUsageM_arg ua) ub, SubType.refl _⟩
    ev_infer [e₁, e₂, e₃, e₄]
  | @letPair σ Γ γ_s γ_b q r A B C scrut body l₁ l₂ l₃ hr hA hB hC hs hbody
      ihA ihB ihC ihs ihbody =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rC, rs, rb⟩ := hrn
    obtain ⟨mC, ms, mb⟩ := hm
    obtain ⟨γs, Ts, is, us, ss, _, lT, vT⟩ := ihs.inf hΓ hsub hΓ' rs ms
    obtain ⟨A₁, B₁, lA, lB, hev, hcA, hcB, vA₁, vB₁⟩ := whnf_sigma N hΓ' vT ss
    obtain ⟨_, uC, _, vC⟩ := ihC.univ N (.cons hΓ (.sigma hA hB))
      (.cons hsub (.conv (conv_sigma hcA hcB))) (.cons hΓ' (.sigma vA₁ vB₁)) rC mC
    obtain ⟨γb, cb, ub, _⟩ := ihbody.chk (.cons (.cons hΓ hA) hB)
      (.cons (.cons hsub (.conv hcA)) (.conv hcB)) (.cons (.cons hΓ' vA₁) vB₁) rb mb
      (pairMotive_wf vA₁ vB₁ vC) (SubType.conv (pairMotive_conv C hcA.symm hcB.symm))
    obtain ⟨g₁, γ₁', rfl, hg₁, h₁⟩ := subUsageM_cons_inv ub
    obtain ⟨g₂, γ₂', rfl, hg₂, h₂⟩ := subUsageM_cons_inv h₁
    refine ⟨addVec (scaleVec (Grade.mul σ.toGrade r) γs) γ₂', subst0 scrut C,
      (is.and (hev.and (uC.and cb))).step (fun f c ⟨e₁, e₂, e₃, e₄⟩ => ?_),
      addVec_subUsageM (scaleVec_subUsageM _ us) h₂, SubType.refl _⟩
    ev_infer [e₁, e₂, e₃, e₄, gradeNeZero_complete hr, hg₁, hg₂]
  | @eqTy σ Γ A x y l hA hx hy ihA ihx ihy =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rA, rx, ry⟩ := hrn
    obtain ⟨mA, mx, my⟩ := hm
    obtain ⟨l', uA, le, vA⟩ := ihA.univ N hΓ hsub hΓ' rA mA
    obtain ⟨γx, cx, _, _⟩ := ihx.chk hΓ hsub hΓ' rx mx vA (.refl _)
    obtain ⟨γy, cy, _, _⟩ := ihy.chk hΓ hsub hΓ' ry my vA (.refl _)
    refine ⟨zeroVec Γ.length, .univ l', (uA.and (cx.and cy)).step (fun f c ⟨e₁, e₂, e₃⟩ => ?_),
      SubUsageM.refl _ _, SubType.univ le⟩
    ev_infer [e₁, e₂, e₃, hsub.length]
  | @refl σ Γ A x l hA hx ihA ihx =>
    intro hΓ Γ' hsub hΓ' hrn
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨γx, Tx, ix, _, sx, _, _, _⟩ := ihx.inf hΓ hsub hΓ' hrn hm
      refine ⟨zeroVec Γ.length, .eqTy Tx x x, ix.step (fun f c e₁ => ?_), SubUsageM.refl _ _,
        SubType.eqTy sx (Conv.refl _) (Conv.refl _)⟩
      ev_infer [e₁, hsub.length]
    · intro A' l' hA' hst
      obtain ⟨A₂, lhs, rhs, l₂, hev, hsA, hcl, hcr, vA₂, vl, vr⟩ :=
        whnf_from_eqTy N hΓ' hA' hst
      have hx' := N.wn hΓ hx
      have c₁ := Ev.ofConv (convCheck_eventually hcl hx' (N.wn hΓ' vl))
      have c₂ := Ev.ofConv (convCheck_eventually hcr hx' (N.wn hΓ' vr))
      obtain ⟨γx, cx, _, _⟩ := ihx.chk hΓ hsub hΓ' hrn hm vA₂ hsA
      refine ⟨zeroVec Γ.length,
        (hev.and (c₁.and (c₂.and cx))).step (fun f c ⟨e₀, e₁, e₂, e₃⟩ => ?_), SubUsageM.refl _ _⟩
      ev_check [e₀, e₁, e₂, e₃, hsub.length]
  | @eqElim σ Γ γ A C reflCase x y p l₁ l₂ hA hC hr hx hy hp ihA ihC ihr ihx ihy ihp =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rA, rC, rr, rx, ry, rp⟩ := hrn
    obtain ⟨mA, mC, mr, mx, my, mp⟩ := hm
    obtain ⟨_, uA, _, vA⟩ := ihA.univ N hΓ hsub hΓ' rA mA
    obtain ⟨_, uC, _, vC⟩ := ihC.univ N (.cons hΓ hA) (.cons hsub (.refl _)) (.cons hΓ' vA) rC mC
    obtain ⟨γx, cx, _, tx⟩ := ihx.chk hΓ hsub hΓ' rx mx vA (.refl _)
    obtain ⟨γy, cy, _, ty⟩ := ihy.chk hΓ hsub hΓ' ry my vA (.refl _)
    obtain ⟨γp, cp, _, _⟩ := ihp.chk hΓ hsub hΓ' rp mp
      (HasQTypeM.eqTy (σ := .zero) vA (demote_to_zero tx) (demote_to_zero ty)) (.refl _)
    obtain ⟨γr, cr, ur, _⟩ := ihr.chk hΓ hsub hΓ' rr mr (qtt_type_subst_zero vC tx) (.refl _)
    refine ⟨γr, subst0 y C,
      (uA.and (uC.and (cx.and (cy.and (cp.and cr))))).step
        (fun f c ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ => ?_), ur, SubType.refl _⟩
    ev_infer [e₁, e₂, e₃, e₄, e₅, e₆]
  | @emptyTy σ Γ =>
    intro _ Γ' hsub hΓ' _
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun _ => ?_)
    refine ⟨zeroVec Γ.length, .univ 0, infer_const (fun f c => ?_), SubUsageM.refl _ _,
      SubType.refl _⟩
    ev_infer [hsub.length]
  | @absurd σ Γ γ A e l hA he ihA ihe =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rA, re⟩ := hrn
    obtain ⟨mA, me⟩ := hm
    obtain ⟨_, uA, _, vA⟩ := ihA.univ N hΓ hsub hΓ' rA mA
    obtain ⟨γe, ce, ue, _⟩ :=
      ihe.chk hΓ hsub hΓ' re me (HasQTypeM.emptyTy (σ := .zero)) (.refl _)
    refine ⟨γe, A, (uA.and ce).step (fun f c ⟨e₁, e₂⟩ => ?_), ue, SubType.refl _⟩
    ev_infer [e₁, e₂]
  | @unitTy σ Γ =>
    intro _ Γ' hsub hΓ' _
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun _ => ?_)
    refine ⟨zeroVec Γ.length, .univ 0, infer_const (fun f c => ?_), SubUsageM.refl _ _,
      SubType.refl _⟩
    ev_infer [hsub.length]
  | @star σ Γ =>
    intro _ Γ' hsub hΓ' _
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun _ => ?_)
    refine ⟨zeroVec Γ.length, .unitTy, infer_const (fun f c => ?_), SubUsageM.refl _ _,
      SubType.refl _⟩
    ev_infer [hsub.length]
  | @unitElim σ Γ γ_u γ_b C u body l hC hu hb ihC ihu ihb =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rC, ru, rb⟩ := hrn
    obtain ⟨mC, mu, mb⟩ := hm
    obtain ⟨_, uC, _, vC⟩ := ihC.univ N (.cons hΓ .unitTy) (.cons hsub (.refl _))
      (.cons hΓ' .unitTy) rC mC
    obtain ⟨γu, cu, uu, _⟩ :=
      ihu.chk hΓ hsub hΓ' ru mu (HasQTypeM.unitTy (σ := .zero)) (.refl _)
    obtain ⟨γb, cb, ub, _⟩ := ihb.chk hΓ hsub hΓ' rb mb
      (qtt_type_subst_zero vC (HasQTypeM.star (σ := .zero))) (.refl _)
    refine ⟨addVec γu γb, subst0 u C, (uC.and (cu.and cb)).step (fun f c ⟨e₁, e₂, e₃⟩ => ?_),
      addVec_subUsageM uu ub, SubType.refl _⟩
    ev_infer [e₁, e₂, e₃]
  | @sumTy σ Γ A B l₁ l₂ hA hB ihA ihB =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rA, rB⟩ := hrn
    obtain ⟨mA, mB⟩ := hm
    obtain ⟨l₁', uA, le₁, vA⟩ := ihA.univ N hΓ hsub hΓ' rA mA
    obtain ⟨l₂', uB, le₂, vB⟩ := ihB.univ N hΓ hsub hΓ' rB mB
    refine ⟨zeroVec Γ.length, .univ (uMax l₁' l₂'), (uA.and uB).step (fun f c ⟨e₁, e₂⟩ => ?_),
      SubUsageM.refl _ _, SubType.univ (uMax_mono le₁ le₂)⟩
    ev_infer [e₁, e₂, hsub.length]
  | @inl σ Γ γ A B a l₁ l₂ hA hB ha ihA ihB iha =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rA, rB, ra⟩ := hrn
    obtain ⟨mA, mB, ma⟩ := hm
    obtain ⟨_, uA, _, vA⟩ := ihA.univ N hΓ hsub hΓ' rA mA
    obtain ⟨_, uB, _, vB⟩ := ihB.univ N hΓ hsub hΓ' rB mB
    obtain ⟨γa, ca, ua, _⟩ := iha.chk hΓ hsub hΓ' ra ma vA (.refl _)
    refine ⟨γa, .sumTy A B, (uA.and (uB.and ca)).step (fun f c ⟨e₁, e₂, e₃⟩ => ?_), ua,
      SubType.refl _⟩
    ev_infer [e₁, e₂, e₃]
  | @inr σ Γ γ A B b l₁ l₂ hA hB hb ihA ihB ihb =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rA, rB, rb⟩ := hrn
    obtain ⟨mA, mB, mb⟩ := hm
    obtain ⟨_, uA, _, vA⟩ := ihA.univ N hΓ hsub hΓ' rA mA
    obtain ⟨_, uB, _, vB⟩ := ihB.univ N hΓ hsub hΓ' rB mB
    obtain ⟨γb, cb, ub, _⟩ := ihb.chk hΓ hsub hΓ' rb mb vB (.refl _)
    refine ⟨γb, .sumTy A B, (uA.and (uB.and cb)).step (fun f c ⟨e₁, e₂, e₃⟩ => ?_), ub,
      SubType.refl _⟩
    ev_infer [e₁, e₂, e₃]
  | @caseSum σ Γ γ_s γ_br r C A B scrut leftBody rightBody l₁ l₂ l₃ hr hA hB hC hs hl hrb
      ihA ihB ihC ihs ihl ihrb =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rC, rA, rB, rs, rl, rrb⟩ := hrn
    obtain ⟨mC, mA, mB, ms, ml, mrb⟩ := hm
    obtain ⟨_, uA, _, vA⟩ := ihA.univ N hΓ hsub hΓ' rA mA
    obtain ⟨_, uB, _, vB⟩ := ihB.univ N hΓ hsub hΓ' rB mB
    obtain ⟨_, uC, _, vC⟩ := ihC.univ N (.cons hΓ (.sumTy hA hB)) (.cons hsub (.refl _))
      (.cons hΓ' (.sumTy vA vB)) rC mC
    obtain ⟨γs, cs, us, _⟩ :=
      ihs.chk hΓ hsub hΓ' rs ms (HasQTypeM.sumTy (σ := .zero) vA vB) (.refl _)
    obtain ⟨γl, cl, ul, _⟩ := ihl.chk (.cons hΓ hA) (.cons hsub (.refl _)) (.cons hΓ' vA) rl ml
      (inlMotive_wf vA vB vC) (.refl _)
    obtain ⟨γr, cr, ur, _⟩ := ihrb.chk (.cons hΓ hB) (.cons hsub (.refl _)) (.cons hΓ' vB)
      rrb mrb (inrMotive_wf vA vB vC) (.refl _)
    obtain ⟨gl, γl', rfl, hgl, hl'⟩ := subUsageM_cons_inv ul
    obtain ⟨gr, γr', rfl, hgr, hr'⟩ := subUsageM_cons_inv ur
    obtain ⟨γj, hj, uj⟩ := joinUsageM_complete hl' hr'
    refine ⟨addVec (scaleVec (Grade.mul σ.toGrade r) γs) γj, subst0 scrut C,
      (uA.and (uB.and (uC.and (cs.and (cl.and cr))))).step
        (fun f c ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ => ?_),
      addVec_subUsageM (scaleVec_subUsageM _ us) uj, SubType.refl _⟩
    ev_infer [e₁, e₂, e₃, e₄, e₅, e₆, gradeNeZero_complete hr, hgl, hgr, hj]
  | @box σ Γ P Pa l hPa ihPa =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨l', uP, le, vP⟩ := ihPa.univ N hΓ hsub hΓ' hrn hm
    refine ⟨zeroVec Γ.length, .univ l', uP.step (fun f c e₁ => ?_), SubUsageM.refl _ _,
      SubType.univ le⟩
    ev_infer [e₁, hsub.length]
  | @roll σ Γ γ P Pa arg l hPa harg ihPa iharg =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rP, ra⟩ := hrn
    obtain ⟨mP, ma⟩ := hm
    obtain ⟨_, uP, _, vP⟩ := ihPa.univ N hΓ hsub hΓ' rP mP
    obtain ⟨γa, ca, ua, _⟩ := iharg.chk hΓ hsub hΓ' ra ma
      (interpPoly_wf_level P vP (HasQTypeM.box (σ := .zero) vP)) (.refl _)
    refine ⟨γa, .box P Pa, (uP.and ca).step (fun f c ⟨e₁, e₂⟩ => ?_), ua, SubType.refl _⟩
    ev_infer [e₁, e₂]
  | @indBox σ Γ γ_s γ_n P Pa M step scrut lp l hlen hPa hM hstep hscrut
      ihPa ihM ihstep ihscrut =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rP, rM, rst, rsc⟩ := hrn
    obtain ⟨mP, mM, mst, msc⟩ := hm
    obtain ⟨_, uP, _, vP⟩ := ihPa.univ N hΓ hsub hΓ' rP mP
    obtain ⟨_, uM, _, vM⟩ := ihM.univ N (.cons hΓ (.box hPa)) (.cons hsub (.refl _))
      (.cons hΓ' (.box vP)) rM mM
    obtain ⟨γst, cst, ust, _⟩ :=
      ihstep.chk hΓ hsub hΓ' rst mst (indBoxStepTy_wf vP vM) (.refl _)
    obtain ⟨γn, cn, un, _⟩ :=
      ihscrut.chk hΓ hsub hΓ' rsc msc (HasQTypeM.box (σ := .zero) vP) (.refl _)
    refine ⟨addVec (scaleVec (Grade.mul σ.toGrade .omega) γst) γn, subst0 scrut M,
      (uP.and (uM.and (cst.and cn))).step (fun f c ⟨e₀, e₁, e₂, e₃⟩ => ?_),
      addVec_subUsageM (scale_omega_subUsageM ust) un, SubType.refl _⟩
    ev_infer [e₀, e₁, e₂, e₃]
  | @nuBox σ Γ P Pa l hPa ihPa =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨l', uP, le, vP⟩ := ihPa.univ N hΓ hsub hΓ' hrn hm
    refine ⟨zeroVec Γ.length, .univ l', uP.step (fun f c e₁ => ?_), SubUsageM.refl _ _,
      SubType.univ le⟩
    ev_infer [e₁, hsub.length]
  | @unfoldNu σ Γ γ_c γ_s P Pa S coalg seed lp l hlen hPa hS hc hs ihPa ihS ihc ihs =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rP, rS, rc, rs⟩ := hrn
    obtain ⟨mP, mS, mc, ms⟩ := hm
    obtain ⟨_, uP, _, vP⟩ := ihPa.univ N hΓ hsub hΓ' rP mP
    obtain ⟨_, uS, _, vS⟩ := ihS.univ N hΓ hsub hΓ' rS mS
    obtain ⟨γc, cc, uc, _⟩ :=
      ihc.chk hΓ hsub hΓ' rc mc (unfoldCoalgTy_wf P vP vS) (.refl _)
    obtain ⟨γs, cs, us, _⟩ := ihs.chk hΓ hsub hΓ' rs ms vS (.refl _)
    refine ⟨addVec (scaleVec (Grade.mul σ.toGrade .omega) γc) γs, .nuBox P Pa,
      (uP.and (uS.and (cc.and cs))).step (fun f c ⟨e₀, e₁, e₂, e₃⟩ => ?_),
      addVec_subUsageM (scale_omega_subUsageM uc) us, SubType.refl _⟩
    ev_infer [e₀, e₁, e₂, e₃]
  | @outNu σ Γ γ P Pa t l hPa ht ihPa iht =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rP, rt⟩ := hrn
    obtain ⟨mP, mt⟩ := hm
    obtain ⟨_, uP, _, vP⟩ := ihPa.univ N hΓ hsub hΓ' rP mP
    obtain ⟨γt, ct, ut, _⟩ :=
      iht.chk hΓ hsub hΓ' rt mt (HasQTypeM.nuBox (σ := .zero) vP) (.refl _)
    refine ⟨γt, interpPoly P Pa (.nuBox P Pa), (uP.and ct).step (fun f c ⟨e₁, e₂⟩ => ?_), ut,
      SubType.refl _⟩
    ev_infer [e₁, e₂]
  | @ibox σ Γ I D Pa idx l hwf hPa hidx ihPa ihidx =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rP, ri⟩ := hrn
    obtain ⟨mP, mi⟩ := hm
    obtain ⟨l', uP, le, vP⟩ := ihPa.univ N hΓ hsub hΓ' rP mP
    obtain ⟨γi, ci, _, _⟩ := ihidx.chk hΓ hsub hΓ' ri mi boxUnit_wf (.refl _)
    refine ⟨zeroVec Γ.length, .univ l', (uP.and ci).step (fun f c ⟨e₁, e₂⟩ => ?_),
      SubUsageM.refl _ _, SubType.univ le⟩
    ev_infer [e₁, e₂, hwf, hsub.length]
  | @iroll σ Γ γ I D Pa idx arg l hwf hPa hidx harg ihPa ihidx iharg =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rP, ri, ra⟩ := hrn
    obtain ⟨mP, mi, ma⟩ := hm
    obtain ⟨_, uP, _, vP⟩ := ihPa.univ N hΓ hsub hΓ' rP mP
    obtain ⟨γi, ci, _, ti⟩ := ihidx.chk hΓ hsub hΓ' ri mi boxUnit_wf (.refl _)
    obtain ⟨γa, ca, ua, _⟩ := iharg.chk hΓ hsub hΓ' ra ma
      (interpIPoly_wf_level hwf hwf vP (EnvTyped.singleton (demote_to_zero ti))) (.refl _)
    refine ⟨γa, .ibox I D Pa idx, (uP.and (ci.and ca)).step (fun f c ⟨e₀, e₁, e₂⟩ => ?_), ua,
      SubType.refl _⟩
    ev_infer [e₀, e₁, e₂, hwf]
  | @indIBox σ Γ γ_s γ_n I D Pa M step idx scrut lp l hlen hwf hPa hM hstep hidx hscrut
      ihPa ihM ihstep ihidx ihscrut =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rP, rM, rst, ri, rsc⟩ := hrn
    obtain ⟨mP, mM, mst, mi, msc⟩ := hm
    obtain ⟨_, uP, _, vP⟩ := ihPa.univ N hΓ hsub hΓ' rP mP
    obtain ⟨_, uM, _, vM⟩ := ihM.univ N (.cons (.cons hΓ boxUnit_wf) (iboxVar_wf hwf hPa))
      (.cons (.cons hsub (.refl _)) (.refl _))
      (.cons (.cons hΓ' boxUnit_wf) (iboxVar_wf hwf vP)) rM mM
    obtain ⟨γst, cst, ust, _⟩ :=
      ihstep.chk hΓ hsub hΓ' rst mst (indIBoxStepTy_wf hwf vP vM) (.refl _)
    obtain ⟨γi, ci, _, ti⟩ := ihidx.chk hΓ hsub hΓ' ri mi boxUnit_wf (.refl _)
    obtain ⟨γn, cn, un, _⟩ := ihscrut.chk hΓ hsub hΓ' rsc msc
      (HasQTypeM.ibox (σ := .zero) hwf vP (demote_to_zero ti)) (.refl _)
    refine ⟨addVec (scaleVec (Grade.mul σ.toGrade .omega) γst) γn, subst2 idx scrut M,
      (uP.and (uM.and (cst.and (ci.and cn)))).step (fun f c ⟨e₀, e₁, e₂, e₃, e₄⟩ => ?_),
      addVec_subUsageM (scale_omega_subUsageM ust) un, SubType.refl _⟩
    ev_infer [e₀, e₁, e₂, e₃, e₄, hwf]
  | @isect σ Γ A B l₁ l₂ hA hB ihA ihB =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rA, rB⟩ := hrn
    obtain ⟨mA, mB⟩ := hm
    obtain ⟨l₁', uA, le₁, vA⟩ := ihA.univ N hΓ hsub hΓ' rA mA
    obtain ⟨l₂', uB, le₂, vB⟩ :=
      ihB.univ N (.cons hΓ hA) (.cons hsub (.refl _)) (.cons hΓ' vA) rB mB
    refine ⟨zeroVec Γ.length, .univ (uMax l₁' l₂'), (uA.and uB).step (fun f c ⟨e₁, e₂⟩ => ?_),
      SubUsageM.refl _ _, SubType.univ (uMax_mono le₁ le₂)⟩
    ev_infer [e₁, e₂, hsub.length]
  | @isectIntro σ Γ γ A B w p l₁ l₂ hA hB hw hp hrc ihA ihB ihw ihp =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rA, rB, rw, rp, hnorm⟩ := hrn
    obtain ⟨mA, mB, mw, mp⟩ := hm
    obtain ⟨_, uA, _, vA⟩ := ihA.univ N hΓ hsub hΓ' rA mA
    obtain ⟨_, uB, _, vB⟩ := ihB.univ N (.cons hΓ hA) (.cons hsub (.refl _)) (.cons hΓ' vA) rB mB
    obtain ⟨γw, cw, uw, tw⟩ := ihw.chk hΓ hsub hΓ' rw mw vA (.refl _)
    obtain ⟨γp, cp, up, _⟩ := ihp.chk hΓ hsub hΓ' rp mp (qtt_type_subst_zero vB tw) (.refl _)
    have hex : ∃ C, ∀ c, C ≤ c → rConvCheck c (erase w) (erase p) = true := by
      rcases hnorm with heq | ⟨nw, np⟩
      · exact ⟨0, fun c _ => by simp [rConvCheck, heq]⟩
      · exact rConvCheck_eventually hrc nw np
    have hrc' := Ev.ofConv hex
    obtain ⟨γj, hj, uj⟩ := joinUsageM_complete uw up
    refine ⟨γj, .isect A B,
      (hrc'.and (uA.and (uB.and (cw.and cp)))).step (fun f c ⟨e₀, e₁, e₂, e₃, e₄⟩ => ?_), uj,
      SubType.refl _⟩
    ev_infer [e₀, e₁, e₂, e₃, e₄, hj]
  | @isectBase σ Γ γ A B m hm ihm =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hmo => ?_)
    obtain ⟨γm, Tm, im, um, sm, _, lT, vT⟩ := ihm.inf hΓ hsub hΓ' hrn hmo
    obtain ⟨A₁, B₁, hev, hcA, hcB⟩ := whnf_isect N hΓ' vT sm
    refine ⟨γm, A₁, (im.and hev).step (fun f c ⟨e₁, e₂⟩ => ?_), um, SubType.conv hcA⟩
    ev_infer [e₁, e₂]
  | @isectFiber σ Γ γ A B m hm ihm =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hmo => ?_)
    obtain ⟨γm, Tm, im, um, sm, _, lT, vT⟩ := ihm.inf hΓ hsub hΓ' hrn hmo
    obtain ⟨A₁, B₁, hev, hcA, hcB⟩ := whnf_isect N hΓ' vT sm
    refine ⟨γm, subst0 (.isectBase m) B₁, (im.and hev).step (fun f c ⟨e₁, e₂⟩ => ?_), um,
      SubType.subst0 (Conv.refl _) (SubType.conv hcB)⟩
    ev_infer [e₁, e₂]
  | @compTy σ Γ A l hA ihA =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨l', uA, le, vA⟩ := ihA.univ N hΓ hsub hΓ' hrn hm
    refine ⟨zeroVec Γ.length, .univ l', uA.step (fun f c e₁ => ?_), SubUsageM.refl _ _,
      SubType.univ le⟩
    ev_infer [e₁, hsub.length]
  | @ret σ Γ γ A e l hA he ihA ihe =>
    intro hΓ Γ' hsub hΓ' hrn
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨γe, Te, ie, ue, se, _, _, _⟩ := ihe.inf hΓ hsub hΓ' hrn hm
      refine ⟨γe, .comp Te, ie.step (fun f c e₁ => ?_), ue, SubType.comp se⟩
      ev_infer [e₁]
    · intro A' l' hA' hst
      obtain ⟨A₂, l₂, hev, hsA, vA₂⟩ := whnf_from_comp N hΓ' hA' hst
      obtain ⟨γe, ce, ue, _⟩ := ihe.chk hΓ hsub hΓ' hrn hm vA₂ hsA
      refine ⟨γe, (hev.and ce).step (fun f c ⟨e₀, e₁⟩ => ?_), ue⟩
      ev_check [e₀, e₁]
  | @bindComp σ Γ γ_m γ_k q A B m k l₁ l₂ hq hA hB hm hk ihA ihB ihm ihk =>
    intro hΓ Γ' hsub hΓ' hrn
    obtain ⟨rm, rk⟩ := hrn
    refine ⟨fun hmo => absurd hmo.1 (by decide), fun hmo => ?_⟩
    obtain ⟨_, mm, mk⟩ := hmo
    intro A' l' hA' hst
    obtain ⟨B₂, lB, hev, hsB, vB₂⟩ := whnf_from_comp N hΓ' hA' hst
    obtain ⟨γm', Tm, im, um, sm, _, lT, vT⟩ := ihm.inf hΓ hsub hΓ' rm mm
    obtain ⟨A₁, lA, hev₂, hsA, vA₁⟩ := whnf_to_comp N hΓ' vT sm
    obtain ⟨γk', ck, uk, _⟩ := ihk.chk (.cons hΓ hA) (.cons hsub hsA) (.cons hΓ' vA₁) rk mk
      (HasQTypeM.compTy (σ := .zero) (hasQTypeM_weaken0 vB₂)) (SubType.comp (hsB.rename _))
    obtain ⟨g, γk'', rfl, hg, hk''⟩ := subUsageM_cons_inv uk
    refine ⟨addVec (scaleVec (Grade.mul σ.toGrade q) γm') γk'',
      (hev.and (im.and (hev₂.and ck))).step (fun f c ⟨e₀, e₁, e₂, e₃⟩ => ?_),
      addVec_subUsageM (scaleVec_subUsageM _ um) hk''⟩
    ev_check [e₀, e₁, e₂, e₃, gradeNeZero_complete hq, hg]
  | @fixComp σ Γ γ A body l hlen hA hbody ihA ihbody =>
    intro hΓ Γ' hsub hΓ' hrn
    refine mk_generic N hΓ' id (fun _ _ _ => rfl) (fun hm => ?_)
    obtain ⟨rA, rb⟩ := hrn
    obtain ⟨mA, mb⟩ := hm
    obtain ⟨_, uA, _, vA⟩ := ihA.univ N hΓ hsub hΓ' rA mA
    obtain ⟨γb, cb, ub, _⟩ := ihbody.chk (.cons hΓ (.compTy hA)) (.cons hsub (.refl _))
      (.cons hΓ' (.compTy vA)) rb mb (HasQTypeM.compTy (σ := .zero) (hasQTypeM_weaken0 vA))
      (.refl _)
    obtain ⟨g, γt, rfl, hg, ht⟩ := subUsageM_cons_inv ub
    refine ⟨scaleVec (Grade.mul σ.toGrade .omega) γt, .comp A,
      (uA.and cb).step (fun f c ⟨e₁, e₂⟩ => ?_), scale_omega_subUsageM ht, SubType.refl _⟩
    ev_infer [e₁, e₂, hg]
  | @subUsage Γ γ' γ t A h hsu ih =>
    intro hΓ Γ' hsub hΓ' hrn
    obtain ⟨h₁, h₂⟩ := ih hΓ Γ' hsub hΓ' hrn
    refine ⟨fun hm => ?_, fun hm A' l hA' hst => ?_⟩
    · obtain ⟨γm, Tm, hi, hu, hs⟩ := h₁ hm
      exact ⟨γm, Tm, hi, SubUsageM.trans (σ := .one) hu hsu, hs⟩
    · obtain ⟨γm, hc, hu⟩ := h₂ hm A' l hA' hst
      exact ⟨γm, hc, SubUsageM.trans (σ := .one) hu hsu⟩
  | @subType σ Γ γ t A B l ht hB hst ih ihB =>
    intro hΓ Γ' hsub hΓ' hrn
    obtain ⟨h₁, h₂⟩ := ih hΓ Γ' hsub hΓ' hrn
    refine ⟨fun hm => ?_, fun hm A' l' hA' hst' => h₂ hm A' l' hA' (SubType.trans hst hst')⟩
    obtain ⟨γm, Tm, hi, hu, hs⟩ := h₁ hm
    exact ⟨γm, Tm, hi, hu, SubType.trans hs hst⟩

end Main

/-! ## 12. Headline theorems -/

/-- Side condition on a context whose well-formedness the top-level checker re-establishes by
running itself on every entry. Trivial for the empty context. -/
def CtxOk (Γ : Ctx) : Prop := ∀ B, B ∈ Γ → RNormalizingIsect B ∧ ModeOk B false

theorem CtxOk.nil : CtxOk [] := fun _ h => nomatch h

section Headline

variable (N : NormHyps)
include N

/-- **Completeness of inference** at the level of the checker engine: every derivable judgement
whose subject is in the synthesizing fragment is inferred, for all sufficiently large fuels, at
a fixed usage below the derived usage and a fixed type below the derived type. -/
theorem infer_complete {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (hΓ : WfCtx Γ) (ht : HasQTypeM σ Γ γ t A) (hrn : RNormalizingIsect t)
    (hmode : ModeOk t false) : Infer σ Γ t γ A :=
  (complete_aux N ht hΓ Γ (CtxSub.refl Γ) hΓ hrn).1 hmode

/-- **Completeness of checking** at the level of the checker engine: every derivable judgement
whose subject is in the checkable fragment is checked, for all sufficiently large fuels, at a
fixed usage below the derived usage. -/
theorem check_complete {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (hΓ : WfCtx Γ) (ht : HasQTypeM σ Γ γ t A) (hrn : RNormalizingIsect t)
    (hmode : ModeOk t true) : ∃ γ_min, ChecksEv σ Γ t A γ_min ∧ SubUsageM σ γ_min γ := by
  obtain ⟨l, hA⟩ := qtt_type_regularity ht
  exact (complete_aux N ht hΓ Γ (CtxSub.refl Γ) hΓ hrn).2 hmode A l hA (SubType.refl A)

theorem wfCtx_ev {Γ : Ctx} (hΓ : WfCtx Γ) (hok : CtxOk Γ) :
    Ev (fun f c => checkWfCtxWith (checkerAt f c) c Γ = true) := by
  induction hΓ with
  | nil => exact Ev.const rfl
  | @cons A Γ l hΓ hA ih =>
    have ih' := ih (fun B hB => hok B (by simp [hB]))
    obtain ⟨rA, mA⟩ := hok A (by simp)
    obtain ⟨l', uA, _, _⟩ := univEv_of_infer N hΓ (infer_complete N hΓ hA rA mA)
    exact (ih'.and uA).mono (fun f c ⟨e₁, e₂⟩ => by
      simp only [checkWfCtxWith, e₁, e₂, Option.isSome_some, Bool.and_self])

/-- **Completeness of `inferTypeM`.** -/
theorem inferTypeM_complete {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (hΓ : WfCtx Γ) (ht : HasQTypeM σ Γ γ t A) (hrn : RNormalizingIsect t)
    (hmode : ModeOk t false) (hctx : CtxOk Γ) :
    ∃ fuel convFuel γ_min T_min,
      inferTypeM fuel convFuel σ Γ t = some (γ_min, T_min) ∧ SubUsageM σ γ_min γ ∧
      SubType T_min A := by
  obtain ⟨γm, Tm, hi, hu, hs⟩ := infer_complete N hΓ ht hrn hmode
  obtain ⟨F, C, h⟩ := (wfCtx_ev N hΓ hctx).and hi
  obtain ⟨e₁, e₂⟩ := h F C (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨F, C, γm, Tm, by simp only [inferTypeM, e₁, e₂, ↓reduceIte], hu, hs⟩

/-- **Completeness of `checkQType`.** -/
theorem checkQType_complete {Γ : Ctx} {γ : Usage} {t A : Term}
    (hΓ : WfCtx Γ) (ht : HasQType Γ γ t A) (hrn : RNormalizingIsect t)
    (hmode : ModeOk t true) (hctx : CtxOk Γ)
    (hA : RNormalizingIsect A ∧ ModeOk A false) :
    ∃ fuel convFuel, checkQType fuel convFuel Γ γ t A = true := by
  obtain ⟨l, hAv⟩ := qtt_type_regularity ht
  obtain ⟨l', uA, _, _⟩ := univEv_of_infer N hΓ (infer_complete N hΓ hAv hA.1 hA.2)
  obtain ⟨γm, hc, hu⟩ := check_complete N hΓ ht hrn hmode
  have hu' : SubUsage γm γ := hu
  obtain ⟨F, C, h⟩ := (wfCtx_ev N hΓ hctx).and (uA.and hc)
  obtain ⟨e₁, e₂, e₃⟩ := h F C (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨F, C, by
    simp only [checkQType, checkTypeM, e₁, e₂, e₃, ↓reduceIte, subUsageBool_complete hu']⟩

end Headline

/-- Builds `NormHyps` from an open-normalization interface over a boolean normal-form test:
weak normalization of well-typed terms to `isNf` normal forms, stability of `isNf` normal forms
under `ParSteps`, and head normalization of valid types to canonical type formers. -/
theorem NormHyps.ofInterface {isNf : Term → Bool}
    (parSteps_eq_of_isNf : ∀ {t t' : Term}, isNf t = true → ParSteps t t' → t' = t)
    (open_normalization : ∀ {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term},
      WfCtx Γ → HasQTypeM σ Γ γ t A → ∃ nf, ParSteps t nf ∧ isNf nf = true)
    (head_normalization : ∀ {Γ : Ctx} {T H : Term} {l : Nat} {tag : TypeHeadTag},
      WfCtx Γ → HasZeroType Γ T (.univ l) → ParSteps T H → typeHead? H = some tag →
      ∃ n, typeHead? (pureRunSteps n T) = some tag) : NormHyps where
  wn hΓ ht := by
    obtain ⟨nf, hs, hn⟩ := open_normalization hΓ ht
    exact ⟨nf, hs, fun t' h => parSteps_eq_of_isNf hn (ParSteps.step h (ParSteps.refl _))⟩
  whnf := head_normalization

end DisplayedSelf.Core.CheckerComplete
