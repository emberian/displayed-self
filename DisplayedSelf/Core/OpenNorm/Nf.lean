/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.EvalCheck

/-!
# Normal forms, weak normalization, and choice-free search (`DisplayedSelf.Core.OpenNorm`)
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

/-! ## Choice-free minimization and Takahashi iteration -/

/-- Step relation for unbounded search on `Nat → Bool`. -/
def SearchRel (P : Nat → Bool) (m n : Nat) : Prop :=
  m = n + 1 ∧ P n = false

theorem acc_search_of_le {P : Nat → Bool} {k : Nat} (hk : P k = true) :
    ∀ (d m : Nat), m + d = k → Acc (SearchRel P) m
  | 0, m, h =>
      Acc.intro m fun _ ⟨_, hf⟩ => by
        rw [Nat.add_zero] at h; subst h; rw [hk] at hf; cases hf
  | d + 1, m, h =>
      Acc.intro m fun y ⟨hy, _⟩ => by
        subst hy; exact acc_search_of_le hk d (m + 1) (by omega)

/-- Minimization extracting a concrete `k` with `P k = true` from `∃ k, P k = true`. -/
def findNat {P : Nat → Bool} (h : ∃ k, P k = true) : { k : Nat // P k = true } :=
  have hacc : Acc (SearchRel P) 0 :=
    let ⟨k, hk⟩ := h; acc_search_of_le hk k 0 (Nat.zero_add k)
  Acc.rec (motive := fun _ _ => { k : Nat // P k = true })
    (fun n _ ih =>
      match hp : P n with
      | true  => ⟨n, hp⟩
      | false => ih (n + 1) ⟨rfl, hp⟩)
    hacc

theorem completeDev_mono {a b : Term} (h : ParRed a b) : ParRed (completeDev a) (completeDev b) :=
  parRed_triangle (parRed_triangle h)

theorem cdIter_mono (k : Nat) {a b : Term} (h : ParRed a b) : ParRed (cdIter k a) (cdIter k b) := by
  induction k generalizing a b with
  | zero => exact h
  | succ k ih => exact ih (completeDev_mono h)

theorem parSteps_to_exists_cdIter {t u : Term} (h : ParSteps t u) :
    ∃ k : Nat, ParSteps u (cdIter k t) := by
  induction h with
  | refl t => exact ⟨0, ParSteps.refl t⟩
  | @step t₁ t₂ t₃ hp _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, ParSteps.trans hk (ParSteps.step (cdIter_mono k (parRed_triangle hp)) (ParSteps.refl _))⟩

/-! ## Normal and neutral forms -/

/-- `ParRed`-normal forms: no β/ι-redex anywhere (`fixComp` is opaque). -/
def isNf : Term → Bool
  | .var _ | .univ _ | .empty | .unitTy | .star => true
  | .box _ A | .nuBox _ A => isNf A
  | .pi _ A B | .lam _ A B | .sigma _ A B | .absurd A B
  | .sumTy A B | .isect A B | .fixComp A B | .roll _ A B | .ibox _ _ A B => isNf A && isNf B
  | .app q f a =>
      isNf f && isNf a &&
        match f with
        | .lam q' _ _ => !(q == q')
        | _ => true
  | .pair _ A B a b | .isectIntro A B a b =>
      isNf A && isNf B && isNf a && isNf b
  | .letPair q _ C s b =>
      isNf C && isNf s && isNf b &&
        match s with
        | .pair q' _ _ _ _ => !(q == q')
        | _ => true
  | .eqTy A x y | .inl A x y | .inr A x y | .iroll _ _ A x y => isNf A && isNf x && isNf y
  | .unfoldNu _ Pa S c s => isNf Pa && isNf S && isNf c && isNf s
  | .refl x | .comp x | .ret x => isNf x
  | .eqElim A C r x y p =>
      isNf A && isNf C && isNf r && isNf x && isNf y && isNf p &&
        match p with
        | .refl _ => false
        | _ => true
  | .unitElim C u b =>
      isNf C && isNf u && isNf b &&
        match u with
        | .star => false
        | _ => true
  | .caseSum _ C A B s l b =>
      isNf C && isNf A && isNf B && isNf s && isNf l && isNf b &&
        match s with
        | .inl .. | .inr .. => false
        | _ => true
  | .indBox P Pa M st s =>
      isNf Pa && isNf M && isNf st && isNf s &&
        match s with
        | .roll P' _ _ => !(P == P')
        | _ => true
  | .outNu P Pa t =>
      isNf Pa && isNf t &&
        match t with
        | .unfoldNu P' _ _ _ _ => !(P == P')
        | _ => true
  | .indIBox I D Pa M st idx s =>
      isNf Pa && isNf M && isNf st && isNf idx && isNf s &&
        match s with
        | .iroll I' D' _ _ _ => !(I == I' && D == D')
        | _ => true
  | .isectBase m | .isectFiber m =>
      isNf m &&
        match m with
        | .isectIntro .. => false
        | _ => true
  | .bindComp _ m k =>
      isNf m && isNf k &&
        match m with
        | .ret _ => false
        | _ => true

/-- Neutral normal forms: a variable or `fixComp` under a spine of stuck eliminators. -/
def isNe : Term → Bool
  | .var _ => true
  | .fixComp A b => isNf A && isNf b
  | .app _ f a => isNe f && isNf a
  | .letPair _ _ C s b => isNf C && isNe s && isNf b
  | .eqElim A C r x y p => isNf A && isNf C && isNf r && isNf x && isNf y && isNe p
  | .absurd A e => isNf A && isNe e
  | .unitElim C u b => isNf C && isNe u && isNf b
  | .caseSum _ C A B s l b => isNf C && isNf A && isNf B && isNe s && isNf l && isNf b
  | .indBox _ Pa M st s => isNf Pa && isNf M && isNf st && isNe s
  | .outNu _ Pa t => isNf Pa && isNe t
  | .indIBox _ _ Pa M st idx s => isNf Pa && isNf M && isNf st && isNf idx && isNe s
  | .isectBase m | .isectFiber m => isNe m
  | .bindComp _ m k => isNe m && isNf k
  | _ => false

/-- Canonical heads: type formers and introduction forms. Stable under reduction. -/
def isCanon : Term → Bool
  | .univ _ | .pi .. | .lam .. | .sigma .. | .pair .. | .eqTy .. | .refl _ | .empty | .unitTy
  | .star | .sumTy .. | .inl .. | .inr .. | .box .. | .roll .. | .nuBox .. | .unfoldNu ..
  | .ibox .. | .iroll .. | .isect .. | .isectIntro .. | .comp _ | .ret _ => true
  | _ => false

theorem isNe_not_canon {t : Term} (h : isNe t = true) : isCanon t = false := by
  cases t <;> first | rfl | cases h

theorem isNe_typeHead_none {t : Term} (h : isNe t = true) : typeHead? t = none := by
  cases t <;> first | rfl | cases h

theorem typeHead_canon {t : Term} {tag : TypeHeadTag} (h : typeHead? t = some tag) :
    isCanon t = true := by
  cases t <;> first | rfl | cases h

theorem parRed_canon {t t' : Term} (hp : ParRed t t') (h : isCanon t = true) :
    isCanon t' = true := by
  cases hp <;> first | rfl | cases h

theorem parSteps_canon {t t' : Term} (hs : ParSteps t t') (h : isCanon t = true) :
    isCanon t' = true := by
  induction hs with
  | refl _ => exact h
  | step hp _ ih => exact ih (parRed_canon hp h)

theorem isNe_to_isNf {t : Term} (h : isNe t = true) : isNf t = true := by
  induction t with
  | var _ => rfl
  | fixComp _ _ => exact h
  | app _ f _ ihf _ =>
      simp only [isNe, Bool.and_eq_true] at h
      have hnf := ihf h.1
      dsimp only [isNf]; rw [hnf, h.2]; cases f <;> first | rfl | cases h.1
  | letPair _ _ _ s _ _ ihs _ =>
      simp only [isNe, Bool.and_eq_true] at h
      have hnf := ihs h.1.2
      dsimp only [isNf]; rw [h.1.1, hnf, h.2]; cases s <;> first | rfl | cases h.1.2
  | eqElim _ _ _ _ _ p _ _ _ _ _ ihp =>
      simp only [isNe, Bool.and_eq_true] at h
      have hnf := ihp h.2
      dsimp only [isNf]; rw [h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, hnf]
      cases p <;> first | rfl | cases h.2
  | absurd _ _ _ ihe =>
      simp only [isNe, Bool.and_eq_true] at h
      dsimp only [isNf]; rw [h.1, ihe h.2]; rfl
  | unitElim _ u _ _ ihu _ =>
      simp only [isNe, Bool.and_eq_true] at h
      have hnf := ihu h.1.2
      dsimp only [isNf]; rw [h.1.1, hnf, h.2]; cases u <;> first | rfl | cases h.1.2
  | caseSum _ _ _ _ s _ _ _ _ _ ihs _ _ =>
      simp only [isNe, Bool.and_eq_true] at h
      have hnf := ihs h.1.1.2
      dsimp only [isNf]; rw [h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, hnf, h.1.2, h.2]
      cases s <;> first | rfl | cases h.1.1.2
  | indBox _ _ _ _ s _ _ _ ihs =>
      simp only [isNe, Bool.and_eq_true] at h
      have hnf := ihs h.2
      dsimp only [isNf]; rw [h.1.1.1, h.1.1.2, h.1.2, hnf]; cases s <;> first | rfl | cases h.2
  | outNu _ _ t _ iht =>
      simp only [isNe, Bool.and_eq_true] at h
      have hnf := iht h.2
      dsimp only [isNf]; rw [h.1, hnf]; cases t <;> first | rfl | cases h.2
  | indIBox _ _ _ _ _ _ s _ _ _ _ ihs =>
      simp only [isNe, Bool.and_eq_true] at h
      have hnf := ihs h.2
      dsimp only [isNf]; rw [h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, hnf]; cases s <;> first | rfl | cases h.2
  | isectBase m ihm | isectFiber m ihm =>
      have hnf := ihm h
      dsimp only [isNf]; rw [hnf]; cases m <;> first | rfl | cases h
  | bindComp _ m _ ihm _ =>
      simp only [isNe, Bool.and_eq_true] at h
      have hnf := ihm h.1
      dsimp only [isNf]; rw [hnf, h.2]; cases m <;> first | rfl | cases h.1
  | _ => cases h

theorem parRed_eq_of_isNf {t t' : Term} (hnf : isNf t = true) (h : ParRed t t') : t' = t := by
  induction h <;> simp_all [isNf]

theorem parSteps_eq_of_isNf {t t' : Term} (hnf : isNf t = true) (h : ParSteps t t') : t' = t := by
  induction h with
  | refl _ => rfl
  | step hp _ ih =>
      have heq := parRed_eq_of_isNf hnf hp
      subst heq
      exact ih hnf

theorem isNf_rename (ξ : Nat → Nat) {t : Term} (h : isNf t = true) : isNf (rename ξ t) = true := by
  induction t generalizing ξ with
  | app _ f _ ihf iha =>
      simp only [isNf, Bool.and_eq_true] at h
      simp only [rename, isNf, Bool.and_eq_true]
      refine ⟨⟨ihf ξ h.1.1, iha ξ h.1.2⟩, ?_⟩
      cases f <;> first | rfl | exact h.2
  | letPair _ _ _ s _ ihC ihs ihb =>
      simp only [isNf, Bool.and_eq_true] at h
      simp only [rename, isNf, Bool.and_eq_true]
      refine ⟨⟨⟨ihC _ h.1.1.1, ihs ξ h.1.1.2⟩, ihb _ h.1.2⟩, ?_⟩
      cases s <;> first | rfl | exact h.2
  | eqElim _ _ _ _ _ p ih1 ih2 ih3 ih4 ih5 ih6 =>
      simp only [isNf, Bool.and_eq_true] at h
      simp only [rename, isNf, Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨⟨ih1 ξ h.1.1.1.1.1.1, ih2 _ h.1.1.1.1.1.2⟩, ih3 ξ h.1.1.1.1.2⟩,
        ih4 ξ h.1.1.1.2⟩, ih5 ξ h.1.1.2⟩, ih6 ξ h.1.2⟩, ?_⟩
      cases p <;> first | rfl | exact h.2
  | unitElim _ u _ ih1 ih2 ih3 =>
      simp only [isNf, Bool.and_eq_true] at h
      simp only [rename, isNf, Bool.and_eq_true]
      refine ⟨⟨⟨ih1 _ h.1.1.1, ih2 ξ h.1.1.2⟩, ih3 ξ h.1.2⟩, ?_⟩
      cases u <;> first | rfl | exact h.2
  | caseSum _ _ _ _ s _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
      simp only [isNf, Bool.and_eq_true] at h
      simp only [rename, isNf, Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨⟨ih1 _ h.1.1.1.1.1.1, ih2 ξ h.1.1.1.1.1.2⟩, ih3 ξ h.1.1.1.1.2⟩,
        ih4 ξ h.1.1.1.2⟩, ih5 _ h.1.1.2⟩, ih6 _ h.1.2⟩, ?_⟩
      cases s <;> first | rfl | exact h.2
  | indBox _ _ _ _ s ih0 ih1 ih2 ih3 =>
      simp only [isNf, Bool.and_eq_true] at h
      simp only [rename, isNf, Bool.and_eq_true]
      refine ⟨⟨⟨⟨ih0 ξ h.1.1.1.1, ih1 _ h.1.1.1.2⟩, ih2 ξ h.1.1.2⟩, ih3 ξ h.1.2⟩, ?_⟩
      cases s <;> first | rfl | exact h.2
  | outNu _ _ t ih0 ih =>
      simp only [isNf, Bool.and_eq_true] at h
      simp only [rename, isNf, Bool.and_eq_true]
      refine ⟨⟨ih0 ξ h.1.1, ih ξ h.1.2⟩, ?_⟩
      cases t <;> first | rfl | exact h.2
  | indIBox _ _ _ _ _ _ s ih0 ih1 ih2 ih3 ih4 =>
      simp only [isNf, Bool.and_eq_true] at h
      simp only [rename, isNf, Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨ih0 ξ h.1.1.1.1.1, ih1 _ h.1.1.1.1.2⟩, ih2 ξ h.1.1.1.2⟩, ih3 ξ h.1.1.2⟩, ih4 ξ h.1.2⟩, ?_⟩
      cases s <;> first | rfl | exact h.2
  | isectBase m ih | isectFiber m ih =>
      simp only [isNf, Bool.and_eq_true] at h
      simp only [rename, isNf, Bool.and_eq_true]
      refine ⟨ih ξ h.1, ?_⟩
      cases m <;> first | rfl | exact h.2
  | bindComp _ m _ ih1 ih2 =>
      simp only [isNf, Bool.and_eq_true] at h
      simp only [rename, isNf, Bool.and_eq_true]
      refine ⟨⟨ih1 ξ h.1.1, ih2 _ h.1.2⟩, ?_⟩
      cases m <;> first | rfl | exact h.2
  | _ => simp_all [isNf, rename]

theorem isNe_rename (ξ : Nat → Nat) {t : Term} (h : isNe t = true) : isNe (rename ξ t) = true := by
  induction t generalizing ξ <;> simp_all [isNe, rename, isNf_rename]

/-! ## Weak normalization -/

/-- Weak normalization. -/
def WN (t : Term) : Prop := ∃ nf, ParSteps t nf ∧ isNf nf = true

/-- Weak normalization to a neutral. -/
def WNe (t : Term) : Prop := ∃ ne, ParSteps t ne ∧ isNe ne = true

theorem wn_iff_exists_cdIter_isNf (t : Term) : WN t ↔ ∃ k, isNf (cdIter k t) = true := by
  constructor
  · rintro ⟨nf, hps, hnf⟩
    obtain ⟨k, hk⟩ := parSteps_to_exists_cdIter hps
    have heq := parSteps_eq_of_isNf hnf hk
    exact ⟨k, heq ▸ hnf⟩
  · rintro ⟨k, hnf⟩
    exact ⟨cdIter k t, parSteps_cdIter k t, hnf⟩

/-- Normalizer extracting the unique `ParRed`-normal form from `WN t`. -/
def normalizeOfWN {t : Term} (h : WN t) : { nf : Term // ParSteps t nf ∧ isNf nf = true } :=
  let ⟨k, hk⟩ := findNat ((wn_iff_exists_cdIter_isNf t).mp h)
  ⟨cdIter k t, parSteps_cdIter k t, hk⟩

/-- Conversion of weakly normalizing terms is decidable. -/
def decidableConvOfWN {t₁ t₂ : Term} (h₁ : WN t₁) (h₂ : WN t₂) : Decidable (Conv t₁ t₂) :=
  let ⟨n₁, hp₁, hnf₁⟩ := normalizeOfWN h₁
  let ⟨n₂, hp₂, hnf₂⟩ := normalizeOfWN h₂
  if heq : n₁ = n₂ then
    isTrue (Conv.trans (parSteps_to_conv hp₁) (heq ▸ Conv.symm (parSteps_to_conv hp₂)))
  else
    isFalse fun hconv => by
      have hc : Conv n₁ n₂ :=
        Conv.trans (Conv.symm (parSteps_to_conv hp₁)) (Conv.trans hconv (parSteps_to_conv hp₂))
      obtain ⟨u, hu₁, hu₂⟩ := conv_confluence hc
      exact heq ((parSteps_eq_of_isNf hnf₁ hu₁).symm.trans (parSteps_eq_of_isNf hnf₂ hu₂))

theorem parSteps_single {t t' : Term} (h : ParRed t t') : ParSteps t t' :=
  ParSteps.step h (ParSteps.refl _)

theorem parSteps_map {f : Term → Term} (hf : ∀ {x y}, ParRed x y → ParRed (f x) (f y))
    {a b : Term} (h : ParSteps a b) : ParSteps (f a) (f b) := by
  induction h with
  | refl _ => exact ParSteps.refl _
  | step hp _ ih => exact ParSteps.step (hf hp) ih

theorem parSteps_rename (ξ : Nat → Nat) {a b : Term} (h : ParSteps a b) :
    ParSteps (rename ξ a) (rename ξ b) :=
  parSteps_map (fun hp => ParRed.rename ξ hp) h

theorem parSteps_subst0 {u u' t t' : Term} (hu : ParSteps u u') (ht : ParSteps t t') :
    ParSteps (subst0 u t) (subst0 u' t') :=
  ParSteps.trans
    (parSteps_map (f := fun x => subst0 x t) (fun hp => ParRed.subst0 hp (ParRed.refl _)) hu)
    (parSteps_map (f := fun x => subst0 u' x) (fun hp => ParRed.subst0 (ParRed.refl _) hp) ht)

theorem WNe.wn {t : Term} (h : WNe t) : WN t :=
  let ⟨n, hs, hn⟩ := h; ⟨n, hs, isNe_to_isNf hn⟩

theorem WN.back {t t' : Term} (hs : ParSteps t t') (h : WN t') : WN t :=
  let ⟨n, hs', hn⟩ := h; ⟨n, ParSteps.trans hs hs', hn⟩

theorem WNe.back {t t' : Term} (hs : ParSteps t t') (h : WNe t') : WNe t :=
  let ⟨n, hs', hn⟩ := h; ⟨n, ParSteps.trans hs hs', hn⟩

theorem WN.fwd {t t' : Term} (hs : ParSteps t t') (h : WN t) : WN t' := by
  obtain ⟨n, hs', hn⟩ := h
  obtain ⟨u, hu₁, hu₂⟩ := parSteps_confluence hs' hs
  have := parSteps_eq_of_isNf hn hu₁; subst this
  exact ⟨_, hu₂, hn⟩

theorem WNe.fwd {t t' : Term} (hs : ParSteps t t') (h : WNe t) : WNe t' := by
  obtain ⟨n, hs', hn⟩ := h
  obtain ⟨u, hu₁, hu₂⟩ := parSteps_confluence hs' hs
  have := parSteps_eq_of_isNf (isNe_to_isNf hn) hu₁; subst this
  exact ⟨_, hu₂, hn⟩

theorem WN.conv {t t' : Term} (hc : Conv t t') (h : WN t) : WN t' :=
  let ⟨_, h₁, h₂⟩ := conv_confluence hc; WN.back h₂ (WN.fwd h₁ h)

theorem WNe.conv {t t' : Term} (hc : Conv t t') (h : WNe t) : WNe t' :=
  let ⟨_, h₁, h₂⟩ := conv_confluence hc; WNe.back h₂ (WNe.fwd h₁ h)

theorem WN.rename (ξ : Nat → Nat) {t : Term} (h : WN t) : WN (rename ξ t) :=
  let ⟨_, hs, hn⟩ := h; ⟨_, parSteps_rename ξ hs, isNf_rename ξ hn⟩

theorem WNe.rename (ξ : Nat → Nat) {t : Term} (h : WNe t) : WNe (rename ξ t) :=
  let ⟨_, hs, hn⟩ := h; ⟨_, parSteps_rename ξ hs, isNe_rename ξ hn⟩

/-- A term reducing to a neutral never reduces to a canonical head. -/
theorem WNe.not_canon {t u : Term} (h : WNe t) (hs : ParSteps t u) (hc : isCanon u = true) :
    False := by
  obtain ⟨n, hs', hn⟩ := WNe.fwd hs h
  have := parSteps_canon hs' hc
  rw [isNe_not_canon hn] at this; cases this

theorem WNe.conv_not_canon {t u : Term} (h : WNe t) (hc : Conv t u) (hu : isCanon u = true) :
    False := by
  obtain ⟨w, h₁, h₂⟩ := conv_confluence hc
  exact WNe.not_canon h h₁ (parSteps_canon h₂ hu)

theorem wne_var (i : Nat) : WNe (.var i) := ⟨_, ParSteps.refl _, rfl⟩

/-- Convertible normal forms are equal. -/
theorem isNf_conv_eq {a b : Term} (ha : isNf a = true) (hb : isNf b = true) (h : Conv a b) :
    a = b := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence h
  exact (parSteps_eq_of_isNf ha h₁).symm.trans (parSteps_eq_of_isNf hb h₂)

end DisplayedSelf.Core.OpenNorm
