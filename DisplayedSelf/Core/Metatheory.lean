/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Weakening

/-!
# Quantitative Substitution & Type Regularity (`DisplayedSelf.Core.Metatheory`)

This module establishes the general QTT substitution theorem (`hasQTypeM_subst_aux`,
`qtt_substitution`, `qtt_subst0_zero`, `qtt_type_subst_zero`), displayed-algebra motive
well-formedness (`allPoly_wf`, `indBoxStepTy_wf`), and mode-uniform type regularity
(`qtt_type_regularity`), closing zero-grade type-leakage channels.
-/

namespace DisplayedSelf.Core

open DisplayedSelf.Core.Grades

theorem substAt_def (k : Nat) (a t : Term) :
    psubst (substAtSub k a) t = substAt k a t := rfl

private theorem mul_eq_zero_or {a b : Grade} (h : Grade.mul a b = .zero) :
    a = .zero ∨ b = .zero := by
  cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h

/-! ## Context Substitution & Reusable Substitution Combinators -/

/-- Substitutes `a` across each entry of a front context `Γ₁` above `A :: Γ₂`. -/
def substCtx (a : Term) : Ctx → Ctx
  | []     => []
  | T :: Δ => substAt Δ.length a T :: substCtx a Δ

@[simp] theorem substCtx_length (a : Term) (Δ : Ctx) : (substCtx a Δ).length = Δ.length := by
  induction Δ with
  | nil => rfl
  | cons _ Δ ih => simp [substCtx, ih]

theorem lookupCtx_substCtx_lt {Γ₁ Γ₂ : Ctx} {A A₀ a : Term} {i : Nat}
    (hi : i < Γ₁.length) (hlk : lookupCtx (Γ₁ ++ A :: Γ₂) i = some A₀) :
    lookupCtx (substCtx a Γ₁ ++ Γ₂) i = some (substAt (Γ₁.length - 1 - i) a A₀) := by
  induction Γ₁ generalizing i with
  | nil => simp at hi
  | cons T Δ ih =>
    cases i with
    | zero =>
      simp only [List.cons_append, lookupCtx, Option.some.injEq] at hlk
      subst hlk; simp [substCtx, lookupCtx]
    | succ i =>
      have hi' : i < Δ.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.cons_append, lookupCtx] at hlk
      have heq : (T :: Δ).length - 1 - (i + 1) = Δ.length - 1 - i := by
        simp only [List.length_cons]; omega
      rw [heq]; exact ih hi' hlk

theorem lookupCtx_substCtx_eq (Γ₁ Γ₂ : Ctx) (A : Term) :
    lookupCtx (Γ₁ ++ A :: Γ₂) Γ₁.length = some A := by
  induction Γ₁ with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem lookupCtx_substCtx_gt {Γ₁ Γ₂ : Ctx} {A a : Term} {i : Nat}
    (hi : Γ₁.length < i) :
    lookupCtx (substCtx a Γ₁ ++ Γ₂) (i - 1) = lookupCtx (Γ₁ ++ A :: Γ₂) i := by
  induction Γ₁ generalizing i with
  | nil => cases i with | zero => omega | succ _ => rfl
  | cons _ Δ ih =>
    cases i with
    | zero => simp at hi
    | succ j =>
      have hi' : Δ.length < j := Nat.lt_of_succ_lt_succ hi
      cases j with
      | zero => simp at hi'
      | succ _ => simpa [substCtx, lookupCtx] using ih hi'

theorem substAt_rename_lt {k i : Nat} (hi : i < k) (a A₀ : Term) :
    rename (· + (i + 1)) (substAt (k - 1 - i) a A₀) =
    substAt k a (rename (· + (i + 1)) A₀) := by
  simp only [substAt]
  rw [rename_psubst, psubst_rename]
  apply psubst_ext
  intro m
  simp only [substAtSub]
  by_cases hm : m < k - 1 - i
  · have hm' : m + (i + 1) < k := by omega
    simp [hm, hm', rename]
  · by_cases heq : m = k - 1 - i
    · subst heq
      have h1 : ¬ (k - 1 - i < k - 1 - i) := Nat.lt_irrefl _
      have heq2 : k - 1 - i + (i + 1) = k := by omega
      simp only [h1, heq2, Nat.lt_irrefl, ite_false, ite_true]
      rw [rename_rename]
      exact rename_ext a (fun j => by omega)
    · have hm' : ¬ (m + (i + 1) < k) := by omega
      have heq' : ¬ (m + (i + 1) = k) := by omega
      simp only [hm, heq, hm', heq', ite_false, rename]
      exact congrArg Term.var (by omega)

theorem substAt_rename_eq (k : Nat) (a A : Term) :
    rename (· + k) A = substAt k a (rename (· + (k + 1)) A) := by
  simp only [substAt]
  rw [psubst_rename, rename_eq_psubst]
  apply psubst_ext
  intro m
  have h1 : ¬ (m + (k + 1) < k) := by omega
  have h2 : ¬ (m + (k + 1) = k) := by omega
  simp only [substAtSub, h1, h2, ite_false]
  exact congrArg Term.var (by omega)

theorem substAt_rename_gt {k i : Nat} (hi : k < i) (a A₀ : Term) :
    rename (· + i) A₀ = substAt k a (rename (· + (i + 1)) A₀) := by
  simp only [substAt]
  rw [psubst_rename, rename_eq_psubst]
  apply psubst_ext
  intro m
  have h1 : ¬ (m + (i + 1) < k) := by omega
  have h2 : ¬ (m + (i + 1) = k) := by omega
  simp only [substAtSub, h1, h2, ite_false]
  exact congrArg Term.var (by omega)

theorem substAt_rename_one (k : Nat) (a B : Term) :
    substAt (k + 1) a (rename (· + 1) B) = rename (· + 1) (substAt k a B) := by
  simp only [substAt]
  rw [psubst_rename, rename_psubst]
  apply psubst_ext
  intro m
  exact (liftSub_substAtSub k a (m + 1)).symm

theorem substAt_liftSub (k : Nat) (a t : Term) :
    psubst (liftSub (substAtSub k a)) t = substAt (k + 1) a t :=
  psubst_ext t (liftSub_substAtSub k a)

theorem substAt_liftSub2 (k : Nat) (a t : Term) :
    psubst (liftSub (liftSub (substAtSub k a))) t = substAt (k + 2) a t :=
  psubst_ext t (fun i =>
    (liftSub_ext (liftSub_substAtSub k a) i).trans (liftSub_substAtSub (k + 1) a i))

theorem substAt_pairMotive (k : Nat) (q : Grade) (a A B C : Term) :
    substAt (k + 2) a (pairMotive q A B C) =
    pairMotive q (substAt k a A) (substAt (k + 1) a B) (substAt (k + 1) a C) := by
  simp only [pairMotive, substAt]
  rw [psubst_psubst, psubst_psubst]
  apply psubst_ext
  intro m
  cases m with
  | zero =>
    have hv1 : substAtSub (k + 2) a 1 = .var 1 := by simp [substAtSub]
    have hv0 : substAtSub (k + 2) a 0 = .var 0 := by simp [substAtSub]
    have hs0 : substAtSub (k + 1) a 0 = .var 0 := by simp [substAtSub]
    have hA : psubst (substAtSub (k + 2) a) (rename (· + 2) A) =
        rename (· + 2) (psubst (substAtSub k a) A) := by
      rw [psubst_rename, rename_psubst]
      apply psubst_ext; intro j
      have hstep1 := (liftSub_substAtSub k a (j + 1)).symm
      have hstep2 := (liftSub_substAtSub (k + 1) a (j + 2)).symm
      simp only [liftSub] at hstep1 hstep2
      rw [hstep2, hstep1, rename_rename]
    have hB : psubst (liftSub (substAtSub (k + 2) a)) (rename (liftRen (· + 2)) B) =
        rename (liftRen (· + 2)) (psubst (substAtSub (k + 1) a) B) := by
      rw [psubst_rename, rename_psubst]
      apply psubst_ext; intro j
      cases j with
      | zero => rfl
      | succ j =>
        simp only [liftRen, liftSub]
        by_cases hj : j < k
        · have hj1 : j + 1 < k + 1 := by omega
          have hj2 : j + 2 < k + 2 := by omega
          simp [substAtSub, hj1, hj2, rename, liftRen]
        · by_cases heq : j = k
          · subst heq
            have hn1 : ¬ (j + 1 < j + 1) := Nat.lt_irrefl _
            have hn2 : ¬ (j + 2 < j + 2) := Nat.lt_irrefl _
            simp only [substAtSub, hn1, hn2, ite_false, ite_true]
            rw [rename_rename, rename_rename]
            apply rename_ext; intro n
            have hsh : n + (j + 1) = (n + j) + 1 := by omega
            rw [hsh]; simp only [liftRen]; omega
          · have hn1 : ¬ (j + 1 < k + 1) := by omega
            have hne1 : ¬ (j + 1 = k + 1) := by omega
            have hn2 : ¬ (j + 2 < k + 2) := by omega
            have hne2 : ¬ (j + 2 = k + 2) := by omega
            simp only [substAtSub, hn1, hne1, hn2, hne2, ite_false, rename]
            have hd2 : j + 2 - 1 = j + 1 := by omega
            have hd1 : j + 1 - 1 = (j - 1) + 1 := by omega
            rw [hd2, hd1]; simp only [liftRen]
            exact congrArg Term.var (by omega)
    simp only [consSub, psubst, hv1, hv0, hs0, hA, hB]
  | succ j =>
    simp only [consSub, psubst]
    by_cases hj : j < k
    · have hj1 : j + 1 < k + 1 := by omega
      have hj2 : j + 2 < k + 2 := by omega
      simp only [substAtSub, hj1, hj2, ite_true, psubst, consSub]
    · by_cases heq : j = k
      · subst heq
        have hn1 : ¬ (j + 1 < j + 1) := Nat.lt_irrefl _
        have hn2 : ¬ (j + 2 < j + 2) := Nat.lt_irrefl _
        simp only [substAtSub, hn1, hn2, ite_false, ite_true]
        rw [psubst_rename, rename_eq_psubst]
        apply psubst_ext; intro n
        have hshift : n + (j + 1) = (n + j) + 1 := by omega
        rw [hshift]; simp only [consSub]
        exact congrArg Term.var (by omega)
      · have hn1 : ¬ (j + 1 < k + 1) := by omega
        have hne1 : ¬ (j + 1 = k + 1) := by omega
        have hn2 : ¬ (j + 2 < k + 2) := by omega
        have hne2 : ¬ (j + 2 = k + 2) := by omega
        simp only [substAtSub, hn1, hne1, hn2, hne2, ite_false, psubst]
        have hidx1 : j + 1 - 1 = (j - 1) + 1 := by omega
        have hidx2 : j + 2 - 1 = (j - 1) + 2 := by omega
        rw [hidx1, hidx2]; rfl

theorem substAt_inlMotive (k : Nat) (a A B C : Term) :
    substAt (k + 1) a (inlMotive A B C) =
    inlMotive (substAt k a A) (substAt k a B) (substAt (k + 1) a C) := by
  simp only [inlMotive, substAt]
  rw [psubst_psubst, psubst_psubst]
  apply psubst_ext; intro m
  cases m with
  | zero =>
    have hv0 : substAtSub (k + 1) a 0 = .var 0 := by simp [substAtSub]
    dsimp only [consSub, psubst]
    simp only [hv0, substAt_def]
    rw [substAt_rename_one k a A, substAt_rename_one k a B]; rfl
  | succ j =>
    simp only [consSub, psubst]
    by_cases hj : j < k
    · have hj1 : j + 1 < k + 1 := by omega
      simp [substAtSub, hj1, psubst, consSub]
    · by_cases heq : j = k
      · subst heq
        have hn1 : ¬ (j + 1 < j + 1) := Nat.lt_irrefl _
        simp only [substAtSub, hn1, ite_false, ite_true]
        rw [psubst_rename, rename_eq_psubst]
        apply psubst_ext; intro n
        have hshift : n + (j + 1) = (n + j) + 1 := by omega
        rw [hshift]; rfl
      · have hn1 : ¬ (j + 1 < k + 1) := by omega
        have hne1 : ¬ (j + 1 = k + 1) := by omega
        simp only [substAtSub, hn1, hne1, ite_false, psubst]
        have hidx1 : j + 1 - 1 = (j - 1) + 1 := by omega
        rw [hidx1]; rfl

theorem substAt_inrMotive (k : Nat) (a A B C : Term) :
    substAt (k + 1) a (inrMotive A B C) =
    inrMotive (substAt k a A) (substAt k a B) (substAt (k + 1) a C) := by
  simp only [inrMotive, substAt]
  rw [psubst_psubst, psubst_psubst]
  apply psubst_ext; intro m
  cases m with
  | zero =>
    have hv0 : substAtSub (k + 1) a 0 = .var 0 := by simp [substAtSub]
    dsimp only [consSub, psubst]
    simp only [hv0, substAt_def]
    rw [substAt_rename_one k a A, substAt_rename_one k a B]; rfl
  | succ j =>
    simp only [consSub, psubst]
    by_cases hj : j < k
    · have hj1 : j + 1 < k + 1 := by omega
      simp [substAtSub, hj1, psubst, consSub]
    · by_cases heq : j = k
      · subst heq
        have hn1 : ¬ (j + 1 < j + 1) := Nat.lt_irrefl _
        simp only [substAtSub, hn1, ite_false, ite_true]
        rw [psubst_rename, rename_eq_psubst]
        apply psubst_ext; intro n
        have hshift : n + (j + 1) = (n + j) + 1 := by omega
        rw [hshift]; rfl
      · have hn1 : ¬ (j + 1 < k + 1) := by omega
        have hne1 : ¬ (j + 1 = k + 1) := by omega
        simp only [substAtSub, hn1, hne1, ite_false, psubst]
        have hidx1 : j + 1 - 1 = (j - 1) + 1 := by omega
        rw [hidx1]; rfl

theorem usage_subst_comb_right (p q_α q_β : Grade) {α₂ β₂ γ_a : Usage}
    (hα : α₂.length = γ_a.length) (hβ : β₂.length = γ_a.length) :
    addVec (addVec α₂ (scaleVec q_α γ_a)) (scaleVec p (addVec β₂ (scaleVec q_β γ_a))) =
    addVec (addVec α₂ (scaleVec p β₂)) (scaleVec (Grade.add q_α (Grade.mul p q_β)) γ_a) := by
  induction γ_a generalizing α₂ β₂ with
  | nil => cases α₂ <;> cases β₂ <;> first | rfl | cases hα | cases hβ
  | cons g gs ih =>
    cases α₂ with
    | nil => cases hα
    | cons a as =>
      cases β₂ with
      | nil => cases hβ
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hα hβ
        simp only [scaleVec, addVec]
        have hhead : Grade.add (Grade.add a (Grade.mul q_α g))
            (Grade.mul p (Grade.add b (Grade.mul q_β g))) =
            Grade.add (Grade.add a (Grade.mul p b))
              (Grade.mul (Grade.add q_α (Grade.mul p q_β)) g) := by
          cases p <;> cases q_α <;> cases q_β <;> cases a <;> cases b <;> cases g <;> rfl
        rw [hhead, ih hα hβ]

theorem usage_subst_comb_left (p q_α q_β : Grade) {α₂ β₂ γ_a : Usage}
    (hα : α₂.length = γ_a.length) (hβ : β₂.length = γ_a.length) :
    addVec (scaleVec p (addVec α₂ (scaleVec q_α γ_a))) (addVec β₂ (scaleVec q_β γ_a)) =
    addVec (addVec (scaleVec p α₂) β₂) (scaleVec (Grade.add (Grade.mul p q_α) q_β) γ_a) := by
  induction γ_a generalizing α₂ β₂ with
  | nil => cases α₂ <;> cases β₂ <;> first | rfl | cases hα | cases hβ
  | cons g gs ih =>
    cases α₂ with
    | nil => cases hα
    | cons a as =>
      cases β₂ with
      | nil => cases hβ
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hα hβ
        simp only [scaleVec, addVec]
        have hhead : Grade.add (Grade.mul p (Grade.add a (Grade.mul q_α g)))
            (Grade.add b (Grade.mul q_β g)) =
            Grade.add (Grade.add (Grade.mul p a) b)
              (Grade.mul (Grade.add (Grade.mul p q_α) q_β) g) := by
          cases p <;> cases q_α <;> cases q_β <;> cases a <;> cases b <;> cases g <;> rfl
        rw [hhead, ih hα hβ]

theorem zero_subst_tail {n₂ : Nat} {γ_a : Usage} (h : γ_a.length = n₂) :
    addVec (zeroVec n₂) (scaleVec .zero γ_a) = zeroVec n₂ := by
  subst h; rw [scaleVec_zero, addVec_zeroVec]

/-- Splits a usage vector of length `(Γ₁ ++ A :: Γ₂).length` into `δ₁ ++ q_δ :: δ₂`. -/
private theorem splitSubstAt {Γ₁ Γ₂ : Ctx} {A : Term} {δ : Usage}
    (h : δ.length = (Γ₁ ++ A :: Γ₂).length) :
    ∃ δ₁ q_δ δ₂, δ = δ₁ ++ q_δ :: δ₂ ∧ δ₁.length = Γ₁.length ∧ δ₂.length = Γ₂.length := by
  have h' : δ.length = Γ₁.length + (Γ₂.length + 1) := by
    rw [List.length_append, List.length_cons] at h
    exact h
  obtain ⟨δ₁, rest, rfl, h₁, hr⟩ := splitUsageAt h'
  cases rest with
  | nil =>
    rw [List.length_nil] at hr
    exact Nat.noConfusion hr
  | cons q_δ δ₂ =>
    rw [List.length_cons] at hr
    exact ⟨δ₁, q_δ, δ₂, rfl, h₁, Nat.succ.inj hr⟩

/-- Reusable combinator resolving `zeroVec` splits across substitution. -/
private theorem zeroVec_subst_eq (Γ₁ Γ₂ : Ctx) (A a : Term) {γ₁ γ₂ γ_a : Usage} {q_x : Grade}
    (hγ : zeroVec (Γ₁ ++ A :: Γ₂).length = γ₁ ++ q_x :: γ₂)
    (hlen₁ : γ₁.length = Γ₁.length) (hlen_a : γ_a.length = Γ₂.length) :
    γ₁ ++ addVec γ₂ (scaleVec q_x γ_a) = zeroVec (substCtx a Γ₁ ++ Γ₂).length := by
  have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
    simp [zeroVec_append, zeroVec]
  obtain ⟨rfl, htail⟩ := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hz0.symm.trans hγ)
  simp only [List.cons.injEq] at htail
  rcases htail with ⟨rfl, rfl⟩
  rw [zero_subst_tail hlen_a]
  simp [zeroVec_append]

private theorem ihZeroSub0 {Γ₁ Γ₂ : Ctx} {γ_a : Usage} {A a t T : Term}
    (hlen_a : γ_a.length = Γ₂.length) (ha₀ : HasZeroType Γ₂ a A)
    (ih : ∀ (Δ₁ Δ₂ : Ctx) (δ₁ δ₂ δ_a : Usage) (q : Grade) (Dom v : Term),
      Γ₁ ++ A :: Γ₂ = Δ₁ ++ Dom :: Δ₂ →
      zeroVec (Γ₁ ++ A :: Γ₂).length = δ₁ ++ q :: δ₂ →
      δ₁.length = Δ₁.length →
      δ_a.length = Δ₂.length →
      HasZeroType Δ₂ v Dom →
      (q ≠ .zero → HasQTypeM .one Δ₂ δ_a v Dom) →
      HasQTypeM .zero (substCtx v Δ₁ ++ Δ₂) (δ₁ ++ addVec δ₂ (scaleVec q δ_a))
        (substAt Δ₁.length v t) (substAt Δ₁.length v T)) :
    HasQTypeM .zero (substCtx a Γ₁ ++ Γ₂) (zeroVec (substCtx a Γ₁ ++ Γ₂).length)
      (substAt Γ₁.length a t) (substAt Γ₁.length a T) := by
  have h := ih Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
    (by simp [zeroVec_append, zeroVec]) (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
  rw [zero_subst_tail hlen_a] at h
  simpa [zeroVec_append] using h

private theorem ihZeroSub1 {Γ₁ Γ₂ : Ctx} {γ_a : Usage} {X A a t T : Term}
    (hlen_a : γ_a.length = Γ₂.length) (ha₀ : HasZeroType Γ₂ a A)
    (ih : ∀ (Δ₁ Δ₂ : Ctx) (δ₁ δ₂ δ_a : Usage) (q : Grade) (Dom v : Term),
      X :: (Γ₁ ++ A :: Γ₂) = Δ₁ ++ Dom :: Δ₂ →
      .zero :: zeroVec (Γ₁ ++ A :: Γ₂).length = δ₁ ++ q :: δ₂ →
      δ₁.length = Δ₁.length →
      δ_a.length = Δ₂.length →
      HasZeroType Δ₂ v Dom →
      (q ≠ .zero → HasQTypeM .one Δ₂ δ_a v Dom) →
      HasQTypeM .zero (substCtx v Δ₁ ++ Δ₂) (δ₁ ++ addVec δ₂ (scaleVec q δ_a))
        (substAt Δ₁.length v t) (substAt Δ₁.length v T)) :
    HasQTypeM .zero (substAt Γ₁.length a X :: substCtx a Γ₁ ++ Γ₂)
      (.zero :: zeroVec (substCtx a Γ₁ ++ Γ₂).length)
      (substAt (Γ₁.length + 1) a t) (substAt (Γ₁.length + 1) a T) := by
  have h := ih (X :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
    (by simp [zeroVec_append, zeroVec]) (by simp) hlen_a ha₀ (fun h => absurd rfl h)
  rw [zero_subst_tail hlen_a] at h
  simpa [substCtx, zeroVec_append] using h

private theorem ihZeroSub2 {Γ₁ Γ₂ : Ctx} {γ_a : Usage} {X Y A a t T : Term}
    (hlen_a : γ_a.length = Γ₂.length) (ha₀ : HasZeroType Γ₂ a A)
    (ih : ∀ (Δ₁ Δ₂ : Ctx) (δ₁ δ₂ δ_a : Usage) (q : Grade) (Dom v : Term),
      Y :: X :: (Γ₁ ++ A :: Γ₂) = Δ₁ ++ Dom :: Δ₂ →
      .zero :: .zero :: zeroVec (Γ₁ ++ A :: Γ₂).length = δ₁ ++ q :: δ₂ →
      δ₁.length = Δ₁.length →
      δ_a.length = Δ₂.length →
      HasZeroType Δ₂ v Dom →
      (q ≠ .zero → HasQTypeM .one Δ₂ δ_a v Dom) →
      HasQTypeM .zero (substCtx v Δ₁ ++ Δ₂) (δ₁ ++ addVec δ₂ (scaleVec q δ_a))
        (substAt Δ₁.length v t) (substAt Δ₁.length v T)) :
    HasQTypeM .zero (substAt (Γ₁.length + 1) a Y :: substAt Γ₁.length a X :: substCtx a Γ₁ ++ Γ₂)
      (.zero :: .zero :: zeroVec (substCtx a Γ₁ ++ Γ₂).length)
      (substAt (Γ₁.length + 2) a t) (substAt (Γ₁.length + 2) a T) := by
  have h := ih (Y :: X :: Γ₁) Γ₂ (.zero :: .zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
    (by simp [zeroVec_append, zeroVec]) (by simp) hlen_a ha₀ (fun h => absurd rfl h)
  rw [zero_subst_tail hlen_a] at h
  simpa [substCtx, zeroVec_append] using h

/-! ## QTT Substitution Theorem (`hasQTypeM_subst_aux`) -/

theorem hasQTypeM_subst_aux {σ : Mode} {Γ : Ctx} {γ : Usage} {t B : Term}
    (ht : HasQTypeM σ Γ γ t B) :
    ∀ (Γ₁ Γ₂ : Ctx) (γ₁ γ₂ γ_a : Usage) (q_x : Grade) (A a : Term),
      Γ = Γ₁ ++ A :: Γ₂ →
      γ = γ₁ ++ q_x :: γ₂ →
      γ₁.length = Γ₁.length →
      γ_a.length = Γ₂.length →
      HasZeroType Γ₂ a A →
      (q_x ≠ .zero → HasQTypeM .one Γ₂ γ_a a A) →
      HasQTypeM σ (substCtx a Γ₁ ++ Γ₂)
        (γ₁ ++ addVec γ₂ (scaleVec q_x γ_a))
        (substAt Γ₁.length a t) (substAt Γ₁.length a B) := by
  induction ht with
  | @var σ' _ idx A₀ _ hlk _ ihA =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ
    have hlen_out : (substCtx a Γ₁ ++ Γ₂).length = Γ₁.length + Γ₂.length := by simp
    have hA_sub := ihZeroSub0 hlen_a ha₀ ihA
    by_cases hlt : idx < Γ₁.length
    · have hu : unitVec (Γ₁ ++ A :: Γ₂).length idx σ'.toGrade =
          unitVec Γ₁.length idx σ'.toGrade ++ .zero :: zeroVec Γ₂.length := by
        rw [List.length_append, List.length_cons]; exact unitVec_insert_lt hlt σ'.toGrade
      obtain ⟨rfl, htail⟩ := append_inj_exact ((unitVec_length _ _ _).trans hlen₁.symm) (hu.symm.trans hγ)
      simp only [List.cons.injEq] at htail; rcases htail with ⟨rfl, rfl⟩
      have hlk' := lookupCtx_substCtx_lt (a := a) hlt hlk
      have hvar : substAt Γ₁.length a (.var idx) = .var idx := by
        simp [substAt, psubst, substAtSub, hlt]
      rw [hvar, zero_subst_tail hlen_a, ← substAt_rename_lt hlt a A₀]
      rw [← substAt_rename_lt hlt a A₀] at hA_sub
      have huv : unitVec Γ₁.length idx σ'.toGrade ++ zeroVec Γ₂.length =
          unitVec (substCtx a Γ₁ ++ Γ₂).length idx σ'.toGrade := by
        rw [hlen_out]; exact (unitVec_append_lt hlt σ'.toGrade).symm
      rw [huv]; exact HasQTypeM.var hlk' hA_sub
    · by_cases heq : idx = Γ₁.length
      · subst heq
        have hu : unitVec (Γ₁ ++ A :: Γ₂).length Γ₁.length σ'.toGrade =
            zeroVec Γ₁.length ++ σ'.toGrade :: zeroVec Γ₂.length := by
          rw [List.length_append, List.length_cons,
            unitVec_append_ge (Nat.le_refl Γ₁.length) σ'.toGrade, Nat.sub_self]; rfl
        obtain ⟨rfl, htail⟩ := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hu.symm.trans hγ)
        simp only [List.cons.injEq] at htail; rcases htail with ⟨rfl, rfl⟩
        have hlkA := lookupCtx_substCtx_eq Γ₁ Γ₂ A
        rw [hlkA] at hlk; injection hlk with hAeq; subst hAeq
        have hvar : substAt Γ₁.length a (.var Γ₁.length) = rename (· + Γ₁.length) a := by
          simp [substAt, psubst, substAtSub]
        rw [hvar, ← substAt_rename_eq Γ₁.length a A]
        cases σ' with
        | zero =>
          have hw := hasQTypeM_weaken_prefix (substCtx a Γ₁) ha₀
          simp only [substCtx_length] at hw
          dsimp only [Mode.toGrade]
          rw [zero_subst_tail hlen_a]; exact hw
        | one =>
          have hw := hasQTypeM_weaken_prefix (substCtx a Γ₁) (ha₁ (by decide))
          simp only [substCtx_length] at hw
          have hvec : addVec (zeroVec Γ₂.length) (scaleVec Mode.one.toGrade γ_a) = γ_a := by
            simp [Mode.toGrade, ← hlen_a, zero_addVec]
          rw [hvec]; exact hw
      · have hgt : Γ₁.length < idx := by omega
        have hge1 : Γ₁.length ≤ idx - 1 := by omega
        have hidx : (idx - 1) + 1 = idx := by omega
        have hu : unitVec (Γ₁ ++ A :: Γ₂).length idx σ'.toGrade =
            zeroVec Γ₁.length ++ .zero :: unitVec Γ₂.length (idx - 1 - Γ₁.length) σ'.toGrade := by
          rw [List.length_append, List.length_cons, ← hidx]
          exact unitVec_insert_ge hge1 σ'.toGrade
        obtain ⟨rfl, htail⟩ := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hu.symm.trans hγ)
        simp only [List.cons.injEq] at htail; rcases htail with ⟨rfl, rfl⟩
        have hlk' : lookupCtx (substCtx a Γ₁ ++ Γ₂) (idx - 1) = some A₀ :=
          (lookupCtx_substCtx_gt (A := A) (a := a) hgt).trans hlk
        have hvar : substAt Γ₁.length a (.var idx) = .var (idx - 1) := by
          simp [substAt, psubst, substAtSub, hlt, heq]
        have hren : rename (· + ((idx - 1) + 1)) A₀ = substAt Γ₁.length a (rename (· + (idx + 1)) A₀) := by
          rw [hidx]; exact substAt_rename_gt hgt a A₀
        rw [hvar, ← hren]
        rw [← hren] at hA_sub
        have htail_vec : addVec (unitVec Γ₂.length (idx - 1 - Γ₁.length) σ'.toGrade)
            (scaleVec .zero γ_a) = unitVec Γ₂.length (idx - 1 - Γ₁.length) σ'.toGrade := by
          rw [scaleVec_zero, hlen_a]
          have hlen_u : Γ₂.length = (unitVec Γ₂.length (idx - 1 - Γ₁.length) σ'.toGrade).length :=
            (unitVec_length _ _ _).symm
          conv => lhs; arg 2; rw [hlen_u]
          exact addVec_zero
        rw [htail_vec]
        have huv : zeroVec Γ₁.length ++ unitVec Γ₂.length (idx - 1 - Γ₁.length) σ'.toGrade =
            unitVec (substCtx a Γ₁ ++ Γ₂).length (idx - 1) σ'.toGrade := by
          rw [hlen_out]; exact (unitVec_append_ge hge1 σ'.toGrade).symm
        rw [huv]; exact HasQTypeM.var hlk' hA_sub
  | univ l =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a _ _; subst hΓ
    rw [zeroVec_subst_eq Γ₁ Γ₂ A a hγ hlen₁ hlen_a]; exact HasQTypeM.univ l
  | pi _ _ ihA ihB =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ _; subst hΓ
    rw [zeroVec_subst_eq Γ₁ Γ₂ A a hγ hlen₁ hlen_a]
    dsimp only [substAt, psubst]
    simp only [substAt_liftSub, substAt_def]
    exact HasQTypeM.pi (ihZeroSub0 hlen_a ha₀ ihA) (ihZeroSub1 hlen_a ha₀ ihB)
  | @lam σ' _ _ q Dom _ _ _ _ _ _ _ ihDom ihCod ihbody =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ; subst hγ
    have hbody' := ihbody (Dom :: Γ₁) Γ₂ (Grade.mul σ'.toGrade q :: γ₁) γ₂ γ_a q_x A a
      rfl rfl (congrArg Nat.succ hlen₁) hlen_a ha₀ ha₁
    dsimp only [substCtx, List.cons_append, List.length_cons, substAt, psubst] at hbody' ⊢
    simp only [substAt_liftSub, substAt_def] at hbody' ⊢
    exact HasQTypeM.lam (ihZeroSub0 hlen_a ha₀ ihDom) (ihZeroSub1 hlen_a ha₀ ihCod) hbody'
  | @app σ' _ _ _ q Dom _ _ a_tm hf ha ihf iha =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ
    obtain ⟨α₁, q_α, α₂, rfl, hα₁, hα₂⟩ := splitSubstAt (hasQTypeM_length hf)
    obtain ⟨β₁, q_β, β₂, rfl, hβ₁, hβ₂⟩ := splitSubstAt (hasQTypeM_length ha)
    let p := Grade.mul σ'.toGrade q
    have happ : addVec (α₁ ++ q_α :: α₂) (scaleVec p (β₁ ++ q_β :: β₂)) =
        addVec α₁ (scaleVec p β₁) ++
          Grade.add q_α (Grade.mul p q_β) :: addVec α₂ (scaleVec p β₂) := by
      rw [scaleVec_append, addVec_append (hα₁.trans (by simp [hβ₁]))]; rfl
    obtain ⟨rfl, htail⟩ := append_inj_exact
      ((addVec_length (hα₁.trans (by simp [hβ₁]))).trans (hα₁.trans hlen₁.symm))
      (happ.symm.trans hγ)
    simp only [List.cons.injEq] at htail; rcases htail with ⟨rfl, rfl⟩
    have hf' := ihf Γ₁ Γ₂ α₁ α₂ γ_a q_α A a rfl rfl hα₁ hlen_a ha₀
      (fun hnz => ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).1))
    dsimp only [substAt, psubst] at hf'
    simp only [substAt_liftSub, substAt_def] at hf'
    have ha_arg : HasQTypeM (σ'.mul (Mode.ofGrade q)) (substCtx a Γ₁ ++ Γ₂)
        (β₁ ++ addVec β₂ (scaleVec q_β γ_a)) (substAt Γ₁.length a a_tm) (substAt Γ₁.length a Dom) := by
      by_cases hpz : p = .zero
      · have hmode0 : σ'.mul (Mode.ofGrade q) = .zero := by
          cases σ' <;> cases q <;> first | rfl | simp [p, Mode.toGrade, Grade.mul] at hpz
        have hbz := zero_mode_usage (hmode0 ▸ ha)
        obtain ⟨rfl, hbt⟩ := append_inj_exact ((zeroVec_length _).trans hβ₁.symm)
          ((by simp [zeroVec_append, zeroVec] :
            zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length).symm.trans hbz.symm)
        simp only [List.cons.injEq] at hbt; rcases hbt with ⟨rfl, rfl⟩
        exact iha Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl rfl
          (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
      · exact iha Γ₁ Γ₂ β₁ β₂ γ_a q_β A a rfl rfl hβ₁ hlen_a ha₀
          (fun hnz => ha₁ (fun hz => by
            have hmul0 := (Grade.add_eq_zero_iff.mp hz).2
            rcases mul_eq_zero_or hmul0 with hp0 | hqb0
            · exact hpz hp0
            · exact hnz hqb0))
    have hres := HasQTypeM.app hf' ha_arg
    have hcomb : addVec (α₁ ++ addVec α₂ (scaleVec q_α γ_a))
        (scaleVec p (β₁ ++ addVec β₂ (scaleVec q_β γ_a))) =
        addVec α₁ (scaleVec p β₁) ++
          addVec (addVec α₂ (scaleVec p β₂)) (scaleVec (Grade.add q_α (Grade.mul p q_β)) γ_a) := by
      rw [scaleVec_append, addVec_append (hα₁.trans (by simp [hβ₁])),
        usage_subst_comb_right p q_α q_β (hα₂.trans hlen_a.symm) (hβ₂.trans hlen_a.symm)]
    rw [hcomb] at hres
    rw [substAt_subst0_comm]
    exact hres
  | sigma _ _ ihA ihB =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ _; subst hΓ
    rw [zeroVec_subst_eq Γ₁ Γ₂ A a hγ hlen₁ hlen_a]
    dsimp only [substAt, psubst]
    simp only [substAt_liftSub, substAt_def]
    exact HasQTypeM.sigma (ihZeroSub0 hlen_a ha₀ ihA) (ihZeroSub1 hlen_a ha₀ ihB)
  | @pair σ' _ _ _ q Dom _ a_tm _ _ _ _ _ ha hb ihA ihB iha ihb =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ
    obtain ⟨α₁, q_α, α₂, rfl, hα₁, hα₂⟩ := splitSubstAt (hasQTypeM_length ha)
    obtain ⟨β₁, q_β, β₂, rfl, hβ₁, hβ₂⟩ := splitSubstAt (hasQTypeM_length hb)
    let p := Grade.mul σ'.toGrade q
    have happ : addVec (scaleVec p (α₁ ++ q_α :: α₂)) (β₁ ++ q_β :: β₂) =
        addVec (scaleVec p α₁) β₁ ++
          Grade.add (Grade.mul p q_α) q_β :: addVec (scaleVec p α₂) β₂ := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]; rfl
    obtain ⟨rfl, htail⟩ := append_inj_exact
      ((addVec_length (by simp [hα₁, hβ₁])).trans ((scaleVec_length _ _).trans (hα₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    simp only [List.cons.injEq] at htail; rcases htail with ⟨rfl, rfl⟩
    have ha_fst : HasQTypeM (σ'.mul (Mode.ofGrade q)) (substCtx a Γ₁ ++ Γ₂)
        (α₁ ++ addVec α₂ (scaleVec q_α γ_a)) (substAt Γ₁.length a a_tm) (substAt Γ₁.length a Dom) := by
      by_cases hpz : p = .zero
      · have hmode0 : σ'.mul (Mode.ofGrade q) = .zero := by
          cases σ' <;> cases q <;> first | rfl | simp [p, Mode.toGrade, Grade.mul] at hpz
        have haz := zero_mode_usage (hmode0 ▸ ha)
        obtain ⟨rfl, hat⟩ := append_inj_exact ((zeroVec_length _).trans hα₁.symm)
          ((by simp [zeroVec_append, zeroVec] :
            zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length).symm.trans haz.symm)
        simp only [List.cons.injEq] at hat; rcases hat with ⟨rfl, rfl⟩
        exact iha Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl rfl
          (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
      · exact iha Γ₁ Γ₂ α₁ α₂ γ_a q_α A a rfl rfl hα₁ hlen_a ha₀
          (fun hnz => ha₁ (fun hz => by
            have hmul0 := (Grade.add_eq_zero_iff.mp hz).1
            rcases mul_eq_zero_or hmul0 with hp0 | hqa0
            · exact hpz hp0
            · exact hnz hqa0))
    have hb' := ihb Γ₁ Γ₂ β₁ β₂ γ_a q_β A a rfl rfl hβ₁ hlen_a ha₀
      (fun hnz => ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).2))
    rw [substAt_subst0_comm] at hb'
    have hcomb : addVec (scaleVec p (α₁ ++ addVec α₂ (scaleVec q_α γ_a)))
        (β₁ ++ addVec β₂ (scaleVec q_β γ_a)) =
        addVec (scaleVec p α₁) β₁ ++
          addVec (addVec (scaleVec p α₂) β₂) (scaleVec (Grade.add (Grade.mul p q_α) q_β) γ_a) := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁]),
        usage_subst_comb_left p q_α q_β (hα₂.trans hlen_a.symm) (hβ₂.trans hlen_a.symm)]
    rw [← hcomb]
    dsimp only [substAt, psubst]
    simp only [substAt_liftSub, substAt_def]
    exact HasQTypeM.pair (ihZeroSub0 hlen_a ha₀ ihA) (ihZeroSub1 hlen_a ha₀ ihB) ha_fst hb'
  | @letPair σ' _ _ _ q r Dom Cod C scrut _ _ _ _ hr _ _ _ hs hbody ihDom ihCod ihC ihs ihb =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ
    obtain ⟨α₁, q_α, α₂, rfl, hα₁, hα₂⟩ := splitSubstAt (hasQTypeM_length hs)
    have hblen := by
      have := hasQTypeM_length hbody
      simp only [List.length_cons, Nat.succ.injEq] at this; exact this
    obtain ⟨β₁, q_β, β₂, rfl, hβ₁, hβ₂⟩ := splitSubstAt hblen
    let p := Grade.mul σ'.toGrade r
    have happ : addVec (scaleVec p (α₁ ++ q_α :: α₂)) (β₁ ++ q_β :: β₂) =
        addVec (scaleVec p α₁) β₁ ++
          Grade.add (Grade.mul p q_α) q_β :: addVec (scaleVec p α₂) β₂ := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]; rfl
    obtain ⟨rfl, htail⟩ := append_inj_exact
      ((addVec_length (by simp [hα₁, hβ₁])).trans ((scaleVec_length _ _).trans (hα₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    simp only [List.cons.injEq] at htail; rcases htail with ⟨rfl, rfl⟩
    have hC' := ihZeroSub1 hlen_a ha₀ ihC
    dsimp only [substAt, psubst] at hC'
    simp only [substAt_liftSub, substAt_def] at hC'
    have hs_sub : HasQTypeM σ' (substCtx a Γ₁ ++ Γ₂)
        (α₁ ++ addVec α₂ (scaleVec q_α γ_a)) (substAt Γ₁.length a scrut)
        (substAt Γ₁.length a (.sigma q Dom Cod)) := by
      by_cases hpz : p = .zero
      · have hσz : σ' = .zero := by
          cases σ'
          · rfl
          · exfalso; exact hr (by cases r <;> first | rfl | simp [p, Mode.toGrade, Grade.mul] at hpz)
        subst hσz
        have hsz := zero_mode_usage hs
        obtain ⟨rfl, hst⟩ := append_inj_exact ((zeroVec_length _).trans hα₁.symm)
          ((by simp [zeroVec_append, zeroVec] :
            zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length).symm.trans hsz.symm)
        simp only [List.cons.injEq] at hst; rcases hst with ⟨rfl, rfl⟩
        exact ihs Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl rfl
          (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
      · exact ihs Γ₁ Γ₂ α₁ α₂ γ_a q_α A a rfl rfl hα₁ hlen_a ha₀
          (fun hnz => ha₁ (fun hz => by
            rcases mul_eq_zero_or (Grade.add_eq_zero_iff.mp hz).1 with hp0 | hqa0
            · exact hpz hp0
            · exact hnz hqa0))
    dsimp only [substAt, psubst] at hs_sub
    simp only [substAt_liftSub, substAt_def] at hs_sub
    have hb' := ihb (Cod :: Dom :: Γ₁) Γ₂ (p :: Grade.mul p q :: β₁) β₂ γ_a q_β A a rfl rfl
      (by simp [hβ₁]) hlen_a ha₀ (fun hnz => ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).2))
    simp only [substCtx, List.cons_append, List.length_cons] at hb'
    rw [substAt_pairMotive] at hb'
    have hcomb : addVec (scaleVec p (α₁ ++ addVec α₂ (scaleVec q_α γ_a)))
        (β₁ ++ addVec β₂ (scaleVec q_β γ_a)) =
        addVec (scaleVec p α₁) β₁ ++
          addVec (addVec (scaleVec p α₂) β₂) (scaleVec (Grade.add (Grade.mul p q_α) q_β) γ_a) := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁]),
        usage_subst_comb_left p q_α q_β (hα₂.trans hlen_a.symm) (hβ₂.trans hlen_a.symm)]
    rw [← hcomb, substAt_subst0_comm]
    dsimp only [substAt, psubst]
    simp only [substAt_liftSub, substAt_liftSub2, substAt_def]
    exact HasQTypeM.letPair hr (ihZeroSub0 hlen_a ha₀ ihDom) (ihZeroSub1 hlen_a ha₀ ihCod)
      hC' hs_sub hb'
  | eqTy _ _ _ ihA ihx ihy =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ _; subst hΓ
    rw [zeroVec_subst_eq Γ₁ Γ₂ A a hγ hlen₁ hlen_a]
    exact HasQTypeM.eqTy (ihZeroSub0 hlen_a ha₀ ihA)
      (ihZeroSub0 hlen_a ha₀ ihx) (ihZeroSub0 hlen_a ha₀ ihy)
  | refl _ _ ihA ihx =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ _; subst hΓ
    rw [zeroVec_subst_eq Γ₁ Γ₂ A a hγ hlen₁ hlen_a]
    exact HasQTypeM.refl (ihZeroSub0 hlen_a ha₀ ihA) (ihZeroSub0 hlen_a ha₀ ihx)
  | eqElim _ _ _ _ _ _ ihA ihC ihr ihx ihy ihp =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ; subst hγ
    have ihr' := ihr Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a rfl rfl hlen₁ hlen_a ha₀ ha₁
    rw [substAt_subst0_comm] at ihr'
    rw [substAt_subst0_comm]
    dsimp only [substAt, psubst]
    simp only [substAt_liftSub, substAt_def]
    exact HasQTypeM.eqElim (ihZeroSub0 hlen_a ha₀ ihA) (ihZeroSub1 hlen_a ha₀ ihC) ihr'
      (ihZeroSub0 hlen_a ha₀ ihx) (ihZeroSub0 hlen_a ha₀ ihy) (ihZeroSub0 hlen_a ha₀ ihp)
  | emptyTy =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a _ _; subst hΓ
    rw [zeroVec_subst_eq Γ₁ Γ₂ A a hγ hlen₁ hlen_a]; exact HasQTypeM.emptyTy
  | absurd _ _ ihA ihe =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ; subst hγ
    exact HasQTypeM.absurd (ihZeroSub0 hlen_a ha₀ ihA)
      (ihe Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a rfl rfl hlen₁ hlen_a ha₀ ha₁)
  | unitTy =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a _ _; subst hΓ
    rw [zeroVec_subst_eq Γ₁ Γ₂ A a hγ hlen₁ hlen_a]; exact HasQTypeM.unitTy
  | star =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a _ _; subst hΓ
    rw [zeroVec_subst_eq Γ₁ Γ₂ A a hγ hlen₁ hlen_a]; exact HasQTypeM.star
  | @unitElim _ _ _ _ _ _ _ _ _ hu hb ihC ihu ihb =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ
    obtain ⟨α₁, q_α, α₂, rfl, hα₁, hα₂⟩ := splitSubstAt (hasQTypeM_length hu)
    obtain ⟨β₁, q_β, β₂, rfl, hβ₁, hβ₂⟩ := splitSubstAt (hasQTypeM_length hb)
    have happ : addVec (α₁ ++ q_α :: α₂) (β₁ ++ q_β :: β₂) =
        addVec α₁ β₁ ++ Grade.add q_α q_β :: addVec α₂ β₂ := by
      rw [addVec_append (hα₁.trans hβ₁.symm)]; rfl
    obtain ⟨rfl, htail⟩ := append_inj_exact
      ((addVec_length (hα₁.trans hβ₁.symm)).trans (hα₁.trans hlen₁.symm))
      (happ.symm.trans hγ)
    simp only [List.cons.injEq] at htail; rcases htail with ⟨rfl, rfl⟩
    have ihb' := ihb Γ₁ Γ₂ β₁ β₂ γ_a q_β A a rfl rfl hβ₁ hlen_a ha₀
      (fun hnz => ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).2))
    rw [substAt_subst0_comm] at ihb'
    have hcomb : addVec (α₁ ++ addVec α₂ (scaleVec q_α γ_a)) (β₁ ++ addVec β₂ (scaleVec q_β γ_a)) =
        addVec α₁ β₁ ++ addVec (addVec α₂ β₂) (scaleVec (Grade.add q_α q_β) γ_a) := by
      rw [addVec_append (hα₁.trans hβ₁.symm)]
      have htail2 := usage_subst_comb_right .one q_α q_β (hα₂.trans hlen_a.symm) (hβ₂.trans hlen_a.symm)
      simp only [scaleVec_one, Grade.one_mul] at htail2
      rw [htail2]
    rw [← hcomb, substAt_subst0_comm]
    dsimp only [substAt, psubst]
    simp only [substAt_liftSub, substAt_def]
    exact HasQTypeM.unitElim (ihZeroSub1 hlen_a ha₀ ihC)
      (ihu Γ₁ Γ₂ α₁ α₂ γ_a q_α A a rfl rfl hα₁ hlen_a ha₀
        (fun hnz => ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).1)))
      ihb'
  | sumTy _ _ ihA ihB =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ _; subst hΓ
    rw [zeroVec_subst_eq Γ₁ Γ₂ A a hγ hlen₁ hlen_a]
    exact HasQTypeM.sumTy (ihZeroSub0 hlen_a ha₀ ihA) (ihZeroSub0 hlen_a ha₀ ihB)
  | inl _ _ _ ihA ihB iha =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ; subst hγ
    exact HasQTypeM.inl (ihZeroSub0 hlen_a ha₀ ihA) (ihZeroSub0 hlen_a ha₀ ihB)
      (iha Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a rfl rfl hlen₁ hlen_a ha₀ ha₁)
  | inr _ _ _ ihA ihB ihb =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ; subst hγ
    exact HasQTypeM.inr (ihZeroSub0 hlen_a ha₀ ihA) (ihZeroSub0 hlen_a ha₀ ihB)
      (ihb Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a rfl rfl hlen₁ hlen_a ha₀ ha₁)
  | @caseSum σ' _ _ _ r C A₁ B₁ scrut _ _ _ _ _ hr _ _ _ hs hl _ ihA₁ ihB₁ ihC ihs ihl ihr =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ
    obtain ⟨α₁, q_α, α₂, rfl, hα₁, hα₂⟩ := splitSubstAt (hasQTypeM_length hs)
    have hllen := by
      have := hasQTypeM_length hl
      simp only [List.length_cons, Nat.succ.injEq] at this; exact this
    obtain ⟨β₁, q_β, β₂, rfl, hβ₁, hβ₂⟩ := splitSubstAt hllen
    let p := Grade.mul σ'.toGrade r
    have happ : addVec (scaleVec p (α₁ ++ q_α :: α₂)) (β₁ ++ q_β :: β₂) =
        addVec (scaleVec p α₁) β₁ ++
          Grade.add (Grade.mul p q_α) q_β :: addVec (scaleVec p α₂) β₂ := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]; rfl
    obtain ⟨rfl, htail⟩ := append_inj_exact
      ((addVec_length (by simp [hα₁, hβ₁])).trans ((scaleVec_length _ _).trans (hα₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    simp only [List.cons.injEq] at htail; rcases htail with ⟨rfl, rfl⟩
    have hs_sub : HasQTypeM σ' (substCtx a Γ₁ ++ Γ₂)
        (α₁ ++ addVec α₂ (scaleVec q_α γ_a)) (substAt Γ₁.length a scrut)
        (substAt Γ₁.length a (.sumTy A₁ B₁)) := by
      by_cases hpz : p = .zero
      · have hσz : σ' = .zero := by
          cases σ'
          · rfl
          · exfalso; exact hr (by cases r <;> first | rfl | simp [p, Mode.toGrade, Grade.mul] at hpz)
        subst hσz
        have hsz := zero_mode_usage hs
        obtain ⟨rfl, hst⟩ := append_inj_exact ((zeroVec_length _).trans hα₁.symm)
          ((by simp [zeroVec_append, zeroVec] :
            zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length).symm.trans hsz.symm)
        simp only [List.cons.injEq] at hst; rcases hst with ⟨rfl, rfl⟩
        exact ihs Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl rfl
          (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
      · exact ihs Γ₁ Γ₂ α₁ α₂ γ_a q_α A a rfl rfl hα₁ hlen_a ha₀
          (fun hnz => ha₁ (fun hz => by
            rcases mul_eq_zero_or (Grade.add_eq_zero_iff.mp hz).1 with hp0 | hqa0
            · exact hpz hp0
            · exact hnz hqa0))
    have ihl' := ihl (A₁ :: Γ₁) Γ₂ (p :: β₁) β₂ γ_a q_β A a rfl rfl
      (congrArg Nat.succ hβ₁) hlen_a ha₀ (fun hnz => ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).2))
    have ihr' := ihr (B₁ :: Γ₁) Γ₂ (p :: β₁) β₂ γ_a q_β A a rfl rfl
      (congrArg Nat.succ hβ₁) hlen_a ha₀ (fun hnz => ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).2))
    simp only [substCtx, List.cons_append, List.length_cons] at ihl' ihr'
    rw [substAt_inlMotive] at ihl'
    rw [substAt_inrMotive] at ihr'
    have hcomb : addVec (scaleVec p (α₁ ++ addVec α₂ (scaleVec q_α γ_a)))
        (β₁ ++ addVec β₂ (scaleVec q_β γ_a)) =
        addVec (scaleVec p α₁) β₁ ++
          addVec (addVec (scaleVec p α₂) β₂) (scaleVec (Grade.add (Grade.mul p q_α) q_β) γ_a) := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁]),
        usage_subst_comb_left p q_α q_β (hα₂.trans hlen_a.symm) (hβ₂.trans hlen_a.symm)]
    rw [← hcomb, substAt_subst0_comm]
    dsimp only [substAt, psubst]
    simp only [substAt_liftSub, substAt_def]
    exact HasQTypeM.caseSum hr (ihZeroSub0 hlen_a ha₀ ihA₁) (ihZeroSub0 hlen_a ha₀ ihB₁)
      (ihZeroSub1 hlen_a ha₀ ihC) hs_sub ihl' ihr'
  | box _ ihPa =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ _; subst hΓ
    rw [zeroVec_subst_eq Γ₁ Γ₂ A a hγ hlen₁ hlen_a]
    exact HasQTypeM.box (ihZeroSub0 hlen_a ha₀ ihPa)
  | @roll _ _ _ P Pa _ _ _ _ ihPa iha =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ
    have ha' := iha Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a rfl hγ hlen₁ hlen_a ha₀ ha₁
    have hpoly : substAt Γ₁.length a (interpPoly P Pa (.box P Pa)) =
        interpPoly P (substAt Γ₁.length a Pa) (.box P (substAt Γ₁.length a Pa)) :=
      psubst_interpPoly (substAtSub Γ₁.length a) P Pa _
    rw [hpoly] at ha'
    exact HasQTypeM.roll (ihZeroSub0 hlen_a ha₀ ihPa) ha'
  | @indBox σ' _ γ_s _ P Pa M _ _ _ _ hlen_s _ _ _ hs ihPa ihM ihst ihs =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ
    obtain ⟨σ₁, q_s, σ₂, rfl, hσ₁, hσ₂⟩ := splitSubstAt hlen_s
    obtain ⟨ν₁, q_n, ν₂, rfl, hν₁, hν₂⟩ := splitSubstAt (hasQTypeM_length hs)
    let p := Grade.mul σ'.toGrade .omega
    have happ : addVec (scaleVec p (σ₁ ++ q_s :: σ₂)) (ν₁ ++ q_n :: ν₂) =
        addVec (scaleVec p σ₁) ν₁ ++
          Grade.add (Grade.mul p q_s) q_n :: addVec (scaleVec p σ₂) ν₂ := by
      rw [scaleVec_append, addVec_append (by simp [hσ₁, hν₁])]; rfl
    obtain ⟨rfl, htail⟩ := append_inj_exact
      ((addVec_length (by simp [hσ₁, hν₁])).trans ((scaleVec_length _ _).trans (hσ₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    simp only [List.cons.injEq] at htail; rcases htail with ⟨rfl, rfl⟩
    have hst' := ihst Γ₁ Γ₂ (scaleVec p σ₁) (scaleVec p σ₂) γ_a (Grade.mul p q_s) A a rfl
      (scaleVec_append p σ₁ (q_s :: σ₂)) (by simp [hσ₁]) hlen_a ha₀
      (fun hnz => ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).1))
    have hst_vec : scaleVec p σ₁ ++ addVec (scaleVec p σ₂) (scaleVec (Grade.mul p q_s) γ_a) =
        scaleVec p (σ₁ ++ addVec σ₂ (scaleVec q_s γ_a)) := by
      rw [← scaleVec_mul p q_s γ_a,
        ← scaleVec_addVec p (hσ₂.trans (hlen_a.symm.trans (scaleVec_length q_s γ_a).symm)),
        ← scaleVec_append]
    rw [hst_vec] at hst'
    dsimp only [substAt] at hst'
    rw [psubst_indBoxStepTy, substAt_liftSub, substAt_def] at hst'
    have hs' := ihs Γ₁ Γ₂ ν₁ ν₂ γ_a q_n A a rfl rfl hν₁ hlen_a ha₀
      (fun hnz => ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).2))
    have hcomb : addVec (scaleVec p (σ₁ ++ addVec σ₂ (scaleVec q_s γ_a)))
        (ν₁ ++ addVec ν₂ (scaleVec q_n γ_a)) =
        addVec (scaleVec p σ₁) ν₁ ++
          addVec (addVec (scaleVec p σ₂) ν₂) (scaleVec (Grade.add (Grade.mul p q_s) q_n) γ_a) := by
      rw [scaleVec_append, addVec_append (by simp [hσ₁, hν₁]),
        usage_subst_comb_left p q_s q_n (hσ₂.trans hlen_a.symm) (hν₂.trans hlen_a.symm)]
    rw [← hcomb, substAt_subst0_comm]
    dsimp only [substAt, psubst]
    simp only [substAt_liftSub, substAt_def]
    exact HasQTypeM.indBox
      (by simp [hσ₁, addVec_length (hσ₂.trans (hlen_a.symm.trans (scaleVec_length _ _).symm)), hσ₂])
      (ihZeroSub0 hlen_a ha₀ ihPa) (ihZeroSub1 hlen_a ha₀ ihM) hst' hs'
  | nuBox _ ihPa =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ _; subst hΓ
    rw [zeroVec_subst_eq Γ₁ Γ₂ A a hγ hlen₁ hlen_a]
    exact HasQTypeM.nuBox (ihZeroSub0 hlen_a ha₀ ihPa)
  | @unfoldNu σ' _ γ_c _ P Pa S _ _ _ _ hlen_c _ _ _ hs ihPa ihS ihc ihs =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ
    obtain ⟨σ₁, q_s, σ₂, rfl, hσ₁, hσ₂⟩ := splitSubstAt hlen_c
    obtain ⟨ν₁, q_n, ν₂, rfl, hν₁, hν₂⟩ := splitSubstAt (hasQTypeM_length hs)
    let p := Grade.mul σ'.toGrade .omega
    have happ : addVec (scaleVec p (σ₁ ++ q_s :: σ₂)) (ν₁ ++ q_n :: ν₂) =
        addVec (scaleVec p σ₁) ν₁ ++
          Grade.add (Grade.mul p q_s) q_n :: addVec (scaleVec p σ₂) ν₂ := by
      rw [scaleVec_append, addVec_append (by simp [hσ₁, hν₁])]; rfl
    obtain ⟨rfl, htail⟩ := append_inj_exact
      ((addVec_length (by simp [hσ₁, hν₁])).trans ((scaleVec_length _ _).trans (hσ₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    simp only [List.cons.injEq] at htail; rcases htail with ⟨rfl, rfl⟩
    have hc' := ihc Γ₁ Γ₂ (scaleVec p σ₁) (scaleVec p σ₂) γ_a (Grade.mul p q_s) A a rfl
      (scaleVec_append p σ₁ (q_s :: σ₂)) (by simp [hσ₁]) hlen_a ha₀
      (fun hnz => ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).1))
    have hc_vec : scaleVec p σ₁ ++ addVec (scaleVec p σ₂) (scaleVec (Grade.mul p q_s) γ_a) =
        scaleVec p (σ₁ ++ addVec σ₂ (scaleVec q_s γ_a)) := by
      rw [← scaleVec_mul p q_s γ_a,
        ← scaleVec_addVec p (hσ₂.trans (hlen_a.symm.trans (scaleVec_length q_s γ_a).symm)),
        ← scaleVec_append]
    rw [hc_vec] at hc'
    dsimp only [substAt, psubst] at hc'
    rw [substAt_liftSub, substAt_def, substAt_rename_one] at hc'
    have hpi : substAt Γ₁.length a (interpPoly P Pa S) =
        interpPoly P (substAt Γ₁.length a Pa) (substAt Γ₁.length a S) :=
      psubst_interpPoly (substAtSub Γ₁.length a) P Pa S
    rw [hpi] at hc'
    have hs' := ihs Γ₁ Γ₂ ν₁ ν₂ γ_a q_n A a rfl rfl hν₁ hlen_a ha₀
      (fun hnz => ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).2))
    have hcomb : addVec (scaleVec p (σ₁ ++ addVec σ₂ (scaleVec q_s γ_a)))
        (ν₁ ++ addVec ν₂ (scaleVec q_n γ_a)) =
        addVec (scaleVec p σ₁) ν₁ ++
          addVec (addVec (scaleVec p σ₂) ν₂) (scaleVec (Grade.add (Grade.mul p q_s) q_n) γ_a) := by
      rw [scaleVec_append, addVec_append (by simp [hσ₁, hν₁]),
        usage_subst_comb_left p q_s q_n (hσ₂.trans hlen_a.symm) (hν₂.trans hlen_a.symm)]
    rw [← hcomb]
    exact HasQTypeM.unfoldNu
      (by simp [hσ₁, addVec_length (hσ₂.trans (hlen_a.symm.trans (scaleVec_length _ _).symm)), hσ₂])
      (ihZeroSub0 hlen_a ha₀ ihPa) (ihZeroSub0 hlen_a ha₀ ihS) hc' hs'
  | @outNu _ _ _ P Pa _ _ _ _ ihPa iht =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ
    have ht' := iht Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a rfl hγ hlen₁ hlen_a ha₀ ha₁
    have hpoly : substAt Γ₁.length a (interpPoly P Pa (.nuBox P Pa)) =
        interpPoly P (substAt Γ₁.length a Pa) (.nuBox P (substAt Γ₁.length a Pa)) :=
      psubst_interpPoly (substAtSub Γ₁.length a) P Pa _
    rw [hpoly]
    exact HasQTypeM.outNu (ihZeroSub0 hlen_a ha₀ ihPa) ht'
  | ibox hwf _ _ ihPa ihidx =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ _; subst hΓ
    rw [zeroVec_subst_eq Γ₁ Γ₂ A a hγ hlen₁ hlen_a]
    exact HasQTypeM.ibox hwf (ihZeroSub0 hlen_a ha₀ ihPa) (ihZeroSub0 hlen_a ha₀ ihidx)
  | @iroll _ _ _ I D Pa idx _ _ hwf _ _ _ ihPa ihidx iha =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ
    have ha' := iha Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a rfl hγ hlen₁ hlen_a ha₀ ha₁
    have hipi : substAt Γ₁.length a (interpIPoly I D D Pa [idx]) =
        interpIPoly I D D (substAt Γ₁.length a Pa) [substAt Γ₁.length a idx] := by
      dsimp only [substAt]; rw [psubst_interpIPoly]; rfl
    rw [hipi] at ha'
    exact HasQTypeM.iroll hwf (ihZeroSub0 hlen_a ha₀ ihPa) (ihZeroSub0 hlen_a ha₀ ihidx) ha'
  | @indIBox σ' _ γ_s _ I D Pa M _ idx _ _ _ hlen_s hwf _ _ _ _ hs ihPa ihM ihst ihidx ihs =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ
    obtain ⟨σ₁, q_s, σ₂, rfl, hσ₁, hσ₂⟩ := splitSubstAt hlen_s
    obtain ⟨ν₁, q_n, ν₂, rfl, hν₁, hν₂⟩ := splitSubstAt (hasQTypeM_length hs)
    let p := Grade.mul σ'.toGrade .omega
    have happ : addVec (scaleVec p (σ₁ ++ q_s :: σ₂)) (ν₁ ++ q_n :: ν₂) =
        addVec (scaleVec p σ₁) ν₁ ++
          Grade.add (Grade.mul p q_s) q_n :: addVec (scaleVec p σ₂) ν₂ := by
      rw [scaleVec_append, addVec_append (by simp [hσ₁, hν₁])]; rfl
    obtain ⟨rfl, htail⟩ := append_inj_exact
      ((addVec_length (by simp [hσ₁, hν₁])).trans ((scaleVec_length _ _).trans (hσ₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    simp only [List.cons.injEq] at htail; rcases htail with ⟨rfl, rfl⟩
    have hM' := ihZeroSub2 hlen_a ha₀ ihM
    have h0 : substAt (Γ₁.length + 1) a (.ibox I D (rename (· + 1) Pa) (.var 0)) =
        .ibox I D (rename (· + 1) (substAt Γ₁.length a Pa)) (.var 0) := by
      have h1 := substAt_rename_one Γ₁.length a Pa
      simp only [substAt] at h1
      simp [substAt, psubst, substAtSub, h1]
    rw [h0] at hM'
    have hst' := ihst Γ₁ Γ₂ (scaleVec p σ₁) (scaleVec p σ₂) γ_a (Grade.mul p q_s) A a rfl
      (scaleVec_append p σ₁ (q_s :: σ₂)) (by simp [hσ₁]) hlen_a ha₀
      (fun hnz => ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).1))
    have hst_vec : scaleVec p σ₁ ++ addVec (scaleVec p σ₂) (scaleVec (Grade.mul p q_s) γ_a) =
        scaleVec p (σ₁ ++ addVec σ₂ (scaleVec q_s γ_a)) := by
      rw [← scaleVec_mul p q_s γ_a,
        ← scaleVec_addVec p (hσ₂.trans (hlen_a.symm.trans (scaleVec_length q_s γ_a).symm)),
        ← scaleVec_append]
    rw [hst_vec] at hst'
    dsimp only [substAt] at hst'
    rw [psubst_indIBoxStepTy, substAt_liftSub2, substAt_def] at hst'
    have hs' := ihs Γ₁ Γ₂ ν₁ ν₂ γ_a q_n A a rfl rfl hν₁ hlen_a ha₀
      (fun hnz => ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).2))
    have hcomb : addVec (scaleVec p (σ₁ ++ addVec σ₂ (scaleVec q_s γ_a)))
        (ν₁ ++ addVec ν₂ (scaleVec q_n γ_a)) =
        addVec (scaleVec p σ₁) ν₁ ++
          addVec (addVec (scaleVec p σ₂) ν₂) (scaleVec (Grade.add (Grade.mul p q_s) q_n) γ_a) := by
      rw [scaleVec_append, addVec_append (by simp [hσ₁, hν₁]),
        usage_subst_comb_left p q_s q_n (hσ₂.trans hlen_a.symm) (hν₂.trans hlen_a.symm)]
    rw [← hcomb, substAt_subst2_comm]
    dsimp only [substAt, psubst]
    simp only [substAt_liftSub2, substAt_def]
    exact HasQTypeM.indIBox
      (by simp [hσ₁, addVec_length (hσ₂.trans (hlen_a.symm.trans (scaleVec_length _ _).symm)), hσ₂])
      hwf (ihZeroSub0 hlen_a ha₀ ihPa) hM' hst' (ihZeroSub0 hlen_a ha₀ ihidx) hs'
  | isect _ _ ihA ihB =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ _; subst hΓ
    rw [zeroVec_subst_eq Γ₁ Γ₂ A a hγ hlen₁ hlen_a]
    dsimp only [substAt, psubst]
    simp only [substAt_liftSub, substAt_def]
    exact HasQTypeM.isect (ihZeroSub0 hlen_a ha₀ ihA) (ihZeroSub1 hlen_a ha₀ ihB)
  | isectIntro _ _ _ _ her ihA ihB ihw ihp =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ; subst hγ
    have ihp' := ihp Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a rfl rfl hlen₁ hlen_a ha₀ ha₁
    rw [substAt_subst0_comm] at ihp'
    dsimp only [substAt, psubst]
    simp only [substAt_liftSub, substAt_def]
    exact HasQTypeM.isectIntro (ihZeroSub0 hlen_a ha₀ ihA) (ihZeroSub1 hlen_a ha₀ ihB)
      (ihw Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a rfl rfl hlen₁ hlen_a ha₀ ha₁) ihp'
      (by simp only [substAt, erase_psubst]; exact RConv.rPsubst_right her)
  | isectBase _ ihm =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁
    exact HasQTypeM.isectBase (ihm Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁)
  | isectFiber _ ihm =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁
    have hm' := ihm Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁
    dsimp only [substAt, psubst] at hm'
    simp only [substAt_liftSub, substAt_def] at hm'
    rw [substAt_subst0_comm]
    exact HasQTypeM.isectFiber hm'
  | compTy _ ihA =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ _; subst hΓ
    rw [zeroVec_subst_eq Γ₁ Γ₂ A a hγ hlen₁ hlen_a]
    exact HasQTypeM.compTy (ihZeroSub0 hlen_a ha₀ ihA)
  | ret _ _ ihA ihe =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ; subst hγ
    exact HasQTypeM.ret (ihZeroSub0 hlen_a ha₀ ihA)
      (ihe Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a rfl rfl hlen₁ hlen_a ha₀ ha₁)
  | @bindComp σ' _ _ _ q Dom Cod m_tm _ _ _ hq _ _ hm hk ihDom ihCod ihm ihk =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ
    obtain ⟨α₁, q_α, α₂, rfl, hα₁, hα₂⟩ := splitSubstAt (hasQTypeM_length hm)
    have hklen := by
      have := hasQTypeM_length hk
      simp only [List.length_cons, Nat.succ.injEq] at this; exact this
    obtain ⟨β₁, q_β, β₂, rfl, hβ₁, hβ₂⟩ := splitSubstAt hklen
    let p := Grade.mul σ'.toGrade q
    have happ : addVec (scaleVec p (α₁ ++ q_α :: α₂)) (β₁ ++ q_β :: β₂) =
        addVec (scaleVec p α₁) β₁ ++
          Grade.add (Grade.mul p q_α) q_β :: addVec (scaleVec p α₂) β₂ := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]; rfl
    obtain ⟨rfl, htail⟩ := append_inj_exact
      ((addVec_length (by simp [hα₁, hβ₁])).trans ((scaleVec_length _ _).trans (hα₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    simp only [List.cons.injEq] at htail; rcases htail with ⟨rfl, rfl⟩
    have hm_sub : HasQTypeM σ' (substCtx a Γ₁ ++ Γ₂)
        (α₁ ++ addVec α₂ (scaleVec q_α γ_a)) (substAt Γ₁.length a m_tm)
        (substAt Γ₁.length a (.comp Dom)) := by
      by_cases hpz : p = .zero
      · have hσz : σ' = .zero := by
          cases σ'
          · rfl
          · exfalso; exact hq (by cases q <;> first | rfl | simp [p, Mode.toGrade, Grade.mul] at hpz)
        subst hσz
        have hmz := zero_mode_usage hm
        obtain ⟨rfl, hmt⟩ := append_inj_exact ((zeroVec_length _).trans hα₁.symm)
          ((by simp [zeroVec_append, zeroVec] :
            zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length).symm.trans hmz.symm)
        simp only [List.cons.injEq] at hmt; rcases hmt with ⟨rfl, rfl⟩
        exact ihm Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl rfl
          (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
      · exact ihm Γ₁ Γ₂ α₁ α₂ γ_a q_α A a rfl rfl hα₁ hlen_a ha₀
          (fun hnz => ha₁ (fun hz => by
            rcases mul_eq_zero_or (Grade.add_eq_zero_iff.mp hz).1 with hp0 | hqa0
            · exact hpz hp0
            · exact hnz hqa0))
    have hk' := ihk (Dom :: Γ₁) Γ₂ (p :: β₁) β₂ γ_a q_β A a rfl rfl
      (congrArg Nat.succ hβ₁) hlen_a ha₀ (fun hnz => ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).2))
    dsimp only [substCtx, List.cons_append, List.length_cons, substAt, psubst] at hk'
    simp only [substAt_def] at hk'
    rw [substAt_rename_one] at hk'
    have hcomb : addVec (scaleVec p (α₁ ++ addVec α₂ (scaleVec q_α γ_a)))
        (β₁ ++ addVec β₂ (scaleVec q_β γ_a)) =
        addVec (scaleVec p α₁) β₁ ++
          addVec (addVec (scaleVec p α₂) β₂) (scaleVec (Grade.add (Grade.mul p q_α) q_β) γ_a) := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁]),
        usage_subst_comb_left p q_α q_β (hα₂.trans hlen_a.symm) (hβ₂.trans hlen_a.symm)]
    rw [← hcomb]
    dsimp only [substAt, psubst]
    simp only [substAt_liftSub, substAt_def]
    exact HasQTypeM.bindComp hq (ihZeroSub0 hlen_a ha₀ ihDom) (ihZeroSub0 hlen_a ha₀ ihCod)
      hm_sub hk'
  | @fixComp σ' _ γ₀ Dom _ _ hlen _ _ ihDom ihb =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ
    obtain ⟨δ₁, q_δ, δ₂, rfl, hδ₁, hδ₂⟩ := splitSubstAt hlen
    let p := Grade.mul σ'.toGrade .omega
    have happ : scaleVec p (δ₁ ++ q_δ :: δ₂) = scaleVec p δ₁ ++ Grade.mul p q_δ :: scaleVec p δ₂ :=
      scaleVec_append p δ₁ (q_δ :: δ₂)
    obtain ⟨rfl, htail⟩ := append_inj_exact
      ((scaleVec_length p δ₁).trans (hδ₁.trans hlen₁.symm))
      (happ.symm.trans hγ)
    simp only [List.cons.injEq] at htail; rcases htail with ⟨rfl, rfl⟩
    have hb' := ihb (.comp Dom :: Γ₁) Γ₂ (p :: scaleVec p δ₁) (scaleVec p δ₂) γ_a
      (Grade.mul p q_δ) A a rfl (congrArg (p :: ·) (scaleVec_append p δ₁ (q_δ :: δ₂)))
      (by simp [hδ₁]) hlen_a ha₀ ha₁
    dsimp only [substCtx, List.cons_append, List.length_cons, substAt, psubst] at hb'
    simp only [substAt_def] at hb'
    rw [substAt_rename_one] at hb'
    have hvec : scaleVec p δ₁ ++ addVec (scaleVec p δ₂) (scaleVec (Grade.mul p q_δ) γ_a) =
        scaleVec p (δ₁ ++ addVec δ₂ (scaleVec q_δ γ_a)) := by
      rw [← scaleVec_mul p q_δ γ_a,
        ← scaleVec_addVec p (hδ₂.trans (hlen_a.symm.trans (scaleVec_length _ _).symm)),
        ← scaleVec_append]
    rw [hvec] at hb' ⊢
    dsimp only [substAt, psubst]
    simp only [substAt_liftSub, substAt_def]
    exact HasQTypeM.fixComp
      (by simp [hδ₁, addVec_length (hδ₂.trans (hlen_a.symm.trans (scaleVec_length _ _).symm)), hδ₂])
      (ihZeroSub0 hlen_a ha₀ ihDom) hb'
  | subUsage _ hsub ih =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hγ
    obtain ⟨β₁, rest, rfl, hsub₁, hsub_r⟩ := subUsage_split hsub
    cases rest with
    | nil => cases hsub_r
    | cons q_β β₂ =>
      cases hsub_r with
      | cons hq hsub₂ =>
        have hres := ih Γ₁ Γ₂ β₁ β₂ γ_a q_β A a hΓ rfl ((subUsage_length hsub₁).trans hlen₁)
          hlen_a ha₀ (fun hnz => ha₁ (fun hz => by subst hz; exact hnz (Grade.subGrade_zero_inv hq)))
        exact HasQTypeM.subUsage hres
          (subUsage_append hsub₁ (addVec_mono hsub₂ (scaleVec_mono hq (subUsage_refl γ_a))))
  | subType _ _ hsub iht ihB =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁; subst hΓ
    exact HasQTypeM.subType (iht Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a rfl hγ hlen₁ hlen_a ha₀ ha₁)
      (ihZeroSub0 hlen_a ha₀ ihB) (SubType.psubst_right hsub)

/-- **QTT Runtime Substitution Theorem**:
If `Γ, x :^q A ; γ₁, q ⊢^1 t : B` and `Γ ; γ₂ ⊢^(ofGrade q) a : A`, then
`Γ ; γ₁ + q • γ₂ ⊢^1 t[x := a] : B[x := a]`. -/
theorem qtt_substitution {Γ : Ctx} {γ₁ γ₂ : Usage} {q : Grade} {A B t a : Term}
    (ht : HasQType (A :: Γ) (q :: γ₁) t B)
    (ha : HasQTypeM (Mode.ofGrade q) Γ γ₂ a A) :
    HasQType Γ (addVec γ₁ (scaleVec q γ₂)) (subst0 a t) (subst0 a B) := by
  have hlen₂ := hasQTypeM_length ha
  have ha₀ : HasZeroType Γ a A := demote_to_zero ha
  have ha₁ : q ≠ .zero → HasQTypeM .one Γ γ₂ a A := by
    intro hq
    have hm : Mode.ofGrade q = .one := by cases q <;> first | exact absurd rfl hq | rfl
    simpa [hm] using ha
  have h := hasQTypeM_subst_aux ht [] Γ [] γ₁ γ₂ q A a rfl rfl rfl hlen₂ ha₀ ha₁
  simp only [substCtx, List.nil_append, List.length_nil, substAt_zero] at h
  exact h

/-- Zero-mode substitution (`0 • Γ, x :^0 A ⊢^0 t : B` + `0 • Γ ⊢^0 a : A` ⟹ `0 • Γ ⊢^0 t[a] : B[a]`). -/
theorem qtt_subst0_zero {Γ : Ctx} {A B t a : Term}
    (ht : HasZeroType (A :: Γ) t B) (ha : HasZeroType Γ a A) :
    HasZeroType Γ (subst0 a t) (subst0 a B) := by
  have h := hasQTypeM_subst_aux ht [] Γ [] (zeroVec Γ.length) (zeroVec Γ.length) .zero A a
    rfl rfl rfl (zeroVec_length _) ha (fun h => absurd rfl h)
  simp only [substCtx, List.nil_append, List.length_nil, substAt_zero] at h
  rw [zero_subst_tail (zeroVec_length Γ.length)] at h
  exact h

/-- **QTT Zero-Mode Type Substitution Theorem (Refuting the Zero-Grade Leakage Bug)**. -/
theorem qtt_type_subst_zero {σ : Mode} {Γ : Ctx} {γ₂ : Usage} {A B a : Term} {l : Nat}
    (hB : HasZeroType (A :: Γ) B (.univ l))
    (ha : HasQTypeM σ Γ γ₂ a A) :
    HasZeroType Γ (subst0 a B) (.univ l) :=
  qtt_subst0_zero hB (demote_to_zero ha)

/-- Two-binder zero-mode type substitution (`0 • Γ, x :^0 A, y :^0 B ⊢^0 M : U_l` ⟹
`0 • Γ ⊢^0 M[x := a, y := b] : U_l`). -/
theorem qtt_type_subst2_zero {σ₁ σ₂ : Mode} {Γ : Ctx} {γ₁ γ₂ : Usage} {A B M a b : Term} {l : Nat}
    (hM : HasZeroType (B :: A :: Γ) M (.univ l))
    (ha : HasQTypeM σ₁ Γ γ₁ a A)
    (hb : HasQTypeM σ₂ Γ γ₂ b (subst0 a B)) :
    HasZeroType Γ (subst2 a b M) (.univ l) := by
  have h1 := hasQTypeM_subst_aux hM [B] Γ [.zero] (zeroVec Γ.length) (zeroVec Γ.length) .zero A a
    rfl rfl rfl (zeroVec_length _) (demote_to_zero ha) (fun h => absurd rfl h)
  simp only [substCtx, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    substAt_zero, zero_subst_tail (zeroVec_length _)] at h1
  have h2 := qtt_subst0_zero h1 (demote_to_zero hb)
  rwa [subst0_substAt1_eq_subst2] at h2

/-! ## QTT Type Regularity (`qtt_type_regularity`), `interpPoly_wf`, and `allPoly_wf` -/

theorem validType_univ (Γ : Ctx) (l : Nat) : ValidType Γ (.univ l) :=
  ⟨l + 1, HasQTypeM.univ l⟩

theorem interpPoly_wf_level {Γ : Ctx} {Pa X : Term} {l : Nat} (P : PPolyDesc)
    (hPa : HasZeroType Γ Pa (.univ l)) (hX : HasZeroType Γ X (.univ l)) :
    HasZeroType Γ (interpPoly P Pa X) (.univ l) := by
  induction P with
  | void => exact HasQTypeM.cumul_zero l HasQTypeM.emptyTy
  | unit => exact HasQTypeM.cumul_zero l HasQTypeM.unitTy
  | param => exact hPa
  | recVar => exact hX
  | sum P₁ P₂ ih₁ ih₂ =>
    simpa [interpPoly, uMax] using HasQTypeM.sumTy ih₁ ih₂
  | prod P₁ P₂ ih₁ ih₂ =>
    simpa [interpPoly, uMax] using HasQTypeM.sigma ih₁ (hasQTypeM_weaken0 ih₂)

theorem interpPoly_wf {Γ : Ctx} {Pa X : Term} {l : Nat} (P : PPolyDesc)
    (hPa : HasZeroType Γ Pa (.univ l)) (hX : HasZeroType Γ X (.univ l)) :
    ∃ l_P : Nat, HasZeroType Γ (interpPoly P Pa X) (.univ l_P) :=
  ⟨l, interpPoly_wf_level P hPa hX⟩

theorem allPoly_wf {Γ : Ctx} {Pa X M v : Term} {l : Nat} (Q : PPolyDesc)
    (hPa : HasZeroType Γ Pa (.univ l))
    (hX : HasZeroType Γ X (.univ l))
    (hM : HasZeroType (X :: Γ) M (.univ l))
    (hv : HasZeroType Γ v (interpPoly Q Pa X)) :
    HasZeroType Γ (allPoly Q Pa X M v) (.univ l) := by
  induction Q generalizing Γ Pa X M v with
  | void => exact HasQTypeM.cumul_zero l HasQTypeM.emptyTy
  | unit =>
    have hEq : HasZeroType Γ (.eqTy .unitTy .star v) (.univ 0) :=
      HasQTypeM.eqTy HasQTypeM.unitTy HasQTypeM.star hv
    have hSig : HasZeroType Γ (.sigma .zero (.eqTy .unitTy .star v) .unitTy) (.univ 0) := by
      simpa [uMax] using HasQTypeM.sigma hEq HasQTypeM.unitTy
    exact HasQTypeM.cumul_zero l hSig
  | param =>
    dsimp only [allPoly]
    have hPa₁ : HasZeroType (Pa :: Γ) (rename (· + 1) Pa) (.univ l) := hasQTypeM_weaken0 hPa
    have hx0 : HasZeroType (Pa :: Γ) (.var 0) (rename (· + 1) Pa) :=
      HasQTypeM.var (σ := .zero) (Γ := Pa :: Γ) (i := 0) (A₀ := Pa) rfl hPa₁
    have hv₁ : HasZeroType (Pa :: Γ) (rename (· + 1) v) (rename (· + 1) Pa) := hasQTypeM_weaken0 hv
    have hEq : HasZeroType (Pa :: Γ)
        (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v)) (.univ l) :=
      HasQTypeM.eqTy hPa₁ hx0 hv₁
    have hPa₂ : HasZeroType (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v) :: Pa :: Γ)
        (rename (· + 2) Pa) (.univ l) :=
      hasQTypeM_weaken_prefix [.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v), Pa] hPa
    simpa [uMax] using HasQTypeM.isect hPa (HasQTypeM.sigma hEq hPa₂)
  | recVar => exact qtt_type_subst_zero hM hv
  | sum Q₁ Q₂ ih₁ ih₂ =>
    dsimp only [allPoly]
    have hA₁ : HasZeroType Γ (interpPoly Q₁ Pa X) (.univ l) := interpPoly_wf_level Q₁ hPa hX
    have hA₂ : HasZeroType Γ (interpPoly Q₂ Pa X) (.univ l) := interpPoly_wf_level Q₂ hPa hX
    have hS : HasZeroType Γ (.sumTy (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X)) (.univ l) := by
      simpa [uMax] using HasQTypeM.sumTy hA₁ hA₂
    -- Left summand
    let A₁ := interpPoly Q₁ Pa X
    let A₂ := interpPoly Q₂ Pa X
    let S := Term.sumTy A₁ A₂
    have hS₁ : HasZeroType (A₁ :: Γ) (rename (· + 1) S) (.univ l) := hasQTypeM_weaken0 hS
    have hA₁₁ : HasZeroType (A₁ :: Γ) (rename (· + 1) A₁) (.univ l) := hasQTypeM_weaken0 hA₁
    have hA₂₁ : HasZeroType (A₁ :: Γ) (rename (· + 1) A₂) (.univ l) := hasQTypeM_weaken0 hA₂
    have hv₁L : HasZeroType (A₁ :: Γ) (rename (· + 1) v) (rename (· + 1) S) := hasQTypeM_weaken0 hv
    have hx0L : HasZeroType (A₁ :: Γ) (.var 0) (rename (· + 1) A₁) :=
      HasQTypeM.var (σ := .zero) (Γ := A₁ :: Γ) (i := 0) (A₀ := A₁) rfl hA₁₁
    have hEqL : HasZeroType (A₁ :: Γ)
        (.eqTy (rename (· + 1) S) (.inl (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0))
          (rename (· + 1) v)) (.univ l) :=
      HasQTypeM.eqTy hS₁ (HasQTypeM.inl hA₁₁ hA₂₁ hx0L) hv₁L
    let EqL := Term.eqTy (rename (· + 1) S)
      (.inl (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) v)
    have hX₂L : HasZeroType (EqL :: A₁ :: Γ) (rename (· + 2) X) (.univ l) :=
      hasQTypeM_weaken_prefix [EqL, A₁] hX
    have hPa₂L : HasZeroType (EqL :: A₁ :: Γ) (rename (· + 2) Pa) (.univ l) :=
      hasQTypeM_weaken_prefix [EqL, A₁] hPa
    have hM₂L : HasZeroType (rename (· + 2) X :: EqL :: A₁ :: Γ) (rename (liftRen (· + 2)) M) (.univ l) :=
      hasQTypeM_weaken_under1_prefix [EqL, A₁] hM
    have hA₁₂L : HasZeroType (EqL :: A₁ :: Γ) (rename (· + 2) A₁) (.univ l) :=
      hasQTypeM_weaken_prefix [EqL, A₁] hA₁
    have hx1L : HasZeroType (EqL :: A₁ :: Γ) (.var 1) (interpPoly Q₁ (rename (· + 2) Pa) (rename (· + 2) X)) := by
      have hvar : HasZeroType (EqL :: A₁ :: Γ) (.var 1) (rename (· + 2) A₁) :=
        HasQTypeM.var (σ := .zero) (Γ := EqL :: A₁ :: Γ) (i := 1) (A₀ := A₁) rfl hA₁₂L
      simpa [A₁, rename_interpPoly] using hvar
    have hAllL := ih₁ hPa₂L hX₂L hM₂L hx1L
    have hLeft : HasZeroType Γ (.sigma .zero A₁ (.sigma .zero EqL
        (allPoly Q₁ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1)))) (.univ l) := by
      simpa [uMax] using HasQTypeM.sigma hA₁ (HasQTypeM.sigma hEqL hAllL)
    -- Right summand
    have hS₁R : HasZeroType (A₂ :: Γ) (rename (· + 1) S) (.univ l) := hasQTypeM_weaken0 hS
    have hA₁₁R : HasZeroType (A₂ :: Γ) (rename (· + 1) A₁) (.univ l) := hasQTypeM_weaken0 hA₁
    have hA₂₁R : HasZeroType (A₂ :: Γ) (rename (· + 1) A₂) (.univ l) := hasQTypeM_weaken0 hA₂
    have hv₁R : HasZeroType (A₂ :: Γ) (rename (· + 1) v) (rename (· + 1) S) := hasQTypeM_weaken0 hv
    have hx0R : HasZeroType (A₂ :: Γ) (.var 0) (rename (· + 1) A₂) :=
      HasQTypeM.var (σ := .zero) (Γ := A₂ :: Γ) (i := 0) (A₀ := A₂) rfl hA₂₁R
    have hEqR : HasZeroType (A₂ :: Γ)
        (.eqTy (rename (· + 1) S) (.inr (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0))
          (rename (· + 1) v)) (.univ l) :=
      HasQTypeM.eqTy hS₁R (HasQTypeM.inr hA₁₁R hA₂₁R hx0R) hv₁R
    let EqR := Term.eqTy (rename (· + 1) S)
      (.inr (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) v)
    have hX₂R : HasZeroType (EqR :: A₂ :: Γ) (rename (· + 2) X) (.univ l) :=
      hasQTypeM_weaken_prefix [EqR, A₂] hX
    have hPa₂R : HasZeroType (EqR :: A₂ :: Γ) (rename (· + 2) Pa) (.univ l) :=
      hasQTypeM_weaken_prefix [EqR, A₂] hPa
    have hM₂R : HasZeroType (rename (· + 2) X :: EqR :: A₂ :: Γ) (rename (liftRen (· + 2)) M) (.univ l) :=
      hasQTypeM_weaken_under1_prefix [EqR, A₂] hM
    have hA₂₂R : HasZeroType (EqR :: A₂ :: Γ) (rename (· + 2) A₂) (.univ l) :=
      hasQTypeM_weaken_prefix [EqR, A₂] hA₂
    have hx1R : HasZeroType (EqR :: A₂ :: Γ) (.var 1) (interpPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X)) := by
      have hvar : HasZeroType (EqR :: A₂ :: Γ) (.var 1) (rename (· + 2) A₂) :=
        HasQTypeM.var (σ := .zero) (Γ := EqR :: A₂ :: Γ) (i := 1) (A₀ := A₂) rfl hA₂₂R
      simpa [A₂, rename_interpPoly] using hvar
    have hAllR := ih₂ hPa₂R hX₂R hM₂R hx1R
    have hRight : HasZeroType Γ (.sigma .zero A₂ (.sigma .zero EqR
        (allPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1)))) (.univ l) := by
      simpa [uMax] using HasQTypeM.sigma hA₂ (HasQTypeM.sigma hEqR hAllR)
    simpa [uMax] using HasQTypeM.sumTy hLeft hRight
  | prod Q₁ Q₂ ih₁ ih₂ =>
    dsimp only [allPoly]
    let A₁ := interpPoly Q₁ Pa X
    let A₂ := interpPoly Q₂ Pa X
    let Pr := Term.sigma .one A₁ (rename (· + 1) A₂)
    have hA₁ : HasZeroType Γ A₁ (.univ l) := interpPoly_wf_level Q₁ hPa hX
    have hA₂ : HasZeroType Γ A₂ (.univ l) := interpPoly_wf_level Q₂ hPa hX
    have hA₂₁ : HasZeroType (A₁ :: Γ) (rename (· + 1) A₂) (.univ l) := hasQTypeM_weaken0 hA₂
    have hPr : HasZeroType Γ Pr (.univ l) := by
      simpa [uMax] using HasQTypeM.sigma hA₁ hA₂₁
    let Γ₂ := rename (· + 1) A₂ :: A₁ :: Γ
    have hPr₂ : HasZeroType Γ₂ (rename (· + 2) Pr) (.univ l) :=
      hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hPr
    have hv₂ : HasZeroType Γ₂ (rename (· + 2) v) (rename (· + 2) Pr) :=
      hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hv
    have hA₁₂ : HasZeroType Γ₂ (rename (· + 2) A₁) (.univ l) :=
      hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hA₁
    have hA₂₂ : HasZeroType Γ₂ (rename (· + 2) A₂) (.univ l) :=
      hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hA₂
    have hA₂_cod : HasZeroType (rename (· + 2) A₁ :: Γ₂)
        (rename (liftRen (· + 2)) (rename (· + 1) A₂)) (.univ l) := by
      have h := hasQTypeM_weaken0 (W := rename (· + 2) A₁) hA₂₂
      have heq : rename (· + 1) (rename (· + 2) A₂) =
          rename (liftRen (· + 2)) (rename (· + 1) A₂) := by
        rw [rename_rename, rename_rename]
        exact rename_ext A₂ (fun i => by simp [liftRen])
      rwa [heq] at h
    have hx1 : HasZeroType Γ₂ (.var 1) (rename (· + 2) A₁) :=
      HasQTypeM.var (σ := .zero) (Γ := Γ₂) (i := 1) (A₀ := A₁) rfl hA₁₂
    have hx0 : HasZeroType Γ₂ (.var 0) (subst0 (.var 1) (rename (liftRen (· + 2)) (rename (· + 1) A₂))) := by
      have hvar : HasZeroType Γ₂ (.var 0) (rename (· + 1) (rename (· + 1) A₂)) :=
        HasQTypeM.var (σ := .zero) (Γ := Γ₂) (i := 0) (A₀ := rename (· + 1) A₂) rfl
          (by rw [rename_rename]; exact hA₂₂)
      have hsub : subst0 (.var 1) (rename (liftRen (· + 2)) (rename (· + 1) A₂)) =
          rename (· + 1) (rename (· + 1) A₂) := by
        rw [rename_rename, rename_rename, subst0, psubst_rename, rename_eq_psubst]
        exact psubst_ext A₂ (fun i => by simp [liftRen, consSub, varSub])
      rwa [hsub]
    have hPair : HasZeroType Γ₂
        (.pair .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) (rename (· + 1) A₂))
          (.var 1) (.var 0)) (rename (· + 2) Pr) := by
      have hp := HasQTypeM.pair (σ := .zero) (q := .one) hA₁₂ hA₂_cod hx1 hx0
      simpa [Mode.toGrade, Grade.mul, addVec_zeroVec, Pr, rename] using hp
    let EqP := Term.eqTy (rename (· + 2) Pr)
      (.pair .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) (rename (· + 1) A₂))
        (.var 1) (.var 0))
      (rename (· + 2) v)
    have hEqP : HasZeroType Γ₂ EqP (.univ l) := HasQTypeM.eqTy hPr₂ hPair hv₂
    let Γ₃ := EqP :: Γ₂
    have hX₃ : HasZeroType Γ₃ (rename (· + 3) X) (.univ l) :=
      hasQTypeM_weaken_prefix [EqP, rename (· + 1) A₂, A₁] hX
    have hPa₃ : HasZeroType Γ₃ (rename (· + 3) Pa) (.univ l) :=
      hasQTypeM_weaken_prefix [EqP, rename (· + 1) A₂, A₁] hPa
    have hM₃ : HasZeroType (rename (· + 3) X :: Γ₃) (rename (liftRen (· + 3)) M) (.univ l) :=
      hasQTypeM_weaken_under1_prefix [EqP, rename (· + 1) A₂, A₁] hM
    have hA₁₃ : HasZeroType Γ₃ (rename (· + 3) A₁) (.univ l) :=
      hasQTypeM_weaken_prefix [EqP, rename (· + 1) A₂, A₁] hA₁
    have hA₂₃ : HasZeroType Γ₃ (rename (· + 3) A₂) (.univ l) :=
      hasQTypeM_weaken_prefix [EqP, rename (· + 1) A₂, A₁] hA₂
    have hx2 : HasZeroType Γ₃ (.var 2) (interpPoly Q₁ (rename (· + 3) Pa) (rename (· + 3) X)) := by
      have hvar : HasZeroType Γ₃ (.var 2) (rename (· + 3) A₁) :=
        HasQTypeM.var (σ := .zero) (Γ := Γ₃) (i := 2) (A₀ := A₁) rfl hA₁₃
      simpa [A₁, rename_interpPoly] using hvar
    have hx1_3 : HasZeroType Γ₃ (.var 1) (interpPoly Q₂ (rename (· + 3) Pa) (rename (· + 3) X)) := by
      have hvar : HasZeroType Γ₃ (.var 1) (rename (· + 2) (rename (· + 1) A₂)) :=
        HasQTypeM.var (σ := .zero) (Γ := Γ₃) (i := 1) (A₀ := rename (· + 1) A₂) rfl
          (by rw [rename_rename]; exact hA₂₃)
      have heq : rename (· + 2) (rename (· + 1) A₂) = interpPoly Q₂ (rename (· + 3) Pa) (rename (· + 3) X) := by
        rw [rename_rename]; simp [A₂, rename_interpPoly]
      rwa [heq] at hvar
    have hAll₁ := ih₁ hPa₃ hX₃ hM₃ hx2
    have hAll₂ := ih₂ hPa₃ hX₃ hM₃ hx1_3
    have hInner : HasZeroType Γ₃
        (.sigma .one (allPoly Q₁ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 2))
          (rename (· + 1) (allPoly Q₂ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1))))
        (.univ l) := by
      simpa [uMax] using HasQTypeM.sigma hAll₁ (hasQTypeM_weaken0 hAll₂)
    simpa [uMax] using HasQTypeM.sigma hA₁ (HasQTypeM.sigma hA₂₁ (HasQTypeM.sigma hEqP hInner))

theorem indBoxStepTy_wf {Γ : Ctx} {P : PPolyDesc} {lp l : Nat} {Pa M : Term}
    (hPa : HasZeroType Γ Pa (.univ lp))
    (hM : HasZeroType (.box P Pa :: Γ) M (.univ l)) :
    HasZeroType Γ (indBoxStepTy P Pa M) (.univ (uMax lp l)) := by
  dsimp only [indBoxStepTy]
  have hle₁ : lp ≤ uMax lp l := Nat.le_max_left lp l
  have hle₂ : l ≤ uMax lp l := Nat.le_max_right lp l
  have hFP : HasZeroType Γ (interpPoly P Pa (.box P Pa)) (.univ lp) :=
    interpPoly_wf_level P hPa (HasQTypeM.box hPa)
  let Γ₁ := interpPoly P Pa (.box P Pa) :: Γ
  have hPa₁ : HasZeroType Γ₁ (rename (· + 1) Pa) (.univ lp) := hasQTypeM_weaken0 hPa
  have hM₁ : HasZeroType (.box P (rename (· + 1) Pa) :: Γ₁) (rename (liftRen (· + 1)) M) (.univ l) := by
    simpa [HasZeroType, Γ₁, rename, zeroVec] using
      hasQTypeM_weaken_under1 (W := interpPoly P Pa (.box P Pa)) hM
  have hFP₁ : HasZeroType Γ₁ (rename (· + 1) (interpPoly P Pa (.box P Pa))) (.univ lp) :=
    hasQTypeM_weaken0 hFP
  have hv0 : HasZeroType Γ₁ (.var 0)
      (interpPoly P (rename (· + 1) Pa) (.box P (rename (· + 1) Pa))) := by
    have hvar := HasQTypeM.var (σ := .zero) (Γ := Γ₁) (i := 0)
      (A₀ := interpPoly P Pa (.box P Pa)) rfl hFP₁
    simpa [HasZeroType, Mode.toGrade, unitVec_zero_eq_zeroVec, rename_interpPoly, rename] using hvar
  have hAll : HasZeroType Γ₁
      (allPoly P (rename (· + 1) Pa) (.box P (rename (· + 1) Pa)) (rename (liftRen (· + 1)) M)
        (.var 0)) (.univ (uMax lp l)) :=
    allPoly_wf P (HasQTypeM.cumul_le hle₁ hPa₁) (HasQTypeM.cumul_le hle₁ (HasQTypeM.box hPa₁))
      (HasQTypeM.cumul_le hle₂ hM₁) hv0
  let All := allPoly P (rename (· + 1) Pa) (.box P (rename (· + 1) Pa))
    (rename (liftRen (· + 1)) M) (.var 0)
  let Γ₂ := All :: Γ₁
  have hPa₂ : HasZeroType Γ₂ (rename (· + 2) Pa) (.univ lp) :=
    hasQTypeM_weaken_prefix [All, interpPoly P Pa (.box P Pa)] hPa
  have hM₂ : HasZeroType (.box P (rename (· + 2) Pa) :: Γ₂) (rename (liftRen (· + 2)) M) (.univ l) := by
    simpa [HasZeroType, Γ₂, Γ₁, rename, zeroVec] using
      hasQTypeM_weaken_under1_prefix [All, interpPoly P Pa (.box P Pa)] hM
  have hFP₂ : HasZeroType Γ₂ (rename (· + 2) (interpPoly P Pa (.box P Pa))) (.univ lp) :=
    hasQTypeM_weaken_prefix [All, interpPoly P Pa (.box P Pa)] hFP
  have hv1 : HasZeroType Γ₂ (.var 1)
      (interpPoly P (rename (· + 2) Pa) (.box P (rename (· + 2) Pa))) := by
    have hvar := HasQTypeM.var (σ := .zero) (Γ := Γ₂) (i := 1)
      (A₀ := interpPoly P Pa (.box P Pa)) rfl hFP₂
    simpa [HasZeroType, Mode.toGrade, unitVec_zero_eq_zeroVec, rename_interpPoly, rename] using hvar
  have hRet : HasZeroType Γ₂
      (subst0 (.roll P (rename (· + 2) Pa) (.var 1)) (rename (liftRen (· + 2)) M)) (.univ l) :=
    qtt_type_subst_zero hM₂ (HasQTypeM.roll hPa₂ hv1)
  simpa [uMax] using HasQTypeM.pi (HasQTypeM.cumul_le hle₁ hFP)
    (HasQTypeM.pi hAll (HasQTypeM.cumul_le hle₂ hRet))

/-! ## Indexed Polynomial Functor Well-Formedness (`interpIPoly_wf_level`, `allIPoly_wf`, `indIBoxStepTy_wf`) -/

/-- Well-typedness of a `0`-graded index environment `env` against polynomial index types `envTy`. -/
def EnvTyped (Γ : Ctx) (envTy : List PPolyDesc) (env : List Term) : Prop :=
  ∀ k P, lookupCtx envTy k = some P → HasZeroType Γ ((lookupCtx env k).getD .star) (.box P .unitTy)

theorem EnvTyped.singleton {Γ : Ctx} {I : PPolyDesc} {idx : Term}
    (hidx : HasZeroType Γ idx (.box I .unitTy)) : EnvTyped Γ [I] [idx] := by
  intro k P hlk
  cases k with
  | zero =>
    simp only [lookupCtx, Option.some.injEq] at hlk
    subst hlk; exact hidx
  | succ k => cases hlk

theorem EnvTyped.cons {Γ : Ctx} {P : PPolyDesc} {t : Term} {envTy : List PPolyDesc} {env : List Term}
    (ht : HasZeroType Γ t (.box P .unitTy)) (henv : EnvTyped Γ envTy env) :
    EnvTyped Γ (P :: envTy) (t :: env) := by
  intro k Q hlk
  cases k with
  | zero =>
    simp only [lookupCtx, Option.some.injEq] at hlk
    subst hlk; exact ht
  | succ k => exact henv k Q hlk

theorem EnvTyped.weaken0 {Γ : Ctx} {W : Term} {envTy : List PPolyDesc} {env : List Term}
    (henv : EnvTyped Γ envTy env) :
    EnvTyped (W :: Γ) envTy (shiftEnv 1 env) := by
  intro k P hlk
  have h := hasQTypeM_weaken0 (W := W) (henv k P hlk)
  simp only [shiftEnv, lookupCtx_map]
  cases hlk_e : lookupCtx env k with
  | none =>
    rw [hlk_e] at h; exact h
  | some t =>
    rw [hlk_e] at h; exact h

theorem EnvTyped.weaken_prefix {Γ : Ctx} (Δ : Ctx) {envTy : List PPolyDesc} {env : List Term}
    (henv : EnvTyped Γ envTy env) :
    EnvTyped (Δ ++ Γ) envTy (shiftEnv Δ.length env) := by
  intro k P hlk
  have h := hasQTypeM_weaken_prefix Δ (henv k P hlk)
  simp only [shiftEnv, lookupCtx_map]
  cases hlk_e : lookupCtx env k with
  | none =>
    rw [hlk_e] at h
    simpa [HasZeroType, zeroVec_append, rename] using h
  | some t =>
    rw [hlk_e] at h
    simpa [HasZeroType, zeroVec_append, rename] using h

theorem checkPoly_sound {Γ : Ctx} {envTy : List PPolyDesc} {env : List Term}
    (henv : EnvTyped Γ envTy env) (e : PolyValExpr) :
    (∀ P Q, checkPolyLayer envTy P Q e = true →
      HasZeroType Γ (evalPolyValExpr env P e) (interpPoly Q .unitTy (.box P .unitTy))) ∧
    (∀ P, checkPolyBox envTy P e = true →
      HasZeroType Γ (evalPolyValExpr env P e) (.box P .unitTy)) := by
  induction e with
  | ivar k =>
    constructor
    · intro P Q hc
      cases Q with
      | recVar =>
        simp only [checkPolyLayer, checkPolyBox, decide_eq_true_eq] at hc
        exact henv k P hc
      | void | unit | param | sum _ _ | prod _ _ => simp [checkPolyLayer] at hc
    · intro P hc
      simp only [checkPolyBox, decide_eq_true_eq] at hc
      exact henv k P hc
  | star =>
    constructor
    · intro P Q hc
      cases Q with
      | unit | param => exact HasQTypeM.star
      | void | recVar | sum _ _ | prod _ _ => simp [checkPolyLayer, checkPolyBox] at hc
    · intro P hc; simp [checkPolyBox] at hc
  | inl P₁ P₂ e ih =>
    constructor
    · intro P Q hc
      cases Q with
      | sum Q₁ Q₂ =>
        simp only [checkPolyLayer, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨rfl, rfl⟩, he⟩
        exact HasQTypeM.inl (interpPoly_wf_level P₁ HasQTypeM.unitTy (HasQTypeM.box HasQTypeM.unitTy))
          (interpPoly_wf_level P₂ HasQTypeM.unitTy (HasQTypeM.box HasQTypeM.unitTy)) (ih.1 P P₁ he)
      | void | unit | param | recVar | prod _ _ => simp [checkPolyLayer, checkPolyBox] at hc
    · intro P hc; simp [checkPolyBox] at hc
  | inr P₁ P₂ e ih =>
    constructor
    · intro P Q hc
      cases Q with
      | sum Q₁ Q₂ =>
        simp only [checkPolyLayer, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨rfl, rfl⟩, he⟩
        exact HasQTypeM.inr (interpPoly_wf_level P₁ HasQTypeM.unitTy (HasQTypeM.box HasQTypeM.unitTy))
          (interpPoly_wf_level P₂ HasQTypeM.unitTy (HasQTypeM.box HasQTypeM.unitTy)) (ih.1 P P₂ he)
      | void | unit | param | recVar | prod _ _ => simp [checkPolyLayer, checkPolyBox] at hc
    · intro P hc; simp [checkPolyBox] at hc
  | pair P₁ P₂ e₁ e₂ ih₁ ih₂ =>
    constructor
    · intro P Q hc
      cases Q with
      | prod Q₁ Q₂ =>
        simp only [checkPolyLayer, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩
        have hA₁ := interpPoly_wf_level P₁ HasQTypeM.unitTy (Γ := Γ) ((HasQTypeM.box (P := P) HasQTypeM.unitTy))
        have hA₂ := interpPoly_wf_level P₂ HasQTypeM.unitTy (Γ := Γ) ((HasQTypeM.box (P := P) HasQTypeM.unitTy))
        have hB : HasZeroType (interpPoly P₁ .unitTy (.box P .unitTy) :: Γ)
            (rename (· + 1) (interpPoly P₂ .unitTy (.box P .unitTy))) (.univ 0) := hasQTypeM_weaken0 hA₂
        have hb : HasZeroType Γ (evalPolyValExpr env P e₂)
            (subst0 (evalPolyValExpr env P e₁) (rename (· + 1) (interpPoly P₂ .unitTy (.box P .unitTy)))) := by
          rw [subst0_rename_one]; exact ih₂.1 P P₂ h₂
        have hp := HasQTypeM.pair (σ := .zero) (q := .one) hA₁ hB (ih₁.1 P P₁ h₁) hb
        simpa [HasZeroType, Mode.toGrade, Grade.mul, addVec_zeroVec, evalPolyValExpr, interpPoly] using hp
      | void | unit | param | recVar | sum _ _ => simp [checkPolyLayer, checkPolyBox] at hc
    · intro P hc; simp [checkPolyBox] at hc
  | roll P' e ih =>
    constructor
    · intro P Q hc
      cases Q with
      | recVar =>
        simp only [checkPolyLayer, checkPolyBox, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨rfl, he⟩
        exact HasQTypeM.roll HasQTypeM.unitTy (ih.1 P' P' he)
      | void | unit | param | sum _ _ | prod _ _ => simp [checkPolyLayer] at hc
    · intro P hc
      simp only [checkPolyBox, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨rfl, he⟩
      exact HasQTypeM.roll HasQTypeM.unitTy (ih.1 P' P' he)

theorem checkPolyBox_sound {Γ : Ctx} {envTy : List PPolyDesc} {env : List Term} {P : PPolyDesc}
    {e : PolyValExpr} (henv : EnvTyped Γ envTy env) (hc : checkPolyBox envTy P e = true) :
    HasZeroType Γ (evalPolyValExpr env P e) (.box P .unitTy) :=
  (checkPoly_sound henv e).2 P hc

theorem interpIPoly_wf_level {Γ : Ctx} {I : PPolyDesc} {D_root D : IPolyDesc}
    {envTy : List PPolyDesc} {env : List Term} {Pa : Term} {l : Nat}
    (hwf_root : wfIPolyDesc I [I] D_root = true)
    (hwf : wfIPolyDesc I envTy D = true)
    (hPa : HasZeroType Γ Pa (.univ l))
    (henv : EnvTyped Γ envTy env) :
    HasZeroType Γ (interpIPoly I D_root D Pa env) (.univ l) := by
  induction D generalizing Γ envTy env Pa with
  | void => exact HasQTypeM.cumul_zero l HasQTypeM.emptyTy
  | unit => exact HasQTypeM.cumul_zero l HasQTypeM.unitTy
  | constBox Q => exact HasQTypeM.cumul_zero l (HasQTypeM.box HasQTypeM.unitTy)
  | param => exact hPa
  | recVar idx =>
    exact HasQTypeM.ibox hwf_root hPa (checkPolyBox_sound henv hwf)
  | existsIdx P_k D ih =>
    have hv0 : HasZeroType (.box P_k .unitTy :: Γ) (.var 0) (.box P_k .unitTy) :=
      HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
    have hB := ih hwf (hasQTypeM_weaken0 hPa) (EnvTyped.cons hv0 (EnvTyped.weaken0 henv))
    simpa [interpIPoly, uMax] using
      HasQTypeM.sigma (q := .zero) (HasQTypeM.box (P := P_k) HasQTypeM.unitTy) hB
  | guardEq lhs rhs D ih =>
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    rcases hwf with ⟨⟨hl, hr⟩, hD⟩
    have hEq : HasZeroType Γ
        (.eqTy (.box I .unitTy) (evalPolyValExpr env I lhs) (evalPolyValExpr env I rhs)) (.univ 0) :=
      HasQTypeM.eqTy (HasQTypeM.box HasQTypeM.unitTy) (checkPolyBox_sound henv hl)
        (checkPolyBox_sound henv hr)
    have hB := ih hD (hasQTypeM_weaken0 hPa)
      (EnvTyped.weaken0 (W := .eqTy (.box I .unitTy) (evalPolyValExpr env I lhs) (evalPolyValExpr env I rhs)) henv)
    simpa [interpIPoly, uMax] using HasQTypeM.sigma (q := .zero) hEq hB
  | sum D₁ D₂ ih₁ ih₂ =>
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    simpa [interpIPoly, uMax] using HasQTypeM.sumTy (ih₁ hwf.1 hPa henv) (ih₂ hwf.2 hPa henv)
  | prod D₁ D₂ ih₁ ih₂ =>
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    simpa [interpIPoly, uMax] using
      HasQTypeM.sigma (q := .one) (ih₁ hwf.1 hPa henv) (hasQTypeM_weaken0 (ih₂ hwf.2 hPa henv))

theorem allIPoly_wf {Γ : Ctx} {I : PPolyDesc} {D_root D : IPolyDesc}
    {envTy : List PPolyDesc} {env : List Term} {Pa M v : Term} {l : Nat}
    (hwf_root : wfIPolyDesc I [I] D_root = true)
    (hwf : wfIPolyDesc I envTy D = true)
    (hPa : HasZeroType Γ Pa (.univ l))
    (henv : EnvTyped Γ envTy env)
    (hM : HasZeroType (.ibox I D_root (rename (· + 1) Pa) (.var 0) :: .box I .unitTy :: Γ) M (.univ l))
    (hv : HasZeroType Γ v (interpIPoly I D_root D Pa env)) :
    HasZeroType Γ (allIPoly I D_root D Pa env M v) (.univ l) := by
  induction D generalizing Γ envTy env Pa M v with
  | void => exact HasQTypeM.cumul_zero l HasQTypeM.emptyTy
  | unit =>
    have hEq : HasZeroType Γ (.eqTy .unitTy .star v) (.univ 0) :=
      HasQTypeM.eqTy HasQTypeM.unitTy HasQTypeM.star hv
    have hSig : HasZeroType Γ (.sigma .zero (.eqTy .unitTy .star v) .unitTy) (.univ 0) := by
      simpa [uMax] using HasQTypeM.sigma hEq HasQTypeM.unitTy
    exact HasQTypeM.cumul_zero l hSig
  | constBox Q =>
    have hx0 : HasZeroType (.box Q .unitTy :: Γ) (.var 0) (.box Q .unitTy) :=
      HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
    have hv1 : HasZeroType (.box Q .unitTy :: Γ) (rename (· + 1) v) (.box Q .unitTy) :=
      hasQTypeM_weaken0 hv
    have hEq : HasZeroType (.box Q .unitTy :: Γ) (.eqTy (.box Q .unitTy) (.var 0) (rename (· + 1) v)) (.univ 0) :=
      HasQTypeM.eqTy (HasQTypeM.box HasQTypeM.unitTy) hx0 hv1
    have hSig : HasZeroType (.box Q .unitTy :: Γ)
        (.sigma .zero (.eqTy (.box Q .unitTy) (.var 0) (rename (· + 1) v)) (.box Q .unitTy)) (.univ 0) := by
      simpa [HasZeroType, uMax] using HasQTypeM.sigma hEq (HasQTypeM.box HasQTypeM.unitTy)
    have hIs : HasZeroType Γ (allIPoly I D_root (.constBox Q) Pa env M v) (.univ 0) := by
      simpa [allIPoly, uMax] using HasQTypeM.isect (HasQTypeM.box HasQTypeM.unitTy) hSig
    exact HasQTypeM.cumul_zero l hIs
  | param =>
    dsimp only [allIPoly]
    have hPa₁ : HasZeroType (Pa :: Γ) (rename (· + 1) Pa) (.univ l) := hasQTypeM_weaken0 hPa
    have hx0 : HasZeroType (Pa :: Γ) (.var 0) (rename (· + 1) Pa) :=
      HasQTypeM.var (σ := .zero) (Γ := Pa :: Γ) (i := 0) (A₀ := Pa) rfl hPa₁
    have hv₁ : HasZeroType (Pa :: Γ) (rename (· + 1) v) (rename (· + 1) Pa) := hasQTypeM_weaken0 hv
    have hEq : HasZeroType (Pa :: Γ)
        (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v)) (.univ l) :=
      HasQTypeM.eqTy hPa₁ hx0 hv₁
    have hPa₂ : HasZeroType (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v) :: Pa :: Γ)
        (rename (· + 2) Pa) (.univ l) :=
      hasQTypeM_weaken_prefix [.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v), Pa] hPa
    simpa [uMax] using HasQTypeM.isect hPa (HasQTypeM.sigma hEq hPa₂)
  | recVar idx =>
    have hi : HasZeroType Γ (evalPolyValExpr env I idx) (.box I .unitTy) :=
      checkPolyBox_sound henv hwf
    have hv' : HasZeroType Γ v
        (subst0 (evalPolyValExpr env I idx) (.ibox I D_root (rename (· + 1) Pa) (.var 0))) := by
      have hs : subst0 (evalPolyValExpr env I idx) (.ibox I D_root (rename (· + 1) Pa) (.var 0)) =
          .ibox I D_root Pa (evalPolyValExpr env I idx) := by
        show Term.ibox I D_root (subst0 _ (rename (· + 1) Pa)) _ = _
        rw [subst0_rename_one]; rfl
      rw [hs]; exact hv
    exact qtt_type_subst2_zero hM hi hv'
  | existsIdx P_k D ih =>
    dsimp only [allIPoly]
    let B_ty := interpIPoly I D_root D (rename (· + 1) Pa) (.var 0 :: shiftEnv 1 env)
    let Sig := Term.sigma .zero (.box P_k .unitTy) B_ty
    have hB : HasZeroType (.box P_k .unitTy :: Γ) B_ty (.univ l) :=
      interpIPoly_wf_level hwf_root hwf (hasQTypeM_weaken0 hPa)
        (EnvTyped.cons (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)) (EnvTyped.weaken0 henv))
    have hSig : HasZeroType Γ Sig (.univ l) := by
      simpa [Sig, uMax] using HasQTypeM.sigma (HasQTypeM.box HasQTypeM.unitTy) hB
    let Γ₂ := B_ty :: .box P_k .unitTy :: Γ
    have hSig₂ : HasZeroType Γ₂ (rename (· + 2) Sig) (.univ l) :=
      hasQTypeM_weaken_prefix [B_ty, .box P_k .unitTy] hSig
    have hv₂ : HasZeroType Γ₂ (rename (· + 2) v) (rename (· + 2) Sig) :=
      hasQTypeM_weaken_prefix [B_ty, .box P_k .unitTy] hv
    have hB_cod : HasZeroType (.box P_k .unitTy :: Γ₂) (rename (liftRen (· + 2)) B_ty) (.univ l) := by
      simpa [HasZeroType, Γ₂, rename, zeroVec] using
        hasQTypeM_weaken_under1_prefix [B_ty, .box P_k .unitTy] hB
    have hx1 : HasZeroType Γ₂ (.var 1) (.box P_k .unitTy) :=
      HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
    have hB_sub : subst0 (.var 1) (rename (liftRen (· + 2)) B_ty) = rename (· + 1) B_ty := by
      rw [subst0, psubst_rename, rename_eq_psubst]
      exact psubst_ext B_ty (fun | 0 => rfl | _ + 1 => rfl)
    have hB₁ : HasZeroType Γ₂ (rename (· + 1) B_ty) (.univ l) := hasQTypeM_weaken0 hB
    have hx0 : HasZeroType Γ₂ (.var 0) (subst0 (.var 1) (rename (liftRen (· + 2)) B_ty)) := by
      rw [hB_sub]; exact HasZeroType.varAt rfl rfl hB₁
    have hPair : HasZeroType Γ₂
        (.pair .zero (.box P_k .unitTy) (rename (liftRen (· + 2)) B_ty) (.var 1) (.var 0))
        (rename (· + 2) Sig) := by
      have hp := HasQTypeM.pair (σ := .zero) (q := .zero) (HasQTypeM.box HasQTypeM.unitTy) hB_cod hx1 hx0
      simpa [HasZeroType, Mode.toGrade, Grade.mul, addVec_zeroVec, Sig, rename] using hp
    let EqP := Term.eqTy (rename (· + 2) Sig)
      (.pair .zero (.box P_k .unitTy) (rename (liftRen (· + 2)) B_ty) (.var 1) (.var 0))
      (rename (· + 2) v)
    have hEqP : HasZeroType Γ₂ EqP (.univ l) := HasQTypeM.eqTy hSig₂ hPair hv₂
    let Γ₃ := EqP :: Γ₂
    have hM₃ : HasZeroType (.ibox I D_root (rename (· + 1) (rename (· + 3) Pa)) (.var 0) :: .box I .unitTy :: Γ₃)
        (rename (liftRen (liftRen (· + 3))) M) (.univ l) := by
      simpa [HasZeroType, Γ₃, Γ₂, rename, liftRen, zeroVec, rename_lift1_shift] using
        hasQTypeM_weaken_under2_prefix [EqP, B_ty, .box P_k .unitTy] hM
    have hx2 : HasZeroType Γ₃ (.var 2) (.box P_k .unitTy) :=
      HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
    have henv₃ : EnvTyped Γ₃ (P_k :: envTy) (.var 2 :: shiftEnv 3 env) :=
      EnvTyped.cons hx2 (EnvTyped.weaken_prefix [EqP, B_ty, .box P_k .unitTy] henv)
    have hPa₃ : HasZeroType Γ₃ (rename (· + 3) Pa) (.univ l) :=
      hasQTypeM_weaken_prefix [EqP, B_ty, .box P_k .unitTy] hPa
    have hB₃ : HasZeroType Γ₃ (rename (· + 2) B_ty) (.univ l) :=
      hasQTypeM_weaken_prefix [EqP, B_ty] hB
    have hl : (shiftEnv 1 env).map (rename (· + 2)) = shiftEnv 3 env := by
      simp only [shiftEnv, List.map_map]
      apply List.map_congr_left; intro t _; dsimp only [Function.comp_def]; rw [rename_rename]
    have hB₃_eq : rename (· + 2) B_ty = interpIPoly I D_root D (rename (· + 3) Pa) (.var 2 :: shiftEnv 3 env) := by
      dsimp only [B_ty]; rw [rename_interpIPoly, rename_rename, List.map_cons, hl]; rfl
    have hx1_3 : HasZeroType Γ₃ (.var 1) (interpIPoly I D_root D (rename (· + 3) Pa) (.var 2 :: shiftEnv 3 env)) :=
      HasZeroType.varAt rfl hB₃_eq (hB₃_eq ▸ hB₃)
    have hAll := ih hwf hPa₃ henv₃ hM₃ hx1_3
    simpa [uMax] using HasQTypeM.sigma (HasQTypeM.box HasQTypeM.unitTy) (HasQTypeM.sigma hB (HasQTypeM.sigma hEqP hAll))
  | guardEq lhs rhs D ih =>
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    rcases hwf with ⟨⟨hl, hr⟩, hD⟩
    dsimp only [allIPoly]
    let Eq_ty := Term.eqTy (.box I .unitTy) (evalPolyValExpr env I lhs) (evalPolyValExpr env I rhs)
    let B_ty := interpIPoly I D_root D (rename (· + 1) Pa) (shiftEnv 1 env)
    let Sig := Term.sigma .zero Eq_ty B_ty
    have hEq_ty : HasZeroType Γ Eq_ty (.univ 0) :=
      HasQTypeM.eqTy (HasQTypeM.box HasQTypeM.unitTy) (checkPolyBox_sound henv hl) (checkPolyBox_sound henv hr)
    have hB : HasZeroType (Eq_ty :: Γ) B_ty (.univ l) :=
      interpIPoly_wf_level hwf_root hD (hasQTypeM_weaken0 hPa) (EnvTyped.weaken0 henv)
    have hSig : HasZeroType Γ Sig (.univ l) := by
      simpa [Sig, uMax] using HasQTypeM.sigma hEq_ty hB
    let Γ₂ := B_ty :: Eq_ty :: Γ
    have hSig₂ : HasZeroType Γ₂ (rename (· + 2) Sig) (.univ l) :=
      hasQTypeM_weaken_prefix [B_ty, Eq_ty] hSig
    have hv₂ : HasZeroType Γ₂ (rename (· + 2) v) (rename (· + 2) Sig) :=
      hasQTypeM_weaken_prefix [B_ty, Eq_ty] hv
    have hEq_ty₂ : HasZeroType Γ₂ (rename (· + 2) Eq_ty) (.univ 0) :=
      hasQTypeM_weaken_prefix [B_ty, Eq_ty] hEq_ty
    have hB_cod : HasZeroType (rename (· + 2) Eq_ty :: Γ₂) (rename (liftRen (· + 2)) B_ty) (.univ l) := by
      simpa [HasZeroType, Γ₂, zeroVec, rename] using
        hasQTypeM_weaken_under1_prefix [B_ty, Eq_ty] hB
    have hx1 : HasZeroType Γ₂ (.var 1) (rename (· + 2) Eq_ty) :=
      HasZeroType.varAt rfl rfl hEq_ty₂
    have hB_sub : subst0 (.var 1) (rename (liftRen (· + 2)) B_ty) = rename (· + 1) B_ty := by
      rw [subst0, psubst_rename, rename_eq_psubst]
      exact psubst_ext B_ty (fun | 0 => rfl | _ + 1 => rfl)
    have hB₁ : HasZeroType Γ₂ (rename (· + 1) B_ty) (.univ l) := hasQTypeM_weaken0 hB
    have hx0 : HasZeroType Γ₂ (.var 0) (subst0 (.var 1) (rename (liftRen (· + 2)) B_ty)) := by
      rw [hB_sub]; exact HasZeroType.varAt rfl rfl hB₁
    have hPair : HasZeroType Γ₂
        (.pair .zero (rename (· + 2) Eq_ty) (rename (liftRen (· + 2)) B_ty) (.var 1) (.var 0))
        (rename (· + 2) Sig) := by
      have hp := HasQTypeM.pair (σ := .zero) (q := .zero) hEq_ty₂ hB_cod hx1 hx0
      simpa [HasZeroType, Mode.toGrade, Grade.mul, addVec_zeroVec, Sig, rename] using hp
    let EqP := Term.eqTy (rename (· + 2) Sig)
      (.pair .zero (rename (· + 2) Eq_ty) (rename (liftRen (· + 2)) B_ty) (.var 1) (.var 0))
      (rename (· + 2) v)
    have hEqP : HasZeroType Γ₂ EqP (.univ l) := HasQTypeM.eqTy hSig₂ hPair hv₂
    let Γ₃ := EqP :: Γ₂
    have hM₃ : HasZeroType (.ibox I D_root (rename (· + 1) (rename (· + 3) Pa)) (.var 0) :: .box I .unitTy :: Γ₃)
        (rename (liftRen (liftRen (· + 3))) M) (.univ l) := by
      simpa [HasZeroType, Γ₃, Γ₂, rename, liftRen, zeroVec, rename_lift1_shift] using
        hasQTypeM_weaken_under2_prefix [EqP, B_ty, Eq_ty] hM
    have henv₃ : EnvTyped Γ₃ envTy (shiftEnv 3 env) :=
      EnvTyped.weaken_prefix [EqP, B_ty, Eq_ty] henv
    have hPa₃ : HasZeroType Γ₃ (rename (· + 3) Pa) (.univ l) :=
      hasQTypeM_weaken_prefix [EqP, B_ty, Eq_ty] hPa
    have hB₃ : HasZeroType Γ₃ (rename (· + 2) B_ty) (.univ l) :=
      hasQTypeM_weaken_prefix [EqP, B_ty] hB
    have hl : (shiftEnv 1 env).map (rename (· + 2)) = shiftEnv 3 env := by
      simp only [shiftEnv, List.map_map]
      apply List.map_congr_left; intro t _; dsimp only [Function.comp_def]; rw [rename_rename]
    have hB₃_eq : rename (· + 2) B_ty = interpIPoly I D_root D (rename (· + 3) Pa) (shiftEnv 3 env) := by
      dsimp only [B_ty]; rw [rename_interpIPoly, rename_rename, hl]
    have hx1_3 : HasZeroType Γ₃ (.var 1) (interpIPoly I D_root D (rename (· + 3) Pa) (shiftEnv 3 env)) :=
      HasZeroType.varAt rfl hB₃_eq (hB₃_eq ▸ hB₃)
    have hAll := ih hD hPa₃ henv₃ hM₃ hx1_3
    simpa [uMax] using HasQTypeM.sigma hEq_ty (HasQTypeM.sigma hB (HasQTypeM.sigma hEqP hAll))
  | sum D₁ D₂ ih₁ ih₂ =>
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    rcases hwf with ⟨hwf₁, hwf₂⟩
    dsimp only [allIPoly]
    let A₁ := interpIPoly I D_root D₁ Pa env
    let A₂ := interpIPoly I D_root D₂ Pa env
    let S := Term.sumTy A₁ A₂
    have hA₁ : HasZeroType Γ A₁ (.univ l) := interpIPoly_wf_level hwf_root hwf₁ hPa henv
    have hA₂ : HasZeroType Γ A₂ (.univ l) := interpIPoly_wf_level hwf_root hwf₂ hPa henv
    have hS : HasZeroType Γ S (.univ l) := by simpa [S, uMax] using HasQTypeM.sumTy hA₁ hA₂
    -- Left summand
    have hS₁L := hasQTypeM_weaken0 (W := A₁) hS
    have hA₁₁L := hasQTypeM_weaken0 (W := A₁) hA₁
    have hA₂₁L := hasQTypeM_weaken0 (W := A₁) hA₂
    have hv₁L := hasQTypeM_weaken0 (W := A₁) hv
    have hx0L : HasZeroType (A₁ :: Γ) (.var 0) (rename (· + 1) A₁) :=
      HasZeroType.varAt rfl rfl hA₁₁L
    let EqL := Term.eqTy (rename (· + 1) S)
      (.inl (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) v)
    have hEqL : HasZeroType (A₁ :: Γ) EqL (.univ l) :=
      HasQTypeM.eqTy hS₁L (HasQTypeM.inl hA₁₁L hA₂₁L hx0L) hv₁L
    have hM₂L : HasZeroType (.ibox I D_root (rename (· + 1) (rename (· + 2) Pa)) (.var 0) :: .box I .unitTy :: EqL :: A₁ :: Γ)
        (rename (liftRen (liftRen (· + 2))) M) (.univ l) := by
      simpa [HasZeroType, rename, liftRen, zeroVec, rename_lift1_shift] using
        hasQTypeM_weaken_under2_prefix [EqL, A₁] hM
    have hA₁₂L : HasZeroType (EqL :: A₁ :: Γ) (rename (· + 2) A₁) (.univ l) :=
      hasQTypeM_weaken_prefix [EqL, A₁] hA₁
    have hA₁₂L_eq : rename (· + 2) A₁ = interpIPoly I D_root D₁ (rename (· + 2) Pa) (shiftEnv 2 env) := by
      dsimp only [A₁, shiftEnv]; rw [rename_interpIPoly]
    have hx1L : HasZeroType (EqL :: A₁ :: Γ) (.var 1) (interpIPoly I D_root D₁ (rename (· + 2) Pa) (shiftEnv 2 env)) :=
      HasZeroType.varAt rfl hA₁₂L_eq (hA₁₂L_eq ▸ hA₁₂L)
    have hAllL := ih₁ hwf₁ (hasQTypeM_weaken_prefix [EqL, A₁] hPa) (EnvTyped.weaken_prefix [EqL, A₁] henv) hM₂L hx1L
    have hLeft : HasZeroType Γ (.sigma .zero A₁ (.sigma .zero EqL
        (allIPoly I D_root D₁ (rename (· + 2) Pa) (shiftEnv 2 env) (rename (liftRen (liftRen (· + 2))) M) (.var 1))))
        (.univ l) := by
      simpa [uMax] using HasQTypeM.sigma hA₁ (HasQTypeM.sigma hEqL hAllL)
    -- Right summand
    have hS₁R := hasQTypeM_weaken0 (W := A₂) hS
    have hA₁₁R := hasQTypeM_weaken0 (W := A₂) hA₁
    have hA₂₁R := hasQTypeM_weaken0 (W := A₂) hA₂
    have hv₁R := hasQTypeM_weaken0 (W := A₂) hv
    have hx0R : HasZeroType (A₂ :: Γ) (.var 0) (rename (· + 1) A₂) :=
      HasZeroType.varAt rfl rfl hA₂₁R
    let EqR := Term.eqTy (rename (· + 1) S)
      (.inr (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) v)
    have hEqR : HasZeroType (A₂ :: Γ) EqR (.univ l) :=
      HasQTypeM.eqTy hS₁R (HasQTypeM.inr hA₁₁R hA₂₁R hx0R) hv₁R
    have hM₂R : HasZeroType (.ibox I D_root (rename (· + 1) (rename (· + 2) Pa)) (.var 0) :: .box I .unitTy :: EqR :: A₂ :: Γ)
        (rename (liftRen (liftRen (· + 2))) M) (.univ l) := by
      simpa [HasZeroType, rename, liftRen, zeroVec, rename_lift1_shift] using
        hasQTypeM_weaken_under2_prefix [EqR, A₂] hM
    have hA₂₂R : HasZeroType (EqR :: A₂ :: Γ) (rename (· + 2) A₂) (.univ l) :=
      hasQTypeM_weaken_prefix [EqR, A₂] hA₂
    have hA₂₂R_eq : rename (· + 2) A₂ = interpIPoly I D_root D₂ (rename (· + 2) Pa) (shiftEnv 2 env) := by
      dsimp only [A₂, shiftEnv]; rw [rename_interpIPoly]
    have hx1R : HasZeroType (EqR :: A₂ :: Γ) (.var 1) (interpIPoly I D_root D₂ (rename (· + 2) Pa) (shiftEnv 2 env)) :=
      HasZeroType.varAt rfl hA₂₂R_eq (hA₂₂R_eq ▸ hA₂₂R)
    have hAllR := ih₂ hwf₂ (hasQTypeM_weaken_prefix [EqR, A₂] hPa) (EnvTyped.weaken_prefix [EqR, A₂] henv) hM₂R hx1R
    have hRight : HasZeroType Γ (.sigma .zero A₂ (.sigma .zero EqR
        (allIPoly I D_root D₂ (rename (· + 2) Pa) (shiftEnv 2 env) (rename (liftRen (liftRen (· + 2))) M) (.var 1))))
        (.univ l) := by
      simpa [uMax] using HasQTypeM.sigma hA₂ (HasQTypeM.sigma hEqR hAllR)
    simpa [uMax] using HasQTypeM.sumTy hLeft hRight
  | prod D₁ D₂ ih₁ ih₂ =>
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    rcases hwf with ⟨hwf₁, hwf₂⟩
    dsimp only [allIPoly]
    let A₁ := interpIPoly I D_root D₁ Pa env
    let A₂ := interpIPoly I D_root D₂ Pa env
    let Pr := Term.sigma .one A₁ (rename (· + 1) A₂)
    have hA₁ : HasZeroType Γ A₁ (.univ l) := interpIPoly_wf_level hwf_root hwf₁ hPa henv
    have hA₂ : HasZeroType Γ A₂ (.univ l) := interpIPoly_wf_level hwf_root hwf₂ hPa henv
    have hA₂₁ : HasZeroType (A₁ :: Γ) (rename (· + 1) A₂) (.univ l) := hasQTypeM_weaken0 hA₂
    have hPr : HasZeroType Γ Pr (.univ l) := by simpa [Pr, uMax] using HasQTypeM.sigma hA₁ hA₂₁
    let Γ₂ := rename (· + 1) A₂ :: A₁ :: Γ
    have hPr₂ : HasZeroType Γ₂ (rename (· + 2) Pr) (.univ l) :=
      hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hPr
    have hv₂ : HasZeroType Γ₂ (rename (· + 2) v) (rename (· + 2) Pr) :=
      hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hv
    have hA₁₂ : HasZeroType Γ₂ (rename (· + 2) A₁) (.univ l) :=
      hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hA₁
    have hA₂₂ : HasZeroType Γ₂ (rename (· + 2) A₂) (.univ l) :=
      hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hA₂
    have hA₂_cod : HasZeroType (rename (· + 2) A₁ :: Γ₂)
        (rename (liftRen (· + 2)) (rename (· + 1) A₂)) (.univ l) := by
      have h := hasQTypeM_weaken0 (W := rename (· + 2) A₁) hA₂₂
      have heq : rename (· + 1) (rename (· + 2) A₂) =
          rename (liftRen (· + 2)) (rename (· + 1) A₂) := by
        rw [rename_rename, rename_rename]
        exact rename_ext A₂ (fun i => by simp [liftRen])
      rwa [heq] at h
    have hx1 : HasZeroType Γ₂ (.var 1) (rename (· + 2) A₁) :=
      HasZeroType.varAt rfl rfl hA₁₂
    have hx0 : HasZeroType Γ₂ (.var 0)
        (subst0 (.var 1) (rename (liftRen (· + 2)) (rename (· + 1) A₂))) := by
      have hsub : subst0 (.var 1) (rename (liftRen (· + 2)) (rename (· + 1) A₂)) =
          rename (· + 1) (rename (· + 1) A₂) := by
        rw [rename_rename, rename_rename, subst0, psubst_rename, rename_eq_psubst]
        exact psubst_ext A₂ (fun i => by simp [liftRen, consSub, varSub])
      rw [hsub]
      exact HasZeroType.varAt rfl rfl (by rw [rename_rename]; exact hA₂₂)
    have hPair : HasZeroType Γ₂
        (.pair .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) (rename (· + 1) A₂))
          (.var 1) (.var 0)) (rename (· + 2) Pr) := by
      have hp := HasQTypeM.pair (σ := .zero) (q := .one) hA₁₂ hA₂_cod hx1 hx0
      simpa [HasZeroType, Mode.toGrade, Grade.mul, addVec_zeroVec, Pr, rename] using hp
    let EqP := Term.eqTy (rename (· + 2) Pr)
      (.pair .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) (rename (· + 1) A₂))
        (.var 1) (.var 0))
      (rename (· + 2) v)
    have hEqP : HasZeroType Γ₂ EqP (.univ l) := HasQTypeM.eqTy hPr₂ hPair hv₂
    let Γ₃ := EqP :: Γ₂
    have hM₃ : HasZeroType (.ibox I D_root (rename (· + 1) (rename (· + 3) Pa)) (.var 0) :: .box I .unitTy :: Γ₃)
        (rename (liftRen (liftRen (· + 3))) M) (.univ l) := by
      simpa [HasZeroType, Γ₃, Γ₂, rename, liftRen, zeroVec, rename_lift1_shift] using
        hasQTypeM_weaken_under2_prefix [EqP, rename (· + 1) A₂, A₁] hM
    have henv₃ : EnvTyped Γ₃ envTy (shiftEnv 3 env) :=
      EnvTyped.weaken_prefix [EqP, rename (· + 1) A₂, A₁] henv
    have hPa₃ : HasZeroType Γ₃ (rename (· + 3) Pa) (.univ l) :=
      hasQTypeM_weaken_prefix [EqP, rename (· + 1) A₂, A₁] hPa
    have hA₁₃ : HasZeroType Γ₃ (rename (· + 3) A₁) (.univ l) :=
      hasQTypeM_weaken_prefix [EqP, rename (· + 1) A₂, A₁] hA₁
    have hA₂₃ : HasZeroType Γ₃ (rename (· + 3) A₂) (.univ l) :=
      hasQTypeM_weaken_prefix [EqP, rename (· + 1) A₂, A₁] hA₂
    have hA₁₃_eq : rename (· + 3) A₁ = interpIPoly I D_root D₁ (rename (· + 3) Pa) (shiftEnv 3 env) := by
      dsimp only [A₁, shiftEnv]; rw [rename_interpIPoly]
    have hA₂₃_eq : rename (· + 2) (rename (· + 1) A₂) = interpIPoly I D_root D₂ (rename (· + 3) Pa) (shiftEnv 3 env) := by
      rw [rename_rename]; dsimp only [A₂, shiftEnv]; rw [rename_interpIPoly]
    have hx2 : HasZeroType Γ₃ (.var 2) (interpIPoly I D_root D₁ (rename (· + 3) Pa) (shiftEnv 3 env)) :=
      HasZeroType.varAt rfl hA₁₃_eq (hA₁₃_eq ▸ hA₁₃)
    have hx1_3 : HasZeroType Γ₃ (.var 1) (interpIPoly I D_root D₂ (rename (· + 3) Pa) (shiftEnv 3 env)) :=
      HasZeroType.varAt rfl hA₂₃_eq (by rw [← hA₂₃_eq, rename_rename]; exact hA₂₃)
    have hAll₁ := ih₁ hwf₁ hPa₃ henv₃ hM₃ hx2
    have hAll₂ := ih₂ hwf₂ hPa₃ henv₃ hM₃ hx1_3
    have hInner : HasZeroType Γ₃
        (.sigma .one (allIPoly I D_root D₁ (rename (· + 3) Pa) (shiftEnv 3 env) (rename (liftRen (liftRen (· + 3))) M) (.var 2))
          (rename (· + 1) (allIPoly I D_root D₂ (rename (· + 3) Pa) (shiftEnv 3 env) (rename (liftRen (liftRen (· + 3))) M) (.var 1))))
        (.univ l) := by
      simpa [uMax] using HasQTypeM.sigma hAll₁ (hasQTypeM_weaken0 hAll₂)
    simpa [uMax] using HasQTypeM.sigma hA₁ (HasQTypeM.sigma hA₂₁ (HasQTypeM.sigma hEqP hInner))

theorem indIBoxStepTy_wf {Γ : Ctx} {I : PPolyDesc} {D : IPolyDesc} {lp l : Nat} {Pa M : Term}
    (hwf : wfIPolyDesc I [I] D = true)
    (hPa : HasZeroType Γ Pa (.univ lp))
    (hM : HasZeroType (.ibox I D (rename (· + 1) Pa) (.var 0) :: .box I .unitTy :: Γ) M (.univ l)) :
    HasZeroType Γ (indIBoxStepTy I D Pa M) (.univ (uMax lp l)) := by
  dsimp only [indIBoxStepTy]
  have hle₁ : lp ≤ uMax lp l := Nat.le_max_left lp l
  have hle₂ : l ≤ uMax lp l := Nat.le_max_right lp l
  have hBoxI : ∀ Δ : Ctx, HasZeroType Δ (.box I .unitTy) (.univ 0) :=
    fun _ => HasQTypeM.box HasQTypeM.unitTy
  let Γ₁ := Term.box I .unitTy :: Γ
  have hi0 : HasZeroType Γ₁ (.var 0) (.box I .unitTy) := HasZeroType.varAt rfl rfl (hBoxI _)
  have hPa₁ : HasZeroType Γ₁ (rename (· + 1) Pa) (.univ lp) := hasQTypeM_weaken0 hPa
  have hFD : HasZeroType Γ₁ (interpIPoly I D D (rename (· + 1) Pa) [.var 0]) (.univ lp) :=
    interpIPoly_wf_level hwf hwf hPa₁ (EnvTyped.singleton hi0)
  let FD := interpIPoly I D D (rename (· + 1) Pa) [.var 0]
  let Γ₂ := FD :: Γ₁
  have hi1 : HasZeroType Γ₂ (.var 1) (.box I .unitTy) := HasZeroType.varAt rfl rfl (hBoxI _)
  have hPa₂ : HasZeroType Γ₂ (rename (· + 2) Pa) (.univ lp) :=
    hasQTypeM_weaken_prefix [FD, .box I .unitTy] hPa
  have hFD₁ : HasZeroType Γ₂ (rename (· + 1) FD) (.univ lp) := hasQTypeM_weaken0 hFD
  have hFD₁_eq : rename (· + 1) FD = interpIPoly I D D (rename (· + 2) Pa) [.var 1] := by
    dsimp only [FD]; rw [rename_interpIPoly, rename_rename]; rfl
  have hv0 : HasZeroType Γ₂ (.var 0) (interpIPoly I D D (rename (· + 2) Pa) [.var 1]) :=
    HasZeroType.varAt rfl hFD₁_eq (hFD₁_eq ▸ hFD₁)
  have hM₂ : HasZeroType
      (.ibox I D (rename (· + 1) (rename (· + 2) Pa)) (.var 0) :: .box I .unitTy :: Γ₂)
      (rename (liftRen (liftRen (· + 2))) M) (.univ l) := by
    simpa [HasZeroType, Γ₂, Γ₁, rename, liftRen, zeroVec, rename_lift1_shift] using
      hasQTypeM_weaken_under2_prefix [FD, .box I .unitTy] hM
  have hAll : HasZeroType Γ₂
      (allIPoly I D D (rename (· + 2) Pa) [.var 1] (rename (liftRen (liftRen (· + 2))) M) (.var 0))
      (.univ (uMax lp l)) :=
    allIPoly_wf hwf hwf (HasQTypeM.cumul_le hle₁ hPa₂) (EnvTyped.singleton hi1)
      (HasQTypeM.cumul_le hle₂ hM₂) hv0
  let All := allIPoly I D D (rename (· + 2) Pa) [.var 1] (rename (liftRen (liftRen (· + 2))) M) (.var 0)
  let Γ₃ := All :: Γ₂
  have hi2 : HasZeroType Γ₃ (.var 2) (.box I .unitTy) := HasZeroType.varAt rfl rfl (hBoxI _)
  have hPa₃ : HasZeroType Γ₃ (rename (· + 3) Pa) (.univ lp) :=
    hasQTypeM_weaken_prefix [All, FD, .box I .unitTy] hPa
  have hFD₂ : HasZeroType Γ₃ (rename (· + 2) FD) (.univ lp) :=
    hasQTypeM_weaken_prefix [All, FD] hFD
  have hFD₂_eq : rename (· + 2) FD = interpIPoly I D D (rename (· + 3) Pa) [.var 2] := by
    dsimp only [FD]; rw [rename_interpIPoly, rename_rename]; rfl
  have hv1 : HasZeroType Γ₃ (.var 1) (interpIPoly I D D (rename (· + 3) Pa) [.var 2]) :=
    HasZeroType.varAt rfl hFD₂_eq (hFD₂_eq ▸ hFD₂)
  have hM₃ : HasZeroType
      (.ibox I D (rename (· + 1) (rename (· + 3) Pa)) (.var 0) :: .box I .unitTy :: Γ₃)
      (rename (liftRen (liftRen (· + 3))) M) (.univ l) := by
    simpa [HasZeroType, Γ₃, Γ₂, Γ₁, rename, liftRen, zeroVec, rename_lift1_shift] using
      hasQTypeM_weaken_under2_prefix [All, FD, .box I .unitTy] hM
  have hRoll : HasZeroType Γ₃ (.iroll I D (rename (· + 3) Pa) (.var 2) (.var 1))
      (subst0 (.var 2) (.ibox I D (rename (· + 1) (rename (· + 3) Pa)) (.var 0))) := by
    have hs : subst0 (.var 2) (.ibox I D (rename (· + 1) (rename (· + 3) Pa)) (.var 0)) =
        .ibox I D (rename (· + 3) Pa) (.var 2) := by
      show Term.ibox I D (subst0 _ (rename (· + 1) (rename (· + 3) Pa))) _ = _
      rw [subst0_rename_one]; rfl
    rw [hs]; exact HasQTypeM.iroll hwf hPa₃ hi2 hv1
  have hRet : HasZeroType Γ₃
      (subst2 (.var 2) (.iroll I D (rename (· + 3) Pa) (.var 2) (.var 1))
        (rename (liftRen (liftRen (· + 3))) M))
      (.univ l) :=
    qtt_type_subst2_zero hM₃ hi2 hRoll
  simpa [uMax] using HasQTypeM.pi (hBoxI Γ)
    (HasQTypeM.pi (HasQTypeM.cumul_le hle₁ hFD) (HasQTypeM.pi hAll (HasQTypeM.cumul_le hle₂ hRet)))

/-- **QTT Type Regularity (`qtt_type_regularity`)**:
Every well-typed judgement `Γ ; γ ⊢^σ t : A` has a valid type `A` formed at **zero**
runtime grade (`∃ l : Nat, 0 • Γ ⊢^0 A : U_l`). -/
theorem qtt_type_regularity {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (ht : HasQTypeM σ Γ γ t A) : ValidType Γ A := by
  induction ht with
  | var _ hA => exact ⟨_, hA⟩
  | univ l => exact validType_univ _ (l + 1)
  | pi _ _ | sigma _ _ | eqTy _ _ _ | emptyTy | unitTy
  | sumTy _ _ | box _ | nuBox _ | ibox _ _ _ | isect _ _ | compTy _ => exact validType_univ _ _
  | lam hA hB _ => exact ⟨_, HasQTypeM.pi hA hB⟩
  | app _ ha ihf _ =>
    obtain ⟨_, hPi⟩ := ihf
    obtain ⟨_, l₂, _, hB⟩ := pi_type_inv hPi
    exact ⟨l₂, qtt_type_subst_zero hB ha⟩
  | pair hA hB _ _ => exact ⟨_, HasQTypeM.sigma hA hB⟩
  | letPair _ _ _ hC hs _ => exact ⟨_, qtt_type_subst_zero hC hs⟩
  | refl hA hx => exact ⟨_, HasQTypeM.eqTy hA hx hx⟩
  | eqElim _ hC _ _ hy _ => exact ⟨_, qtt_type_subst_zero hC hy⟩
  | absurd hA _ => exact ⟨_, hA⟩
  | star => exact ⟨0, HasQTypeM.unitTy⟩
  | unitElim hC hu _ => exact ⟨_, qtt_type_subst_zero hC hu⟩
  | inl hA hB _ => exact ⟨_, HasQTypeM.sumTy hA hB⟩
  | inr hA hB _ => exact ⟨_, HasQTypeM.sumTy hA hB⟩
  | caseSum _ _ _ hC hs _ _ => exact ⟨_, qtt_type_subst_zero hC hs⟩
  | roll hPa _ => exact ⟨_, HasQTypeM.box hPa⟩
  | indBox _ _ hM _ hs => exact ⟨_, qtt_type_subst_zero hM hs⟩
  | unfoldNu _ hPa _ _ _ => exact ⟨_, HasQTypeM.nuBox hPa⟩
  | @outNu _ _ _ P _ _ _ hPa _ _ _ =>
    exact ⟨_, interpPoly_wf_level P hPa (HasQTypeM.nuBox hPa)⟩
  | iroll hwf hPa hidx _ => exact ⟨_, HasQTypeM.ibox hwf hPa hidx⟩
  | @indIBox _ _ _ _ I D Pa _ _ idx scrut _ _ _ _ _ hM _ hidx hs =>
    have hsub : subst0 idx (.ibox I D (rename (· + 1) Pa) (.var 0)) = .ibox I D Pa idx := by
      show Term.ibox I D (subst0 _ (rename (· + 1) Pa)) _ = _
      rw [subst0_rename_one]; rfl
    exact ⟨_, qtt_type_subst2_zero hM hidx (hsub ▸ hs)⟩
  | isectIntro hA hB _ _ _ => exact ⟨_, HasQTypeM.isect hA hB⟩
  | isectBase _ ihm =>
    obtain ⟨_, hIs⟩ := ihm
    obtain ⟨l₁, _, hA, _⟩ := isect_type_inv hIs
    exact ⟨l₁, hA⟩
  | isectFiber hm ihm =>
    obtain ⟨_, hIs⟩ := ihm
    obtain ⟨_, l₂, _, hB⟩ := isect_type_inv hIs
    exact ⟨l₂, qtt_type_subst_zero hB (HasQTypeM.isectBase hm)⟩
  | ret hA _ => exact ⟨_, HasQTypeM.compTy hA⟩
  | bindComp _ _ hB _ _ => exact ⟨_, HasQTypeM.compTy hB⟩
  | fixComp _ hA _ => exact ⟨_, HasQTypeM.compTy hA⟩
  | subUsage _ _ ih => exact ih
  | subType _ hB _ _ _ => exact ⟨_, hB⟩

/-- Concrete witness closing the `DisplayedSelf.Audit.GradedMLTT` bug. -/
theorem zero_grade_double_occurrence_regular :
    let f       := Term.lam .zero natTy (.refl (.var 0))
    let appTerm := Term.app .zero f (.var 0)
    HasQType [natTy] [.zero] appTerm (.eqTy natTy (.var 0) (.var 0)) ∧
    HasZeroType [natTy] (.eqTy natTy (.var 0) (.var 0)) (.univ 0) := by
  dsimp only
  have hNat1 : HasZeroType [natTy] natTy (.univ 0) := HasQTypeM.natTy_wf
  have hNat2 : HasZeroType [natTy, natTy] natTy (.univ 0) := HasQTypeM.natTy_wf
  have hv0_2 : HasZeroType [natTy, natTy] (.var 0) natTy :=
    HasQTypeM.var (σ := .zero) (Γ := [natTy, natTy]) (i := 0) (A₀ := natTy) rfl hNat2
  have hCod : HasZeroType [natTy, natTy] (.eqTy natTy (.var 0) (.var 0)) (.univ 0) :=
    HasQTypeM.eqTy hNat2 hv0_2 hv0_2
  have hf : HasQType [natTy] [.zero] (.lam .zero natTy (.refl (.var 0)))
      (.pi .zero natTy (.eqTy natTy (.var 0) (.var 0))) :=
    HasQTypeM.lam hNat1 hCod (HasQTypeM.refl hNat2 hv0_2)
  have hy0 : HasZeroType [natTy] (.var 0) natTy :=
    HasQTypeM.var (σ := .zero) (Γ := [natTy]) (i := 0) (A₀ := natTy) rfl hNat1
  have happ := HasQTypeM.app hf hy0
  simp only [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, List.length_cons,
    List.length_nil] at happ
  have hvec : addVec [Grade.zero] (zeroVec 1) = [Grade.zero] := rfl
  have hsub : subst0 (.var 0) (.eqTy natTy (.var 0) (.var 0)) = .eqTy natTy (.var 0) (.var 0) := rfl
  rw [hvec, hsub] at happ
  exact ⟨happ, HasQTypeM.eqTy hNat1 hy0 hy0⟩


end DisplayedSelf.Core
