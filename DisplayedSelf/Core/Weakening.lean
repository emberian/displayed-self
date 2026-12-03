/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Typing

/-!
# Context Weakening for Unified `λ_GDS` (`DisplayedSelf.Core.Weakening`)

This module proves context shifting and the general QTT weakening theorem (`hasQTypeM_weaken_aux`,
`hasQTypeM_weaken0`, `hasQTypeM_weaken_prefix`) across all modes and term formers of unified
`λ_GDS`.
-/

namespace DisplayedSelf.Core

open DisplayedSelf.Core.Grades

/-! ## Context Shifting & Reusable Weakening Combinators -/

/-- Shifts each entry of a front context `Γ₁` at its binder depth above an inserted binding. -/
def shiftCtx : Ctx → Ctx
  | []     => []
  | T :: Δ => shiftAt Δ.length T :: shiftCtx Δ

@[simp] theorem shiftCtx_length (Δ : Ctx) : (shiftCtx Δ).length = Δ.length := by
  induction Δ with
  | nil => rfl
  | cons _ Δ ih => simp [shiftCtx, ih]

theorem lookupCtx_shiftCtx_lt {Γ₁ Γ₂ : Ctx} {W A₀ : Term} {i : Nat}
    (hi : i < Γ₁.length) (hlk : lookupCtx (Γ₁ ++ Γ₂) i = some A₀) :
    lookupCtx (shiftCtx Γ₁ ++ W :: Γ₂) i = some (shiftAt (Γ₁.length - 1 - i) A₀) := by
  induction Γ₁ generalizing i with
  | nil => simp at hi
  | cons T Δ ih =>
    cases i with
    | zero =>
      simp only [List.cons_append, lookupCtx, Option.some.injEq] at hlk
      subst hlk
      simp [shiftCtx, lookupCtx]
    | succ i =>
      have hi' : i < Δ.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.cons_append, lookupCtx] at hlk
      have heq : (T :: Δ).length - 1 - (i + 1) = Δ.length - 1 - i := by
        simp only [List.length_cons]; omega
      rw [heq]
      exact ih hi' hlk

theorem lookupCtx_shiftCtx_ge {Γ₁ Γ₂ : Ctx} {W : Term} {i : Nat}
    (hi : Γ₁.length ≤ i) :
    lookupCtx (shiftCtx Γ₁ ++ W :: Γ₂) (i + 1) = lookupCtx (Γ₁ ++ Γ₂) i := by
  induction Γ₁ generalizing i with
  | nil => rfl
  | cons _ Δ ih =>
    cases i with
    | zero => simp at hi
    | succ i => exact ih (Nat.le_of_succ_le_succ hi)

theorem unitVec_append_lt {n₁ n₂ i : Nat} (hi : i < n₁) (q : Grade) :
    unitVec (n₁ + n₂) i q = unitVec n₁ i q ++ zeroVec n₂ := by
  induction n₁ generalizing i with
  | zero => omega
  | succ n₁ ih =>
    have hadd : n₁ + 1 + n₂ = (n₁ + n₂) + 1 := by omega
    cases i with
    | zero =>
      rw [hadd]
      simp only [unitVec, List.cons_append]
      rw [zeroVec_append]
    | succ i =>
      rw [hadd]
      simp only [unitVec, List.cons_append]
      exact congrArg (Grade.zero :: ·) (ih (Nat.lt_of_succ_lt_succ hi))

theorem unitVec_append_ge {n₁ n₂ i : Nat} (hi : n₁ ≤ i) (q : Grade) :
    unitVec (n₁ + n₂) i q = zeroVec n₁ ++ unitVec n₂ (i - n₁) q := by
  induction n₁ generalizing i with
  | zero => simp [zeroVec]
  | succ n₁ ih =>
    cases i with
    | zero => omega
    | succ i =>
      have hi' : n₁ ≤ i := Nat.le_of_succ_le_succ hi
      have hadd : n₁ + 1 + n₂ = (n₁ + n₂) + 1 := by omega
      have hsub : i + 1 - (n₁ + 1) = i - n₁ := by omega
      rw [hadd]
      simp only [unitVec, zeroVec, List.cons_append, hsub]
      exact congrArg (Grade.zero :: ·) (ih hi')

theorem unitVec_insert_lt {n₁ n₂ i : Nat} (hi : i < n₁) (q : Grade) :
    unitVec (n₁ + (n₂ + 1)) i q = unitVec n₁ i q ++ .zero :: zeroVec n₂ :=
  unitVec_append_lt hi q

theorem unitVec_insert_ge {n₁ n₂ i : Nat} (hi : n₁ ≤ i) (q : Grade) :
    unitVec (n₁ + (n₂ + 1)) (i + 1) q = zeroVec n₁ ++ .zero :: unitVec n₂ (i - n₁) q := by
  rw [unitVec_append_ge (by omega : n₁ ≤ i + 1)]
  have hsub : i + 1 - n₁ = (i - n₁) + 1 := by omega
  rw [hsub]
  rfl

theorem shiftAt_rename_lt {k i : Nat} (hi : i < k) (A₀ : Term) :
    rename (· + (i + 1)) (shiftAt (k - 1 - i) A₀) =
    shiftAt k (rename (· + (i + 1)) A₀) := by
  simp only [shiftAt]
  rw [rename_rename, rename_rename]
  apply rename_ext
  intro m
  simp only [shiftRen]
  by_cases hm : m < k - 1 - i
  · have hm' : m + (i + 1) < k := by omega
    simp [hm, hm']
  · have hm' : ¬ (m + (i + 1) < k) := by omega
    simp only [hm, hm', ite_false]
    omega

theorem shiftAt_rename_ge {k i : Nat} (hi : k ≤ i) (A₀ : Term) :
    rename (· + (i + 2)) A₀ = shiftAt k (rename (· + (i + 1)) A₀) := by
  simp only [shiftAt]
  rw [rename_rename]
  apply rename_ext
  intro m
  have hm : ¬ (m + (i + 1) < k) := by omega
  simp only [shiftRen, hm, ite_false]
  omega

theorem shiftAt_rename_one (k : Nat) (B : Term) :
    shiftAt (k + 1) (rename (· + 1) B) = rename (· + 1) (shiftAt k B) := by
  simp only [shiftAt]
  rw [rename_rename, rename_rename]
  apply rename_ext
  intro m
  simp only [shiftRen]
  by_cases hm : m < k
  · have hm' : m + 1 < k + 1 := Nat.succ_lt_succ hm
    simp [hm, hm']
  · have hm' : ¬ (m + 1 < k + 1) := fun h => hm (Nat.lt_of_succ_lt_succ h)
    simp [hm, hm']

theorem shiftAt_def (c : Nat) (t : Term) :
    rename (shiftRen c) t = shiftAt c t := rfl

theorem shiftAt_liftRen (k : Nat) (t : Term) :
    rename (liftRen (shiftRen k)) t = shiftAt (k + 1) t :=
  rename_ext t (liftRen_shiftRen k)

theorem shiftAt_liftRen2 (k : Nat) (t : Term) :
    rename (liftRen (liftRen (shiftRen k))) t = shiftAt (k + 2) t :=
  rename_ext t (fun i =>
    (liftRen_ext (liftRen_shiftRen k) i).trans (liftRen_shiftRen (k + 1) i))

theorem shiftAt_pairMotive (k : Nat) (q : Grade) (A B C : Term) :
    shiftAt (k + 2) (pairMotive q A B C) =
    pairMotive q (shiftAt k A) (shiftAt (k + 1) B) (shiftAt (k + 1) C) := by
  simp only [pairMotive, shiftAt]
  rw [rename_psubst, psubst_rename]
  apply psubst_ext
  intro m
  cases m with
  | zero =>
    have hv1 : shiftRen (k + 2) 1 = 1 := by simp [shiftRen]
    have hv0 : shiftRen (k + 2) 0 = 0 := by simp [shiftRen]
    have hs0 : shiftRen (k + 1) 0 = 0 := by simp [shiftRen]
    have hA : rename (shiftRen (k + 2)) (rename (· + 2) A) =
        rename (· + 2) (rename (shiftRen k) A) := by
      rw [rename_rename, rename_rename]
      apply rename_ext; intro j; simp only [shiftRen]
      by_cases hj : j < k
      · have hj2 : j + 2 < k + 2 := by omega
        simp [hj, hj2]
      · have hj2 : ¬ (j + 2 < k + 2) := by omega
        simp only [hj, hj2, ite_false]
    have hB : rename (liftRen (shiftRen (k + 2))) (rename (liftRen (· + 2)) B) =
        rename (liftRen (· + 2)) (rename (shiftRen (k + 1)) B) := by
      rw [rename_rename, rename_rename]
      apply rename_ext; intro j
      cases j with
      | zero => rfl
      | succ j =>
        simp only [liftRen, shiftRen]
        by_cases hj : j < k
        · have hj1 : j + 1 < k + 1 := by omega
          have hj2 : j + 2 < k + 2 := by omega
          simp [hj1, hj2]
        · have hj1 : ¬ (j + 1 < k + 1) := by omega
          have hj2 : ¬ (j + 2 < k + 2) := by omega
          simp only [hj1, hj2, ite_false]
    simp only [consSub, rename, hv1, hv0, hs0, hA, hB]
  | succ j =>
    by_cases hj : j < k
    · have hj1 : j + 1 < k + 1 := by omega
      have hj2 : j + 2 < k + 2 := by omega
      simp [consSub, rename, shiftRen, hj1, hj2]
    · have hj1 : ¬ (j + 1 < k + 1) := by omega
      have hj2 : ¬ (j + 2 < k + 2) := by omega
      simp [consSub, rename, shiftRen, hj1, hj2]

theorem shiftAt_inlMotive (k : Nat) (A B C : Term) :
    shiftAt (k + 1) (inlMotive A B C) =
    inlMotive (shiftAt k A) (shiftAt k B) (shiftAt (k + 1) C) := by
  simp only [inlMotive, shiftAt]
  rw [rename_psubst, psubst_rename]
  apply psubst_ext
  intro m
  cases m with
  | zero =>
    have hv0 : shiftRen (k + 1) 0 = 0 := by simp [shiftRen]
    dsimp only [consSub, rename]
    simp only [hv0, shiftAt_def]
    rw [shiftAt_rename_one k A, shiftAt_rename_one k B]
  | succ j =>
    by_cases hj : j < k
    · have hj1 : j + 1 < k + 1 := by omega
      simp [consSub, rename, shiftRen, hj1]
    · have hj1 : ¬ (j + 1 < k + 1) := by omega
      simp [consSub, rename, shiftRen, hj1]

theorem shiftAt_inrMotive (k : Nat) (A B C : Term) :
    shiftAt (k + 1) (inrMotive A B C) =
    inrMotive (shiftAt k A) (shiftAt k B) (shiftAt (k + 1) C) := by
  simp only [inrMotive, shiftAt]
  rw [rename_psubst, psubst_rename]
  apply psubst_ext
  intro m
  cases m with
  | zero =>
    have hv0 : shiftRen (k + 1) 0 = 0 := by simp [shiftRen]
    dsimp only [consSub, rename]
    simp only [hv0, shiftAt_def]
    rw [shiftAt_rename_one k A, shiftAt_rename_one k B]
  | succ j =>
    by_cases hj : j < k
    · have hj1 : j + 1 < k + 1 := by omega
      simp [consSub, rename, shiftRen, hj1]
    · have hj1 : ¬ (j + 1 < k + 1) := by omega
      simp [consSub, rename, shiftRen, hj1]

/-- Reusable combinator resolving `zeroVec` splits across weakening. -/
private theorem zeroVec_weaken_eq (Γ₁ Γ₂ : Ctx) (W : Term) {γ₁ γ₂ : Usage}
    (hγ : zeroVec (Γ₁ ++ Γ₂).length = γ₁ ++ γ₂) (hlen₁ : γ₁.length = Γ₁.length) :
    γ₁ ++ .zero :: γ₂ = zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by
  have hz : zeroVec (Γ₁ ++ Γ₂).length = zeroVec Γ₁.length ++ zeroVec Γ₂.length := by
    simp [zeroVec_append]
  obtain ⟨rfl, rfl⟩ := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hz.symm.trans hγ)
  simp [zeroVec_append, zeroVec]

private theorem ihZeroWk0 {Γ₁ Γ₂ : Ctx} {W t T : Term}
    (ih : ∀ (Δ₁ Δ₂ : Ctx) (δ₁ δ₂ : Usage) (V : Term),
      Γ₁ ++ Γ₂ = Δ₁ ++ Δ₂ →
      zeroVec (Γ₁ ++ Γ₂).length = δ₁ ++ δ₂ →
      δ₁.length = Δ₁.length →
      HasQTypeM .zero (shiftCtx Δ₁ ++ V :: Δ₂) (δ₁ ++ .zero :: δ₂)
        (shiftAt Δ₁.length t) (shiftAt Δ₁.length T)) :
    HasQTypeM .zero (shiftCtx Γ₁ ++ W :: Γ₂) (zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length)
      (shiftAt Γ₁.length t) (shiftAt Γ₁.length T) := by
  have h := ih Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
    (by simp [zeroVec_append]) (zeroVec_length _)
  have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
      zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
  rw [hz] at h
  exact h

private theorem ihZeroWk1 {Γ₁ Γ₂ : Ctx} {W X t T : Term}
    (ih : ∀ (Δ₁ Δ₂ : Ctx) (δ₁ δ₂ : Usage) (V : Term),
      X :: (Γ₁ ++ Γ₂) = Δ₁ ++ Δ₂ →
      .zero :: zeroVec (Γ₁ ++ Γ₂).length = δ₁ ++ δ₂ →
      δ₁.length = Δ₁.length →
      HasQTypeM .zero (shiftCtx Δ₁ ++ V :: Δ₂) (δ₁ ++ .zero :: δ₂)
        (shiftAt Δ₁.length t) (shiftAt Δ₁.length T)) :
    HasQTypeM .zero (shiftAt Γ₁.length X :: shiftCtx Γ₁ ++ W :: Γ₂)
      (.zero :: zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length)
      (shiftAt (Γ₁.length + 1) t) (shiftAt (Γ₁.length + 1) T) := by
  have h := ih (X :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
    (by simp [zeroVec_append]) (by simp)
  have hz : (.zero :: zeroVec Γ₁.length) ++ .zero :: zeroVec Γ₂.length =
      .zero :: zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
  rw [hz] at h
  exact h

private theorem ihZeroWk2 {Γ₁ Γ₂ : Ctx} {W X Y t T : Term}
    (ih : ∀ (Δ₁ Δ₂ : Ctx) (δ₁ δ₂ : Usage) (V : Term),
      Y :: X :: (Γ₁ ++ Γ₂) = Δ₁ ++ Δ₂ →
      .zero :: .zero :: zeroVec (Γ₁ ++ Γ₂).length = δ₁ ++ δ₂ →
      δ₁.length = Δ₁.length →
      HasQTypeM .zero (shiftCtx Δ₁ ++ V :: Δ₂) (δ₁ ++ .zero :: δ₂)
        (shiftAt Δ₁.length t) (shiftAt Δ₁.length T)) :
    HasQTypeM .zero (shiftAt (Γ₁.length + 1) Y :: shiftAt Γ₁.length X :: shiftCtx Γ₁ ++ W :: Γ₂)
      (.zero :: .zero :: zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length)
      (shiftAt (Γ₁.length + 2) t) (shiftAt (Γ₁.length + 2) T) := by
  have h := ih (Y :: X :: Γ₁) Γ₂ (.zero :: .zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
    (by simp [zeroVec_append]) (by simp)
  have hz : (.zero :: .zero :: zeroVec Γ₁.length) ++ .zero :: zeroVec Γ₂.length =
      .zero :: .zero :: zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
  rw [hz] at h
  exact h

theorem shiftAt_subst2_comm (c : Nat) (a b t : Term) :
    shiftAt c (subst2 a b t) = subst2 (shiftAt c a) (shiftAt c b) (shiftAt (c + 2) t) := by
  dsimp only [shiftAt]
  rw [rename_subst2_comm, shiftAt_liftRen2]
  rfl

/-! ## Weakening Theorem (`hasQTypeM_weaken_aux`) -/

theorem hasQTypeM_weaken_aux {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (ht : HasQTypeM σ Γ γ t A) :
    ∀ (Γ₁ Γ₂ : Ctx) (γ₁ γ₂ : Usage) (W : Term),
      Γ = Γ₁ ++ Γ₂ →
      γ = γ₁ ++ γ₂ →
      γ₁.length = Γ₁.length →
      HasQTypeM σ (shiftCtx Γ₁ ++ W :: Γ₂) (γ₁ ++ .zero :: γ₂)
        (shiftAt Γ₁.length t) (shiftAt Γ₁.length A) := by
  induction ht with
  | @var σ' _ idx A₀ _ hlk _ ihA =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    have hlen_tot : (shiftCtx Γ₁ ++ W :: Γ₂).length = Γ₁.length + (Γ₂.length + 1) := by simp
    have hA_wk := ihZeroWk0 (W := W) ihA
    by_cases hi : idx < Γ₁.length
    · have hu : unitVec (Γ₁ ++ Γ₂).length idx σ'.toGrade =
          unitVec Γ₁.length idx σ'.toGrade ++ zeroVec Γ₂.length := by
        rw [List.length_append]; exact unitVec_append_lt hi σ'.toGrade
      obtain ⟨rfl, rfl⟩ := append_inj_exact ((unitVec_length _ _ _).trans hlen₁.symm) (hu.symm.trans hγ)
      have hlk' := lookupCtx_shiftCtx_lt (W := W) hi hlk
      have hsh : shiftAt Γ₁.length (.var idx) = .var idx := by simp [shiftAt, rename, shiftRen, hi]
      rw [hsh, ← shiftAt_rename_lt hi A₀]
      rw [← shiftAt_rename_lt hi A₀] at hA_wk
      have huv : unitVec Γ₁.length idx σ'.toGrade ++ .zero :: zeroVec Γ₂.length =
          unitVec (shiftCtx Γ₁ ++ W :: Γ₂).length idx σ'.toGrade := by
        rw [hlen_tot]; exact (unitVec_insert_lt hi σ'.toGrade).symm
      rw [huv]
      exact HasQTypeM.var hlk' hA_wk
    · have hge : Γ₁.length ≤ idx := Nat.le_of_not_lt hi
      have hu : unitVec (Γ₁ ++ Γ₂).length idx σ'.toGrade =
          zeroVec Γ₁.length ++ unitVec Γ₂.length (idx - Γ₁.length) σ'.toGrade := by
        rw [List.length_append]; exact unitVec_append_ge hge σ'.toGrade
      obtain ⟨rfl, rfl⟩ := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hu.symm.trans hγ)
      have hlk' : lookupCtx (shiftCtx Γ₁ ++ W :: Γ₂) (idx + 1) = some A₀ :=
        (lookupCtx_shiftCtx_ge hge).trans hlk
      have hsh : shiftAt Γ₁.length (.var idx) = .var (idx + 1) := by
        simp [shiftAt, rename, shiftRen, hi]
      rw [hsh, ← shiftAt_rename_ge hge A₀]
      rw [← shiftAt_rename_ge hge A₀] at hA_wk
      have huv : zeroVec Γ₁.length ++ .zero :: unitVec Γ₂.length (idx - Γ₁.length) σ'.toGrade =
          unitVec (shiftCtx Γ₁ ++ W :: Γ₂).length (idx + 1) σ'.toGrade := by
        rw [hlen_tot]; exact (unitVec_insert_ge hge σ'.toGrade).symm
      rw [huv]
      exact HasQTypeM.var hlk' hA_wk
  | univ l =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    rw [zeroVec_weaken_eq Γ₁ Γ₂ W hγ hlen₁]; exact HasQTypeM.univ l
  | pi _ _ ihA ihB =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    rw [zeroVec_weaken_eq Γ₁ Γ₂ W hγ hlen₁]
    dsimp only [shiftAt, rename]
    simp only [shiftAt_liftRen, shiftAt_def]
    exact HasQTypeM.pi (ihZeroWk0 ihA) (ihZeroWk1 ihB)
  | @lam σ' _ _ q A B body _ _ _ _ _ ihA ihB ihbody =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ; subst hγ
    have hbody' := ihbody (A :: Γ₁) Γ₂ (Grade.mul σ'.toGrade q :: γ₁) γ₂ W rfl rfl
      (congrArg Nat.succ hlen₁)
    dsimp only [shiftAt, rename]
    simp only [shiftAt_liftRen, shiftAt_def]
    exact HasQTypeM.lam (ihZeroWk0 ihA) (ihZeroWk1 ihB) hbody'
  | @app σ' _ _ _ q _ B _ a hf ha ihf iha =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    obtain ⟨α₁, α₂, rfl, hα₁, _⟩ := splitUsageAt (hasQTypeM_length hf |>.trans (List.length_append ..))
    obtain ⟨β₁, β₂, rfl, hβ₁, _⟩ := splitUsageAt (hasQTypeM_length ha |>.trans (List.length_append ..))
    have happ : addVec (α₁ ++ α₂) (scaleVec (Grade.mul σ'.toGrade q) (β₁ ++ β₂)) =
        addVec α₁ (scaleVec (Grade.mul σ'.toGrade q) β₁) ++
          addVec α₂ (scaleVec (Grade.mul σ'.toGrade q) β₂) := by
      rw [scaleVec_append, addVec_append (hα₁.trans (by simp [hβ₁]))]
    obtain ⟨rfl, rfl⟩ := append_inj_exact
      ((addVec_length (hα₁.trans (by simp [hβ₁]))).trans (hα₁.trans hlen₁.symm))
      (happ.symm.trans hγ)
    have hf' := ihf Γ₁ Γ₂ α₁ α₂ W rfl rfl hα₁
    dsimp only [shiftAt, rename] at hf'
    simp only [shiftAt_liftRen, shiftAt_def] at hf'
    have ha' := iha Γ₁ Γ₂ β₁ β₂ W rfl rfl hβ₁
    have hvec : addVec α₁ (scaleVec (Grade.mul σ'.toGrade q) β₁) ++
        .zero :: addVec α₂ (scaleVec (Grade.mul σ'.toGrade q) β₂) =
        addVec (α₁ ++ .zero :: α₂) (scaleVec (Grade.mul σ'.toGrade q) (β₁ ++ .zero :: β₂)) := by
      rw [scaleVec_append, addVec_append (hα₁.trans (by simp [hβ₁]))]
      simp [scaleVec, addVec]
    rw [hvec, shiftAt_subst0_comm]
    exact HasQTypeM.app hf' ha'
  | sigma _ _ ihA ihB =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    rw [zeroVec_weaken_eq Γ₁ Γ₂ W hγ hlen₁]
    dsimp only [shiftAt, rename]
    simp only [shiftAt_liftRen, shiftAt_def]
    exact HasQTypeM.sigma (ihZeroWk0 ihA) (ihZeroWk1 ihB)
  | @pair σ' _ _ _ q _ B a _ _ _ _ _ ha hb ihA ihB iha ihb =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    obtain ⟨α₁, α₂, rfl, hα₁, _⟩ := splitUsageAt (hasQTypeM_length ha |>.trans (List.length_append ..))
    obtain ⟨β₁, β₂, rfl, hβ₁, _⟩ := splitUsageAt (hasQTypeM_length hb |>.trans (List.length_append ..))
    let p := Grade.mul σ'.toGrade q
    have happ : addVec (scaleVec p (α₁ ++ α₂)) (β₁ ++ β₂) =
        addVec (scaleVec p α₁) β₁ ++ addVec (scaleVec p α₂) β₂ := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
    obtain ⟨rfl, rfl⟩ := append_inj_exact
      ((addVec_length (by simp [hα₁, hβ₁])).trans ((scaleVec_length _ _).trans (hα₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    have hb' := ihb Γ₁ Γ₂ β₁ β₂ W rfl rfl hβ₁
    rw [shiftAt_subst0_comm] at hb'
    have hvec : addVec (scaleVec p α₁) β₁ ++ .zero :: addVec (scaleVec p α₂) β₂ =
        addVec (scaleVec p (α₁ ++ .zero :: α₂)) (β₁ ++ .zero :: β₂) := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
      simp [scaleVec, addVec]
    rw [hvec]
    dsimp only [shiftAt, rename]
    simp only [shiftAt_liftRen, shiftAt_def]
    exact HasQTypeM.pair (ihZeroWk0 ihA) (ihZeroWk1 ihB) (iha Γ₁ Γ₂ α₁ α₂ W rfl rfl hα₁) hb'
  | @letPair σ' _ _ _ q r A B C scrut body _ _ _ hr _ _ _ hs hbody ihA ihB ihC ihs ihb =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    obtain ⟨α₁, α₂, rfl, hα₁, _⟩ := splitUsageAt (hasQTypeM_length hs |>.trans (List.length_append ..))
    have hblen := by
      have := hasQTypeM_length hbody
      simp only [List.length_cons, List.length_append, Nat.succ.injEq] at this
      exact this
    obtain ⟨β₁, β₂, rfl, hβ₁, _⟩ := splitUsageAt hblen
    let p := Grade.mul σ'.toGrade r
    have happ : addVec (scaleVec p (α₁ ++ α₂)) (β₁ ++ β₂) =
        addVec (scaleVec p α₁) β₁ ++ addVec (scaleVec p α₂) β₂ := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
    obtain ⟨rfl, rfl⟩ := append_inj_exact
      ((addVec_length (by simp [hα₁, hβ₁])).trans ((scaleVec_length _ _).trans (hα₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    have hC' := ihZeroWk1 (W := W) ihC
    dsimp only [shiftAt, rename] at hC'
    simp only [shiftAt_liftRen, shiftAt_def] at hC'
    have hs' := ihs Γ₁ Γ₂ α₁ α₂ W rfl rfl hα₁
    dsimp only [shiftAt, rename] at hs'
    simp only [shiftAt_liftRen, shiftAt_def] at hs'
    have hb' := ihb (B :: A :: Γ₁) Γ₂ (p :: Grade.mul p q :: β₁) β₂ W rfl rfl
      (by simp [hβ₁])
    simp only [shiftCtx, List.cons_append, List.length_cons] at hb'
    rw [shiftAt_pairMotive] at hb'
    have hvec : addVec (scaleVec p α₁) β₁ ++ .zero :: addVec (scaleVec p α₂) β₂ =
        addVec (scaleVec p (α₁ ++ .zero :: α₂)) (β₁ ++ .zero :: β₂) := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
      simp [scaleVec, addVec]
    rw [hvec, shiftAt_subst0_comm]
    dsimp only [shiftAt, rename]
    simp only [shiftAt_liftRen, shiftAt_liftRen2, shiftAt_def]
    exact HasQTypeM.letPair hr (ihZeroWk0 ihA) (ihZeroWk1 ihB) hC' hs' hb'
  | eqTy _ _ _ ihA ihx ihy =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    rw [zeroVec_weaken_eq Γ₁ Γ₂ W hγ hlen₁]
    exact HasQTypeM.eqTy (ihZeroWk0 ihA) (ihZeroWk0 ihx) (ihZeroWk0 ihy)
  | refl _ _ ihA ihx =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    rw [zeroVec_weaken_eq Γ₁ Γ₂ W hγ hlen₁]
    exact HasQTypeM.refl (ihZeroWk0 ihA) (ihZeroWk0 ihx)
  | eqElim _ _ _ _ _ _ ihA ihC ihr ihx ihy ihp =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ; subst hγ
    have ihr' := ihr Γ₁ Γ₂ γ₁ γ₂ W rfl rfl hlen₁
    rw [shiftAt_subst0_comm] at ihr'
    rw [shiftAt_subst0_comm]
    dsimp only [shiftAt, rename]
    simp only [shiftAt_liftRen, shiftAt_def]
    exact HasQTypeM.eqElim (ihZeroWk0 ihA) (ihZeroWk1 ihC) ihr'
      (ihZeroWk0 ihx) (ihZeroWk0 ihy) (ihZeroWk0 ihp)
  | emptyTy =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    rw [zeroVec_weaken_eq Γ₁ Γ₂ W hγ hlen₁]; exact HasQTypeM.emptyTy
  | absurd _ _ ihA ihe =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ; subst hγ
    exact HasQTypeM.absurd (ihZeroWk0 ihA) (ihe Γ₁ Γ₂ γ₁ γ₂ W rfl rfl hlen₁)
  | unitTy =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    rw [zeroVec_weaken_eq Γ₁ Γ₂ W hγ hlen₁]; exact HasQTypeM.unitTy
  | star =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    rw [zeroVec_weaken_eq Γ₁ Γ₂ W hγ hlen₁]; exact HasQTypeM.star
  | @unitElim _ _ _ _ C u body _ _ hu hb ihC ihu ihb =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    obtain ⟨α₁, α₂, rfl, hα₁, _⟩ := splitUsageAt (hasQTypeM_length hu |>.trans (List.length_append ..))
    obtain ⟨β₁, β₂, rfl, hβ₁, _⟩ := splitUsageAt (hasQTypeM_length hb |>.trans (List.length_append ..))
    have happ := addVec_append (α₂ := α₂) (β₂ := β₂) (hα₁.trans hβ₁.symm)
    obtain ⟨rfl, rfl⟩ := append_inj_exact
      ((addVec_length (hα₁.trans hβ₁.symm)).trans (hα₁.trans hlen₁.symm))
      (happ.symm.trans hγ)
    have ihb' := ihb Γ₁ Γ₂ β₁ β₂ W rfl rfl hβ₁
    rw [shiftAt_subst0_comm] at ihb'
    have hvec : addVec α₁ β₁ ++ .zero :: addVec α₂ β₂ =
        addVec (α₁ ++ .zero :: α₂) (β₁ ++ .zero :: β₂) := by
      rw [addVec_append (hα₁.trans hβ₁.symm)]
      simp [addVec]
    rw [hvec, shiftAt_subst0_comm]
    dsimp only [shiftAt, rename]
    simp only [shiftAt_liftRen, shiftAt_def]
    exact HasQTypeM.unitElim (ihZeroWk1 ihC) (ihu Γ₁ Γ₂ α₁ α₂ W rfl rfl hα₁) ihb'
  | sumTy _ _ ihA ihB =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    rw [zeroVec_weaken_eq Γ₁ Γ₂ W hγ hlen₁]
    exact HasQTypeM.sumTy (ihZeroWk0 ihA) (ihZeroWk0 ihB)
  | inl _ _ _ ihA ihB iha =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ; subst hγ
    exact HasQTypeM.inl (ihZeroWk0 ihA) (ihZeroWk0 ihB) (iha Γ₁ Γ₂ γ₁ γ₂ W rfl rfl hlen₁)
  | inr _ _ _ ihA ihB ihb =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ; subst hγ
    exact HasQTypeM.inr (ihZeroWk0 ihA) (ihZeroWk0 ihB) (ihb Γ₁ Γ₂ γ₁ γ₂ W rfl rfl hlen₁)
  | @caseSum σ' _ _ _ r C A B scrut leftBody rightBody _ _ _ hr _ _ _ hs hl _ ihA ihB ihC ihs ihl ihr =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    obtain ⟨α₁, α₂, rfl, hα₁, _⟩ := splitUsageAt (hasQTypeM_length hs |>.trans (List.length_append ..))
    have hllen := by
      have := hasQTypeM_length hl
      simp only [List.length_cons, List.length_append, Nat.succ.injEq] at this
      exact this
    obtain ⟨β₁, β₂, rfl, hβ₁, _⟩ := splitUsageAt hllen
    let p := Grade.mul σ'.toGrade r
    have happ : addVec (scaleVec p (α₁ ++ α₂)) (β₁ ++ β₂) =
        addVec (scaleVec p α₁) β₁ ++ addVec (scaleVec p α₂) β₂ := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
    obtain ⟨rfl, rfl⟩ := append_inj_exact
      ((addVec_length (by simp [hα₁, hβ₁])).trans ((scaleVec_length _ _).trans (hα₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    have hC' := ihZeroWk1 (W := W) ihC
    have hs' := ihs Γ₁ Γ₂ α₁ α₂ W rfl rfl hα₁
    have ihl' := ihl (A :: Γ₁) Γ₂ (p :: β₁) β₂ W rfl rfl (congrArg Nat.succ hβ₁)
    have ihr' := ihr (B :: Γ₁) Γ₂ (p :: β₁) β₂ W rfl rfl (congrArg Nat.succ hβ₁)
    simp only [shiftCtx, List.cons_append, List.length_cons] at ihl' ihr'
    rw [shiftAt_inlMotive] at ihl'
    rw [shiftAt_inrMotive] at ihr'
    have hvec : addVec (scaleVec p α₁) β₁ ++ .zero :: addVec (scaleVec p α₂) β₂ =
        addVec (scaleVec p (α₁ ++ .zero :: α₂)) (β₁ ++ .zero :: β₂) := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
      simp [scaleVec, addVec]
    rw [hvec, shiftAt_subst0_comm]
    dsimp only [shiftAt, rename]
    simp only [shiftAt_liftRen, shiftAt_def]
    exact HasQTypeM.caseSum hr (ihZeroWk0 ihA) (ihZeroWk0 ihB) hC' hs' ihl' ihr'
  | box _ ihPa =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    rw [zeroVec_weaken_eq Γ₁ Γ₂ W hγ hlen₁]; exact HasQTypeM.box (ihZeroWk0 ihPa)
  | @roll _ _ _ P Pa _ _ _ _ ihPa iha =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    have ha' := iha Γ₁ Γ₂ γ₁ γ₂ W rfl hγ hlen₁
    have hpoly : shiftAt Γ₁.length (interpPoly P Pa (.box P Pa)) =
        interpPoly P (shiftAt Γ₁.length Pa) (.box P (shiftAt Γ₁.length Pa)) :=
      rename_interpPoly (shiftRen Γ₁.length) P Pa _
    rw [hpoly] at ha'
    exact HasQTypeM.roll (ihZeroWk0 ihPa) ha'
  | @indBox σ' _ γ_s _ P Pa M step scrut _ _ hlen_s _ _ _ hs ihPa ihM ihst ihs =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    obtain ⟨σ₁, σ₂, rfl, hσ₁, hσ₂⟩ := splitUsageAt (hlen_s.trans (List.length_append ..))
    obtain ⟨ν₁, ν₂, rfl, hν₁, _⟩ := splitUsageAt (hasQTypeM_length hs |>.trans (List.length_append ..))
    let p := Grade.mul σ'.toGrade .omega
    have happ : addVec (scaleVec p (σ₁ ++ σ₂)) (ν₁ ++ ν₂) =
        addVec (scaleVec p σ₁) ν₁ ++ addVec (scaleVec p σ₂) ν₂ := by
      rw [scaleVec_append, addVec_append (by simp [hσ₁, hν₁])]
    obtain ⟨rfl, rfl⟩ := append_inj_exact
      ((addVec_length (by simp [hσ₁, hν₁])).trans ((scaleVec_length _ _).trans (hσ₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    have hst' := ihst Γ₁ Γ₂ (scaleVec p σ₁) (scaleVec p σ₂) W rfl
      (scaleVec_append p σ₁ σ₂) (by simp [hσ₁])
    have hst_vec : scaleVec p σ₁ ++ .zero :: scaleVec p σ₂ = scaleVec p (σ₁ ++ .zero :: σ₂) := by
      simp [scaleVec_append, scaleVec]
    rw [hst_vec] at hst'
    dsimp only [shiftAt] at hst'
    rw [rename_indBoxStepTy, shiftAt_liftRen, shiftAt_def] at hst'
    have hvec : addVec (scaleVec p σ₁) ν₁ ++ .zero :: addVec (scaleVec p σ₂) ν₂ =
        addVec (scaleVec p (σ₁ ++ .zero :: σ₂)) (ν₁ ++ .zero :: ν₂) := by
      rw [scaleVec_append, addVec_append (by simp [hσ₁, hν₁])]
      simp [scaleVec, addVec]
    rw [hvec, shiftAt_subst0_comm]
    dsimp only [shiftAt, rename]
    simp only [shiftAt_liftRen, shiftAt_def]
    exact HasQTypeM.indBox (by simp [hσ₁, hσ₂]) (ihZeroWk0 ihPa) (ihZeroWk1 ihM) hst'
      (ihs Γ₁ Γ₂ ν₁ ν₂ W rfl rfl hν₁)
  | nuBox _ ihPa =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    rw [zeroVec_weaken_eq Γ₁ Γ₂ W hγ hlen₁]; exact HasQTypeM.nuBox (ihZeroWk0 ihPa)
  | @unfoldNu σ' _ γ_c _ P Pa S coalg seed _ _ hlen_c _ _ _ hs ihPa ihS ihc ihs =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    obtain ⟨σ₁, σ₂, rfl, hσ₁, hσ₂⟩ := splitUsageAt (hlen_c.trans (List.length_append ..))
    obtain ⟨ν₁, ν₂, rfl, hν₁, _⟩ := splitUsageAt (hasQTypeM_length hs |>.trans (List.length_append ..))
    let p := Grade.mul σ'.toGrade .omega
    have happ : addVec (scaleVec p (σ₁ ++ σ₂)) (ν₁ ++ ν₂) =
        addVec (scaleVec p σ₁) ν₁ ++ addVec (scaleVec p σ₂) ν₂ := by
      rw [scaleVec_append, addVec_append (by simp [hσ₁, hν₁])]
    obtain ⟨rfl, rfl⟩ := append_inj_exact
      ((addVec_length (by simp [hσ₁, hν₁])).trans ((scaleVec_length _ _).trans (hσ₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    have hc' := ihc Γ₁ Γ₂ (scaleVec p σ₁) (scaleVec p σ₂) W rfl
      (scaleVec_append p σ₁ σ₂) (by simp [hσ₁])
    have hc_vec : scaleVec p σ₁ ++ .zero :: scaleVec p σ₂ = scaleVec p (σ₁ ++ .zero :: σ₂) := by
      simp [scaleVec_append, scaleVec]
    rw [hc_vec] at hc'
    dsimp only [shiftAt, rename] at hc'
    rw [shiftAt_liftRen, shiftAt_def, shiftAt_rename_one] at hc'
    have hpi : shiftAt Γ₁.length (interpPoly P Pa S) =
        interpPoly P (shiftAt Γ₁.length Pa) (shiftAt Γ₁.length S) :=
      rename_interpPoly (shiftRen Γ₁.length) P Pa S
    rw [hpi] at hc'
    have hvec : addVec (scaleVec p σ₁) ν₁ ++ .zero :: addVec (scaleVec p σ₂) ν₂ =
        addVec (scaleVec p (σ₁ ++ .zero :: σ₂)) (ν₁ ++ .zero :: ν₂) := by
      rw [scaleVec_append, addVec_append (by simp [hσ₁, hν₁])]
      simp [scaleVec, addVec]
    rw [hvec]
    exact HasQTypeM.unfoldNu (by simp [hσ₁, hσ₂]) (ihZeroWk0 ihPa) (ihZeroWk0 ihS) hc'
      (ihs Γ₁ Γ₂ ν₁ ν₂ W rfl rfl hν₁)
  | @outNu _ _ _ P Pa _ _ _ _ ihPa iht =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    have ht' := iht Γ₁ Γ₂ γ₁ γ₂ W rfl hγ hlen₁
    have hpoly : shiftAt Γ₁.length (interpPoly P Pa (.nuBox P Pa)) =
        interpPoly P (shiftAt Γ₁.length Pa) (.nuBox P (shiftAt Γ₁.length Pa)) :=
      rename_interpPoly (shiftRen Γ₁.length) P Pa _
    rw [hpoly]
    exact HasQTypeM.outNu (ihZeroWk0 ihPa) ht'
  | ibox hwf _ _ ihPa ihidx =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    rw [zeroVec_weaken_eq Γ₁ Γ₂ W hγ hlen₁]
    exact HasQTypeM.ibox hwf (ihZeroWk0 ihPa) (ihZeroWk0 ihidx)
  | @iroll _ _ _ I D Pa idx _ _ hwf _ _ _ ihPa ihidx iha =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    have ha' := iha Γ₁ Γ₂ γ₁ γ₂ W rfl hγ hlen₁
    have hipi : shiftAt Γ₁.length (interpIPoly I D D Pa [idx]) =
        interpIPoly I D D (shiftAt Γ₁.length Pa) [shiftAt Γ₁.length idx] := by
      dsimp only [shiftAt]; rw [rename_interpIPoly]; rfl
    rw [hipi] at ha'
    exact HasQTypeM.iroll hwf (ihZeroWk0 ihPa) (ihZeroWk0 ihidx) ha'
  | @indIBox σ' _ γ_s _ I D Pa M step idx scrut _ _ hlen_s hwf _ _ _ _ hs ihPa ihM ihst ihidx ihs =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    obtain ⟨σ₁, σ₂, rfl, hσ₁, hσ₂⟩ := splitUsageAt (hlen_s.trans (List.length_append ..))
    obtain ⟨ν₁, ν₂, rfl, hν₁, _⟩ := splitUsageAt (hasQTypeM_length hs |>.trans (List.length_append ..))
    let p := Grade.mul σ'.toGrade .omega
    have happ : addVec (scaleVec p (σ₁ ++ σ₂)) (ν₁ ++ ν₂) =
        addVec (scaleVec p σ₁) ν₁ ++ addVec (scaleVec p σ₂) ν₂ := by
      rw [scaleVec_append, addVec_append (by simp [hσ₁, hν₁])]
    obtain ⟨rfl, rfl⟩ := append_inj_exact
      ((addVec_length (by simp [hσ₁, hν₁])).trans ((scaleVec_length _ _).trans (hσ₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    have hM' := ihZeroWk2 (W := W) ihM
    have h0 : shiftAt (Γ₁.length + 1) (.ibox I D (rename (· + 1) Pa) (.var 0)) =
        .ibox I D (rename (· + 1) (shiftAt Γ₁.length Pa)) (.var 0) := by
      have h1 := shiftAt_rename_one Γ₁.length Pa
      simp only [shiftAt] at h1
      simp [shiftAt, rename, shiftRen, h1]
    rw [h0] at hM'
    have hst' := ihst Γ₁ Γ₂ (scaleVec p σ₁) (scaleVec p σ₂) W rfl
      (scaleVec_append p σ₁ σ₂) (by simp [hσ₁])
    have hst_vec : scaleVec p σ₁ ++ .zero :: scaleVec p σ₂ = scaleVec p (σ₁ ++ .zero :: σ₂) := by
      simp [scaleVec_append, scaleVec]
    rw [hst_vec] at hst'
    dsimp only [shiftAt] at hst'
    rw [rename_indIBoxStepTy, shiftAt_liftRen2, shiftAt_def] at hst'
    have hvec : addVec (scaleVec p σ₁) ν₁ ++ .zero :: addVec (scaleVec p σ₂) ν₂ =
        addVec (scaleVec p (σ₁ ++ .zero :: σ₂)) (ν₁ ++ .zero :: ν₂) := by
      rw [scaleVec_append, addVec_append (by simp [hσ₁, hν₁])]
      simp [scaleVec, addVec]
    rw [hvec, shiftAt_subst2_comm]
    dsimp only [shiftAt, rename]
    simp only [shiftAt_liftRen2, shiftAt_def]
    exact HasQTypeM.indIBox (by simp [hσ₁, hσ₂]) hwf (ihZeroWk0 ihPa) hM' hst' (ihZeroWk0 ihidx)
      (ihs Γ₁ Γ₂ ν₁ ν₂ W rfl rfl hν₁)
  | isect _ _ ihA ihB =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    rw [zeroVec_weaken_eq Γ₁ Γ₂ W hγ hlen₁]
    dsimp only [shiftAt, rename]
    simp only [shiftAt_liftRen, shiftAt_def]
    exact HasQTypeM.isect (ihZeroWk0 ihA) (ihZeroWk1 ihB)
  | isectIntro _ _ _ _ her ihA ihB ihw ihp =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ; subst hγ
    have ihp' := ihp Γ₁ Γ₂ γ₁ γ₂ W rfl rfl hlen₁
    rw [shiftAt_subst0_comm] at ihp'
    dsimp only [shiftAt, rename]
    simp only [shiftAt_liftRen, shiftAt_def]
    exact HasQTypeM.isectIntro (ihZeroWk0 ihA) (ihZeroWk1 ihB)
      (ihw Γ₁ Γ₂ γ₁ γ₂ W rfl rfl hlen₁) ihp'
      (by simp only [shiftAt, erase_rename]; exact RConv.rRename _ her)
  | isectBase _ ihm =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    exact HasQTypeM.isectBase (ihm Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁)
  | isectFiber _ ihm =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    have hm' := ihm Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    dsimp only [shiftAt, rename] at hm'
    simp only [shiftAt_liftRen, shiftAt_def] at hm'
    rw [shiftAt_subst0_comm]
    exact HasQTypeM.isectFiber hm'
  | compTy _ ihA =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    rw [zeroVec_weaken_eq Γ₁ Γ₂ W hγ hlen₁]
    exact HasQTypeM.compTy (ihZeroWk0 ihA)
  | ret _ _ ihA ihe =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ; subst hγ
    exact HasQTypeM.ret (ihZeroWk0 ihA) (ihe Γ₁ Γ₂ γ₁ γ₂ W rfl rfl hlen₁)
  | @bindComp σ' _ _ _ q A B _ _ _ _ hq _ _ hm hk ihA ihB ihm ihk =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    obtain ⟨α₁, α₂, rfl, hα₁, _⟩ := splitUsageAt (hasQTypeM_length hm |>.trans (List.length_append ..))
    have hklen := by
      have := hasQTypeM_length hk
      simp only [List.length_cons, List.length_append, Nat.succ.injEq] at this
      exact this
    obtain ⟨β₁, β₂, rfl, hβ₁, _⟩ := splitUsageAt hklen
    let p := Grade.mul σ'.toGrade q
    have happ : addVec (scaleVec p (α₁ ++ α₂)) (β₁ ++ β₂) =
        addVec (scaleVec p α₁) β₁ ++ addVec (scaleVec p α₂) β₂ := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
    obtain ⟨rfl, rfl⟩ := append_inj_exact
      ((addVec_length (by simp [hα₁, hβ₁])).trans ((scaleVec_length _ _).trans (hα₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    have hk' := ihk (A :: Γ₁) Γ₂ (p :: β₁) β₂ W rfl rfl (congrArg Nat.succ hβ₁)
    dsimp only [shiftCtx, List.cons_append, List.length_cons, shiftAt, rename] at hk'
    simp only [shiftAt_def] at hk'
    rw [shiftAt_rename_one] at hk'
    have hvec : addVec (scaleVec p α₁) β₁ ++ .zero :: addVec (scaleVec p α₂) β₂ =
        addVec (scaleVec p (α₁ ++ .zero :: α₂)) (β₁ ++ .zero :: β₂) := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
      simp [scaleVec, addVec]
    rw [hvec]
    dsimp only [shiftAt, rename]
    simp only [shiftAt_liftRen, shiftAt_def]
    exact HasQTypeM.bindComp hq (ihZeroWk0 ihA) (ihZeroWk0 ihB)
      (ihm Γ₁ Γ₂ α₁ α₂ W rfl rfl hα₁) hk'
  | @fixComp σ' _ γ₀ A body _ hlen _ _ ihA ihb =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    obtain ⟨δ₁, δ₂, rfl, hδ₁, hδ₂⟩ := splitUsageAt (hlen.trans (List.length_append ..))
    let p := Grade.mul σ'.toGrade .omega
    obtain ⟨rfl, rfl⟩ := append_inj_exact
      ((scaleVec_length p δ₁).trans (hδ₁.trans hlen₁.symm))
      ((scaleVec_append p δ₁ δ₂).symm.trans hγ)
    have hb' := ihb (.comp A :: Γ₁) Γ₂ (p :: scaleVec p δ₁) (scaleVec p δ₂) W rfl
      (congrArg (p :: ·) (scaleVec_append p δ₁ δ₂)) (by simp [hδ₁])
    dsimp only [shiftCtx, List.cons_append, List.length_cons, shiftAt, rename] at hb'
    simp only [shiftAt_def] at hb'
    rw [shiftAt_rename_one] at hb'
    have hout_vec : scaleVec p δ₁ ++ .zero :: scaleVec p δ₂ = scaleVec p (δ₁ ++ .zero :: δ₂) := by
      simp [scaleVec_append, scaleVec]
    rw [hout_vec] at hb' ⊢
    dsimp only [shiftAt, rename]
    simp only [shiftAt_liftRen, shiftAt_def]
    exact HasQTypeM.fixComp (by simp [hδ₁, hδ₂]) (ihZeroWk0 ihA) hb'
  | subUsage _ hsub ih =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hγ
    obtain ⟨β₁, β₂, rfl, hsub₁, hsub₂⟩ := subUsage_split hsub
    exact HasQTypeM.subUsage
      (ih Γ₁ Γ₂ β₁ β₂ W hΓ rfl ((subUsage_length hsub₁).trans hlen₁))
      (subUsage_append hsub₁ (SubUsage.cons Grade.SubGrade.zero_refl hsub₂))
  | subType _ _ hsub iht ihB =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁; subst hΓ
    exact HasQTypeM.subType (iht Γ₁ Γ₂ γ₁ γ₂ W rfl hγ hlen₁) (ihZeroWk0 ihB) (SubType.rename _ hsub)

/-- Single weakening at the front of `Γ` with grade `0`. -/
theorem hasQTypeM_weaken0 {σ : Mode} {Γ : Ctx} {γ : Usage} {W t A : Term}
    (ht : HasQTypeM σ Γ γ t A) :
    HasQTypeM σ (W :: Γ) (.zero :: γ) (rename (· + 1) t) (rename (· + 1) A) := by
  have h := hasQTypeM_weaken_aux ht [] Γ [] γ W rfl rfl rfl
  simp only [shiftCtx, List.nil_append, List.length_nil] at h
  have heq_t : shiftAt 0 t = rename (· + 1) t := rename_ext t (fun _ => rfl)
  have heq_A : shiftAt 0 A = rename (· + 1) A := rename_ext A (fun _ => rfl)
  rw [heq_t, heq_A] at h
  exact h

/-- Iterated weakening prepending an erased context prefix `Δ` (`zeroVec Δ.length ++ γ`). -/
theorem hasQTypeM_weaken_prefix {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (Δ : Ctx) (ht : HasQTypeM σ Γ γ t A) :
    HasQTypeM σ (Δ ++ Γ) (zeroVec Δ.length ++ γ)
      (rename (· + Δ.length) t) (rename (· + Δ.length) A) := by
  induction Δ with
  | nil =>
    simp only [List.nil_append, List.length_nil, zeroVec]
    have ht_id : rename (· + 0) t = t := rename_id t
    have hA_id : rename (· + 0) A = A := rename_id A
    rw [ht_id, hA_id]
    exact ht
  | cons W Δ ih =>
    have hw := hasQTypeM_weaken0 (W := W) ih
    rw [rename_rename, rename_rename] at hw
    have ht_eq : rename (fun i => i + Δ.length + 1) t = rename (· + (W :: Δ).length) t :=
      rename_ext t (fun i => by simp [Nat.add_assoc])
    have hA_eq : rename (fun i => i + Δ.length + 1) A = rename (· + (W :: Δ).length) A :=
      rename_ext A (fun i => by simp [Nat.add_assoc])
    rw [ht_eq, hA_eq] at hw
    exact hw

/-- Weakening under one binder: inserts `W` at index `1` (just below the top binding `X`). -/
theorem hasQTypeM_weaken_under1 {σ : Mode} {Γ : Ctx} {γ : Usage} {q : Grade} {X W t A : Term}
    (ht : HasQTypeM σ (X :: Γ) (q :: γ) t A) :
    HasQTypeM σ (rename (· + 1) X :: W :: Γ) (q :: .zero :: γ)
      (rename (liftRen (· + 1)) t) (rename (liftRen (· + 1)) A) := by
  have h := hasQTypeM_weaken_aux ht [X] Γ [q] γ W rfl rfl rfl
  simp only [shiftCtx, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h
  have hX : shiftAt 0 X = rename (· + 1) X := rename_ext X (fun _ => rfl)
  have ht_eq : shiftAt 1 t = rename (liftRen (· + 1)) t :=
    rename_ext t (fun | 0 => rfl | _ + 1 => rfl)
  have hA_eq : shiftAt 1 A = rename (liftRen (· + 1)) A :=
    rename_ext A (fun | 0 => rfl | _ + 1 => rfl)
  rw [hX, ht_eq, hA_eq] at h
  exact h

/-- Iterated weakening under one binder: inserts erased context `Δ` below the top binding `X`. -/
theorem hasQTypeM_weaken_under1_prefix {σ : Mode} {Γ : Ctx} {γ : Usage} {q : Grade} {X t A : Term}
    (Δ : Ctx) (ht : HasQTypeM σ (X :: Γ) (q :: γ) t A) :
    HasQTypeM σ (rename (· + Δ.length) X :: Δ ++ Γ) (q :: (zeroVec Δ.length ++ γ))
      (rename (liftRen (· + Δ.length)) t) (rename (liftRen (· + Δ.length)) A) := by
  induction Δ with
  | nil =>
    simp only [List.nil_append, List.length_nil, zeroVec]
    have hX : rename (· + 0) X = X := rename_id X
    have ht_id : rename (liftRen (· + 0)) t = t :=
      (rename_ext (ξ₂ := fun i => i) t (fun | 0 => rfl | _ + 1 => rfl)).trans (rename_id t)
    have hA_id : rename (liftRen (· + 0)) A = A :=
      (rename_ext (ξ₂ := fun i => i) A (fun | 0 => rfl | _ + 1 => rfl)).trans (rename_id A)
    rw [hX, ht_id, hA_id]
    exact ht
  | cons W Δ ih =>
    have hw := hasQTypeM_weaken_under1 (W := W) ih
    rw [rename_rename, rename_rename, rename_rename] at hw
    have hX : rename (fun i => i + Δ.length + 1) X = rename (· + (W :: Δ).length) X :=
      rename_ext X (fun i => by simp [Nat.add_assoc])
    have ht_eq : rename (fun i => liftRen (· + 1) (liftRen (· + Δ.length) i)) t =
        rename (liftRen (· + (W :: Δ).length)) t :=
      rename_ext t (fun | 0 => rfl | i + 1 => by simp [liftRen, Nat.add_assoc])
    have hA_eq : rename (fun i => liftRen (· + 1) (liftRen (· + Δ.length) i)) A =
        rename (liftRen (· + (W :: Δ).length)) A :=
      rename_ext A (fun | 0 => rfl | i + 1 => by simp [liftRen, Nat.add_assoc])
    rw [hX, ht_eq, hA_eq] at hw
    exact hw

/-- Weakening under two binders: inserts `W` at index `2` (just below `Y :: X`). -/
theorem hasQTypeM_weaken_under2 {σ : Mode} {Γ : Ctx} {γ : Usage} {q₁ q₂ : Grade} {X Y W t A : Term}
    (ht : HasQTypeM σ (Y :: X :: Γ) (q₂ :: q₁ :: γ) t A) :
    HasQTypeM σ (rename (liftRen (· + 1)) Y :: rename (· + 1) X :: W :: Γ) (q₂ :: q₁ :: .zero :: γ)
      (rename (liftRen (liftRen (· + 1))) t) (rename (liftRen (liftRen (· + 1))) A) := by
  have h := hasQTypeM_weaken_aux ht [Y, X] Γ [q₂, q₁] γ W rfl rfl rfl
  simp only [shiftCtx, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h
  have hX : shiftAt 0 X = rename (· + 1) X := rename_ext X (fun _ => rfl)
  have hY : shiftAt 1 Y = rename (liftRen (· + 1)) Y := rename_ext Y (fun | 0 => rfl | _ + 1 => rfl)
  have ht_eq : shiftAt 2 t = rename (liftRen (liftRen (· + 1))) t :=
    rename_ext t (fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)
  have hA_eq : shiftAt 2 A = rename (liftRen (liftRen (· + 1))) A :=
    rename_ext A (fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)
  rw [hX, hY, ht_eq, hA_eq] at h
  exact h

/-- Iterated weakening under two binders: inserts erased context `Δ` below `Y :: X`. -/
theorem hasQTypeM_weaken_under2_prefix {σ : Mode} {Γ : Ctx} {γ : Usage} {q₁ q₂ : Grade}
    {X Y t A : Term} (Δ : Ctx) (ht : HasQTypeM σ (Y :: X :: Γ) (q₂ :: q₁ :: γ) t A) :
    HasQTypeM σ (rename (liftRen (· + Δ.length)) Y :: rename (· + Δ.length) X :: Δ ++ Γ)
      (q₂ :: q₁ :: (zeroVec Δ.length ++ γ))
      (rename (liftRen (liftRen (· + Δ.length))) t)
      (rename (liftRen (liftRen (· + Δ.length))) A) := by
  induction Δ with
  | nil =>
    simp only [List.nil_append, List.length_nil, zeroVec]
    have hX : rename (· + 0) X = X := rename_id X
    have hY : rename (liftRen (· + 0)) Y = Y :=
      (rename_ext (ξ₂ := fun i => i) Y (fun | 0 => rfl | _ + 1 => rfl)).trans (rename_id Y)
    have ht_id : rename (liftRen (liftRen (· + 0))) t = t :=
      (rename_ext (ξ₂ := fun i => i) t (fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)).trans (rename_id t)
    have hA_id : rename (liftRen (liftRen (· + 0))) A = A :=
      (rename_ext (ξ₂ := fun i => i) A (fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)).trans (rename_id A)
    rw [hX, hY, ht_id, hA_id]
    exact ht
  | cons W Δ ih =>
    have hw := hasQTypeM_weaken_under2 (W := W) ih
    rw [rename_rename, rename_rename, rename_rename, rename_rename] at hw
    have hX : rename (fun i => i + Δ.length + 1) X = rename (· + (W :: Δ).length) X :=
      rename_ext X (fun i => by simp [Nat.add_assoc])
    have hY : rename (fun i => liftRen (· + 1) (liftRen (· + Δ.length) i)) Y =
        rename (liftRen (· + (W :: Δ).length)) Y :=
      rename_ext Y (fun | 0 => rfl | i + 1 => by simp [liftRen, Nat.add_assoc])
    have ht_eq : rename (fun i => liftRen (liftRen (· + 1)) (liftRen (liftRen (· + Δ.length)) i)) t =
        rename (liftRen (liftRen (· + (W :: Δ).length))) t :=
      rename_ext t (fun | 0 => rfl | 1 => rfl | i + 2 => by simp [liftRen, Nat.add_assoc])
    have hA_eq : rename (fun i => liftRen (liftRen (· + 1)) (liftRen (liftRen (· + Δ.length)) i)) A =
        rename (liftRen (liftRen (· + (W :: Δ).length))) A :=
      rename_ext A (fun | 0 => rfl | 1 => rfl | i + 2 => by simp [liftRen, Nat.add_assoc])
    rw [hX, hY, ht_eq, hA_eq] at hw
    exact hw

end DisplayedSelf.Core
