/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Metatheory

/-!
# Displayed Lifting Typing & Subject Reduction (`DisplayedSelf.Core.Preservation`)

This module proves QTT typing for the dependent polynomial lifting action (`liftAllPoly_typing`)
and establishes mode-uniform Subject Reduction and Exact Linear Resource Conservation
(`subject_reduction_zero`, `subject_reduction`, `subject_reductionM`,
`subject_reductionM_steps`, `subject_reduction_and_linear_conservation`) across all operational
`Step` rules of unified `λ_GDS`, together with linear capture rejection in `fixComp`
(`linear_capture_in_fixComp_rejected_any`, `linear_capture_in_fixComp_rejected`).
-/

namespace DisplayedSelf.Core

open DisplayedSelf.Core.Grades
open DisplayedSelf.Functorial.Dilemma (PolyDesc)

theorem inlMotive_const (A B T : Term) :
    inlMotive A B (rename (· + 1) T) = rename (· + 1) T := by
  simp only [inlMotive]
  rw [psubst_rename]
  exact (psubst_ext T (fun _ => rfl)).trans (rename_eq_psubst (· + 1) T).symm

theorem inrMotive_const (A B T : Term) :
    inrMotive A B (rename (· + 1) T) = rename (· + 1) T := by
  simp only [inrMotive]
  rw [psubst_rename]
  exact (psubst_ext T (fun _ => rfl)).trans (rename_eq_psubst (· + 1) T).symm

theorem pairMotive_const (q : Grade) (A B T : Term) :
    pairMotive q A B (rename (· + 1) T) = rename (· + 2) T := by
  simp only [pairMotive]
  rw [psubst_rename]
  exact (psubst_ext T (fun _ => rfl)).trans (rename_eq_psubst (· + 2) T).symm

/-! ## Dependent Lifting Action Typing (`liftAllPoly_typing`) -/

private theorem psubst_eq_id {σ : Nat → Term} (t : Term) (h : ∀ i, σ i = varSub i) :
    psubst σ t = t :=
  (psubst_ext t h).trans (psubst_varSub t)

private theorem hasZero_to_mulZero {σ : Mode} {Γ : Ctx} {t A : Term}
    (h : HasZeroType Γ t A) :
    HasQTypeM (σ.mul (Mode.ofGrade .zero)) Γ (zeroVec Γ.length) t A := by
  cases σ <;> exact h

private theorem subst0_allPoly_var0 (Q : PolyDesc) (X M v : Term) :
    subst0 v (allPoly Q (rename (· + 1) X) (rename (liftRen (· + 1)) M) (.var 0)) =
      allPoly Q X M v := by
  simp only [subst0, psubst_allPoly, psubst, consSub]
  have hX : psubst (consSub v varSub) (rename (· + 1) X) = X := subst0_rename_one v X
  have hM : psubst (liftSub (consSub v varSub)) (rename (liftRen (· + 1)) M) = M := by
    rw [psubst_rename]; exact psubst_eq_id M (fun | 0 => rfl | _ + 1 => rfl)
  rw [hX, hM]

private theorem inlMotive_allPoly (Q₁ Q₂ : PolyDesc) (X M : Term) :
    inlMotive (interpPoly Q₁ X) (interpPoly Q₂ X)
      (allPoly (.sum Q₁ Q₂) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (.var 0)) =
    allPoly (.sum Q₁ Q₂) (rename (· + 1) X) (rename (liftRen (· + 1)) M)
      (.inl (interpPoly Q₁ (rename (· + 1) X)) (interpPoly Q₂ (rename (· + 1) X)) (.var 0)) := by
  dsimp only [inlMotive]
  rw [psubst_allPoly]
  have hX : ∀ t, psubst (consSub t (fun i => .var (i + 1))) (rename (· + 1) X) = rename (· + 1) X := by
    intro t; rw [psubst_rename, rename_eq_psubst (· + 1) X]; exact psubst_ext X (fun _ => rfl)
  have hM : ∀ t, psubst (liftSub (consSub t (fun i => .var (i + 1))))
      (rename (liftRen (· + 1)) M) = rename (liftRen (· + 1)) M := by
    intro t; rw [psubst_rename, rename_eq_psubst (liftRen (· + 1)) M]
    exact psubst_ext M (fun | 0 => rfl | _ + 1 => rfl)
  simp only [psubst, consSub, hX, hM, rename_interpPoly]

private theorem inrMotive_allPoly (Q₁ Q₂ : PolyDesc) (X M : Term) :
    inrMotive (interpPoly Q₁ X) (interpPoly Q₂ X)
      (allPoly (.sum Q₁ Q₂) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (.var 0)) =
    allPoly (.sum Q₁ Q₂) (rename (· + 1) X) (rename (liftRen (· + 1)) M)
      (.inr (interpPoly Q₁ (rename (· + 1) X)) (interpPoly Q₂ (rename (· + 1) X)) (.var 0)) := by
  dsimp only [inrMotive]
  rw [psubst_allPoly]
  have hX : ∀ t, psubst (consSub t (fun i => .var (i + 1))) (rename (· + 1) X) = rename (· + 1) X := by
    intro t; rw [psubst_rename, rename_eq_psubst (· + 1) X]; exact psubst_ext X (fun _ => rfl)
  have hM : ∀ t, psubst (liftSub (consSub t (fun i => .var (i + 1))))
      (rename (liftRen (· + 1)) M) = rename (liftRen (· + 1)) M := by
    intro t; rw [psubst_rename, rename_eq_psubst (liftRen (· + 1)) M]
    exact psubst_ext M (fun | 0 => rfl | _ + 1 => rfl)
  simp only [psubst, consSub, hX, hM, rename_interpPoly]

private theorem pairMotive_allPoly (Q₁ Q₂ : PolyDesc) (X M : Term) :
    pairMotive .one (interpPoly Q₁ X) (rename (· + 1) (interpPoly Q₂ X))
      (allPoly (.prod Q₁ Q₂) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (.var 0)) =
    allPoly (.prod Q₁ Q₂) (rename (· + 2) X) (rename (liftRen (· + 2)) M)
      (.pair .one (interpPoly Q₁ (rename (· + 2) X))
        (rename (· + 1) (interpPoly Q₂ (rename (· + 2) X))) (.var 1) (.var 0)) := by
  dsimp only [pairMotive]
  rw [psubst_allPoly]
  have hX : ∀ t, psubst (consSub t (fun i => .var (i + 2))) (rename (· + 1) X) = rename (· + 2) X := by
    intro t; rw [psubst_rename, rename_eq_psubst (· + 2) X]; exact psubst_ext X (fun _ => rfl)
  have hM : ∀ t, psubst (liftSub (consSub t (fun i => .var (i + 2))))
      (rename (liftRen (· + 1)) M) = rename (liftRen (· + 2)) M := by
    intro t; rw [psubst_rename, rename_eq_psubst (liftRen (· + 2)) M]
    exact psubst_ext M (fun | 0 => rfl | _ + 1 => rfl)
  have hA2 : rename (liftRen (· + 2)) (rename (· + 1) (interpPoly Q₂ X)) =
      rename (· + 1) (interpPoly Q₂ (rename (· + 2) X)) := by
    rw [← rename_interpPoly, rename_rename, rename_rename]
    exact rename_ext _ (fun _ => rfl)
  simp only [psubst, consSub, hX, hM]
  rw [hA2, rename_interpPoly]

/-- **Typing of Dependent Lifting (`liftAllPoly_typing`)**:
Given a dependent section `f : Π (x :^1 X), M` at `ω`-scaled usage `scaleVec (σ * ω) γ_f` and
`v : interpPoly Q X` at linear usage `γ_v`, `liftAllPoly Q X M f v` inhabits `allPoly Q X M v`
with exact usage `addVec (scaleVec (σ * ω) γ_f) γ_v`. -/
theorem liftAllPoly_typing {σ : Mode} {Γ : Ctx} {γ_f γ_v : Usage} {X M f v : Term} {l : Nat}
    (Q : PolyDesc)
    (hlen_f : γ_f.length = Γ.length)
    (hX : HasZeroType Γ X (.univ 0))
    (hM : HasZeroType (X :: Γ) M (.univ l))
    (hf : HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ_f) f (.pi .one X M))
    (hv : HasQTypeM σ Γ γ_v v (interpPoly Q X)) :
    HasQTypeM σ Γ (addVec (scaleVec (Grade.mul σ.toGrade .omega) γ_f) γ_v)
      (liftAllPoly Q X M f v) (allPoly Q X M v) := by
  induction Q generalizing Γ γ_f γ_v X M f v with
  | void =>
    have hlen_v := hasQTypeM_length hv
    have hz : SubUsageM σ (zeroVec γ_v.length) (scaleVec (Grade.mul σ.toGrade .omega) γ_f) := by
      rw [hlen_v, ← hlen_f]; exact zeroVec_subUsage_omegaM γ_f
    exact HasQTypeM.subUsageM hv (subUsageM_addVec_of_zero_left γ_v hz)
  | unit =>
    dsimp only [liftAllPoly]
    have hv0 : HasZeroType (.unitTy :: Γ) (.var 0) .unitTy := by
      have hvar := HasQTypeM.var (σ := .zero) (Γ := .unitTy :: Γ) (i := 0) (A₀ := .unitTy)
        rfl HasQTypeM.unitTy
      simpa [HasZeroType, Mode.toGrade, unitVec_zero_eq_zeroVec, rename] using hvar
    have hC : HasZeroType (.unitTy :: Γ)
        (allPoly .unit (rename (· + 1) X) (rename (liftRen (· + 1)) M) (.var 0)) (.univ l) :=
      allPoly_wf .unit (hasQTypeM_weaken0 hX)
        (by simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken_under1 (W := .unitTy) hM) hv0
    have hEqWf : HasZeroType Γ (.eqTy .unitTy .star .star) (.univ 0) :=
      HasQTypeM.eqTy HasQTypeM.unitTy HasQTypeM.star HasQTypeM.star
    have hPair : HasQTypeM σ Γ (zeroVec Γ.length)
        (.pair .zero (.eqTy .unitTy .star .star) .unitTy (.refl .star) .star)
        (subst0 .star (allPoly .unit (rename (· + 1) X) (rename (liftRen (· + 1)) M) (.var 0))) := by
      have hp := HasQTypeM.pair (σ := σ) (q := .zero) hEqWf HasQTypeM.unitTy
        (HasQTypeM.refl HasQTypeM.unitTy HasQTypeM.star) HasQTypeM.star
      simpa [Mode.toGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, allPoly, subst0, psubst,
        consSub] using hp
    have helim := HasQTypeM.unitElim hC hv hPair
    rw [subst0_allPoly_var0] at helim
    have hlen_v := hasQTypeM_length hv
    have hadd0 : addVec γ_v (zeroVec Γ.length) = γ_v := by rw [← hlen_v]; exact addVec_zero
    rw [hadd0] at helim
    have hz : SubUsageM σ (zeroVec γ_v.length) (scaleVec (Grade.mul σ.toGrade .omega) γ_f) := by
      rw [hlen_v, ← hlen_f]; exact zeroVec_subUsage_omegaM γ_f
    exact HasQTypeM.subUsageM helim (subUsageM_addVec_of_zero_left γ_v hz)
  | recVar =>
    have hv_m : HasQTypeM (σ.mul (Mode.ofGrade .one)) Γ γ_v v X := by cases σ <;> exact hv
    have happ := HasQTypeM.app hf hv_m
    have hsc : scaleVec (Grade.mul σ.toGrade .one) γ_v = γ_v := by
      cases σ
      · rw [zero_mode_usage hv]; simp [Mode.toGrade, Grade.mul]
      · simp [Mode.toGrade]
    rw [hsc] at happ
    exact happ
  | sum Q₁ Q₂ ih₁ ih₂ =>
    dsimp only [liftAllPoly]
    let A₁ := interpPoly Q₁ X
    let A₂ := interpPoly Q₂ X
    let X₁ := rename (· + 1) X
    let M₁ := rename (liftRen (· + 1)) M
    let A₁₁ := interpPoly Q₁ X₁
    let A₂₁ := interpPoly Q₂ X₁
    let S₁ := Term.sumTy A₁₁ A₂₁
    let vL := Term.inl A₁₁ A₂₁ (.var 0)
    let vR := Term.inr A₁₁ A₂₁ (.var 0)
    have hA₁ : HasZeroType Γ A₁ (.univ 0) := interpPoly_wf_level Q₁ hX
    have hA₂ : HasZeroType Γ A₂ (.univ 0) := interpPoly_wf_level Q₂ hX
    have hS : HasZeroType Γ (.sumTy A₁ A₂) (.univ 0) := by
      simpa [uMax] using HasQTypeM.sumTy hA₁ hA₂
    have hC : HasZeroType (.sumTy A₁ A₂ :: Γ) (allPoly (.sum Q₁ Q₂) X₁ M₁ (.var 0)) (.univ l) := by
      have hv0 : HasZeroType (.sumTy A₁ A₂ :: Γ) (.var 0) (.sumTy A₁₁ A₂₁) := by
        have hvar := HasQTypeM.var (σ := .zero) (Γ := .sumTy A₁ A₂ :: Γ) (i := 0)
          (A₀ := .sumTy A₁ A₂) rfl (hasQTypeM_weaken0 hS)
        simpa [HasZeroType, Mode.toGrade, unitVec_zero_eq_zeroVec, A₁, A₂, A₁₁, A₂₁, X₁, rename,
          rename_interpPoly] using hvar
      exact allPoly_wf (.sum Q₁ Q₂) (hasQTypeM_weaken0 hX)
        (by simpa [HasZeroType, X₁, M₁, zeroVec, rename] using hasQTypeM_weaken_under1 (W := .sumTy A₁ A₂) hM)
        hv0
    have hmap_vec : addVec (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: γ_f))
        (Grade.mul σ.toGrade .one :: zeroVec Γ.length) =
        Grade.mul σ.toGrade .one :: scaleVec (Grade.mul σ.toGrade .omega) γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 1; rw [← hlen_f, ← scaleVec_length (Grade.mul σ.toGrade .omega) γ_f]; exact addVec_zero
    -- Left branch in `A₁ :: Γ`
    have hX₁L : HasZeroType (A₁ :: Γ) X₁ (.univ 0) := hasQTypeM_weaken0 hX
    have hM₁L : HasZeroType (X₁ :: A₁ :: Γ) M₁ (.univ l) := by
      simpa [HasZeroType, X₁, M₁, zeroVec, rename] using hasQTypeM_weaken_under1 (W := A₁) hM
    have hA₁₁L : HasZeroType (A₁ :: Γ) A₁₁ (.univ 0) := interpPoly_wf_level Q₁ hX₁L
    have hA₂₁L : HasZeroType (A₁ :: Γ) A₂₁ (.univ 0) := interpPoly_wf_level Q₂ hX₁L
    have hS₁L : HasZeroType (A₁ :: Γ) S₁ (.univ 0) := by
      simpa [HasZeroType, S₁, uMax] using HasQTypeM.sumTy hA₁₁L hA₂₁L
    have hx0L_one : HasQTypeM σ (A₁ :: Γ) (Grade.mul σ.toGrade .one :: zeroVec Γ.length)
        (.var 0) A₁₁ := by
      have hvar := HasQTypeM.var (σ := σ) (Γ := A₁ :: Γ) (i := 0) (A₀ := A₁) rfl (hasQTypeM_weaken0 hA₁)
      have huv : unitVec (Γ.length + 1) 0 σ.toGrade = Grade.mul σ.toGrade .one :: zeroVec Γ.length := by
        cases σ <;> rfl
      simpa [A₁, A₁₁, X₁, rename_interpPoly, huv] using hvar
    have hx0L_zero : HasZeroType (A₁ :: Γ) (.var 0) A₁₁ := demote_to_zero hx0L_one
    have hvL_ty : HasZeroType (A₁ :: Γ) vL S₁ := HasQTypeM.inl hA₁₁L hA₂₁L hx0L_zero
    have hAllL_wf := allPoly_wf (.sum Q₁ Q₂) hX₁L hM₁L hvL_ty
    obtain ⟨_, _, hLSig_wf, hRSig_wf⟩ := sumTy_type_inv hAllL_wf
    obtain ⟨_, _, hA1_wf, hLcod_wf⟩ := sigma_type_inv hLSig_wf
    have hSubL_eq : subst0 (.var 0) (.sigma .zero
        (.eqTy (rename (· + 1) S₁)
          (.inl (rename (· + 1) A₁₁) (rename (· + 1) A₂₁) (.var 0))
          (rename (· + 1) vL))
        (allPoly Q₁ (rename (· + 2) X₁) (rename (liftRen (· + 2)) M₁) (.var 1))) =
        .sigma .zero (.eqTy S₁ vL vL)
          (allPoly Q₁ (rename (· + 1) X₁) (rename (liftRen (· + 1)) M₁) (.var 1)) := by
      have hX2 : psubst (liftSub (consSub (.var 0) varSub)) (rename (· + 2) X₁) = rename (· + 1) X₁ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext X₁ (fun _ => rfl)
      have hM2 : psubst (liftSub (liftSub (consSub (.var 0) varSub))) (rename (liftRen (· + 2)) M₁) =
          rename (liftRen (· + 1)) M₁ := by
        rw [psubst_rename, rename_eq_psubst]
        exact psubst_ext M₁ (fun | 0 => rfl | _ + 1 => rfl)
      simp only [subst0, psubst, psubst_allPoly, consSub, liftSub, rename, hX2, hM2]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one,
        ← subst0, subst0_rename_one]
    have hSubL_wf := hSubL_eq ▸ qtt_type_subst_zero hLcod_wf hx0L_zero
    obtain ⟨_, _, hEqL_wf, hAll1L_cod_wf⟩ := sigma_type_inv hSubL_wf
    have hf1L : HasQTypeM σ (A₁ :: Γ) (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: γ_f))
        (rename (· + 1) f) (.pi .one X₁ M₁) := by
      have hw := hasQTypeM_weaken0 (W := A₁) hf
      simpa [scaleVec, rename, X₁, M₁] using hw
    have hliftL := ih₁ (by simp [hlen_f]) hX₁L hM₁L hf1L hx0L_one
    rw [hmap_vec] at hliftL
    have hSubReflL : subst0 (.refl vL)
        (allPoly Q₁ (rename (· + 1) X₁) (rename (liftRen (· + 1)) M₁) (.var 1)) =
        allPoly Q₁ X₁ M₁ (.var 0) := by
      simp only [subst0, psubst_allPoly, psubst, consSub, varSub]
      have hX1 : psubst (consSub (.refl vL) varSub) (rename (· + 1) X₁) = X₁ := subst0_rename_one _ X₁
      have hM1 : psubst (liftSub (consSub (.refl vL) varSub)) (rename (liftRen (· + 1)) M₁) = M₁ := by
        rw [psubst_rename]; exact psubst_eq_id M₁ (fun | 0 => rfl | _ + 1 => rfl)
      rw [hX1, hM1]
    have hPairL_in := HasQTypeM.pair (σ := σ) (q := .zero) hEqL_wf hAll1L_cod_wf
      (HasQTypeM.refl hS₁L hvL_ty) (hSubReflL.symm ▸ hliftL)
    have hPairL_out := HasQTypeM.pair (σ := σ) (q := .zero) hA1_wf hLcod_wf
      (hasZero_to_mulZero hx0L_zero) (hSubL_eq.symm ▸ hPairL_in)
    have hL_vec : ∀ W : Term, addVec (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec (W :: Γ).length))
        (addVec (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec (W :: Γ).length))
          (Grade.mul σ.toGrade .one :: scaleVec (Grade.mul σ.toGrade .omega) γ_f)) =
        Grade.mul σ.toGrade .one :: scaleVec (Grade.mul σ.toGrade .omega) γ_f := by
      intro W
      simp only [Grade.mul_zero, scaleVec_zero, zeroVec_length, List.length_cons]
      have hlen_r : (Grade.mul σ.toGrade .one :: scaleVec (Grade.mul σ.toGrade .omega) γ_f).length =
          Γ.length + 1 := by simp [hlen_f]
      rw [← hlen_r, zero_addVec, zero_addVec]
    rw [hL_vec A₁] at hPairL_out
    have hLeftBr := HasQTypeM.inl hLSig_wf hRSig_wf hPairL_out
    change HasQTypeM σ (A₁ :: Γ) _ _ (allPoly (.sum Q₁ Q₂) X₁ M₁ vL) at hLeftBr
    rw [← inlMotive_allPoly] at hLeftBr
    -- Right branch in `A₂ :: Γ`
    have hX₁R : HasZeroType (A₂ :: Γ) X₁ (.univ 0) := hasQTypeM_weaken0 hX
    have hM₁R : HasZeroType (X₁ :: A₂ :: Γ) M₁ (.univ l) := by
      simpa [HasZeroType, X₁, M₁, zeroVec, rename] using hasQTypeM_weaken_under1 (W := A₂) hM
    have hA₁₁R : HasZeroType (A₂ :: Γ) A₁₁ (.univ 0) := interpPoly_wf_level Q₁ hX₁R
    have hA₂₁R : HasZeroType (A₂ :: Γ) A₂₁ (.univ 0) := interpPoly_wf_level Q₂ hX₁R
    have hS₁R : HasZeroType (A₂ :: Γ) S₁ (.univ 0) := by
      simpa [HasZeroType, S₁, uMax] using HasQTypeM.sumTy hA₁₁R hA₂₁R
    have hx0R_one : HasQTypeM σ (A₂ :: Γ) (Grade.mul σ.toGrade .one :: zeroVec Γ.length)
        (.var 0) A₂₁ := by
      have hvar := HasQTypeM.var (σ := σ) (Γ := A₂ :: Γ) (i := 0) (A₀ := A₂) rfl (hasQTypeM_weaken0 hA₂)
      have huv : unitVec (Γ.length + 1) 0 σ.toGrade = Grade.mul σ.toGrade .one :: zeroVec Γ.length := by
        cases σ <;> rfl
      simpa [A₂, A₂₁, X₁, rename_interpPoly, huv] using hvar
    have hx0R_zero : HasZeroType (A₂ :: Γ) (.var 0) A₂₁ := demote_to_zero hx0R_one
    have hvR_ty : HasZeroType (A₂ :: Γ) vR S₁ := HasQTypeM.inr hA₁₁R hA₂₁R hx0R_zero
    have hAllR_wf := allPoly_wf (.sum Q₁ Q₂) hX₁R hM₁R hvR_ty
    obtain ⟨_, _, hLSigR_wf, hRSigR_wf⟩ := sumTy_type_inv hAllR_wf
    obtain ⟨_, _, hA2_wf, hRcod_wf⟩ := sigma_type_inv hRSigR_wf
    have hSubR_eq : subst0 (.var 0) (.sigma .zero
        (.eqTy (rename (· + 1) S₁)
          (.inr (rename (· + 1) A₁₁) (rename (· + 1) A₂₁) (.var 0))
          (rename (· + 1) vR))
        (allPoly Q₂ (rename (· + 2) X₁) (rename (liftRen (· + 2)) M₁) (.var 1))) =
        .sigma .zero (.eqTy S₁ vR vR)
          (allPoly Q₂ (rename (· + 1) X₁) (rename (liftRen (· + 1)) M₁) (.var 1)) := by
      have hX2 : psubst (liftSub (consSub (.var 0) varSub)) (rename (· + 2) X₁) = rename (· + 1) X₁ := by
        rw [psubst_rename, rename_eq_psubst (· + 1) X₁]; exact psubst_ext X₁ (fun _ => rfl)
      have hM2 : psubst (liftSub (liftSub (consSub (.var 0) varSub))) (rename (liftRen (· + 2)) M₁) =
          rename (liftRen (· + 1)) M₁ := by
        rw [psubst_rename, rename_eq_psubst (liftRen (· + 1)) M₁]
        exact psubst_ext M₁ (fun | 0 => rfl | _ + 1 => rfl)
      simp only [subst0, psubst, psubst_allPoly, consSub, liftSub, rename, hX2, hM2]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one,
        ← subst0, subst0_rename_one]
    have hSubR_wf := hSubR_eq ▸ qtt_type_subst_zero hRcod_wf hx0R_zero
    obtain ⟨_, _, hEqR_wf, hAll2R_cod_wf⟩ := sigma_type_inv hSubR_wf
    have hf1R : HasQTypeM σ (A₂ :: Γ) (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: γ_f))
        (rename (· + 1) f) (.pi .one X₁ M₁) := by
      have hw := hasQTypeM_weaken0 (W := A₂) hf
      simpa [scaleVec, rename, X₁, M₁] using hw
    have hliftR := ih₂ (by simp [hlen_f]) hX₁R hM₁R hf1R hx0R_one
    rw [hmap_vec] at hliftR
    have hSubReflR : subst0 (.refl vR)
        (allPoly Q₂ (rename (· + 1) X₁) (rename (liftRen (· + 1)) M₁) (.var 1)) =
        allPoly Q₂ X₁ M₁ (.var 0) := by
      simp only [subst0, psubst_allPoly, psubst, consSub, varSub]
      have hX1 : psubst (consSub (.refl vR) varSub) (rename (· + 1) X₁) = X₁ := subst0_rename_one _ X₁
      have hM1 : psubst (liftSub (consSub (.refl vR) varSub)) (rename (liftRen (· + 1)) M₁) = M₁ := by
        rw [psubst_rename]; exact psubst_eq_id M₁ (fun | 0 => rfl | _ + 1 => rfl)
      rw [hX1, hM1]
    have hPairR_in := HasQTypeM.pair (σ := σ) (q := .zero) hEqR_wf hAll2R_cod_wf
      (HasQTypeM.refl hS₁R hvR_ty) (hSubReflR.symm ▸ hliftR)
    have hPairR_out := HasQTypeM.pair (σ := σ) (q := .zero) hA2_wf hRcod_wf
      (hasZero_to_mulZero hx0R_zero) (hSubR_eq.symm ▸ hPairR_in)
    rw [hL_vec A₂] at hPairR_out
    have hRightBr := HasQTypeM.inr hLSigR_wf hRSigR_wf hPairR_out
    change HasQTypeM σ (A₂ :: Γ) _ _ (allPoly (.sum Q₁ Q₂) X₁ M₁ vR) at hRightBr
    rw [← inrMotive_allPoly] at hRightBr
    have hcase := HasQTypeM.caseSum (by decide : Grade.one ≠ .zero) hA₁ hA₂ hC hv hLeftBr hRightBr
    rw [subst0_allPoly_var0] at hcase
    have hsc : scaleVec (Grade.mul σ.toGrade .one) γ_v = γ_v := by
      cases σ
      · rw [zero_mode_usage hv]; simp [Mode.toGrade, Grade.mul]
      · simp [Mode.toGrade]
    rw [hsc, addVec_comm (by simp [hasQTypeM_length hv, hlen_f])] at hcase
    exact hcase
  | prod Q₁ Q₂ ih₁ ih₂ =>
    dsimp only [liftAllPoly]
    let A₁ := interpPoly Q₁ X
    let A₂ := interpPoly Q₂ X
    let X₁ := rename (· + 1) X
    let M₁ := rename (liftRen (· + 1)) M
    let X₂ := rename (· + 2) X
    let M₂ := rename (liftRen (· + 2)) M
    let A₁₂ := interpPoly Q₁ X₂
    let A₂₂ := interpPoly Q₂ X₂
    let Pr₂ := Term.sigma .one A₁₂ (rename (· + 1) A₂₂)
    let vP := Term.pair .one A₁₂ (rename (· + 1) A₂₂) (.var 1) (.var 0)
    have hA₁ : HasZeroType Γ A₁ (.univ 0) := interpPoly_wf_level Q₁ hX
    have hA₂ : HasZeroType Γ A₂ (.univ 0) := interpPoly_wf_level Q₂ hX
    have hPr : HasZeroType Γ (.sigma .one A₁ (rename (· + 1) A₂)) (.univ 0) := by
      simpa [uMax] using HasQTypeM.sigma hA₁ (hasQTypeM_weaken0 hA₂)
    have hC : HasZeroType (.sigma .one A₁ (rename (· + 1) A₂) :: Γ)
        (allPoly (.prod Q₁ Q₂) X₁ M₁ (.var 0)) (.univ l) := by
      have hv0 : HasZeroType (.sigma .one A₁ (rename (· + 1) A₂) :: Γ) (.var 0)
          (.sigma .one (interpPoly Q₁ X₁) (rename (· + 1) (interpPoly Q₂ X₁))) := by
        have hvar := HasQTypeM.var (σ := .zero) (Γ := .sigma .one A₁ (rename (· + 1) A₂) :: Γ)
          (i := 0) (A₀ := .sigma .one A₁ (rename (· + 1) A₂)) rfl (hasQTypeM_weaken0 hPr)
        have hren : rename (liftRen (· + 1)) (rename (· + 1) X) = rename (· + 1) (rename (· + 1) X) := by
          rw [rename_rename, rename_rename]; exact rename_ext X (fun _ => rfl)
        simpa [HasZeroType, Mode.toGrade, unitVec_zero_eq_zeroVec, A₁, A₂, X₁, rename,
          rename_interpPoly, hren] using hvar
      exact allPoly_wf (.prod Q₁ Q₂) (hasQTypeM_weaken0 hX)
        (by simpa [HasZeroType, X₁, M₁, zeroVec, rename] using
          hasQTypeM_weaken_under1 (W := .sigma .one A₁ (rename (· + 1) A₂)) hM) hv0
    let Γ₂ := rename (· + 1) A₂ :: A₁ :: Γ
    have hX₂ : HasZeroType Γ₂ X₂ (.univ 0) := hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hX
    have hM₂ : HasZeroType (X₂ :: Γ₂) M₂ (.univ l) := by
      simpa [HasZeroType, Γ₂, X₂, M₂, zeroVec, rename] using
        hasQTypeM_weaken_under1_prefix [rename (· + 1) A₂, A₁] hM
    have hA₁₂ : HasZeroType Γ₂ A₁₂ (.univ 0) := interpPoly_wf_level Q₁ hX₂
    have hA₂₂ : HasZeroType Γ₂ A₂₂ (.univ 0) := interpPoly_wf_level Q₂ hX₂
    have hPr₂ : HasZeroType Γ₂ Pr₂ (.univ 0) := by
      simpa [uMax] using HasQTypeM.sigma hA₁₂ (hasQTypeM_weaken0 hA₂₂)
    have hv1_one : HasQTypeM σ Γ₂ (.zero :: Grade.mul σ.toGrade .one :: zeroVec Γ.length) (.var 1) A₁₂ := by
      have hvar := HasQTypeM.var (σ := σ) (Γ := Γ₂) (i := 1) (A₀ := A₁) rfl
        (hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hA₁)
      have huv : unitVec Γ₂.length 1 σ.toGrade = .zero :: Grade.mul σ.toGrade .one :: zeroVec Γ.length := by
        cases σ <;> rfl
      simpa [A₁, A₁₂, X₂, rename_interpPoly, huv] using hvar
    have hv0_one : HasQTypeM σ Γ₂ (Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length) (.var 0) A₂₂ := by
      have hA₂_sh : rename (· + 1) (rename (· + 1) A₂) = rename (· + 2) A₂ := by rw [rename_rename]
      have hwf0 : HasZeroType Γ₂ (rename (· + 1) (rename (· + 1) A₂)) (.univ 0) := by
        rw [hA₂_sh]; exact hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hA₂
      have hvar := HasQTypeM.var (σ := σ) (Γ := Γ₂) (i := 0) (A₀ := rename (· + 1) A₂) rfl hwf0
      have huv : unitVec Γ₂.length 0 σ.toGrade = Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length := by
        cases σ <;> rfl
      rw [hA₂_sh, rename_interpPoly, huv] at hvar; exact hvar
    have hv1_zero : HasZeroType Γ₂ (.var 1) A₁₂ := demote_to_zero hv1_one
    have hv0_zero : HasZeroType Γ₂ (.var 0) A₂₂ := demote_to_zero hv0_one
    have hvP_ty : HasZeroType Γ₂ vP Pr₂ := by
      have hp := HasQTypeM.pair (σ := .zero) (q := .one) hA₁₂ (hasQTypeM_weaken0 hA₂₂) hv1_zero
        (by rw [subst0_rename_one]; exact hv0_zero)
      simpa [Mode.toGrade, Grade.mul, scaleVec_zero, addVec_zeroVec] using hp
    have hAllP_wf := allPoly_wf (.prod Q₁ Q₂) hX₂ hM₂ hvP_ty
    obtain ⟨_, _, hA12_wf, hCod1_wf⟩ := sigma_type_inv hAllP_wf
    have hSub1_eq : subst0 (.var 1)
        (.sigma .zero (rename (· + 1) A₂₂)
          (.sigma .zero
            (.eqTy (rename (· + 2) Pr₂)
              (.pair .one (rename (· + 2) A₁₂) (rename (liftRen (· + 2)) (rename (· + 1) A₂₂))
                (.var 1) (.var 0))
              (rename (· + 2) vP))
            (.sigma .one
              (allPoly Q₁ (rename (· + 3) X₂) (rename (liftRen (· + 3)) M₂) (.var 2))
              (rename (· + 1) (allPoly Q₂ (rename (· + 3) X₂) (rename (liftRen (· + 3)) M₂) (.var 1)))))) =
        .sigma .zero A₂₂
          (.sigma .zero
            (.eqTy (rename (· + 1) Pr₂)
              (.pair .one (rename (· + 1) A₁₂) (rename (liftRen (· + 1)) (rename (· + 1) A₂₂))
                (.var 2) (.var 0))
              (rename (· + 1) vP))
            (.sigma .one
              (allPoly Q₁ (rename (· + 2) X₂) (rename (liftRen (· + 2)) M₂) (.var 3))
              (rename (· + 1) (allPoly Q₂ (rename (· + 2) X₂) (rename (liftRen (· + 2)) M₂) (.var 1))))) := by
      have hPr_s : psubst (liftSub (consSub (.var 1) varSub)) (rename (· + 2) Pr₂) = rename (· + 1) Pr₂ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext Pr₂ (fun _ => rfl)
      have hA1_s : psubst (liftSub (consSub (.var 1) varSub)) (rename (· + 2) A₁₂) = rename (· + 1) A₁₂ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext A₁₂ (fun _ => rfl)
      have hA2_s : psubst (liftSub (liftSub (consSub (.var 1) varSub)))
          (rename (liftRen (· + 2)) (rename (· + 1) A₂₂)) =
          rename (liftRen (· + 1)) (rename (· + 1) A₂₂) := by
        rw [rename_rename, rename_rename, psubst_rename, rename_eq_psubst]
        exact psubst_ext A₂₂ (fun _ => rfl)
      have hvP_s : psubst (liftSub (consSub (.var 1) varSub)) (rename (· + 2) vP) = rename (· + 1) vP := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext vP (fun _ => rfl)
      have hX3_s : psubst (liftSub (liftSub (consSub (.var 1) varSub))) (rename (· + 3) X₂) = rename (· + 2) X₂ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext X₂ (fun _ => rfl)
      have hM3_s : psubst (liftSub (liftSub (liftSub (consSub (.var 1) varSub)))) (rename (liftRen (· + 3)) M₂) =
          rename (liftRen (· + 2)) M₂ := by
        rw [psubst_rename, rename_eq_psubst]
        exact psubst_ext M₂ (fun | 0 => rfl | _ + 1 => rfl)
      have hX3_s4 : psubst (liftSub (liftSub (liftSub (consSub (.var 1) varSub)))) (rename (· + 1) (rename (· + 3) X₂)) =
          rename (· + 1) (rename (· + 2) X₂) := by
        rw [rename_rename (· + 1) (· + 3) X₂, rename_rename (· + 1) (· + 2) X₂,
          psubst_rename, rename_eq_psubst _ X₂]
        exact psubst_ext X₂ (fun _ => rfl)
      have hM3_s4 : psubst (liftSub (liftSub (liftSub (liftSub (consSub (.var 1) varSub)))))
          (rename (liftRen (· + 1)) (rename (liftRen (· + 3)) M₂)) =
          rename (liftRen (· + 1)) (rename (liftRen (· + 2)) M₂) := by
        rw [rename_rename (liftRen (· + 1)) (liftRen (· + 3)) M₂,
          rename_rename (liftRen (· + 1)) (liftRen (· + 2)) M₂,
          psubst_rename, rename_eq_psubst _ M₂]
        exact psubst_ext M₂ (fun | 0 => rfl | _ + 1 => rfl)
      simp only [subst0, psubst, rename_allPoly, psubst_allPoly, consSub, liftSub, rename,
        hPr_s, hA1_s, hA2_s, hvP_s, hX3_s, hM3_s, hX3_s4, hM3_s4]
      rw [← subst0, subst0_rename_one]
    have hSub1_wf := hSub1_eq ▸ qtt_type_subst_zero hCod1_wf hv1_zero
    obtain ⟨_, _, hA22_wf, hCod2_wf⟩ := sigma_type_inv hSub1_wf
    have hSub2_eq : subst0 (.var 0)
        (.sigma .zero
          (.eqTy (rename (· + 1) Pr₂)
            (.pair .one (rename (· + 1) A₁₂) (rename (liftRen (· + 1)) (rename (· + 1) A₂₂))
              (.var 2) (.var 0))
            (rename (· + 1) vP))
          (.sigma .one
            (allPoly Q₁ (rename (· + 2) X₂) (rename (liftRen (· + 2)) M₂) (.var 3))
            (rename (· + 1) (allPoly Q₂ (rename (· + 2) X₂) (rename (liftRen (· + 2)) M₂) (.var 1))))) =
        .sigma .zero (.eqTy Pr₂ vP vP)
          (.sigma .one
            (allPoly Q₁ (rename (· + 1) X₂) (rename (liftRen (· + 1)) M₂) (.var 2))
            (rename (· + 1) (allPoly Q₂ (rename (· + 1) X₂) (rename (liftRen (· + 1)) M₂) (.var 1)))) := by
      have hA2_s : psubst (liftSub (consSub (.var 0) varSub))
          (rename (liftRen (· + 1)) (rename (· + 1) A₂₂)) = rename (· + 1) A₂₂ := by
        rw [rename_rename, psubst_rename, rename_eq_psubst]; exact psubst_ext A₂₂ (fun _ => rfl)
      have hX2_s : psubst (liftSub (consSub (.var 0) varSub)) (rename (· + 2) X₂) = rename (· + 1) X₂ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext X₂ (fun _ => rfl)
      have hM2_s : psubst (liftSub (liftSub (consSub (.var 0) varSub))) (rename (liftRen (· + 2)) M₂) =
          rename (liftRen (· + 1)) M₂ := by
        rw [psubst_rename, rename_eq_psubst]
        exact psubst_ext M₂ (fun | 0 => rfl | _ + 1 => rfl)
      have hX2_s3 : psubst (liftSub (liftSub (consSub (.var 0) varSub))) (rename (· + 1) (rename (· + 2) X₂)) =
          rename (· + 1) (rename (· + 1) X₂) := by
        rw [rename_rename (· + 1) (· + 2) X₂, rename_rename (· + 1) (· + 1) X₂,
          psubst_rename, rename_eq_psubst _ X₂]
        exact psubst_ext X₂ (fun _ => rfl)
      have hM2_s3 : psubst (liftSub (liftSub (liftSub (consSub (.var 0) varSub))))
          (rename (liftRen (· + 1)) (rename (liftRen (· + 2)) M₂)) =
          rename (liftRen (· + 1)) (rename (liftRen (· + 1)) M₂) := by
        rw [rename_rename (liftRen (· + 1)) (liftRen (· + 2)) M₂,
          rename_rename (liftRen (· + 1)) (liftRen (· + 1)) M₂,
          psubst_rename, rename_eq_psubst _ M₂]
        exact psubst_ext M₂ (fun | 0 => rfl | _ + 1 => rfl)
      simp only [subst0, psubst, rename_allPoly, psubst_allPoly, consSub, liftSub, rename, varSub,
        hA2_s, hX2_s, hM2_s, hX2_s3, hM2_s3]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one]
    have hSub2_wf := hSub2_eq ▸ qtt_type_subst_zero hCod2_wf hv0_zero
    obtain ⟨_, _, hEqP_wf, hCod3_wf⟩ := sigma_type_inv hSub2_wf
    have hSub3_eq : subst0 (.refl vP)
        (.sigma .one
          (allPoly Q₁ (rename (· + 1) X₂) (rename (liftRen (· + 1)) M₂) (.var 2))
          (rename (· + 1) (allPoly Q₂ (rename (· + 1) X₂) (rename (liftRen (· + 1)) M₂) (.var 1)))) =
        .sigma .one (allPoly Q₁ X₂ M₂ (.var 1)) (rename (· + 1) (allPoly Q₂ X₂ M₂ (.var 0))) := by
      have hX1_s : psubst (consSub (.refl vP) varSub) (rename (· + 1) X₂) = X₂ := subst0_rename_one _ X₂
      have hM1_s : psubst (liftSub (consSub (.refl vP) varSub)) (rename (liftRen (· + 1)) M₂) = M₂ := by
        rw [psubst_rename]; exact psubst_eq_id M₂ (fun | 0 => rfl | _ + 1 => rfl)
      have hX1_s2 : psubst (liftSub (consSub (.refl vP) varSub)) (rename (· + 1) (rename (· + 1) X₂)) =
          rename (· + 1) X₂ := by
        rw [rename_rename (· + 1) (· + 1) X₂, psubst_rename, rename_eq_psubst (· + 1) X₂]
        exact psubst_ext X₂ (fun _ => rfl)
      have hM1_s2 : psubst (liftSub (liftSub (consSub (.refl vP) varSub)))
          (rename (liftRen (· + 1)) (rename (liftRen (· + 1)) M₂)) = rename (liftRen (· + 1)) M₂ := by
        rw [rename_rename (liftRen (· + 1)) (liftRen (· + 1)) M₂,
          psubst_rename, rename_eq_psubst (liftRen (· + 1)) M₂]
        exact psubst_ext M₂ (fun | 0 => rfl | _ + 1 => rfl)
      simp only [subst0, psubst, rename_allPoly, psubst_allPoly, consSub, liftSub, rename, varSub,
        hX1_s, hM1_s, hX1_s2, hM1_s2]
    have hSub3_wf := hSub3_eq ▸ qtt_type_subst_zero hCod3_wf (HasQTypeM.refl (σ := .zero) hPr₂ hvP_ty)
    obtain ⟨_, _, hAll1P_wf, hAll2P_cod_wf⟩ := sigma_type_inv hSub3_wf
    have hf2 : HasQTypeM σ Γ₂ (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: .zero :: γ_f))
        (rename (· + 2) f) (.pi .one X₂ M₂) := by
      have hw := hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hf
      simpa [List.length_cons, List.length_nil, zeroVec, List.cons_append, List.nil_append,
        rename, scaleVec, X₂, M₂] using hw
    have hlift1 := ih₁ (by simp [Γ₂, hlen_f]) hX₂ hM₂ hf2 hv1_one
    have hlift2 := ih₂ (by simp [Γ₂, hlen_f]) hX₂ hM₂ hf2 hv0_one
    have hm1_vec : addVec (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: .zero :: γ_f))
        (.zero :: Grade.mul σ.toGrade .one :: zeroVec Γ.length) =
        .zero :: Grade.mul σ.toGrade .one :: scaleVec (Grade.mul σ.toGrade .omega) γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 2; rw [← hlen_f, ← scaleVec_length (Grade.mul σ.toGrade .omega) γ_f]; exact addVec_zero
    have hm2_vec : addVec (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: .zero :: γ_f))
        (Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length) =
        Grade.mul σ.toGrade .one :: .zero :: scaleVec (Grade.mul σ.toGrade .omega) γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 2; rw [← hlen_f, ← scaleVec_length (Grade.mul σ.toGrade .omega) γ_f]; exact addVec_zero
    rw [hm1_vec] at hlift1
    rw [hm2_vec] at hlift2
    have hlift1_m : HasQTypeM (σ.mul (Mode.ofGrade .one)) Γ₂
        (.zero :: Grade.mul σ.toGrade .one :: scaleVec (Grade.mul σ.toGrade .omega) γ_f)
        (liftAllPoly Q₁ X₂ M₂ (rename (· + 2) f) (.var 1)) (allPoly Q₁ X₂ M₂ (.var 1)) := by
      cases σ <;> exact hlift1
    have hPair_in := HasQTypeM.pair hAll1P_wf hAll2P_cod_wf hlift1_m
      (by rw [subst0_rename_one]; exact hlift2)
    have hpair_vec : addVec (scaleVec (Grade.mul σ.toGrade .one)
        (.zero :: Grade.mul σ.toGrade .one :: scaleVec (Grade.mul σ.toGrade .omega) γ_f))
        (Grade.mul σ.toGrade .one :: .zero :: scaleVec (Grade.mul σ.toGrade .omega) γ_f) =
        Grade.mul σ.toGrade .one :: Grade.mul (Grade.mul σ.toGrade .one) .one ::
          scaleVec (Grade.mul σ.toGrade .omega) γ_f := by
      cases σ
      · simp [Mode.toGrade, Grade.mul, scaleVec, addVec, scaleVec_zero]
      · simp [Mode.toGrade, scaleVec, addVec, omega_addVec_idem]
    rw [hpair_vec] at hPair_in
    have hP3 := HasQTypeM.pair (σ := σ) (q := .zero) hEqP_wf hCod3_wf
      (HasQTypeM.refl hPr₂ hvP_ty) (hSub3_eq.symm ▸ hPair_in)
    have hP2 := HasQTypeM.pair (σ := σ) (q := .zero) hA22_wf hCod2_wf
      (hasZero_to_mulZero hv0_zero) (hSub2_eq.symm ▸ hP3)
    have hP1 := HasQTypeM.pair (σ := σ) (q := .zero) hA12_wf hCod1_wf
      (hasZero_to_mulZero hv1_zero) (hSub1_eq.symm ▸ hP2)
    have hP_vec : addVec (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec Γ₂.length))
        (addVec (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec Γ₂.length))
          (addVec (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec Γ₂.length))
            (Grade.mul σ.toGrade .one :: Grade.mul (Grade.mul σ.toGrade .one) .one ::
              scaleVec (Grade.mul σ.toGrade .omega) γ_f))) =
        Grade.mul σ.toGrade .one :: Grade.mul (Grade.mul σ.toGrade .one) .one ::
          scaleVec (Grade.mul σ.toGrade .omega) γ_f := by
      simp only [Grade.mul_zero, scaleVec_zero, zeroVec_length, Γ₂, List.length_cons]
      have hlen_r : (Grade.mul σ.toGrade .one :: Grade.mul (Grade.mul σ.toGrade .one) .one ::
          scaleVec (Grade.mul σ.toGrade .omega) γ_f).length = Γ.length + 1 + 1 := by simp [hlen_f]
      rw [← hlen_r, zero_addVec, zero_addVec, zero_addVec]
    rw [hP_vec] at hP1
    change HasQTypeM σ Γ₂ _ _ (allPoly (.prod Q₁ Q₂) X₂ M₂ vP) at hP1
    rw [← pairMotive_allPoly] at hP1
    have hlet := HasQTypeM.letPair (by decide : Grade.one ≠ .zero) hA₁ (hasQTypeM_weaken0 hA₂)
      hC hv hP1
    rw [subst0_allPoly_var0] at hlet
    have hsc : scaleVec (Grade.mul σ.toGrade .one) γ_v = γ_v := by
      cases σ
      · rw [zero_mode_usage hv]; simp [Mode.toGrade, Grade.mul]
      · simp [Mode.toGrade]
    rw [hsc, addVec_comm (by simp [hasQTypeM_length hv, hlen_f])] at hlet
    exact hlet

private theorem subst0_indBoxStepTy_body (P : PolyDesc) (M v : Term) :
    subst0 v (.pi .one (allPoly P (.box P) (rename (liftRen (· + 1)) M) (.var 0))
      (subst0 (.roll P (.var 1)) (rename (liftRen (· + 2)) M))) =
    .pi .one (allPoly P (.box P) M v) (rename (· + 1) (subst0 (.roll P v) M)) := by
  simp only [subst0, psubst]
  congr 1
  · exact subst0_allPoly_var0 P (.box P) M v
  · rw [psubst_psubst, psubst_rename, rename_psubst]
    apply psubst_ext; intro i
    cases i with
    | zero => simp [liftRen, consSub, psubst, liftSub, rename]
    | succ i => simp [liftRen, consSub, psubst, liftSub, varSub, rename]

/-! ## Subject Reduction & Exact Linear Conservation (`subject_reduction`) -/

private theorem toZeroType {Γ : Ctx} {γ : Usage} {t A : Term}
    (h : HasQTypeM .zero Γ γ t A) : HasZeroType Γ t A := by
  dsimp only [HasZeroType]
  rwa [← zero_mode_usage h]

/-- Zero-mode subject reduction (`Γ ; γ ⊢^0 t : A → Step t t' → Γ ; γ ⊢^0 t' : A`). -/
theorem subject_reduction_zero_aux {Γ : Ctx} {γ : Usage} {t t' A : Term}
    (ht : HasQTypeM .zero Γ γ t A) (hstep : Step t t') :
    HasQTypeM .zero Γ γ t' A := by
  generalize hm : Mode.zero = m at ht
  induction ht generalizing t' with
  | var | univ | pi | lam | sigma | pair
  | eqTy | refl | emptyTy | unitTy | star | sumTy | inl | inr | box | roll | isect
  | isectIntro | compTy => cases hstep
  | cumul _ ih => exact HasQTypeM.cumul (ih hstep hm)
  | subUsage _ _ _ => cases hm
  | conv _ hB hconv ih _ =>
    exact HasQTypeM.conv (ih hstep hm) hB hconv
  | @app _ Δ γ₁ γ₂ q Dom Cod f a hf ha ihf _ =>
    subst hm
    rw [zero_mode_usage hf, zero_mode_usage ha]
    simp only [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, addVec_zeroVec]
    cases hstep with
    | appFun hfs =>
      have hf' : HasZeroType Δ _ (.pi q Dom Cod) := toZeroType (ihf hfs rfl)
      have ha0 : HasZeroType Δ a Dom := by simpa [Mode.mul] using toZeroType (by simpa [Mode.mul] using ha)
      have hres := HasQTypeM.app (σ := .zero) hf' (by simpa [Mode.mul] using ha0)
      simpa [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, addVec_zeroVec] using hres
    | @appBeta _ A₀ body _ =>
      have hf0 : HasZeroType Δ (.lam q A₀ body) (.pi q Dom Cod) := toZeroType hf
      have ha0 : HasZeroType Δ a Dom := toZeroType (by simpa [Mode.mul] using ha)
      have hCod_wf : ∃ l : Nat, HasZeroType Δ (subst0 a Cod) (.univ l) := by
        obtain ⟨_, hPi⟩ := qtt_type_regularity hf0
        obtain ⟨_, l₂, _, hCod⟩ := pi_type_inv hPi
        exact ⟨l₂, qtt_type_subst_zero hCod ha0⟩
      obtain ⟨_, B₀, _, _, hsub, hA₀, _, hbody, hconvPi⟩ := lam_typing_invM hf0
      obtain ⟨_, hconvDom, hconvCod⟩ := pi_inj hconvPi
      dsimp only [SubUsageM, Mode.toGrade, Grade.zero_mul] at hsub hbody
      subst hsub
      have ha' : HasZeroType Δ a A₀ := HasQTypeM.conv ha0 hA₀ (Conv.symm hconvDom)
      obtain ⟨_, hCod_zero⟩ := hCod_wf
      exact HasQTypeM.conv (qtt_subst0_zero hbody ha') hCod_zero (Conv.subst0 (Conv.refl a) hconvCod)
  | @letPair _ Δ γ_s γ_b q r Dom Cod C scrut body _ l₂ l₃ hr hDom hCod hC hs hbody _ _ _ ihs _ =>
    subst hm
    have hs0 : HasZeroType Δ scrut (.sigma q Dom Cod) := toZeroType hs
    have hb0 : HasZeroType (Cod :: Dom :: Δ) body (pairMotive q Dom Cod C) := by
      have hz := zero_mode_usage hbody
      simpa [HasZeroType] using hz ▸ hbody
    have hzb : γ_b = zeroVec Δ.length := by
      have hz := zero_mode_usage hbody
      simp only [List.length_cons, zeroVec, List.cons.injEq] at hz
      exact hz.2.2
    rw [zero_mode_usage hs, hzb]
    simp only [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, addVec_zeroVec]
    cases hstep with
    | @letPairScrut _ _ _ _ s' _ hss =>
      have hs' : HasZeroType Δ s' (.sigma q Dom Cod) := toZeroType (ihs hss rfl)
      have hres : HasZeroType Δ (.letPair q r C s' body) (subst0 s' C) := by
        simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero] using
          HasQTypeM.letPair (σ := .zero) hr hDom hCod hC hs' hb0
      exact HasQTypeM.conv hres (qtt_type_subst_zero hC hs0)
        (Conv.subst0 (Conv.symm (nonComp_step_to_conv hs0
          (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hss)) (Conv.refl C))
    | @letPairBeta _ _ _ A₀ B₀ a b _ =>
      obtain ⟨_, _, _, _, _, _, _, ha₀, hb_p, hconvSig⟩ := pair_typing_invM hs0
      obtain ⟨_, hconvA, hconvB⟩ := sigma_inj hconvSig
      have ha : HasZeroType Δ a Dom :=
        HasQTypeM.conv (demote_to_zero ha₀) hDom hconvA
      have hb : HasZeroType Δ b (subst0 a Cod) :=
        HasQTypeM.conv (demote_to_zero hb_p) (qtt_type_subst_zero hCod ha)
          (Conv.subst0 (Conv.refl a) hconvB)
      have hstep1 := hasQTypeM_subst_aux hb0 [Cod] Δ [.zero] (zeroVec Δ.length) (zeroVec Δ.length)
        .zero Dom a rfl rfl rfl (zeroVec_length _) ha (fun h => absurd rfl h)
      simp only [substCtx, List.length_cons, List.length_nil, substAt_zero,
        List.cons_append, List.nil_append, zero_subst_tail (zeroVec_length Δ.length)] at hstep1
      have hstep2 := qtt_subst0_zero hstep1 hb
      rw [subst0_substAt1_eq_subst2, subst0_substAt1_eq_subst2, subst2_pairMotive] at hstep2
      exact HasQTypeM.conv hstep2 (qtt_type_subst_zero hC hs0)
        (Conv.subst0 (Conv.pair_types (Conv.symm hconvA) (Conv.symm hconvB)) (Conv.refl C))
  | @eqElim _ Δ γ₀ A₀ C r x y p _ _ hA hC hr hx hy hp _ _ _ _ _ ihp =>
    subst hm
    have hr0 : HasZeroType Δ r (subst0 x C) := toZeroType hr
    rw [zero_mode_usage hr]
    cases hstep with
    | eqElimScrut hps =>
      exact HasQTypeM.eqElim hA hC hr0 hx hy (ihp hps rfl)
    | eqElimBeta =>
      obtain ⟨_, _, _, _, _, hcEq⟩ := refl_typing_invM hp
      obtain ⟨_, hzx, hzy⟩ := eqTy_inj hcEq
      have hxy : Conv x y := Conv.trans (Conv.symm hzx) hzy
      exact HasQTypeM.conv hr0 (qtt_type_subst_zero hC hy) (Conv.subst0 hxy (Conv.refl C))
  | @absurd _ Δ γ₀ A₀ e _ hA he _ ihe =>
    subst hm
    rw [zero_mode_usage he]
    cases hstep with
    | absurdScrut hes => exact HasQTypeM.absurd hA (toZeroType (ihe hes rfl))
  | @unitElim _ Δ γ_u γ_b C u body _ hC hu hb _ ihu _ =>
    subst hm
    have hu0 : HasZeroType Δ u .unitTy := toZeroType hu
    have hb0 : HasZeroType Δ body (subst0 .star C) := toZeroType hb
    rw [zero_mode_usage hu, zero_mode_usage hb, addVec_zeroVec]
    cases hstep with
    | @unitElimScrut _ _ u' _ hus =>
      have hu' : HasZeroType Δ u' .unitTy := toZeroType (ihu hus rfl)
      have hres : HasZeroType Δ (.unitElim C u' body) (subst0 u' C) := by
        simpa [HasZeroType] using HasQTypeM.unitElim (σ := .zero) hC hu' hb0
      exact HasQTypeM.conv hres (qtt_type_subst_zero hC hu0)
        (Conv.subst0 (Conv.symm (nonComp_step_to_conv hu0
          (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hus)) (Conv.refl C))
    | unitElimBeta => exact hb0
  | @caseSum _ Δ γ_s γ_br r C A₀ B₀ scrut l b _ _ _ hr hA hB hC hs hl hb _ _ _ ihs _ _ =>
    subst hm
    have hs0 : HasZeroType Δ scrut (.sumTy A₀ B₀) := toZeroType hs
    have hl0 : HasZeroType (A₀ :: Δ) l (inlMotive A₀ B₀ C) := by
      have hz := zero_mode_usage hl; simpa [HasZeroType] using hz ▸ hl
    have hb0 : HasZeroType (B₀ :: Δ) b (inrMotive A₀ B₀ C) := by
      have hz := zero_mode_usage hb; simpa [HasZeroType] using hz ▸ hb
    have hzbr : γ_br = zeroVec Δ.length := by
      have hz := zero_mode_usage hl
      simp only [List.length_cons, zeroVec, List.cons.injEq] at hz; exact hz.2
    rw [zero_mode_usage hs, hzbr]
    simp only [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, addVec_zeroVec]
    cases hstep with
    | @caseSumScrut _ _ _ _ _ s' _ _ hss =>
      have hs' : HasZeroType Δ s' (.sumTy A₀ B₀) := toZeroType (ihs hss rfl)
      have hres : HasZeroType Δ (.caseSum r C A₀ B₀ s' l b) (subst0 s' C) := by
        simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero] using
          HasQTypeM.caseSum (σ := .zero) hr hA hB hC hs' hl0 hb0
      exact HasQTypeM.conv hres (qtt_type_subst_zero hC hs0)
        (Conv.subst0 (Conv.symm (nonComp_step_to_conv hs0
          (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hss)) (Conv.refl C))
    | @caseSumInl _ _ _ _ A₁ B₁ a _ _ =>
      obtain ⟨_, _, _, _, _, _, ha₀, hcSum⟩ := inl_typing_invM hs0
      obtain ⟨hcA, hcB⟩ := sumTy_inj hcSum
      have ha : HasZeroType Δ a A₀ := HasQTypeM.conv (demote_to_zero ha₀) hA hcA
      have hsub := qtt_subst0_zero hl0 ha
      rw [subst0_inlMotive] at hsub
      exact HasQTypeM.conv hsub (qtt_type_subst_zero hC hs0)
        (Conv.subst0 (Conv.inl_types (Conv.symm hcA) (Conv.symm hcB)) (Conv.refl C))
    | @caseSumInr _ _ _ _ A₁ B₁ a _ _ =>
      obtain ⟨_, _, _, _, _, _, ha₀, hcSum⟩ := inr_typing_invM hs0
      obtain ⟨hcA, hcB⟩ := sumTy_inj hcSum
      have ha : HasZeroType Δ a B₀ := HasQTypeM.conv (demote_to_zero ha₀) hB hcB
      have hsub := qtt_subst0_zero hb0 ha
      rw [subst0_inrMotive] at hsub
      exact HasQTypeM.conv hsub (qtt_type_subst_zero hC hs0)
        (Conv.subst0 (Conv.inr_types (Conv.symm hcA) (Conv.symm hcB)) (Conv.refl C))
  | @indBox _ Δ γ_s γ_n P M step scrut l hlen_s hM hst hs _ _ ihs =>
    subst hm
    have hst0 : HasZeroType Δ step (indBoxStepTy P M) := toZeroType hst
    have hs0 : HasZeroType Δ scrut (.box P) := toZeroType hs
    rw [zero_mode_usage hs]
    simp only [Mode.toGrade, Grade.mul, scaleVec_zero, hlen_s, addVec_zeroVec]
    cases hstep with
    | @indBoxScrut _ _ _ _ s' hss =>
      have hs' : HasZeroType Δ s' (.box P) := toZeroType (ihs hss rfl)
      have hst0' : HasQTypeM .zero Δ (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length))
          step (indBoxStepTy P M) := by simpa [Mode.toGrade, Grade.mul] using hst0
      have hres : HasZeroType Δ (.indBox P M step s') (subst0 s' M) := by
        simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero] using
          HasQTypeM.indBox (σ := .zero) (zeroVec_length _) hM hst0' hs'
      exact HasQTypeM.conv hres (qtt_type_subst_zero hM hs0)
        (Conv.subst0 (Conv.symm (nonComp_step_to_conv hs0
          (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hss)) (Conv.refl M))
    | @indBoxBeta _ _ _ v =>
      obtain ⟨_, _, hv₀, _⟩ := roll_typing_invM hs0
      have hv : HasZeroType Δ v (interpPoly P (.box P)) := demote_to_zero hv₀
      have hrec : HasQTypeM .zero Δ
          (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length))
          (.lam .one (.box P) (.indBox P (rename (liftRen (· + 1)) M) (rename (· + 1) step) (.var 0)))
          (.pi .one (.box P) M) := by
        have hM_wk : HasZeroType (.box P :: .box P :: Δ) (rename (liftRen (· + 1)) M) (.univ l) := by
          simpa [HasZeroType, rename, zeroVec] using hasQTypeM_weaken_under1 (W := .box P) hM
        have hst_wk : HasQTypeM .zero (.box P :: Δ)
            (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec (.box P :: Δ).length))
            (rename (· + 1) step) (indBoxStepTy P (rename (liftRen (· + 1)) M)) := by
          have hw := hasQTypeM_weaken0 (W := .box P) hst0
          rw [rename_indBoxStepTy] at hw
          simpa [Mode.toGrade, Grade.mul, zeroVec] using hw
        have hv0_var : HasZeroType (.box P :: Δ) (.var 0) (.box P) :=
          HasQTypeM.var (σ := .zero) (Γ := .box P :: Δ) (i := 0) (A₀ := .box P) rfl HasQTypeM.box
        have hib : HasQTypeM .zero (.box P :: Δ)
            (Grade.mul Mode.zero.toGrade .one :: zeroVec Δ.length)
            (.indBox P (rename (liftRen (· + 1)) M) (rename (· + 1) step) (.var 0)) M := by
          have hib0 := HasQTypeM.indBox (σ := .zero) (zeroVec_length _) hM_wk hst_wk hv0_var
          have hsub0 : subst0 (.var 0) (rename (liftRen (· + 1)) M) = M := by
            rw [subst0, psubst_rename]; exact psubst_eq_id M (fun | 0 => rfl | _ + 1 => rfl)
          rw [hsub0] at hib0
          simpa [HasZeroType, Mode.toGrade, Grade.mul, Grade.add, scaleVec_zero, zeroVec_length,
            addVec, addVec_zeroVec, zeroVec] using hib0
        simpa [Mode.toGrade, Grade.mul, scaleVec_zero] using HasQTypeM.lam HasQTypeM.box hM hib
      have hlift := liftAllPoly_typing P (zeroVec_length _) HasQTypeM.box hM hrec hv
      simp only [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, addVec_zeroVec] at hlift
      have happ0 : HasZeroType Δ (.app .zero step v)
          (.pi .one (allPoly P (.box P) M v) (rename (· + 1) (subst0 (.roll P v) M))) := by
        have ha := HasQTypeM.app (σ := .zero) hst0 hv
        rw [subst0_indBoxStepTy_body] at ha
        simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero, addVec_zeroVec] using ha
      have happ1 := HasQTypeM.app (σ := .zero) happ0 hlift
      rw [subst0_rename_one] at happ1
      simpa [Mode.toGrade, Grade.mul, scaleVec_zero] using happ1
  | @isectBase _ Δ γ₀ A₀ B₀ m hm ihm =>
    subst hm
    have hm0 : HasZeroType Δ m (.isect A₀ B₀) := toZeroType hm
    rw [zero_mode_usage hm]
    cases hstep with
    | isectBaseCong hms =>
      exact HasQTypeM.isectBase (toZeroType (ihm hms rfl))
    | isectBaseBeta =>
      obtain ⟨_, _, _, _, _, _, hw₀, _, _, hcIs⟩ := isectIntro_typing_invM hm0
      obtain ⟨hcA, _⟩ := isect_inj hcIs
      obtain ⟨_, hIs⟩ := qtt_type_regularity hm0
      obtain ⟨_, _, hA_wf, _⟩ := isect_type_inv hIs
      exact HasQTypeM.conv (demote_to_zero hw₀) hA_wf hcA
  | @isectFiber _ Δ γ₀ A₀ B₀ m hm ihm =>
    subst hm
    have hm0 : HasZeroType Δ m (.isect A₀ B₀) := toZeroType hm
    rw [zero_mode_usage hm]
    obtain ⟨_, hIs⟩ := qtt_type_regularity hm0
    obtain ⟨_, _, _, hB_wf⟩ := isect_type_inv hIs
    cases hstep with
    | @isectFiberCong _ m' hms =>
      have hm' : HasZeroType Δ m' (.isect A₀ B₀) := toZeroType (ihm hms rfl)
      have hcm : Conv m m' :=
        nonComp_step_to_conv hm0 (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hms
      exact HasQTypeM.conv (HasQTypeM.isectFiber hm')
        (qtt_type_subst_zero hB_wf (HasQTypeM.isectBase hm0))
        (Conv.subst0 (Conv.symm (Conv.isectBase_cong hcm)) (Conv.refl B₀))
    | @isectFiberBeta A₁ B₁ w _ =>
      obtain ⟨_, _, _, _, _, _, _, hp₀, _, hcIs⟩ := isectIntro_typing_invM hm0
      obtain ⟨_, hcB⟩ := isect_inj hcIs
      have hcw : Conv w (.isectBase (.isectIntro A₁ B₁ w t')) :=
        Conv.symm (Conv.par (ParRed.isectBaseBeta (ParRed.refl w)))
      exact HasQTypeM.conv (demote_to_zero hp₀)
        (qtt_type_subst_zero hB_wf (HasQTypeM.isectBase hm0))
        (Conv.subst0 hcw hcB)
  | @ret _ Δ γ₀ A₀ e _ hA he _ ihe =>
    subst hm
    rw [zero_mode_usage he]
    cases hstep with
    | retCong hes => exact HasQTypeM.ret hA (toZeroType (ihe hes rfl))
  | @bindComp _ Δ γ_m γ_k q Dom Cod m k _ _ hq hDom hCod hm_ty hk _ _ ihm _ =>
    subst hm
    have hm0 : HasZeroType Δ m (.comp Dom) := toZeroType hm_ty
    have hk0 : HasZeroType (Dom :: Δ) k (.comp (rename (· + 1) Cod)) := by
      have hz := zero_mode_usage hk; simpa [HasZeroType] using hz ▸ hk
    have hzk : γ_k = zeroVec Δ.length := by
      have hz := zero_mode_usage hk
      simp only [List.length_cons, zeroVec, List.cons.injEq] at hz; exact hz.2
    rw [zero_mode_usage hm_ty, hzk]
    simp only [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, addVec_zeroVec]
    cases hstep with
    | bindLeft hms =>
      have hm' : HasZeroType Δ _ (.comp Dom) := toZeroType (ihm hms rfl)
      simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero] using
        HasQTypeM.bindComp (σ := .zero) hq hDom hCod hm' hk0
    | @bindRet _ v _ =>
      obtain ⟨_, _, _, hv₀, hcComp⟩ := ret_typing_invM hm0
      have hv : HasZeroType Δ v Dom :=
        HasQTypeM.conv (demote_to_zero hv₀) hDom (comp_inj hcComp)
      have hsub := qtt_subst0_zero hk0 hv
      have hty_eq : subst0 v (.comp (rename (· + 1) Cod)) = .comp Cod := by
        simp only [subst0, psubst]; exact congrArg Term.comp (subst0_rename_one v Cod)
      rw [hty_eq] at hsub
      exact hsub
  | @fixComp _ Δ γ₀ Dom body _ hlen hDom hbody _ _ =>
    subst hm
    simp only [Mode.toGrade, Grade.mul, scaleVec_zero, hlen]
    cases hstep with
    | fixUnfold =>
      have hb0 : HasZeroType (.comp Dom :: Δ) body (.comp (rename (· + 1) Dom)) := by
        have hz := zero_mode_usage hbody; simpa [HasZeroType] using hz ▸ hbody
      have hfix : HasZeroType Δ (.fixComp Dom body) (.comp Dom) := by
        have hb' : HasQTypeM .zero (.comp Dom :: Δ)
            (Grade.mul Mode.zero.toGrade .omega ::
              scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length))
            body (.comp (rename (· + 1) Dom)) := by
          dsimp only [HasZeroType] at hb0
          simpa [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, zeroVec] using hb0
        simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero] using
          HasQTypeM.fixComp (σ := .zero) (zeroVec_length _) hDom hb'
      have hsub := qtt_subst0_zero hb0 hfix
      have hty_eq : subst0 (.fixComp Dom body) (.comp (rename (· + 1) Dom)) = .comp Dom := by
        simp only [subst0, psubst]; exact congrArg Term.comp (subst0_rename_one _ Dom)
      rw [hty_eq] at hsub
      exact hsub

/-- Zero-mode subject reduction (`0 • Γ ⊢^0 t : A → Step t t' → 0 • Γ ⊢^0 t' : A`). -/
theorem subject_reduction_zero {Γ : Ctx} {t t' A : Term}
    (ht : HasZeroType Γ t A) (hstep : Step t t') :
    HasZeroType Γ t' A :=
  subject_reduction_zero_aux ht hstep

/-- **Subject Reduction & Exact Linear Conservation (`subject_reduction`)**:
Operational reduction preserves **both** dependent types and exact QTT usage vectors:
`Γ ; γ ⊢^1 t : A → Step t t' → Γ ; γ ⊢^1 t' : A`. -/
theorem subject_reduction {Γ : Ctx} {γ : Usage} {t t' A : Term}
    (ht : HasQType Γ γ t A) (hstep : Step t t') :
    HasQType Γ γ t' A := by
  dsimp only [HasQType] at ht ⊢
  generalize hm : Mode.one = m at ht
  induction ht generalizing t' with
  | var | univ | pi | lam | sigma | pair
  | eqTy | refl | emptyTy | unitTy | star | sumTy | inl | inr | box | roll | isect
  | isectIntro | compTy => cases hstep
  | cumul _ ih => exact HasQTypeM.cumul (ih hstep hm)
  | subUsage _ hsub ih => exact HasQTypeM.subUsage (ih hstep rfl) hsub
  | conv _ hB hconv ih _ => exact HasQTypeM.conv (ih hstep hm) hB hconv
  | @app _ Δ γ₁ γ₂ q Dom Cod f a hf ha ihf _ =>
    subst hm
    cases hstep with
    | appFun hfs => exact HasQTypeM.app (ihf hfs rfl) ha
    | @appBeta _ A₀ body _ =>
      have hCod_wf : ∃ l : Nat, HasZeroType Δ (subst0 a Cod) (.univ l) := by
        obtain ⟨_, hPi⟩ := qtt_type_regularity hf
        obtain ⟨_, l₂, _, hCod⟩ := pi_type_inv hPi
        exact ⟨l₂, qtt_type_subst_zero hCod ha⟩
      simp only [Mode.toGrade, Grade.one_mul, Mode.mul_one_left] at ha ⊢
      obtain ⟨γ₁', B₀, _, _, hsub₁, hA₀, _, hbody, hconvPi⟩ := lam_typing_inv hf
      obtain ⟨_, hconvDom, hconvCod⟩ := pi_inj hconvPi
      have ha' : HasQTypeM (Mode.ofGrade q) Δ γ₂ a A₀ :=
        HasQTypeM.conv ha hA₀ (Conv.symm hconvDom)
      obtain ⟨_, hCod_zero⟩ := hCod_wf
      exact HasQTypeM.subUsage
        (HasQTypeM.conv (qtt_substitution hbody ha') hCod_zero (Conv.subst0 (Conv.refl a) hconvCod))
        (addVec_mono hsub₁ (subUsage_refl _))
  | @letPair _ Δ γ_s γ_b q r Dom Cod C scrut body _ l₂ l₃ hr hDom hCod hC hs hbody _ _ _ ihs _ =>
    subst hm
    simp only [Mode.toGrade, Grade.one_mul] at hbody ⊢
    cases hstep with
    | @letPairScrut _ _ _ _ s' _ hss =>
      have hs' := ihs hss rfl
      have hstep_res : HasQType Δ (addVec (scaleVec r γ_s) γ_b)
          (.letPair q r C s' body) (subst0 s' C) := by
        simpa [Mode.toGrade, Grade.one_mul] using
          HasQTypeM.letPair (σ := .one) hr hDom hCod hC hs' (by
            simpa [Mode.toGrade, Grade.one_mul] using hbody)
      exact HasQTypeM.conv hstep_res (qtt_type_subst_zero hC hs)
        (Conv.subst0 (Conv.symm (nonComp_step_to_conv hs
          (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hss)) (Conv.refl C))
    | @letPairBeta _ _ _ A₀ B₀ a b _ =>
      obtain ⟨γ₁, γ₂, _, _, hsub_s, _, _, ha₀, hb₀, hconvSig⟩ := pair_typing_inv hs
      obtain ⟨_, hconvA, hconvB⟩ := sigma_inj hconvSig
      have ha : HasQTypeM (Mode.ofGrade q) Δ γ₁ a Dom := HasQTypeM.conv ha₀ hDom hconvA
      have hb : HasQType Δ γ₂ b (subst0 a Cod) :=
        HasQTypeM.conv hb₀ (qtt_type_subst_zero hCod ha) (Conv.subst0 (Conv.refl a) hconvB)
      have ha_one : Grade.mul r q ≠ .zero → HasQType Δ γ₁ a Dom := by
        intro hnz
        have hq_nz : q ≠ .zero := fun hqz => by simp [hqz] at hnz
        have hm1 : Mode.ofGrade q = .one := by cases q <;> first | exact absurd rfl hq_nz | rfl
        simpa [hm1] using ha
      have hstep1 := hasQTypeM_subst_aux hbody [Cod] Δ [r] γ_b γ₁ (Grade.mul r q) Dom a
        rfl rfl rfl (hasQTypeM_length ha) (demote_to_zero ha) ha_one
      simp only [substCtx, List.length_cons, List.length_nil, substAt_zero,
        List.cons_append, List.nil_append] at hstep1
      have hr_mode : Mode.ofGrade r = .one := by cases r <;> first | exact absurd rfl hr | rfl
      have hstep2 := qtt_substitution hstep1 (by simpa [hr_mode] using hb)
      rw [subst0_substAt1_eq_subst2, subst0_substAt1_eq_subst2, subst2_pairMotive] at hstep2
      have htyped : HasQType Δ
          (addVec (addVec γ_b (scaleVec (Grade.mul r q) γ₁)) (scaleVec r γ₂))
          (subst2 a b body) (subst0 (.pair q A₀ B₀ a b) C) :=
        HasQTypeM.conv hstep2 (qtt_type_subst_zero hC hs)
          (Conv.subst0 (Conv.pair_types (Conv.symm hconvA) (Conv.symm hconvB)) (Conv.refl C))
      have hlen₁ := hasQTypeM_length ha
      have hlen₂ := hasQTypeM_length hb
      have hlen_b : γ_b.length = Δ.length := by
        have := hasQTypeM_length hbody
        simp only [List.length_cons, Nat.succ.injEq] at this; exact this
      have hrearr : addVec (addVec γ_b (scaleVec (Grade.mul r q) γ₁)) (scaleVec r γ₂) =
          addVec (scaleVec r (addVec (scaleVec q γ₁) γ₂)) γ_b := by
        have hl_q1 : (scaleVec q γ₁).length = γ₂.length := by simp [hlen₁, hlen₂]
        have hl_b_rq1 : γ_b.length = (scaleVec (Grade.mul r q) γ₁).length := by simp [hlen_b, hlen₁]
        have hl_rq1_r2 : (scaleVec (Grade.mul r q) γ₁).length = (scaleVec r γ₂).length := by
          simp [hlen₁, hlen₂]
        rw [addVec_assoc hl_b_rq1 hl_rq1_r2, ← scaleVec_mul r q γ₁, ← scaleVec_addVec r hl_q1]
        exact addVec_comm (by simp [addVec_length hl_q1, hlen_b, hlen₁])
      rw [hrearr] at htyped
      exact HasQTypeM.subUsage htyped
        (addVec_mono (scaleVec_mono (Grade.subGrade_refl r) hsub_s) (subUsage_refl γ_b))
  | @eqElim _ Δ _ A₀ C r x y p _ _ hA hC hr hx hy hp _ _ _ _ _ _ =>
    subst hm
    cases hstep with
    | eqElimScrut hps =>
      exact HasQTypeM.eqElim hA hC hr hx hy (subject_reduction_zero hp hps)
    | eqElimBeta =>
      obtain ⟨_, _, _, _, _, hcEq⟩ := refl_typing_invM hp
      obtain ⟨_, hzx, hzy⟩ := eqTy_inj hcEq
      exact HasQTypeM.conv hr (qtt_type_subst_zero hC hy)
        (Conv.subst0 (Conv.trans (Conv.symm hzx) hzy) (Conv.refl C))
  | absurd hA _ _ ihe =>
    subst hm
    cases hstep with
    | absurdScrut hes => exact HasQTypeM.absurd hA (ihe hes rfl)
  | @unitElim _ Δ _ _ C u body _ hC hu hb _ ihu _ =>
    subst hm
    cases hstep with
    | unitElimScrut hus =>
      exact HasQTypeM.conv (HasQTypeM.unitElim (σ := .one) hC (ihu hus rfl) hb)
        (qtt_type_subst_zero hC hu)
        (Conv.subst0 (Conv.symm (nonComp_step_to_conv hu
          (fun D h => nomatch conv_typeHead_eq h rfl rfl) hus)) (Conv.refl C))
    | unitElimBeta =>
      have hu0 : SubUsage (zeroVec Δ.length) _ := (star_typing_invM hu).1
      rw [← hasQTypeM_length hb] at hu0
      exact HasQTypeM.subUsage hb (subUsage_addVec_of_zero_sub hu0)
  | @caseSum _ Δ γ_s γ_br r C A₀ B₀ scrut l b _ _ _ hr hA hB hC hs hl hb _ _ _ ihs _ _ =>
    subst hm
    simp only [Mode.toGrade, Grade.one_mul] at hl hb ⊢
    cases hstep with
    | @caseSumScrut _ _ _ _ _ s' _ _ hss =>
      have hs' := ihs hss rfl
      have hres : HasQType Δ (addVec (scaleVec r γ_s) γ_br)
          (.caseSum r C A₀ B₀ s' l b) (subst0 s' C) := by
        simpa [Mode.toGrade, Grade.one_mul] using
          HasQTypeM.caseSum (σ := .one) hr hA hB hC hs'
            (by simpa [Mode.toGrade, Grade.one_mul] using hl)
            (by simpa [Mode.toGrade, Grade.one_mul] using hb)
      exact HasQTypeM.conv hres (qtt_type_subst_zero hC hs)
        (Conv.subst0 (Conv.symm (nonComp_step_to_conv hs
          (fun D h => nomatch conv_typeHead_eq h rfl rfl) hss)) (Conv.refl C))
    | @caseSumInl _ _ _ _ A₁ B₁ a _ _ =>
      obtain ⟨γ_a, _, _, hsub_a, _, _, ha₀, hcSum⟩ := inl_typing_invM hs
      obtain ⟨hcA, hcB⟩ := sumTy_inj hcSum
      have ha : HasQType Δ γ_a a A₀ := HasQTypeM.conv ha₀ hA hcA
      have hr_mode : Mode.ofGrade r = .one := by cases r <;> first | exact absurd rfl hr | rfl
      have hsub_res := qtt_substitution hl (by simpa [hr_mode] using ha)
      rw [subst0_inlMotive] at hsub_res
      have hlen_br : γ_br.length = Δ.length := by
        have := hasQTypeM_length hl
        simp only [List.length_cons, Nat.succ.injEq] at this; exact this
      rw [addVec_comm (by simp [hlen_br, hasQTypeM_length ha])] at hsub_res
      exact HasQTypeM.subUsage
        (HasQTypeM.conv hsub_res (qtt_type_subst_zero hC hs)
          (Conv.subst0 (Conv.inl_types (Conv.symm hcA) (Conv.symm hcB)) (Conv.refl C)))
        (addVec_mono (scaleVec_mono (Grade.subGrade_refl r) hsub_a) (subUsage_refl γ_br))
    | @caseSumInr _ _ _ _ A₁ B₁ a _ _ =>
      obtain ⟨γ_a, _, _, hsub_a, _, _, ha₀, hcSum⟩ := inr_typing_invM hs
      obtain ⟨hcA, hcB⟩ := sumTy_inj hcSum
      have ha : HasQType Δ γ_a a B₀ := HasQTypeM.conv ha₀ hB hcB
      have hr_mode : Mode.ofGrade r = .one := by cases r <;> first | exact absurd rfl hr | rfl
      have hsub_res := qtt_substitution hb (by simpa [hr_mode] using ha)
      rw [subst0_inrMotive] at hsub_res
      have hlen_br : γ_br.length = Δ.length := by
        have := hasQTypeM_length hb
        simp only [List.length_cons, Nat.succ.injEq] at this; exact this
      rw [addVec_comm (by simp [hlen_br, hasQTypeM_length ha])] at hsub_res
      exact HasQTypeM.subUsage
        (HasQTypeM.conv hsub_res (qtt_type_subst_zero hC hs)
          (Conv.subst0 (Conv.inr_types (Conv.symm hcA) (Conv.symm hcB)) (Conv.refl C)))
        (addVec_mono (scaleVec_mono (Grade.subGrade_refl r) hsub_a) (subUsage_refl γ_br))
  | @indBox _ Δ γ_s γ_n P M step scrut l hlen_s hM hst hs _ _ ihs =>
    subst hm
    simp only [Mode.toGrade, Grade.one_mul] at hst ⊢
    cases hstep with
    | @indBoxScrut _ _ _ _ s' hss =>
      have hres : HasQType Δ (addVec (scaleVec .omega γ_s) γ_n)
          (.indBox P M step s') (subst0 s' M) := by
        simpa [Mode.toGrade, Grade.one_mul] using
          HasQTypeM.indBox (σ := .one) hlen_s hM
            (by simpa [Mode.toGrade, Grade.one_mul] using hst) (ihs hss rfl)
      exact HasQTypeM.conv hres (qtt_type_subst_zero hM hs)
        (Conv.subst0 (Conv.symm (nonComp_step_to_conv hs
          (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hss)) (Conv.refl M))
    | @indBoxBeta _ _ _ v =>
      obtain ⟨γ_v, hsub_v, hv, _⟩ := roll_typing_invM hs
      have hrec : HasQTypeM .one Δ (scaleVec (Grade.mul Mode.one.toGrade .omega) γ_s)
          (.lam .one (.box P) (.indBox P (rename (liftRen (· + 1)) M) (rename (· + 1) step) (.var 0)))
          (.pi .one (.box P) M) := by
        have hM_wk : HasZeroType (.box P :: .box P :: Δ) (rename (liftRen (· + 1)) M) (.univ l) := by
          simpa [HasZeroType, rename, zeroVec] using hasQTypeM_weaken_under1 (W := .box P) hM
        have hst_wk : HasQTypeM .one (.box P :: Δ)
            (scaleVec (Grade.mul Mode.one.toGrade .omega) (.zero :: γ_s))
            (rename (· + 1) step) (indBoxStepTy P (rename (liftRen (· + 1)) M)) := by
          have hw := hasQTypeM_weaken0 (W := .box P) hst
          rw [rename_indBoxStepTy] at hw
          simpa [Mode.toGrade, scaleVec] using hw
        have hv0_var : HasQType (.box P :: Δ) (.one :: zeroVec Δ.length) (.var 0) (.box P) :=
          HasQTypeM.var (σ := .one) (Γ := .box P :: Δ) (i := 0) (A₀ := .box P) rfl HasQTypeM.box
        have hib := HasQTypeM.indBox (σ := .one) (by simp [hlen_s]) hM_wk hst_wk hv0_var
        have hsub0 : subst0 (.var 0) (rename (liftRen (· + 1)) M) = M := by
          rw [subst0, psubst_rename]; exact psubst_eq_id M (fun | 0 => rfl | _ + 1 => rfl)
        rw [hsub0] at hib
        have hib_vec : addVec (scaleVec (Grade.mul Mode.one.toGrade .omega) (.zero :: γ_s))
            (.one :: zeroVec Δ.length) =
            Grade.mul Mode.one.toGrade .one :: scaleVec .omega γ_s := by
          simp only [Mode.toGrade, Grade.one_mul, scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
          congr 1; rw [← hlen_s, ← scaleVec_length .omega γ_s]; exact addVec_zero
        rw [hib_vec] at hib
        exact HasQTypeM.lam HasQTypeM.box hM hib
      have hlift := liftAllPoly_typing P hlen_s HasQTypeM.box hM hrec hv
      simp only [Mode.toGrade, Grade.one_mul] at hlift
      have happ0 : HasQType Δ (scaleVec .omega γ_s) (.app .zero step v)
          (.pi .one (allPoly P (.box P) M v) (rename (· + 1) (subst0 (.roll P v) M))) := by
        have ha := HasQTypeM.app (σ := .one) hst (demote_to_zero hv)
        rw [subst0_indBoxStepTy_body] at ha
        have hsc0 : addVec (scaleVec .omega γ_s)
            (scaleVec (Grade.mul Mode.one.toGrade .zero) (zeroVec Δ.length)) =
            scaleVec .omega γ_s := by
          simp only [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length]
          rw [← hlen_s, ← scaleVec_length .omega γ_s]; exact addVec_zero
        rw [hsc0] at ha
        exact ha
      have happ1 := HasQTypeM.app (σ := .one) happ0 hlift
      simp only [Mode.toGrade, Grade.one_mul, scaleVec_one, subst0_rename_one] at happ1
      have hlen_v := hasQTypeM_length hv
      have hvec : addVec (scaleVec .omega γ_s) (addVec (scaleVec .omega γ_s) γ_v) =
          addVec (scaleVec .omega γ_s) γ_v := by
        rw [← addVec_assoc rfl (by simp [hlen_s, hlen_v]), omega_addVec_idem]
      rw [hvec] at happ1
      exact HasQTypeM.subUsage happ1 (addVec_mono (subUsage_refl _) hsub_v)
  | @isectBase _ Δ _ A₀ B₀ m hm ihm =>
    subst hm
    cases hstep with
    | isectBaseCong hms => exact HasQTypeM.isectBase (ihm hms rfl)
    | isectBaseBeta =>
      obtain ⟨γ', _, _, hsub, _, _, hw₀, _, _, hcIs⟩ := isectIntro_typing_invM hm
      obtain ⟨hcA, _⟩ := isect_inj hcIs
      obtain ⟨_, hIs⟩ := qtt_type_regularity hm
      obtain ⟨_, _, hA_wf, _⟩ := isect_type_inv hIs
      exact HasQTypeM.subUsage (HasQTypeM.conv hw₀ hA_wf hcA) hsub
  | @isectFiber _ Δ _ A₀ B₀ m hm ihm =>
    subst hm
    obtain ⟨_, hIs⟩ := qtt_type_regularity hm
    obtain ⟨_, _, _, hB_wf⟩ := isect_type_inv hIs
    cases hstep with
    | @isectFiberCong _ m' hms =>
      have hcm : Conv m m' :=
        nonComp_step_to_conv hm (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hms
      exact HasQTypeM.conv (HasQTypeM.isectFiber (ihm hms rfl))
        (qtt_type_subst_zero hB_wf (HasQTypeM.isectBase hm))
        (Conv.subst0 (Conv.symm (Conv.isectBase_cong hcm)) (Conv.refl B₀))
    | @isectFiberBeta A₁ B₁ w _ =>
      obtain ⟨γ', _, _, hsub, _, _, _, hp₀, _, hcIs⟩ := isectIntro_typing_invM hm
      obtain ⟨_, hcB⟩ := isect_inj hcIs
      have hcw : Conv w (.isectBase (.isectIntro A₁ B₁ w t')) :=
        Conv.symm (Conv.par (ParRed.isectBaseBeta (ParRed.refl w)))
      exact HasQTypeM.subUsage
        (HasQTypeM.conv hp₀ (qtt_type_subst_zero hB_wf (HasQTypeM.isectBase hm))
          (Conv.subst0 hcw hcB))
        hsub
  | ret hA _ _ ihe =>
    subst hm
    cases hstep with
    | retCong hes => exact HasQTypeM.ret hA (ihe hes rfl)
  | @bindComp _ Δ γ_m γ_k q Dom Cod m k _ _ hq hDom hCod hm_ty hk _ _ ihm _ =>
    subst hm
    cases hstep with
    | bindLeft hms =>
      exact HasQTypeM.bindComp (σ := .one) hq hDom hCod (ihm hms rfl) hk
    | @bindRet _ v _ =>
      simp only [Mode.toGrade, Grade.one_mul] at hk ⊢
      obtain ⟨γ_v, A₀, hsub_v, hv₀, hconvComp⟩ := ret_typing_inv hm_ty
      have hv : HasQType Δ γ_v v Dom := HasQTypeM.conv hv₀ hDom (comp_inj hconvComp)
      have hq_mode : Mode.ofGrade q = .one := by cases q <;> first | exact absurd rfl hq | rfl
      have hsub_res := qtt_substitution hk (by simpa [hq_mode] using hv)
      have hty_eq : subst0 v (.comp (rename (· + 1) Cod)) = .comp Cod := by
        simp only [subst0, psubst]; exact congrArg Term.comp (subst0_rename_one v Cod)
      rw [hty_eq] at hsub_res
      have hlen_k : γ_k.length = Δ.length := by
        have := hasQTypeM_length hk
        simp only [List.length_cons, Nat.succ.injEq] at this; exact this
      rw [addVec_comm (by simp [hlen_k, hasQTypeM_length hv])] at hsub_res
      exact HasQTypeM.subUsage hsub_res
        (addVec_mono (scaleVec_mono (Grade.subGrade_refl q) hsub_v) (subUsage_refl γ_k))
  | @fixComp _ Δ γ₀ Dom body _ hlen hDom hbody _ _ =>
    subst hm
    simp only [Mode.toGrade, Grade.one_mul] at hbody ⊢
    cases hstep with
    | fixUnfold =>
      have hfix : HasQType Δ (scaleVec .omega γ₀) (.fixComp Dom body) (.comp Dom) := by
        simpa [Mode.toGrade, Grade.one_mul] using
          HasQTypeM.fixComp (σ := .one) hlen hDom hbody
      have hsub_res := qtt_substitution hbody hfix
      have hty_eq : subst0 (.fixComp Dom body) (.comp (rename (· + 1) Dom)) = .comp Dom := by
        simp only [subst0, psubst]; exact congrArg Term.comp (subst0_rename_one _ Dom)
      rw [hty_eq, omega_absorbVec] at hsub_res
      exact hsub_res

/-- Mode-uniform subject reduction across both `Mode.zero` and `Mode.one`. -/
theorem subject_reductionM : {σ : Mode} → {Γ : Ctx} → {γ : Usage} → {t t' A : Term} →
    HasQTypeM σ Γ γ t A → Step t t' → HasQTypeM σ Γ γ t' A
  | .zero, _, _, _, _, _, ht, hs => subject_reduction_zero_aux ht hs
  | .one, _, _, _, _, _, ht, hs => subject_reduction ht hs

/-- Multi-step mode-uniform operational reduction preserves types and exact usage vectors. -/
theorem subject_reductionM_steps {σ : Mode} {Γ : Ctx} {γ : Usage} {t t' A : Term}
    (ht : HasQTypeM σ Γ γ t A) (hsteps : Steps t t') :
    HasQTypeM σ Γ γ t' A := by
  induction hsteps with
  | refl _ => exact ht
  | step hs _ ih => exact ih (subject_reductionM ht hs)

/-- Multi-step operational reduction preserves types and exact linear usage vectors. -/
theorem subject_reduction_and_linear_conservation {Γ : Ctx} {γ : Usage} {t t' A : Term}
    (ht : HasQType Γ γ t A) (hsteps : Steps t t') :
    HasQType Γ γ t' A :=
  subject_reductionM_steps ht hsteps

/-- **General Resource Safety of `fixComp` (`linear_capture_in_fixComp_rejected_any`)**:
No general-recursive `fixComp` loop can be typed in **any** context `Γ ; γ` that supplies a
linear `1`-custody resource at any de Bruijn index `i` (`lookupGrade γ i = .one`). -/
theorem linear_capture_in_fixComp_rejected_any {Γ : Ctx} {γ : Usage} {i : Nat}
    (hi : lookupGrade γ i = .one) (A body T : Term) :
    ¬ HasQType Γ γ (.fixComp A body) T := by
  intro h
  obtain ⟨γ₀, _, hsub⟩ := fixComp_typing_inv h
  have hle := lookupGrade_subUsage hsub i
  rw [lookupGrade_scaleVec, hi] at hle
  exact Grade.not_omega_mul_sub_one (lookupGrade γ₀ i) hle

/-- Evaluation with a live linear resource can never reach a head fixpoint. -/
theorem linear_capture_cannot_reach_fixComp {Γ : Ctx} {γ : Usage} {i : Nat} {t T : Term}
    (hi : lookupGrade γ i = .one) (ht : HasQType Γ γ t T) (A body : Term) :
    ¬ Steps t (.fixComp A body) :=
  fun h => linear_capture_in_fixComp_rejected_any hi A body T (subject_reductionM_steps ht h)

/-- **Resource Safety of `fixComp` (`linear_capture_in_fixComp_rejected`)**:
No general-recursive `fixComp` loop can be typed in a context supplying a linear
`1`-custody resource (`[S]` at grade `[.one]`). -/
theorem linear_capture_in_fixComp_rejected (S A body T : Term) :
    ¬ HasQType [S] [.one] (.fixComp A body) T :=
  linear_capture_in_fixComp_rejected_any (i := 0) rfl A body T

end DisplayedSelf.Core
