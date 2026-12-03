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

theorem Conv.interpPoly (P : PPolyDesc) {A A' X X' : Term} (hA : Conv A A') (hX : Conv X X') :
    Conv (Core.interpPoly P A X) (Core.interpPoly P A' X') :=
  (Conv.map (fun hp => ParRed.interpPoly P hp (ParRed.refl X)) hA).trans
    (Conv.map (fun hp => ParRed.interpPoly P (ParRed.refl A') hp) hX)

theorem ParRedEnv.refl : (env : List Term) → ParRedEnv env env
  | [] => .nil
  | t :: ts => .cons (ParRed.refl t) (ParRedEnv.refl ts)

theorem Conv.interpIPoly_param (I : PPolyDesc) (D_root D : IPolyDesc) {A A' : Term}
    (env : List Term) (hA : Conv A A') :
    Conv (Core.interpIPoly I D_root D A env) (Core.interpIPoly I D_root D A' env) :=
  Conv.map (fun hp => ParRed.interpIPoly I D_root D hp (ParRedEnv.refl env)) hA

private theorem hasZero_to_mulZero {σ : Mode} {Γ : Ctx} {t A : Term}
    (h : HasZeroType Γ t A) :
    HasQTypeM (σ.mul (Mode.ofGrade .zero)) Γ (zeroVec Γ.length) t A := by
  cases σ <;> exact h

private theorem subst0_allPoly_var0 (Q : PPolyDesc) (Pa X M v : Term) :
    subst0 v (allPoly Q (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (.var 0)) =
      allPoly Q Pa X M v := by
  simp only [subst0, psubst_allPoly, psubst, consSub]
  have hPa : psubst (consSub v varSub) (rename (· + 1) Pa) = Pa := subst0_rename_one v Pa
  have hX : psubst (consSub v varSub) (rename (· + 1) X) = X := subst0_rename_one v X
  have hM : psubst (liftSub (consSub v varSub)) (rename (liftRen (· + 1)) M) = M := by
    rw [psubst_rename]; exact psubst_eq_id M (fun | 0 => rfl | _ + 1 => rfl)
  rw [hPa, hX, hM]

private theorem inlMotive_allPoly (Q₁ Q₂ : PPolyDesc) (Pa X M : Term) :
    inlMotive (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X)
      (allPoly (.sum Q₁ Q₂) (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (.var 0)) =
    allPoly (.sum Q₁ Q₂) (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M)
      (.inl (interpPoly Q₁ (rename (· + 1) Pa) (rename (· + 1) X)) (interpPoly Q₂ (rename (· + 1) Pa) (rename (· + 1) X)) (.var 0)) := by
  dsimp only [inlMotive]
  rw [psubst_allPoly]
  have hPa : ∀ t, psubst (consSub t (fun i => .var (i + 1))) (rename (· + 1) Pa) = rename (· + 1) Pa := by
    intro t; rw [psubst_rename, rename_eq_psubst (· + 1) Pa]; exact psubst_ext Pa (fun _ => rfl)
  have hX : ∀ t, psubst (consSub t (fun i => .var (i + 1))) (rename (· + 1) X) = rename (· + 1) X := by
    intro t; rw [psubst_rename, rename_eq_psubst (· + 1) X]; exact psubst_ext X (fun _ => rfl)
  have hM : ∀ t, psubst (liftSub (consSub t (fun i => .var (i + 1))))
      (rename (liftRen (· + 1)) M) = rename (liftRen (· + 1)) M := by
    intro t; rw [psubst_rename, rename_eq_psubst (liftRen (· + 1)) M]
    exact psubst_ext M (fun | 0 => rfl | _ + 1 => rfl)
  simp only [psubst, consSub, hPa, hX, hM, rename_interpPoly]

private theorem inrMotive_allPoly (Q₁ Q₂ : PPolyDesc) (Pa X M : Term) :
    inrMotive (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X)
      (allPoly (.sum Q₁ Q₂) (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (.var 0)) =
    allPoly (.sum Q₁ Q₂) (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M)
      (.inr (interpPoly Q₁ (rename (· + 1) Pa) (rename (· + 1) X)) (interpPoly Q₂ (rename (· + 1) Pa) (rename (· + 1) X)) (.var 0)) := by
  dsimp only [inrMotive]
  rw [psubst_allPoly]
  have hPa : ∀ t, psubst (consSub t (fun i => .var (i + 1))) (rename (· + 1) Pa) = rename (· + 1) Pa := by
    intro t; rw [psubst_rename, rename_eq_psubst (· + 1) Pa]; exact psubst_ext Pa (fun _ => rfl)
  have hX : ∀ t, psubst (consSub t (fun i => .var (i + 1))) (rename (· + 1) X) = rename (· + 1) X := by
    intro t; rw [psubst_rename, rename_eq_psubst (· + 1) X]; exact psubst_ext X (fun _ => rfl)
  have hM : ∀ t, psubst (liftSub (consSub t (fun i => .var (i + 1))))
      (rename (liftRen (· + 1)) M) = rename (liftRen (· + 1)) M := by
    intro t; rw [psubst_rename, rename_eq_psubst (liftRen (· + 1)) M]
    exact psubst_ext M (fun | 0 => rfl | _ + 1 => rfl)
  simp only [psubst, consSub, hPa, hX, hM, rename_interpPoly]

private theorem pairMotive_allPoly (Q₁ Q₂ : PPolyDesc) (Pa X M : Term) :
    pairMotive .one (interpPoly Q₁ Pa X) (rename (· + 1) (interpPoly Q₂ Pa X))
      (allPoly (.prod Q₁ Q₂) (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (.var 0)) =
    allPoly (.prod Q₁ Q₂) (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M)
      (.pair .one (interpPoly Q₁ (rename (· + 2) Pa) (rename (· + 2) X))
        (rename (· + 1) (interpPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X))) (.var 1) (.var 0)) := by
  dsimp only [pairMotive]
  rw [psubst_allPoly]
  have hPa : ∀ t, psubst (consSub t (fun i => .var (i + 2))) (rename (· + 1) Pa) = rename (· + 2) Pa := by
    intro t; rw [psubst_rename, rename_eq_psubst (· + 2) Pa]; exact psubst_ext Pa (fun _ => rfl)
  have hX : ∀ t, psubst (consSub t (fun i => .var (i + 2))) (rename (· + 1) X) = rename (· + 2) X := by
    intro t; rw [psubst_rename, rename_eq_psubst (· + 2) X]; exact psubst_ext X (fun _ => rfl)
  have hM : ∀ t, psubst (liftSub (consSub t (fun i => .var (i + 2))))
      (rename (liftRen (· + 1)) M) = rename (liftRen (· + 2)) M := by
    intro t; rw [psubst_rename, rename_eq_psubst (liftRen (· + 2)) M]
    exact psubst_ext M (fun | 0 => rfl | _ + 1 => rfl)
  have hA2 : rename (liftRen (· + 2)) (rename (· + 1) (interpPoly Q₂ Pa X)) =
      rename (· + 1) (interpPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X)) := by
    rw [← rename_interpPoly, rename_rename, rename_rename]
    exact rename_ext _ (fun _ => rfl)
  simp only [psubst, consSub, hPa, hX, hM]
  rw [hA2, rename_interpPoly]

/-- **Typing of Dependent Lifting (`liftAllPoly_typing`)**:
Given a dependent section `f : Π (x :^1 X), M` at `ω`-scaled usage `scaleVec (σ * ω) γ_f` and
`v : interpPoly Q Pa X` at linear usage `γ_v`, `liftAllPoly Q Pa X M f v` inhabits `allPoly Q Pa X M v`
with exact usage `addVec (scaleVec (σ * ω) γ_f) γ_v`. -/
theorem liftAllPoly_typing {σ : Mode} {Γ : Ctx} {γ_f γ_v : Usage} {Pa X M f v : Term} {l : Nat}
    (Q : PPolyDesc)
    (hlen_f : γ_f.length = Γ.length)
    (hPa : HasZeroType Γ Pa (.univ l))
    (hX : HasZeroType Γ X (.univ l))
    (hM : HasZeroType (X :: Γ) M (.univ l))
    (hf : HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ_f) f (.pi .one X M))
    (hv : HasQTypeM σ Γ γ_v v (interpPoly Q Pa X)) :
    HasQTypeM σ Γ (addVec (scaleVec (Grade.mul σ.toGrade .omega) γ_f) γ_v)
      (liftAllPoly Q Pa X M f v) (allPoly Q Pa X M v) := by
  induction Q generalizing Γ γ_f γ_v Pa X M f v with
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
        (allPoly .unit (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (.var 0)) (.univ l) :=
      allPoly_wf .unit (hasQTypeM_weaken0 hPa) (hasQTypeM_weaken0 hX)
        (by simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken_under1 (W := .unitTy) hM) hv0
    have hEqWf : HasZeroType Γ (.eqTy .unitTy .star .star) (.univ 0) :=
      HasQTypeM.eqTy HasQTypeM.unitTy HasQTypeM.star HasQTypeM.star
    have hPair : HasQTypeM σ Γ (zeroVec Γ.length)
        (.pair .zero (.eqTy .unitTy .star .star) .unitTy (.refl .star) .star)
        (subst0 .star (allPoly .unit (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (.var 0))) := by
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
  | param =>
    dsimp only [liftAllPoly, allPoly]
    have hv0 : HasZeroType Γ v Pa := demote_to_zero hv
    have hPa₁ : HasZeroType (Pa :: Γ) (rename (· + 1) Pa) (.univ l) := hasQTypeM_weaken0 hPa
    have hEqCod : HasZeroType (Pa :: Γ)
        (.sigma .zero (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v)) (rename (· + 2) Pa))
        (.univ l) := by
      have hx0 : HasZeroType (Pa :: Γ) (.var 0) (rename (· + 1) Pa) :=
        HasZeroType.varAt rfl rfl hPa₁
      have hEq : HasZeroType (Pa :: Γ)
          (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v)) (.univ l) :=
        HasQTypeM.eqTy hPa₁ hx0 (hasQTypeM_weaken0 hv0)
      have hPa₂ : HasZeroType (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v) :: Pa :: Γ)
          (rename (· + 2) Pa) (.univ l) :=
        hasQTypeM_weaken_prefix [.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v), Pa] hPa
      simpa [HasZeroType, uMax] using HasQTypeM.sigma hEq hPa₂
    have hEqWf : HasZeroType Γ (.eqTy Pa v v) (.univ l) := HasQTypeM.eqTy hPa hv0 hv0
    have hPa₁' : HasZeroType (.eqTy Pa v v :: Γ) (rename (· + 1) Pa) (.univ l) :=
      hasQTypeM_weaken0 hPa
    have hPair : HasQTypeM σ Γ γ_v
        (.pair .zero (.eqTy Pa v v) (rename (· + 1) Pa) (.refl v) v)
        (subst0 v (.sigma .zero (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v))
          (rename (· + 2) Pa))) := by
      have hv' : HasQTypeM σ Γ γ_v v (subst0 (.refl v) (rename (· + 1) Pa)) := by
        rw [subst0_rename_one]; exact hv
      have hp := HasQTypeM.pair (σ := σ) (q := .zero) hEqWf hPa₁' (HasQTypeM.refl hPa hv0) hv'
      have hlen_v := hasQTypeM_length hv
      have hadd0 : addVec (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec Γ.length)) γ_v = γ_v := by
        simp only [Grade.mul_zero, scaleVec_zero, zeroVec_length]; rw [← hlen_v]; exact zero_addVec
      rw [hadd0] at hp
      have h2 : psubst (liftSub (consSub v varSub)) (rename (· + 2) Pa) = rename (· + 1) Pa := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext Pa (fun _ => rfl)
      have hsub : subst0 v (.sigma .zero (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v))
          (rename (· + 2) Pa)) = .sigma .zero (.eqTy Pa v v) (rename (· + 1) Pa) := by
        show Term.sigma .zero (.eqTy (subst0 v (rename (· + 1) Pa)) v (subst0 v (rename (· + 1) v)))
          (psubst (liftSub (consSub v varSub)) (rename (· + 2) Pa)) = _
        rw [subst0_rename_one, subst0_rename_one, h2]
      rwa [hsub]
    have his := HasQTypeM.isectIntro hPa hEqCod hv hPair (RConv.refl _)
    have hlen_v := hasQTypeM_length hv
    have hz : SubUsageM σ (zeroVec γ_v.length) (scaleVec (Grade.mul σ.toGrade .omega) γ_f) := by
      rw [hlen_v, ← hlen_f]; exact zeroVec_subUsage_omegaM γ_f
    exact HasQTypeM.subUsageM his (subUsageM_addVec_of_zero_left γ_v hz)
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
    let A₁ := interpPoly Q₁ Pa X
    let A₂ := interpPoly Q₂ Pa X
    let X₁ := rename (· + 1) X
    let Pa₁ := rename (· + 1) Pa
    let M₁ := rename (liftRen (· + 1)) M
    let A₁₁ := interpPoly Q₁ Pa₁ X₁
    let A₂₁ := interpPoly Q₂ Pa₁ X₁
    let S₁ := Term.sumTy A₁₁ A₂₁
    let vL := Term.inl A₁₁ A₂₁ (.var 0)
    let vR := Term.inr A₁₁ A₂₁ (.var 0)
    have hA₁ : HasZeroType Γ A₁ (.univ l) := interpPoly_wf_level Q₁ hPa hX
    have hA₂ : HasZeroType Γ A₂ (.univ l) := interpPoly_wf_level Q₂ hPa hX
    have hS : HasZeroType Γ (.sumTy A₁ A₂) (.univ l) := by
      simpa [uMax] using HasQTypeM.sumTy hA₁ hA₂
    have hC : HasZeroType (.sumTy A₁ A₂ :: Γ) (allPoly (.sum Q₁ Q₂) Pa₁ X₁ M₁ (.var 0)) (.univ l) := by
      have hv0 : HasZeroType (.sumTy A₁ A₂ :: Γ) (.var 0) (.sumTy A₁₁ A₂₁) := by
        have hvar := HasQTypeM.var (σ := .zero) (Γ := .sumTy A₁ A₂ :: Γ) (i := 0)
          (A₀ := .sumTy A₁ A₂) rfl (hasQTypeM_weaken0 hS)
        simpa [HasZeroType, Mode.toGrade, unitVec_zero_eq_zeroVec, A₁, A₂, A₁₁, A₂₁, Pa₁, X₁, rename,
          rename_interpPoly] using hvar
      exact allPoly_wf (.sum Q₁ Q₂) (hasQTypeM_weaken0 hPa) (hasQTypeM_weaken0 hX)
        (by simpa [HasZeroType, Pa₁, X₁, M₁, zeroVec, rename] using hasQTypeM_weaken_under1 (W := .sumTy A₁ A₂) hM)
        hv0
    have hmap_vec : addVec (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: γ_f))
        (Grade.mul σ.toGrade .one :: zeroVec Γ.length) =
        Grade.mul σ.toGrade .one :: scaleVec (Grade.mul σ.toGrade .omega) γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 1; rw [← hlen_f, ← scaleVec_length (Grade.mul σ.toGrade .omega) γ_f]; exact addVec_zero
    -- Left branch in `A₁ :: Γ`
    have hPa₁L : HasZeroType (A₁ :: Γ) Pa₁ (.univ l) := hasQTypeM_weaken0 hPa
    have hX₁L : HasZeroType (A₁ :: Γ) X₁ (.univ l) := hasQTypeM_weaken0 hX
    have hM₁L : HasZeroType (X₁ :: A₁ :: Γ) M₁ (.univ l) := by
      simpa [HasZeroType, Pa₁, X₁, M₁, zeroVec, rename] using hasQTypeM_weaken_under1 (W := A₁) hM
    have hA₁₁L : HasZeroType (A₁ :: Γ) A₁₁ (.univ l) := interpPoly_wf_level Q₁ hPa₁L hX₁L
    have hA₂₁L : HasZeroType (A₁ :: Γ) A₂₁ (.univ l) := interpPoly_wf_level Q₂ hPa₁L hX₁L
    have hS₁L : HasZeroType (A₁ :: Γ) S₁ (.univ l) := by
      simpa [HasZeroType, S₁, uMax] using HasQTypeM.sumTy hA₁₁L hA₂₁L
    have hx0L_one : HasQTypeM σ (A₁ :: Γ) (Grade.mul σ.toGrade .one :: zeroVec Γ.length)
        (.var 0) A₁₁ := by
      have hvar := HasQTypeM.var (σ := σ) (Γ := A₁ :: Γ) (i := 0) (A₀ := A₁) rfl (hasQTypeM_weaken0 hA₁)
      have huv : unitVec (Γ.length + 1) 0 σ.toGrade = Grade.mul σ.toGrade .one :: zeroVec Γ.length := by
        cases σ <;> rfl
      simpa [A₁, A₁₁, Pa₁, X₁, rename_interpPoly, huv] using hvar
    have hx0L_zero : HasZeroType (A₁ :: Γ) (.var 0) A₁₁ := demote_to_zero hx0L_one
    have hvL_ty : HasZeroType (A₁ :: Γ) vL S₁ := HasQTypeM.inl hA₁₁L hA₂₁L hx0L_zero
    have hAllL_wf := allPoly_wf (.sum Q₁ Q₂) hPa₁L hX₁L hM₁L hvL_ty
    obtain ⟨_, _, hLSig_wf, hRSig_wf⟩ := sumTy_type_inv hAllL_wf
    obtain ⟨_, _, hA1_wf, hLcod_wf⟩ := sigma_type_inv hLSig_wf
    have hSubL_eq : subst0 (.var 0) (.sigma .zero
        (.eqTy (rename (· + 1) S₁)
          (.inl (rename (· + 1) A₁₁) (rename (· + 1) A₂₁) (.var 0))
          (rename (· + 1) vL))
        (allPoly Q₁ (rename (· + 2) Pa₁) (rename (· + 2) X₁) (rename (liftRen (· + 2)) M₁) (.var 1))) =
        .sigma .zero (.eqTy S₁ vL vL)
          (allPoly Q₁ (rename (· + 1) Pa₁) (rename (· + 1) X₁) (rename (liftRen (· + 1)) M₁) (.var 1)) := by
      have hPa2 : psubst (liftSub (consSub (.var 0) varSub)) (rename (· + 2) Pa₁) = rename (· + 1) Pa₁ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext Pa₁ (fun _ => rfl)
      have hX2 : psubst (liftSub (consSub (.var 0) varSub)) (rename (· + 2) X₁) = rename (· + 1) X₁ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext X₁ (fun _ => rfl)
      have hM2 : psubst (liftSub (liftSub (consSub (.var 0) varSub))) (rename (liftRen (· + 2)) M₁) =
          rename (liftRen (· + 1)) M₁ := by
        rw [psubst_rename, rename_eq_psubst]
        exact psubst_ext M₁ (fun | 0 => rfl | _ + 1 => rfl)
      simp only [subst0, psubst, psubst_allPoly, consSub, liftSub, rename, hPa2, hX2, hM2]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one,
        ← subst0, subst0_rename_one]
    have hSubL_wf := hSubL_eq ▸ qtt_type_subst_zero hLcod_wf hx0L_zero
    obtain ⟨_, _, hEqL_wf, hAll1L_cod_wf⟩ := sigma_type_inv hSubL_wf
    have hf1L : HasQTypeM σ (A₁ :: Γ) (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: γ_f))
        (rename (· + 1) f) (.pi .one X₁ M₁) := by
      have hw := hasQTypeM_weaken0 (W := A₁) hf
      simpa [scaleVec, rename, Pa₁, X₁, M₁] using hw
    have hliftL := ih₁ (by simp [hlen_f]) hPa₁L hX₁L hM₁L hf1L hx0L_one
    rw [hmap_vec] at hliftL
    have hSubReflL : subst0 (.refl vL)
        (allPoly Q₁ (rename (· + 1) Pa₁) (rename (· + 1) X₁) (rename (liftRen (· + 1)) M₁) (.var 1)) =
        allPoly Q₁ Pa₁ X₁ M₁ (.var 0) := by
      simp only [subst0, psubst_allPoly, psubst, consSub, varSub]
      have hPa1 : psubst (consSub (.refl vL) varSub) (rename (· + 1) Pa₁) = Pa₁ := subst0_rename_one _ Pa₁
      have hX1 : psubst (consSub (.refl vL) varSub) (rename (· + 1) X₁) = X₁ := subst0_rename_one _ X₁
      have hM1 : psubst (liftSub (consSub (.refl vL) varSub)) (rename (liftRen (· + 1)) M₁) = M₁ := by
        rw [psubst_rename]; exact psubst_eq_id M₁ (fun | 0 => rfl | _ + 1 => rfl)
      rw [hPa1, hX1, hM1]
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
    change HasQTypeM σ (A₁ :: Γ) _ _ (allPoly (.sum Q₁ Q₂) Pa₁ X₁ M₁ vL) at hLeftBr
    rw [← inlMotive_allPoly] at hLeftBr
    -- Right branch in `A₂ :: Γ`
    have hPa₁R : HasZeroType (A₂ :: Γ) Pa₁ (.univ l) := hasQTypeM_weaken0 hPa
    have hX₁R : HasZeroType (A₂ :: Γ) X₁ (.univ l) := hasQTypeM_weaken0 hX
    have hM₁R : HasZeroType (X₁ :: A₂ :: Γ) M₁ (.univ l) := by
      simpa [HasZeroType, Pa₁, X₁, M₁, zeroVec, rename] using hasQTypeM_weaken_under1 (W := A₂) hM
    have hA₁₁R : HasZeroType (A₂ :: Γ) A₁₁ (.univ l) := interpPoly_wf_level Q₁ hPa₁R hX₁R
    have hA₂₁R : HasZeroType (A₂ :: Γ) A₂₁ (.univ l) := interpPoly_wf_level Q₂ hPa₁R hX₁R
    have hS₁R : HasZeroType (A₂ :: Γ) S₁ (.univ l) := by
      simpa [HasZeroType, S₁, uMax] using HasQTypeM.sumTy hA₁₁R hA₂₁R
    have hx0R_one : HasQTypeM σ (A₂ :: Γ) (Grade.mul σ.toGrade .one :: zeroVec Γ.length)
        (.var 0) A₂₁ := by
      have hvar := HasQTypeM.var (σ := σ) (Γ := A₂ :: Γ) (i := 0) (A₀ := A₂) rfl (hasQTypeM_weaken0 hA₂)
      have huv : unitVec (Γ.length + 1) 0 σ.toGrade = Grade.mul σ.toGrade .one :: zeroVec Γ.length := by
        cases σ <;> rfl
      simpa [A₂, A₂₁, Pa₁, X₁, rename_interpPoly, huv] using hvar
    have hx0R_zero : HasZeroType (A₂ :: Γ) (.var 0) A₂₁ := demote_to_zero hx0R_one
    have hvR_ty : HasZeroType (A₂ :: Γ) vR S₁ := HasQTypeM.inr hA₁₁R hA₂₁R hx0R_zero
    have hAllR_wf := allPoly_wf (.sum Q₁ Q₂) hPa₁R hX₁R hM₁R hvR_ty
    obtain ⟨_, _, hLSigR_wf, hRSigR_wf⟩ := sumTy_type_inv hAllR_wf
    obtain ⟨_, _, hA2_wf, hRcod_wf⟩ := sigma_type_inv hRSigR_wf
    have hSubR_eq : subst0 (.var 0) (.sigma .zero
        (.eqTy (rename (· + 1) S₁)
          (.inr (rename (· + 1) A₁₁) (rename (· + 1) A₂₁) (.var 0))
          (rename (· + 1) vR))
        (allPoly Q₂ (rename (· + 2) Pa₁) (rename (· + 2) X₁) (rename (liftRen (· + 2)) M₁) (.var 1))) =
        .sigma .zero (.eqTy S₁ vR vR)
          (allPoly Q₂ (rename (· + 1) Pa₁) (rename (· + 1) X₁) (rename (liftRen (· + 1)) M₁) (.var 1)) := by
      have hPa2 : psubst (liftSub (consSub (.var 0) varSub)) (rename (· + 2) Pa₁) = rename (· + 1) Pa₁ := by
        rw [psubst_rename, rename_eq_psubst (· + 1) Pa₁]; exact psubst_ext Pa₁ (fun _ => rfl)
      have hX2 : psubst (liftSub (consSub (.var 0) varSub)) (rename (· + 2) X₁) = rename (· + 1) X₁ := by
        rw [psubst_rename, rename_eq_psubst (· + 1) X₁]; exact psubst_ext X₁ (fun _ => rfl)
      have hM2 : psubst (liftSub (liftSub (consSub (.var 0) varSub))) (rename (liftRen (· + 2)) M₁) =
          rename (liftRen (· + 1)) M₁ := by
        rw [psubst_rename, rename_eq_psubst (liftRen (· + 1)) M₁]
        exact psubst_ext M₁ (fun | 0 => rfl | _ + 1 => rfl)
      simp only [subst0, psubst, psubst_allPoly, consSub, liftSub, rename, hPa2, hX2, hM2]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one,
        ← subst0, subst0_rename_one]
    have hSubR_wf := hSubR_eq ▸ qtt_type_subst_zero hRcod_wf hx0R_zero
    obtain ⟨_, _, hEqR_wf, hAll2R_cod_wf⟩ := sigma_type_inv hSubR_wf
    have hf1R : HasQTypeM σ (A₂ :: Γ) (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: γ_f))
        (rename (· + 1) f) (.pi .one X₁ M₁) := by
      have hw := hasQTypeM_weaken0 (W := A₂) hf
      simpa [scaleVec, rename, Pa₁, X₁, M₁] using hw
    have hliftR := ih₂ (by simp [hlen_f]) hPa₁R hX₁R hM₁R hf1R hx0R_one
    rw [hmap_vec] at hliftR
    have hSubReflR : subst0 (.refl vR)
        (allPoly Q₂ (rename (· + 1) Pa₁) (rename (· + 1) X₁) (rename (liftRen (· + 1)) M₁) (.var 1)) =
        allPoly Q₂ Pa₁ X₁ M₁ (.var 0) := by
      simp only [subst0, psubst_allPoly, psubst, consSub, varSub]
      have hPa1 : psubst (consSub (.refl vR) varSub) (rename (· + 1) Pa₁) = Pa₁ := subst0_rename_one _ Pa₁
      have hX1 : psubst (consSub (.refl vR) varSub) (rename (· + 1) X₁) = X₁ := subst0_rename_one _ X₁
      have hM1 : psubst (liftSub (consSub (.refl vR) varSub)) (rename (liftRen (· + 1)) M₁) = M₁ := by
        rw [psubst_rename]; exact psubst_eq_id M₁ (fun | 0 => rfl | _ + 1 => rfl)
      rw [hPa1, hX1, hM1]
    have hPairR_in := HasQTypeM.pair (σ := σ) (q := .zero) hEqR_wf hAll2R_cod_wf
      (HasQTypeM.refl hS₁R hvR_ty) (hSubReflR.symm ▸ hliftR)
    have hPairR_out := HasQTypeM.pair (σ := σ) (q := .zero) hA2_wf hRcod_wf
      (hasZero_to_mulZero hx0R_zero) (hSubR_eq.symm ▸ hPairR_in)
    rw [hL_vec A₂] at hPairR_out
    have hRightBr := HasQTypeM.inr hLSigR_wf hRSigR_wf hPairR_out
    change HasQTypeM σ (A₂ :: Γ) _ _ (allPoly (.sum Q₁ Q₂) Pa₁ X₁ M₁ vR) at hRightBr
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
    let A₁ := interpPoly Q₁ Pa X
    let A₂ := interpPoly Q₂ Pa X
    let X₁ := rename (· + 1) X
    let Pa₁ := rename (· + 1) Pa
    let M₁ := rename (liftRen (· + 1)) M
    let X₂ := rename (· + 2) X
    let Pa₂ := rename (· + 2) Pa
    let M₂ := rename (liftRen (· + 2)) M
    let A₁₂ := interpPoly Q₁ Pa₂ X₂
    let A₂₂ := interpPoly Q₂ Pa₂ X₂
    let Pr₂ := Term.sigma .one A₁₂ (rename (· + 1) A₂₂)
    let vP := Term.pair .one A₁₂ (rename (· + 1) A₂₂) (.var 1) (.var 0)
    have hA₁ : HasZeroType Γ A₁ (.univ l) := interpPoly_wf_level Q₁ hPa hX
    have hA₂ : HasZeroType Γ A₂ (.univ l) := interpPoly_wf_level Q₂ hPa hX
    have hPr : HasZeroType Γ (.sigma .one A₁ (rename (· + 1) A₂)) (.univ l) := by
      simpa [uMax] using HasQTypeM.sigma hA₁ (hasQTypeM_weaken0 hA₂)
    have hC : HasZeroType (.sigma .one A₁ (rename (· + 1) A₂) :: Γ)
        (allPoly (.prod Q₁ Q₂) Pa₁ X₁ M₁ (.var 0)) (.univ l) := by
      have hv0 : HasZeroType (.sigma .one A₁ (rename (· + 1) A₂) :: Γ) (.var 0)
          (.sigma .one (interpPoly Q₁ Pa₁ X₁) (rename (· + 1) (interpPoly Q₂ Pa₁ X₁))) := by
        have hvar := HasQTypeM.var (σ := .zero) (Γ := .sigma .one A₁ (rename (· + 1) A₂) :: Γ)
          (i := 0) (A₀ := .sigma .one A₁ (rename (· + 1) A₂)) rfl (hasQTypeM_weaken0 hPr)
        have hren : rename (liftRen (· + 1)) (rename (· + 1) X) = rename (· + 1) (rename (· + 1) X) := by
          rw [rename_rename, rename_rename]; exact rename_ext X (fun _ => rfl)
        simpa [HasZeroType, Mode.toGrade, unitVec_zero_eq_zeroVec, A₁, A₂, Pa₁, X₁, rename,
          rename_interpPoly, hren, rename_lift1_shift] using hvar
      exact allPoly_wf (.prod Q₁ Q₂) (hasQTypeM_weaken0 hPa) (hasQTypeM_weaken0 hX)
        (by simpa [HasZeroType, Pa₁, X₁, M₁, zeroVec, rename] using
          hasQTypeM_weaken_under1 (W := .sigma .one A₁ (rename (· + 1) A₂)) hM) hv0
    let Γ₂ := rename (· + 1) A₂ :: A₁ :: Γ
    have hPa₂ : HasZeroType Γ₂ Pa₂ (.univ l) := hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hPa
    have hX₂ : HasZeroType Γ₂ X₂ (.univ l) := hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hX
    have hM₂ : HasZeroType (X₂ :: Γ₂) M₂ (.univ l) := by
      simpa [HasZeroType, Γ₂, Pa₂, X₂, M₂, zeroVec, rename] using
        hasQTypeM_weaken_under1_prefix [rename (· + 1) A₂, A₁] hM
    have hA₁₂ : HasZeroType Γ₂ A₁₂ (.univ l) := interpPoly_wf_level Q₁ hPa₂ hX₂
    have hA₂₂ : HasZeroType Γ₂ A₂₂ (.univ l) := interpPoly_wf_level Q₂ hPa₂ hX₂
    have hPr₂ : HasZeroType Γ₂ Pr₂ (.univ l) := by
      simpa [uMax] using HasQTypeM.sigma hA₁₂ (hasQTypeM_weaken0 hA₂₂)
    have hv1_one : HasQTypeM σ Γ₂ (.zero :: Grade.mul σ.toGrade .one :: zeroVec Γ.length) (.var 1) A₁₂ := by
      have hvar := HasQTypeM.var (σ := σ) (Γ := Γ₂) (i := 1) (A₀ := A₁) rfl
        (hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hA₁)
      have huv : unitVec Γ₂.length 1 σ.toGrade = .zero :: Grade.mul σ.toGrade .one :: zeroVec Γ.length := by
        cases σ <;> rfl
      simpa [A₁, A₁₂, Pa₂, X₂, rename_interpPoly, huv] using hvar
    have hv0_one : HasQTypeM σ Γ₂ (Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length) (.var 0) A₂₂ := by
      have hA₂_sh : rename (· + 1) (rename (· + 1) A₂) = rename (· + 2) A₂ := by rw [rename_rename]
      have hwf0 : HasZeroType Γ₂ (rename (· + 1) (rename (· + 1) A₂)) (.univ l) := by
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
    have hAllP_wf := allPoly_wf (.prod Q₁ Q₂) hPa₂ hX₂ hM₂ hvP_ty
    obtain ⟨_, _, hA12_wf, hCod1_wf⟩ := sigma_type_inv hAllP_wf
    have hSub1_eq : subst0 (.var 1)
        (.sigma .zero (rename (· + 1) A₂₂)
          (.sigma .zero
            (.eqTy (rename (· + 2) Pr₂)
              (.pair .one (rename (· + 2) A₁₂) (rename (liftRen (· + 2)) (rename (· + 1) A₂₂))
                (.var 1) (.var 0))
              (rename (· + 2) vP))
            (.sigma .one
              (allPoly Q₁ (rename (· + 3) Pa₂) (rename (· + 3) X₂) (rename (liftRen (· + 3)) M₂) (.var 2))
              (rename (· + 1) (allPoly Q₂ (rename (· + 3) Pa₂) (rename (· + 3) X₂) (rename (liftRen (· + 3)) M₂) (.var 1)))))) =
        .sigma .zero A₂₂
          (.sigma .zero
            (.eqTy (rename (· + 1) Pr₂)
              (.pair .one (rename (· + 1) A₁₂) (rename (liftRen (· + 1)) (rename (· + 1) A₂₂))
                (.var 2) (.var 0))
              (rename (· + 1) vP))
            (.sigma .one
              (allPoly Q₁ (rename (· + 2) Pa₂) (rename (· + 2) X₂) (rename (liftRen (· + 2)) M₂) (.var 3))
              (rename (· + 1) (allPoly Q₂ (rename (· + 2) Pa₂) (rename (· + 2) X₂) (rename (liftRen (· + 2)) M₂) (.var 1))))) := by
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
      have hPa3_s : psubst (liftSub (liftSub (consSub (.var 1) varSub))) (rename (· + 3) Pa₂) = rename (· + 2) Pa₂ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext Pa₂ (fun _ => rfl)
      have hX3_s : psubst (liftSub (liftSub (consSub (.var 1) varSub))) (rename (· + 3) X₂) = rename (· + 2) X₂ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext X₂ (fun _ => rfl)
      have hM3_s : psubst (liftSub (liftSub (liftSub (consSub (.var 1) varSub)))) (rename (liftRen (· + 3)) M₂) =
          rename (liftRen (· + 2)) M₂ := by
        rw [psubst_rename, rename_eq_psubst]
        exact psubst_ext M₂ (fun | 0 => rfl | _ + 1 => rfl)
      have hPa3_s4 : psubst (liftSub (liftSub (liftSub (consSub (.var 1) varSub)))) (rename (· + 1) (rename (· + 3) Pa₂)) =
          rename (· + 1) (rename (· + 2) Pa₂) := by
        rw [rename_rename (· + 1) (· + 3) Pa₂, rename_rename (· + 1) (· + 2) Pa₂,
          psubst_rename, rename_eq_psubst _ Pa₂]
        exact psubst_ext Pa₂ (fun _ => rfl)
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
        hPr_s, hA1_s, hA2_s, hvP_s, hPa3_s, hX3_s, hM3_s, hPa3_s4, hX3_s4, hM3_s4]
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
            (allPoly Q₁ (rename (· + 2) Pa₂) (rename (· + 2) X₂) (rename (liftRen (· + 2)) M₂) (.var 3))
            (rename (· + 1) (allPoly Q₂ (rename (· + 2) Pa₂) (rename (· + 2) X₂) (rename (liftRen (· + 2)) M₂) (.var 1))))) =
        .sigma .zero (.eqTy Pr₂ vP vP)
          (.sigma .one
            (allPoly Q₁ (rename (· + 1) Pa₂) (rename (· + 1) X₂) (rename (liftRen (· + 1)) M₂) (.var 2))
            (rename (· + 1) (allPoly Q₂ (rename (· + 1) Pa₂) (rename (· + 1) X₂) (rename (liftRen (· + 1)) M₂) (.var 1)))) := by
      have hA2_s : psubst (liftSub (consSub (.var 0) varSub))
          (rename (liftRen (· + 1)) (rename (· + 1) A₂₂)) = rename (· + 1) A₂₂ := by
        rw [rename_rename, psubst_rename, rename_eq_psubst]; exact psubst_ext A₂₂ (fun _ => rfl)
      have hPa2_s : psubst (liftSub (consSub (.var 0) varSub)) (rename (· + 2) Pa₂) = rename (· + 1) Pa₂ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext Pa₂ (fun _ => rfl)
      have hX2_s : psubst (liftSub (consSub (.var 0) varSub)) (rename (· + 2) X₂) = rename (· + 1) X₂ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext X₂ (fun _ => rfl)
      have hM2_s : psubst (liftSub (liftSub (consSub (.var 0) varSub))) (rename (liftRen (· + 2)) M₂) =
          rename (liftRen (· + 1)) M₂ := by
        rw [psubst_rename, rename_eq_psubst]
        exact psubst_ext M₂ (fun | 0 => rfl | _ + 1 => rfl)
      have hPa2_s3 : psubst (liftSub (liftSub (consSub (.var 0) varSub))) (rename (· + 1) (rename (· + 2) Pa₂)) =
          rename (· + 1) (rename (· + 1) Pa₂) := by
        rw [rename_rename (· + 1) (· + 2) Pa₂, rename_rename (· + 1) (· + 1) Pa₂,
          psubst_rename, rename_eq_psubst _ Pa₂]
        exact psubst_ext Pa₂ (fun _ => rfl)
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
        hA2_s, hPa2_s, hX2_s, hM2_s, hPa2_s3, hX2_s3, hM2_s3]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one]
    have hSub2_wf := hSub2_eq ▸ qtt_type_subst_zero hCod2_wf hv0_zero
    obtain ⟨_, _, hEqP_wf, hCod3_wf⟩ := sigma_type_inv hSub2_wf
    have hSub3_eq : subst0 (.refl vP)
        (.sigma .one
          (allPoly Q₁ (rename (· + 1) Pa₂) (rename (· + 1) X₂) (rename (liftRen (· + 1)) M₂) (.var 2))
          (rename (· + 1) (allPoly Q₂ (rename (· + 1) Pa₂) (rename (· + 1) X₂) (rename (liftRen (· + 1)) M₂) (.var 1)))) =
        .sigma .one (allPoly Q₁ Pa₂ X₂ M₂ (.var 1)) (rename (· + 1) (allPoly Q₂ Pa₂ X₂ M₂ (.var 0))) := by
      have hPa1_s : psubst (consSub (.refl vP) varSub) (rename (· + 1) Pa₂) = Pa₂ := subst0_rename_one _ Pa₂
      have hX1_s : psubst (consSub (.refl vP) varSub) (rename (· + 1) X₂) = X₂ := subst0_rename_one _ X₂
      have hM1_s : psubst (liftSub (consSub (.refl vP) varSub)) (rename (liftRen (· + 1)) M₂) = M₂ := by
        rw [psubst_rename]; exact psubst_eq_id M₂ (fun | 0 => rfl | _ + 1 => rfl)
      have hPa1_s2 : psubst (liftSub (consSub (.refl vP) varSub)) (rename (· + 1) (rename (· + 1) Pa₂)) =
          rename (· + 1) Pa₂ := by
        rw [rename_rename (· + 1) (· + 1) Pa₂, psubst_rename, rename_eq_psubst (· + 1) Pa₂]
        exact psubst_ext Pa₂ (fun _ => rfl)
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
        hPa1_s, hX1_s, hM1_s, hPa1_s2, hX1_s2, hM1_s2]
    have hSub3_wf := hSub3_eq ▸ qtt_type_subst_zero hCod3_wf (HasQTypeM.refl (σ := .zero) hPr₂ hvP_ty)
    obtain ⟨_, _, hAll1P_wf, hAll2P_cod_wf⟩ := sigma_type_inv hSub3_wf
    have hf2 : HasQTypeM σ Γ₂ (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: .zero :: γ_f))
        (rename (· + 2) f) (.pi .one X₂ M₂) := by
      have hw := hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hf
      simpa [List.length_cons, List.length_nil, zeroVec, List.cons_append, List.nil_append,
        rename, scaleVec, Pa₂, X₂, M₂] using hw
    have hlift1 := ih₁ (by simp [Γ₂, hlen_f]) hPa₂ hX₂ hM₂ hf2 hv1_one
    have hlift2 := ih₂ (by simp [Γ₂, hlen_f]) hPa₂ hX₂ hM₂ hf2 hv0_one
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
        (liftAllPoly Q₁ Pa₂ X₂ M₂ (rename (· + 2) f) (.var 1)) (allPoly Q₁ Pa₂ X₂ M₂ (.var 1)) := by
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
    change HasQTypeM σ Γ₂ _ _ (allPoly (.prod Q₁ Q₂) Pa₂ X₂ M₂ vP) at hP1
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

private theorem subst0_indBoxStepTy_body (P : PPolyDesc) (Pa M v : Term) :
    subst0 v (.pi .one (allPoly P (rename (· + 1) Pa) (.box P (rename (· + 1) Pa))
        (rename (liftRen (· + 1)) M) (.var 0))
      (subst0 (.roll P (rename (· + 2) Pa) (.var 1)) (rename (liftRen (· + 2)) M))) =
    .pi .one (allPoly P Pa (.box P Pa) M v) (rename (· + 1) (subst0 (.roll P Pa v) M)) := by
  simp only [subst0, psubst]
  congr 1
  · exact subst0_allPoly_var0 P Pa (.box P Pa) M v
  · have h2 : psubst (liftSub (consSub v varSub)) (rename (· + 2) Pa) = rename (· + 1) Pa := by
      rw [psubst_rename, rename_eq_psubst]; exact psubst_ext Pa (fun _ => rfl)
    rw [psubst_psubst, psubst_rename, rename_psubst]
    apply psubst_ext; intro i
    cases i with
    | zero => simp [liftRen, consSub, psubst, liftSub, rename, h2]
    | succ i => simp [liftRen, consSub, psubst, liftSub, varSub, rename]

/-! ## Non-Dependent Functorial Map Typing (`mapPoly_typing`) -/

/-- Typing of the linear polynomial functorial map `mapPoly P Pa X Y f v : interpPoly P Pa Y`. -/
theorem mapPoly_typing {σ : Mode} {Γ : Ctx} {γ_f γ_v : Usage} {Pa X Y f v : Term} {l : Nat}
    (P : PPolyDesc)
    (hlen_f : γ_f.length = Γ.length)
    (hPa : HasZeroType Γ Pa (.univ l))
    (hX : HasZeroType Γ X (.univ l))
    (hY : HasZeroType Γ Y (.univ l))
    (hf : HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ_f) f
      (.pi .one X (rename (· + 1) Y)))
    (hv : HasQTypeM σ Γ γ_v v (interpPoly P Pa X)) :
    HasQTypeM σ Γ (addVec (scaleVec (Grade.mul σ.toGrade .omega) γ_f) γ_v)
      (mapPoly P Pa X Y f v) (interpPoly P Pa Y) := by
  induction P generalizing Γ γ_f γ_v Pa X Y f v with
  | void | unit | param =>
    have hlen_v := hasQTypeM_length hv
    have hz : SubUsageM σ (zeroVec γ_v.length) (scaleVec (Grade.mul σ.toGrade .omega) γ_f) := by
      rw [hlen_v, ← hlen_f]; exact zeroVec_subUsage_omegaM γ_f
    exact HasQTypeM.subUsageM hv (subUsageM_addVec_of_zero_left γ_v hz)
  | recVar =>
    have hv_m : HasQTypeM (σ.mul (Mode.ofGrade .one)) Γ γ_v v X := by cases σ <;> exact hv
    have happ := HasQTypeM.app hf hv_m
    have hsc : scaleVec (Grade.mul σ.toGrade .one) γ_v = γ_v := by
      cases σ
      · rw [zero_mode_usage hv]; simp [Mode.toGrade, Grade.mul]
      · simp [Mode.toGrade]
    rw [hsc, subst0_rename_one] at happ
    exact happ
  | sum P₁ P₂ ih₁ ih₂ =>
    dsimp only [mapPoly]
    let A₁ := interpPoly P₁ Pa X
    let A₂ := interpPoly P₂ Pa X
    let X₁ := rename (· + 1) X
    let Pa₁ := rename (· + 1) Pa
    let Y₁ := rename (· + 1) Y
    have hA₁ : HasZeroType Γ A₁ (.univ l) := interpPoly_wf_level P₁ hPa hX
    have hA₂ : HasZeroType Γ A₂ (.univ l) := interpPoly_wf_level P₂ hPa hX
    have hPY : HasZeroType Γ (interpPoly (.sum P₁ P₂) Pa Y) (.univ l) :=
      interpPoly_wf_level (.sum P₁ P₂) hPa hY
    have hC : HasZeroType (.sumTy A₁ A₂ :: Γ) (interpPoly (.sum P₁ P₂) Pa₁ Y₁) (.univ l) := by
      have hw := hasQTypeM_weaken0 (W := .sumTy A₁ A₂) hPY
      rwa [rename_interpPoly] at hw
    have hmap_vec : addVec (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: γ_f))
        (Grade.mul σ.toGrade .one :: zeroVec Γ.length) =
        Grade.mul σ.toGrade .one :: scaleVec (Grade.mul σ.toGrade .omega) γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 1; rw [← hlen_f, ← scaleVec_length (Grade.mul σ.toGrade .omega) γ_f]; exact addVec_zero
    have hf1 : ∀ W : Term, HasQTypeM σ (W :: Γ) (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: γ_f))
        (rename (· + 1) f) (.pi .one X₁ (rename (· + 1) Y₁)) := by
      intro W
      have hw := hasQTypeM_weaken0 (W := W) hf
      have hY_ren : rename (liftRen (· + 1)) (rename (· + 1) Y) = rename (· + 1) Y₁ := by
        rw [rename_rename, rename_rename]; exact rename_ext Y (fun _ => rfl)
      simpa [scaleVec, rename, Pa₁, X₁, Y₁, hY_ren] using hw
    -- Left branch
    have hx0L : HasQTypeM σ (A₁ :: Γ) (Grade.mul σ.toGrade .one :: zeroVec Γ.length)
        (.var 0) (interpPoly P₁ Pa₁ X₁) := by
      have hvar := HasQTypeM.var (σ := σ) (Γ := A₁ :: Γ) (i := 0) (A₀ := A₁) rfl (hasQTypeM_weaken0 hA₁)
      have huv : unitVec (Γ.length + 1) 0 σ.toGrade = Grade.mul σ.toGrade .one :: zeroVec Γ.length := by
        cases σ <;> rfl
      simpa [A₁, Pa₁, X₁, rename_interpPoly, huv] using hvar
    have hL := ih₁ (by simp [hlen_f]) (hasQTypeM_weaken0 hPa) (hasQTypeM_weaken0 hX) (hasQTypeM_weaken0 hY) (hf1 A₁) hx0L
    rw [hmap_vec] at hL
    have hL_in := HasQTypeM.inl (interpPoly_wf_level P₁ (hasQTypeM_weaken0 hPa) (hasQTypeM_weaken0 hY))
      (interpPoly_wf_level P₂ (hasQTypeM_weaken0 hPa) (hasQTypeM_weaken0 hY)) hL
    change HasQTypeM σ (A₁ :: Γ) _ _ (interpPoly (.sum P₁ P₂) Pa₁ Y₁) at hL_in
    have hL_mot : inlMotive A₁ A₂ (interpPoly (.sum P₁ P₂) Pa₁ Y₁) = interpPoly (.sum P₁ P₂) Pa₁ Y₁ := by
      have h := inlMotive_const A₁ A₂ (interpPoly (.sum P₁ P₂) Pa Y)
      rwa [rename_interpPoly] at h
    rw [← hL_mot] at hL_in
    -- Right branch
    have hx0R : HasQTypeM σ (A₂ :: Γ) (Grade.mul σ.toGrade .one :: zeroVec Γ.length)
        (.var 0) (interpPoly P₂ Pa₁ X₁) := by
      have hvar := HasQTypeM.var (σ := σ) (Γ := A₂ :: Γ) (i := 0) (A₀ := A₂) rfl (hasQTypeM_weaken0 hA₂)
      have huv : unitVec (Γ.length + 1) 0 σ.toGrade = Grade.mul σ.toGrade .one :: zeroVec Γ.length := by
        cases σ <;> rfl
      simpa [A₂, Pa₁, X₁, rename_interpPoly, huv] using hvar
    have hR := ih₂ (by simp [hlen_f]) (hasQTypeM_weaken0 hPa) (hasQTypeM_weaken0 hX) (hasQTypeM_weaken0 hY) (hf1 A₂) hx0R
    rw [hmap_vec] at hR
    have hR_in := HasQTypeM.inr (interpPoly_wf_level P₁ (hasQTypeM_weaken0 hPa) (hasQTypeM_weaken0 hY))
      (interpPoly_wf_level P₂ (hasQTypeM_weaken0 hPa) (hasQTypeM_weaken0 hY)) hR
    change HasQTypeM σ (A₂ :: Γ) _ _ (interpPoly (.sum P₁ P₂) Pa₁ Y₁) at hR_in
    have hR_mot : inrMotive A₁ A₂ (interpPoly (.sum P₁ P₂) Pa₁ Y₁) = interpPoly (.sum P₁ P₂) Pa₁ Y₁ := by
      have h := inrMotive_const A₁ A₂ (interpPoly (.sum P₁ P₂) Pa Y)
      rwa [rename_interpPoly] at h
    rw [← hR_mot] at hR_in
    have hcase := HasQTypeM.caseSum (by decide : Grade.one ≠ .zero) hA₁ hA₂ hC hv hL_in hR_in
    have hsub : subst0 v (interpPoly (.sum P₁ P₂) Pa₁ Y₁) = interpPoly (.sum P₁ P₂) Pa Y := by
      rw [← rename_interpPoly, subst0_rename_one]
    rw [hsub] at hcase
    have hsc : scaleVec (Grade.mul σ.toGrade .one) γ_v = γ_v := by
      cases σ
      · rw [zero_mode_usage hv]; simp [Mode.toGrade, Grade.mul]
      · simp [Mode.toGrade]
    rw [hsc, addVec_comm (by simp [hasQTypeM_length hv, hlen_f])] at hcase
    exact hcase
  | prod P₁ P₂ ih₁ ih₂ =>
    dsimp only [mapPoly]
    let A₁ := interpPoly P₁ Pa X
    let A₂ := interpPoly P₂ Pa X
    let X₂ := rename (· + 2) X
    let Pa₂ := rename (· + 2) Pa
    let Y₂ := rename (· + 2) Y
    have hA₁ : HasZeroType Γ A₁ (.univ l) := interpPoly_wf_level P₁ hPa hX
    have hA₂ : HasZeroType Γ A₂ (.univ l) := interpPoly_wf_level P₂ hPa hX
    have hPY : HasZeroType Γ (interpPoly (.prod P₁ P₂) Pa Y) (.univ l) :=
      interpPoly_wf_level (.prod P₁ P₂) hPa hY
    have hC : HasZeroType (.sigma .one A₁ (rename (· + 1) A₂) :: Γ)
        (interpPoly (.prod P₁ P₂) (rename (· + 1) Pa) (rename (· + 1) Y)) (.univ l) := by
      have hw := hasQTypeM_weaken0 (W := .sigma .one A₁ (rename (· + 1) A₂)) hPY
      have hren : rename (· + 1) (interpPoly (.prod P₁ P₂) Pa Y) =
          interpPoly (.prod P₁ P₂) (rename (· + 1) Pa) (rename (· + 1) Y) := rename_interpPoly _ _ _ _
      rw [hren] at hw; exact hw
    let Γ₂ := rename (· + 1) A₂ :: A₁ :: Γ
    have hPa₂ : HasZeroType Γ₂ Pa₂ (.univ l) := hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hPa
    have hX₂ : HasZeroType Γ₂ X₂ (.univ l) := hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hX
    have hY₂ : HasZeroType Γ₂ Y₂ (.univ l) := hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hY
    have hf2 : HasQTypeM σ Γ₂ (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: .zero :: γ_f))
        (rename (· + 2) f) (.pi .one X₂ (rename (· + 1) Y₂)) := by
      have hw := hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hf
      have hY_ren : rename (liftRen (· + 2)) (rename (· + 1) Y) = rename (· + 1) Y₂ := by
        rw [rename_rename, rename_rename]; exact rename_ext Y (fun _ => rfl)
      simpa [List.length_cons, List.length_nil, zeroVec, List.cons_append, List.nil_append,
        rename, scaleVec, Pa₂, X₂, Y₂, hY_ren] using hw
    have hv1 : HasQTypeM σ Γ₂ (.zero :: Grade.mul σ.toGrade .one :: zeroVec Γ.length)
        (.var 1) (interpPoly P₁ Pa₂ X₂) := by
      have hvar := HasQTypeM.var (σ := σ) (Γ := Γ₂) (i := 1) (A₀ := A₁) rfl
        (hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hA₁)
      have huv : unitVec Γ₂.length 1 σ.toGrade = .zero :: Grade.mul σ.toGrade .one :: zeroVec Γ.length := by
        cases σ <;> rfl
      simpa [A₁, Pa₂, X₂, rename_interpPoly, huv] using hvar
    have hv0 : HasQTypeM σ Γ₂ (Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length)
        (.var 0) (interpPoly P₂ Pa₂ X₂) := by
      have hA₂_sh : rename (· + 1) (rename (· + 1) A₂) = rename (· + 2) A₂ := by rw [rename_rename]
      have hwf0 : HasZeroType Γ₂ (rename (· + 1) (rename (· + 1) A₂)) (.univ l) := by
        rw [hA₂_sh]; exact hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hA₂
      have hvar := HasQTypeM.var (σ := σ) (Γ := Γ₂) (i := 0) (A₀ := rename (· + 1) A₂) rfl hwf0
      have huv : unitVec Γ₂.length 0 σ.toGrade = Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length := by
        cases σ <;> rfl
      rw [hA₂_sh, rename_interpPoly, huv] at hvar; exact hvar
    have hm1 := ih₁ (by simp [Γ₂, hlen_f]) hPa₂ hX₂ hY₂ hf2 hv1
    have hm2 := ih₂ (by simp [Γ₂, hlen_f]) hPa₂ hX₂ hY₂ hf2 hv0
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
    rw [hm1_vec] at hm1
    rw [hm2_vec] at hm2
    have hm1_m : HasQTypeM (σ.mul (Mode.ofGrade .one)) Γ₂
        (.zero :: Grade.mul σ.toGrade .one :: scaleVec (Grade.mul σ.toGrade .omega) γ_f)
        (mapPoly P₁ Pa₂ X₂ Y₂ (rename (· + 2) f) (.var 1)) (interpPoly P₁ Pa₂ Y₂) := by
      cases σ <;> exact hm1
    have hPair := HasQTypeM.pair (interpPoly_wf_level P₁ hPa₂ hY₂)
      (hasQTypeM_weaken0 (interpPoly_wf_level P₂ hPa₂ hY₂)) hm1_m
      (by rw [subst0_rename_one]; exact hm2)
    have hpair_vec : addVec (scaleVec (Grade.mul σ.toGrade .one)
        (.zero :: Grade.mul σ.toGrade .one :: scaleVec (Grade.mul σ.toGrade .omega) γ_f))
        (Grade.mul σ.toGrade .one :: .zero :: scaleVec (Grade.mul σ.toGrade .omega) γ_f) =
        Grade.mul σ.toGrade .one :: Grade.mul (Grade.mul σ.toGrade .one) .one ::
          scaleVec (Grade.mul σ.toGrade .omega) γ_f := by
      cases σ
      · simp [Mode.toGrade, Grade.mul, scaleVec, addVec, scaleVec_zero]
      · simp [Mode.toGrade, scaleVec, addVec, omega_addVec_idem]
    rw [hpair_vec] at hPair
    change HasQTypeM σ Γ₂ _ _ (interpPoly (.prod P₁ P₂) Pa₂ Y₂) at hPair
    have hP_mot : pairMotive .one A₁ (rename (· + 1) A₂)
        (interpPoly (.prod P₁ P₂) (rename (· + 1) Pa) (rename (· + 1) Y)) = interpPoly (.prod P₁ P₂) Pa₂ Y₂ := by
      have h := pairMotive_const .one A₁ (rename (· + 1) A₂) (interpPoly (.prod P₁ P₂) Pa Y)
      simpa [rename_interpPoly, Y₂] using h
    rw [← hP_mot] at hPair
    have hlet := HasQTypeM.letPair (by decide : Grade.one ≠ .zero) hA₁ (hasQTypeM_weaken0 hA₂)
      hC hv hPair
    have hsub : subst0 v (interpPoly (.prod P₁ P₂) (rename (· + 1) Pa) (rename (· + 1) Y)) = interpPoly (.prod P₁ P₂) Pa Y := by
      rw [← rename_interpPoly, subst0_rename_one]
    rw [hsub] at hlet
    have hsc : scaleVec (Grade.mul σ.toGrade .one) γ_v = γ_v := by
      cases σ
      · rw [zero_mode_usage hv]; simp [Mode.toGrade, Grade.mul]
      · simp [Mode.toGrade]
    rw [hsc, addVec_comm (by simp [hasQTypeM_length hv, hlen_f])] at hlet
    exact hlet

/-! ## Indexed Dependent Lifting Action Typing (`liftAllIPoly_typing`) -/

private theorem psubst_cons1_shift (t x : Term) :
    psubst (consSub t (fun i => .var (i + 1))) (rename (· + 1) x) = rename (· + 1) x := by
  rw [psubst_rename, rename_eq_psubst (· + 1) x]; exact psubst_ext x (fun _ => rfl)

private theorem psubst_cons2_shift (t x : Term) :
    psubst (consSub t (fun i => .var (i + 2))) (rename (· + 1) x) = rename (· + 2) x := by
  rw [psubst_rename, rename_eq_psubst (· + 2) x]; exact psubst_ext x (fun _ => rfl)

private theorem psubst_liftc1_shift (u x : Term) :
    psubst (liftSub (consSub u varSub)) (rename (· + 2) x) = rename (· + 1) x := by
  rw [psubst_rename, rename_eq_psubst]; exact psubst_ext x (fun _ => rfl)

private theorem psubst_liftc2_shift (u x : Term) :
    psubst (liftSub (liftSub (consSub u varSub))) (rename (· + 3) x) = rename (· + 2) x := by
  rw [psubst_rename, rename_eq_psubst]; exact psubst_ext x (fun _ => rfl)

private theorem subst0_shiftEnv_one (u : Term) (env : List Term) :
    (shiftEnv 1 env).map (psubst (consSub u varSub)) = env := by
  simp only [shiftEnv, List.map_map]
  conv => rhs; rw [← List.map_id env]
  apply List.map_congr_left; intro t _
  exact subst0_rename_one u t

private theorem psubst_lift2_rename2 (u M : Term) :
    psubst (liftSub (liftSub (consSub u varSub))) (rename (liftRen (liftRen (· + 1))) M) = M := by
  rw [psubst_rename]
  exact psubst_eq_id M (fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)

private theorem subst0_allIPoly_var0 (I : PPolyDesc) (D_root D : IPolyDesc) (Pa : Term) (env : List Term) (M v : Term) :
    subst0 v (allIPoly I D_root D (rename (· + 1) Pa) (shiftEnv 1 env) (rename (liftRen (liftRen (· + 1))) M) (.var 0)) =
      allIPoly I D_root D Pa env M v := by
  simp only [subst0, psubst_allIPoly, psubst, consSub, subst0_shiftEnv_one, psubst_lift2_rename2,
    psubst_cons_rename_one]

private theorem psubst_shiftEnv_cons1 (t : Term) (env : List Term) :
    (shiftEnv 1 env).map (psubst (consSub t (fun i => .var (i + 1)))) = shiftEnv 1 env := by
  simp only [shiftEnv, List.map_map]
  apply List.map_congr_left; intro x _
  dsimp only [Function.comp_def]
  rw [psubst_rename, rename_eq_psubst (· + 1) x]; exact psubst_ext x (fun _ => rfl)

private theorem psubst_shiftEnv_cons2 (t : Term) (env : List Term) :
    (shiftEnv 1 env).map (psubst (consSub t (fun i => .var (i + 2)))) = shiftEnv 2 env := by
  simp only [shiftEnv, List.map_map]
  apply List.map_congr_left; intro x _
  dsimp only [Function.comp_def]
  rw [psubst_rename, rename_eq_psubst (· + 2) x]; exact psubst_ext x (fun _ => rfl)

private theorem psubst_lift2_cons1 (t M : Term) :
    psubst (liftSub (liftSub (consSub t (fun i => .var (i + 1)))))
      (rename (liftRen (liftRen (· + 1))) M) = rename (liftRen (liftRen (· + 1))) M := by
  rw [psubst_rename, rename_eq_psubst]
  exact psubst_ext M (fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)

private theorem psubst_lift2_cons2 (t M : Term) :
    psubst (liftSub (liftSub (consSub t (fun i => .var (i + 2)))))
      (rename (liftRen (liftRen (· + 1))) M) = rename (liftRen (liftRen (· + 2))) M := by
  rw [psubst_rename, rename_eq_psubst]
  exact psubst_ext M (fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)

private theorem inlMotive_allIPoly (I : PPolyDesc) (D_root D₁ D₂ : IPolyDesc) (Pa : Term) (env : List Term) (M : Term) :
    inlMotive (interpIPoly I D_root D₁ Pa env) (interpIPoly I D_root D₂ Pa env)
      (allIPoly I D_root (.sum D₁ D₂) (rename (· + 1) Pa) (shiftEnv 1 env) (rename (liftRen (liftRen (· + 1))) M) (.var 0)) =
    allIPoly I D_root (.sum D₁ D₂) (rename (· + 1) Pa) (shiftEnv 1 env) (rename (liftRen (liftRen (· + 1))) M)
      (.inl (interpIPoly I D_root D₁ (rename (· + 1) Pa) (shiftEnv 1 env)) (interpIPoly I D_root D₂ (rename (· + 1) Pa) (shiftEnv 1 env)) (.var 0)) := by
  dsimp only [inlMotive]
  rw [psubst_allIPoly, psubst_shiftEnv_cons1, psubst_lift2_cons1, psubst_cons1_shift]
  simp only [psubst, consSub, rename_interpIPoly]; rfl

private theorem inrMotive_allIPoly (I : PPolyDesc) (D_root D₁ D₂ : IPolyDesc) (Pa : Term) (env : List Term) (M : Term) :
    inrMotive (interpIPoly I D_root D₁ Pa env) (interpIPoly I D_root D₂ Pa env)
      (allIPoly I D_root (.sum D₁ D₂) (rename (· + 1) Pa) (shiftEnv 1 env) (rename (liftRen (liftRen (· + 1))) M) (.var 0)) =
    allIPoly I D_root (.sum D₁ D₂) (rename (· + 1) Pa) (shiftEnv 1 env) (rename (liftRen (liftRen (· + 1))) M)
      (.inr (interpIPoly I D_root D₁ (rename (· + 1) Pa) (shiftEnv 1 env)) (interpIPoly I D_root D₂ (rename (· + 1) Pa) (shiftEnv 1 env)) (.var 0)) := by
  dsimp only [inrMotive]
  rw [psubst_allIPoly, psubst_shiftEnv_cons1, psubst_lift2_cons1, psubst_cons1_shift]
  simp only [psubst, consSub, rename_interpIPoly]; rfl

private theorem pairMotive_allIPoly_exists (I P_k : PPolyDesc) (D_root D : IPolyDesc)
    (Pa : Term) (env : List Term) (M : Term) :
    pairMotive .zero (.box P_k .unitTy) (interpIPoly I D_root D (rename (· + 1) Pa) (.var 0 :: shiftEnv 1 env))
      (allIPoly I D_root (.existsIdx P_k D) (rename (· + 1) Pa) (shiftEnv 1 env) (rename (liftRen (liftRen (· + 1))) M) (.var 0)) =
    allIPoly I D_root (.existsIdx P_k D) (rename (· + 2) Pa) (shiftEnv 2 env) (rename (liftRen (liftRen (· + 2))) M)
      (.pair .zero (.box P_k .unitTy) (interpIPoly I D_root D (rename (· + 1) (rename (· + 2) Pa)) (.var 0 :: shiftEnv 1 (shiftEnv 2 env)))
        (.var 1) (.var 0)) := by
  dsimp only [pairMotive]
  rw [psubst_allIPoly]
  have hB : rename (liftRen (· + 2)) (interpIPoly I D_root D (rename (· + 1) Pa) (.var 0 :: shiftEnv 1 env)) =
      interpIPoly I D_root D (rename (· + 1) (rename (· + 2) Pa)) (.var 0 :: shiftEnv 1 (shiftEnv 2 env)) := by
    have hl : (shiftEnv 1 env).map (rename (liftRen (· + 2))) = shiftEnv 1 (shiftEnv 2 env) := by
      simp only [shiftEnv, List.map_map]
      apply List.map_congr_left; intro t _; dsimp only [Function.comp_def]
      rw [rename_rename, rename_rename]; exact rename_ext t (fun i => by simp [liftRen])
    rw [rename_interpIPoly, rename_lift1_shift, List.map_cons, hl]; rfl
  simp only [psubst, consSub, psubst_shiftEnv_cons2, psubst_lift2_cons2, psubst_cons2_shift, rename, hB]

private theorem pairMotive_allIPoly_guard (I : PPolyDesc) (lhs rhs : PolyValExpr)
    (D_root D : IPolyDesc) (Pa : Term) (env : List Term) (M : Term) :
    pairMotive .zero (.eqTy (.box I .unitTy) (evalPolyValExpr env I lhs) (evalPolyValExpr env I rhs))
      (interpIPoly I D_root D (rename (· + 1) Pa) (shiftEnv 1 env))
      (allIPoly I D_root (.guardEq lhs rhs D) (rename (· + 1) Pa) (shiftEnv 1 env) (rename (liftRen (liftRen (· + 1))) M) (.var 0)) =
    allIPoly I D_root (.guardEq lhs rhs D) (rename (· + 2) Pa) (shiftEnv 2 env) (rename (liftRen (liftRen (· + 2))) M)
      (.pair .zero (.eqTy (.box I .unitTy) (evalPolyValExpr (shiftEnv 2 env) I lhs) (evalPolyValExpr (shiftEnv 2 env) I rhs))
        (interpIPoly I D_root D (rename (· + 1) (rename (· + 2) Pa)) (shiftEnv 1 (shiftEnv 2 env))) (.var 1) (.var 0)) := by
  dsimp only [pairMotive]
  rw [psubst_allIPoly, psubst_shiftEnv_cons2, psubst_lift2_cons2, psubst_cons2_shift]
  have hB : rename (liftRen (· + 2)) (interpIPoly I D_root D (rename (· + 1) Pa) (shiftEnv 1 env)) =
      interpIPoly I D_root D (rename (· + 1) (rename (· + 2) Pa)) (shiftEnv 1 (shiftEnv 2 env)) := by
    have hl : (shiftEnv 1 env).map (rename (liftRen (· + 2))) = shiftEnv 1 (shiftEnv 2 env) := by
      simp only [shiftEnv, List.map_map]
      apply List.map_congr_left; intro t _; dsimp only [Function.comp_def]
      rw [rename_rename, rename_rename]; exact rename_ext t (fun i => by simp [liftRen])
    rw [rename_interpIPoly, rename_lift1_shift, hl]
  simp only [psubst, consSub, rename, rename_evalPolyValExpr, hB]; rfl

private theorem pairMotive_allIPoly_prod (I : PPolyDesc) (D_root D₁ D₂ : IPolyDesc)
    (Pa : Term) (env : List Term) (M : Term) :
    pairMotive .one (interpIPoly I D_root D₁ Pa env) (rename (· + 1) (interpIPoly I D_root D₂ Pa env))
      (allIPoly I D_root (.prod D₁ D₂) (rename (· + 1) Pa) (shiftEnv 1 env) (rename (liftRen (liftRen (· + 1))) M) (.var 0)) =
    allIPoly I D_root (.prod D₁ D₂) (rename (· + 2) Pa) (shiftEnv 2 env) (rename (liftRen (liftRen (· + 2))) M)
      (.pair .one (interpIPoly I D_root D₁ (rename (· + 2) Pa) (shiftEnv 2 env))
        (rename (· + 1) (interpIPoly I D_root D₂ (rename (· + 2) Pa) (shiftEnv 2 env))) (.var 1) (.var 0)) := by
  dsimp only [pairMotive]
  rw [psubst_allIPoly]
  have hA2 : rename (liftRen (· + 2)) (rename (· + 1) (interpIPoly I D_root D₂ Pa env)) =
      rename (· + 1) (interpIPoly I D_root D₂ (rename (· + 2) Pa) (shiftEnv 2 env)) := by
    dsimp only [shiftEnv]
    rw [← rename_interpIPoly, rename_rename, rename_rename]
    exact rename_ext _ (fun _ => rfl)
  simp only [psubst, consSub, psubst_shiftEnv_cons2, psubst_lift2_cons2, psubst_cons2_shift]
  rw [hA2, rename_interpIPoly]; rfl

/-- Helper for shifting a `shiftEnv` under a lifted single substitution. -/
private theorem psubst_lift1_shiftEnv (u : Term) (env : List Term) :
    (shiftEnv 2 env).map (psubst (liftSub (consSub u varSub))) = shiftEnv 1 env := by
  simp only [shiftEnv, List.map_map]
  apply List.map_congr_left; intro t _; dsimp only [Function.comp_def]
  rw [psubst_rename, rename_eq_psubst]; exact psubst_ext t (fun _ => rfl)

private theorem psubst_lift2_shiftEnv (u : Term) (env : List Term) :
    (shiftEnv 3 env).map (psubst (liftSub (liftSub (consSub u varSub)))) = shiftEnv 2 env := by
  simp only [shiftEnv, List.map_map]
  apply List.map_congr_left; intro t _; dsimp only [Function.comp_def]
  rw [psubst_rename, rename_eq_psubst]; exact psubst_ext t (fun _ => rfl)

private theorem psubst_lift_M2 (u M : Term) :
    psubst (liftSub (liftSub (liftSub (consSub u varSub))))
      (rename (liftRen (liftRen (· + 2))) M) =
      rename (liftRen (liftRen (· + 1))) M := by
  rw [psubst_rename, rename_eq_psubst]
  exact psubst_ext M (fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)

private theorem psubst_lift2_M2 (u M : Term) :
    psubst (liftSub (liftSub (liftSub (liftSub (consSub u varSub)))))
      (rename (liftRen (liftRen (· + 3))) M) =
      rename (liftRen (liftRen (· + 2))) M := by
  rw [psubst_rename, rename_eq_psubst]
  exact psubst_ext M (fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)

/-- **Typing of Indexed Dependent Lifting (`liftAllIPoly_typing`)**:
Given an indexed dependent section `f : Π (i :^0 box I), Π (x :^1 ibox I D_root i), M` at
`ω`-scaled usage `scaleVec (σ * ω) γ_f` and `v : interpIPoly I D_root D env` at linear usage `γ_v`,
`liftAllIPoly I D_root D Pa env M f v` inhabits `allIPoly I D_root D Pa env M v` with exact usage
`addVec (scaleVec (σ * ω) γ_f) γ_v`. -/
theorem liftAllIPoly_typing {σ : Mode} {Γ : Ctx} {γ_f γ_v : Usage}
    {I : PPolyDesc} {D_root D : IPolyDesc} {envTy : List PPolyDesc} {env : List Term}
    {Pa M f v : Term} {l : Nat}
    (hlen_f : γ_f.length = Γ.length)
    (hwf_root : wfIPolyDesc I [I] D_root = true)
    (hwf : wfIPolyDesc I envTy D = true)
    (hPa : HasZeroType Γ Pa (.univ l))
    (henv : EnvTyped Γ envTy env)
    (hM : HasZeroType (.ibox I D_root (rename (· + 1) Pa) (.var 0) :: .box I .unitTy :: Γ) M (.univ l))
    (hf : HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ_f) f
      (.pi .zero (.box I .unitTy) (.pi .one (.ibox I D_root (rename (· + 1) Pa) (.var 0)) M)))
    (hv : HasQTypeM σ Γ γ_v v (interpIPoly I D_root D Pa env)) :
    HasQTypeM σ Γ (addVec (scaleVec (Grade.mul σ.toGrade .omega) γ_f) γ_v)
      (liftAllIPoly I D_root D Pa env M f v) (allIPoly I D_root D Pa env M v) := by
  induction D generalizing Γ γ_f γ_v envTy env Pa M f v with
  | void =>
    have hlen_v := hasQTypeM_length hv
    have hz : SubUsageM σ (zeroVec γ_v.length) (scaleVec (Grade.mul σ.toGrade .omega) γ_f) := by
      rw [hlen_v, ← hlen_f]; exact zeroVec_subUsage_omegaM γ_f
    exact HasQTypeM.subUsageM hv (subUsageM_addVec_of_zero_left γ_v hz)
  | unit =>
    dsimp only [liftAllIPoly]
    have hv0 : HasZeroType (.unitTy :: Γ) (.var 0) .unitTy :=
      HasZeroType.varAt rfl rfl HasQTypeM.unitTy
    have hC : HasZeroType (.unitTy :: Γ)
        (allIPoly I D_root .unit (rename (· + 1) Pa) (shiftEnv 1 env) (rename (liftRen (liftRen (· + 1))) M) (.var 0))
        (.univ l) :=
      allIPoly_wf hwf_root hwf (hasQTypeM_weaken0 hPa) (EnvTyped.weaken0 henv)
        (by simpa [HasZeroType, zeroVec, rename, liftRen, rename_lift1_shift] using
          hasQTypeM_weaken_under2 (W := .unitTy) hM) hv0
    have hEqWf : HasZeroType Γ (.eqTy .unitTy .star .star) (.univ 0) :=
      HasQTypeM.eqTy HasQTypeM.unitTy HasQTypeM.star HasQTypeM.star
    have hPair : HasQTypeM σ Γ (zeroVec Γ.length)
        (.pair .zero (.eqTy .unitTy .star .star) .unitTy (.refl .star) .star)
        (subst0 .star (allIPoly I D_root .unit (rename (· + 1) Pa) (shiftEnv 1 env)
          (rename (liftRen (liftRen (· + 1))) M) (.var 0))) := by
      have hp := HasQTypeM.pair (σ := σ) (q := .zero) hEqWf HasQTypeM.unitTy
        (HasQTypeM.refl HasQTypeM.unitTy HasQTypeM.star) HasQTypeM.star
      simpa [Mode.toGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, allIPoly, subst0, psubst,
        consSub] using hp
    have helim := HasQTypeM.unitElim hC hv hPair
    rw [subst0_allIPoly_var0] at helim
    have hlen_v := hasQTypeM_length hv
    have hadd0 : addVec γ_v (zeroVec Γ.length) = γ_v := by rw [← hlen_v]; exact addVec_zero
    rw [hadd0] at helim
    have hz : SubUsageM σ (zeroVec γ_v.length) (scaleVec (Grade.mul σ.toGrade .omega) γ_f) := by
      rw [hlen_v, ← hlen_f]; exact zeroVec_subUsage_omegaM γ_f
    exact HasQTypeM.subUsageM helim (subUsageM_addVec_of_zero_left γ_v hz)
  | constBox Q =>
    dsimp only [liftAllIPoly, allIPoly]
    have hv0 : HasZeroType Γ v (.box Q .unitTy) := demote_to_zero hv
    have hEqCod : HasZeroType (.box Q .unitTy :: Γ)
        (.sigma .zero (.eqTy (.box Q .unitTy) (.var 0) (rename (· + 1) v)) (.box Q .unitTy)) (.univ 0) := by
      have hx0 : HasZeroType (.box Q .unitTy :: Γ) (.var 0) (.box Q .unitTy) :=
        HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
      have hEq : HasZeroType (.box Q .unitTy :: Γ) (.eqTy (.box Q .unitTy) (.var 0) (rename (· + 1) v)) (.univ 0) :=
        HasQTypeM.eqTy (HasQTypeM.box HasQTypeM.unitTy) hx0 (hasQTypeM_weaken0 hv0)
      simpa [HasZeroType, uMax] using HasQTypeM.sigma hEq (HasQTypeM.box HasQTypeM.unitTy)
    have hEqWf : HasZeroType Γ (.eqTy (.box Q .unitTy) v v) (.univ 0) :=
      HasQTypeM.eqTy (HasQTypeM.box HasQTypeM.unitTy) hv0 hv0
    have hPair : HasQTypeM σ Γ γ_v
        (.pair .zero (.eqTy (.box Q .unitTy) v v) (.box Q .unitTy) (.refl v) v)
        (subst0 v (.sigma .zero (.eqTy (.box Q .unitTy) (.var 0) (rename (· + 1) v)) (.box Q .unitTy))) := by
      have hp := HasQTypeM.pair (σ := σ) (q := .zero) hEqWf (HasQTypeM.box HasQTypeM.unitTy)
        (HasQTypeM.refl (HasQTypeM.box HasQTypeM.unitTy) hv0) hv
      have hlen_v := hasQTypeM_length hv
      have hadd0 : addVec (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec Γ.length)) γ_v = γ_v := by
        simp only [Grade.mul_zero, scaleVec_zero, zeroVec_length]; rw [← hlen_v]; exact zero_addVec
      rw [hadd0] at hp
      have hsub : subst0 v (.sigma .zero (.eqTy (.box Q .unitTy) (.var 0) (rename (· + 1) v)) (.box Q .unitTy)) =
          .sigma .zero (.eqTy (.box Q .unitTy) v v) (.box Q .unitTy) := by
        simp only [subst0, psubst, consSub]; rw [← subst0, subst0_rename_one]
      rwa [hsub]
    have his := HasQTypeM.isectIntro (HasQTypeM.box HasQTypeM.unitTy) hEqCod hv hPair (RConv.refl _)
    have hlen_v := hasQTypeM_length hv
    have hz : SubUsageM σ (zeroVec γ_v.length) (scaleVec (Grade.mul σ.toGrade .omega) γ_f) := by
      rw [hlen_v, ← hlen_f]; exact zeroVec_subUsage_omegaM γ_f
    exact HasQTypeM.subUsageM his (subUsageM_addVec_of_zero_left γ_v hz)
  | param =>
    dsimp only [liftAllIPoly, allIPoly]
    have hv0 : HasZeroType Γ v Pa := demote_to_zero hv
    have hPa₁ : HasZeroType (Pa :: Γ) (rename (· + 1) Pa) (.univ l) := hasQTypeM_weaken0 hPa
    have hEqCod : HasZeroType (Pa :: Γ)
        (.sigma .zero (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v)) (rename (· + 2) Pa))
        (.univ l) := by
      have hx0 : HasZeroType (Pa :: Γ) (.var 0) (rename (· + 1) Pa) :=
        HasZeroType.varAt rfl rfl hPa₁
      have hEq : HasZeroType (Pa :: Γ)
          (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v)) (.univ l) :=
        HasQTypeM.eqTy hPa₁ hx0 (hasQTypeM_weaken0 hv0)
      have hPa₂ : HasZeroType (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v) :: Pa :: Γ)
          (rename (· + 2) Pa) (.univ l) :=
        hasQTypeM_weaken_prefix [.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v), Pa] hPa
      simpa [HasZeroType, uMax] using HasQTypeM.sigma hEq hPa₂
    have hEqWf : HasZeroType Γ (.eqTy Pa v v) (.univ l) := HasQTypeM.eqTy hPa hv0 hv0
    have hPa₁' : HasZeroType (.eqTy Pa v v :: Γ) (rename (· + 1) Pa) (.univ l) :=
      hasQTypeM_weaken0 hPa
    have hPair : HasQTypeM σ Γ γ_v
        (.pair .zero (.eqTy Pa v v) (rename (· + 1) Pa) (.refl v) v)
        (subst0 v (.sigma .zero (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v))
          (rename (· + 2) Pa))) := by
      have hv' : HasQTypeM σ Γ γ_v v (subst0 (.refl v) (rename (· + 1) Pa)) := by
        rw [subst0_rename_one]; exact hv
      have hp := HasQTypeM.pair (σ := σ) (q := .zero) hEqWf hPa₁' (HasQTypeM.refl hPa hv0) hv'
      have hlen_v := hasQTypeM_length hv
      have hadd0 : addVec (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec Γ.length)) γ_v = γ_v := by
        simp only [Grade.mul_zero, scaleVec_zero, zeroVec_length]; rw [← hlen_v]; exact zero_addVec
      rw [hadd0] at hp
      have h2 : psubst (liftSub (consSub v varSub)) (rename (· + 2) Pa) = rename (· + 1) Pa := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext Pa (fun _ => rfl)
      have hsub : subst0 v (.sigma .zero (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v))
          (rename (· + 2) Pa)) = .sigma .zero (.eqTy Pa v v) (rename (· + 1) Pa) := by
        show Term.sigma .zero (.eqTy (subst0 v (rename (· + 1) Pa)) v (subst0 v (rename (· + 1) v)))
          (psubst (liftSub (consSub v varSub)) (rename (· + 2) Pa)) = _
        rw [subst0_rename_one, subst0_rename_one, h2]
      rwa [hsub]
    have his := HasQTypeM.isectIntro hPa hEqCod hv hPair (RConv.refl _)
    have hlen_v := hasQTypeM_length hv
    have hz : SubUsageM σ (zeroVec γ_v.length) (scaleVec (Grade.mul σ.toGrade .omega) γ_f) := by
      rw [hlen_v, ← hlen_f]; exact zeroVec_subUsage_omegaM γ_f
    exact HasQTypeM.subUsageM his (subUsageM_addVec_of_zero_left γ_v hz)
  | recVar idx =>
    dsimp only [liftAllIPoly, allIPoly]
    have hi : HasZeroType Γ (evalPolyValExpr env I idx) (.box I .unitTy) := checkPolyBox_sound henv hwf
    have hf0 := HasQTypeM.app hf (hasZero_to_mulZero hi)
    have hsc0 : addVec (scaleVec (Grade.mul σ.toGrade .omega) γ_f)
        (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec Γ.length)) =
        scaleVec (Grade.mul σ.toGrade .omega) γ_f := by
      simp only [Grade.mul_zero, scaleVec_zero, zeroVec_length]
      rw [← hlen_f, ← scaleVec_length (Grade.mul σ.toGrade .omega) γ_f]; exact addVec_zero
    rw [hsc0] at hf0
    have hty0 : subst0 (evalPolyValExpr env I idx) (.pi .one (.ibox I D_root (rename (· + 1) Pa) (.var 0)) M) =
        .pi .one (.ibox I D_root Pa (evalPolyValExpr env I idx))
          (substAt 1 (evalPolyValExpr env I idx) M) := by
      have hP : psubst (consSub (evalPolyValExpr env I idx) varSub) (rename (· + 1) Pa) = Pa :=
        psubst_cons_rename_one _ _
      simp only [subst0, psubst, consSub, substAt, hP]
      congr 1; apply psubst_ext; intro j
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          dsimp only [liftSub, consSub, varSub, substAtSub, rename]
          rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega)]
          rfl
    rw [hty0] at hf0
    have hv_m : HasQTypeM (σ.mul (Mode.ofGrade .one)) Γ γ_v v (interpIPoly I D_root (.recVar idx) Pa env) := by
      cases σ <;> exact hv
    have happ := HasQTypeM.app hf0 hv_m
    have hsc : scaleVec (Grade.mul σ.toGrade .one) γ_v = γ_v := by
      cases σ
      · rw [zero_mode_usage hv]; simp [Mode.toGrade, Grade.mul]
      · simp [Mode.toGrade]
    rw [hsc, subst0_substAt1_eq_subst2] at happ
    exact happ
  | existsIdx P_k D ih =>
    dsimp only [liftAllIPoly]
    let B_ty := interpIPoly I D_root D (rename (· + 1) Pa) (.var 0 :: shiftEnv 1 env)
    let M₁ := rename (liftRen (liftRen (· + 1))) M
    let M₂ := rename (liftRen (liftRen (· + 2))) M
    let env₂ := shiftEnv 2 env
    let Pa₂ := rename (· + 2) Pa
    let B_ty₂ := interpIPoly I D_root D (rename (· + 1) Pa₂) (.var 0 :: shiftEnv 1 env₂)
    let Sig₂ := Term.sigma .zero (.box P_k .unitTy) B_ty₂
    let vP := Term.pair .zero (.box P_k .unitTy) B_ty₂ (.var 1) (.var 0)
    have hB : HasZeroType (.box P_k .unitTy :: Γ) B_ty (.univ l) :=
      interpIPoly_wf_level hwf_root hwf
        (hasQTypeM_weaken0 hPa) (EnvTyped.cons (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)) (EnvTyped.weaken0 henv))
    have hSig : HasZeroType Γ (.sigma .zero (.box P_k .unitTy) B_ty) (.univ l) := by
      simpa [uMax] using HasQTypeM.sigma (HasQTypeM.box HasQTypeM.unitTy) hB
    have hC : HasZeroType (.sigma .zero (.box P_k .unitTy) B_ty :: Γ)
        (allIPoly I D_root (.existsIdx P_k D) (rename (· + 1) Pa) (shiftEnv 1 env) M₁ (.var 0)) (.univ l) := by
      have hv0 : HasZeroType (.sigma .zero (.box P_k .unitTy) B_ty :: Γ) (.var 0)
          (interpIPoly I D_root (.existsIdx P_k D) (rename (· + 1) Pa) (shiftEnv 1 env)) := by
        have hvar := HasQTypeM.var (σ := .zero) (Γ := .sigma .zero (.box P_k .unitTy) B_ty :: Γ) (i := 0)
          (A₀ := .sigma .zero (.box P_k .unitTy) B_ty) rfl (hasQTypeM_weaken0 hSig)
        have hren : rename (· + 1) (.sigma .zero (.box P_k .unitTy) B_ty) =
            interpIPoly I D_root (.existsIdx P_k D) (rename (· + 1) Pa) (shiftEnv 1 env) := by
          have hl : (shiftEnv 1 env).map (rename (liftRen (· + 1))) = shiftEnv 1 (shiftEnv 1 env) := by
            simp only [shiftEnv, List.map_map]
            apply List.map_congr_left; intro t _; dsimp only [Function.comp_def]
            rw [rename_rename, rename_rename]; exact rename_ext t (fun i => by simp [liftRen])
          dsimp only [interpIPoly, B_ty, rename]; congr 1
          rw [rename_interpIPoly, rename_lift1_shift, List.map_cons, hl]; rfl
        simpa [HasZeroType, Mode.toGrade, unitVec_zero_eq_zeroVec, hren] using hvar
      exact allIPoly_wf hwf_root hwf (hasQTypeM_weaken0 hPa) (EnvTyped.weaken0 henv)
        (by simpa [HasZeroType, M₁, zeroVec, rename, liftRen, rename_lift1_shift] using
          hasQTypeM_weaken_under2 (W := .sigma .zero (.box P_k .unitTy) B_ty) hM) hv0
    let Γ₂ := B_ty :: .box P_k .unitTy :: Γ
    have hM₂ : HasZeroType (.ibox I D_root (rename (· + 1) Pa₂) (.var 0) :: .box I .unitTy :: Γ₂) M₂ (.univ l) := by
      simpa [HasZeroType, Γ₂, M₂, zeroVec, rename, liftRen, rename_lift1_shift] using
        hasQTypeM_weaken_under2_prefix [B_ty, .box P_k .unitTy] hM
    have hv1_zero : HasZeroType Γ₂ (.var 1) (.box P_k .unitTy) :=
      HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
    have henv₂ : EnvTyped Γ₂ envTy env₂ := EnvTyped.weaken_prefix [B_ty, .box P_k .unitTy] henv
    have hPa₂ : HasZeroType Γ₂ Pa₂ (.univ l) := hasQTypeM_weaken_prefix [B_ty, .box P_k .unitTy] hPa
    have hB₂_wf : HasZeroType (.box P_k .unitTy :: Γ₂) B_ty₂ (.univ l) :=
      interpIPoly_wf_level hwf_root hwf
        (hasQTypeM_weaken0 hPa₂) (EnvTyped.cons (HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)) (EnvTyped.weaken0 henv₂))
    have hSig₂_wf : HasZeroType Γ₂ Sig₂ (.univ l) := by
      simpa [Sig₂, uMax] using HasQTypeM.sigma (HasQTypeM.box HasQTypeM.unitTy) hB₂_wf
    have hB_ren1 : rename (· + 1) B_ty = interpIPoly I D_root D Pa₂ (.var 1 :: env₂) := by
      have hl : (shiftEnv 1 env).map (rename (· + 1)) = shiftEnv 2 env := by
        simp only [shiftEnv, List.map_map]
        apply List.map_congr_left; intro t _; dsimp only [Function.comp_def]; rw [rename_rename]
      dsimp only [B_ty]; rw [rename_interpIPoly, rename_rename, List.map_cons, hl]; rfl
    have hv0_one : HasQTypeM σ Γ₂ (Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length)
        (.var 0) (interpIPoly I D_root D Pa₂ (.var 1 :: env₂)) := by
      have hvar := HasQTypeM.var (σ := σ) (Γ := Γ₂) (i := 0) (A₀ := B_ty) rfl (hasQTypeM_weaken0 hB)
      have huv : unitVec Γ₂.length 0 σ.toGrade = Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length := by
        cases σ <;> rfl
      rw [hB_ren1, huv] at hvar; exact hvar
    have hv0_zero : HasZeroType Γ₂ (.var 0) (interpIPoly I D_root D Pa₂ (.var 1 :: env₂)) :=
      demote_to_zero hv0_one
    have hB₂_sub : subst0 (.var 1) B_ty₂ = interpIPoly I D_root D Pa₂ (.var 1 :: env₂) := by
      dsimp only [B_ty₂]; rw [subst0, psubst_interpIPoly]
      simp only [List.map_cons, subst0_shiftEnv_one, psubst_cons_rename_one]; rfl
    have hvP_ty : HasZeroType Γ₂ vP Sig₂ := by
      have hp := HasQTypeM.pair (σ := .zero) (q := .zero) (HasQTypeM.box HasQTypeM.unitTy) hB₂_wf hv1_zero
        (hB₂_sub.symm ▸ hv0_zero)
      simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero, addVec_zeroVec] using hp
    have hAllP_wf := allIPoly_wf hwf_root hwf hPa₂ henv₂ hM₂ hvP_ty
    obtain ⟨_, _, hPk_wf, hCod1_wf⟩ := sigma_type_inv hAllP_wf
    have hSub1_eq : subst0 (.var 1)
        (.sigma .zero B_ty₂
          (.sigma .zero
            (.eqTy (rename (· + 2) Sig₂)
              (.pair .zero (.box P_k .unitTy) (rename (liftRen (· + 2)) B_ty₂) (.var 1) (.var 0))
              (rename (· + 2) vP))
            (allIPoly I D_root D (rename (· + 3) Pa₂) (.var 2 :: shiftEnv 3 env₂) (rename (liftRen (liftRen (· + 3))) M₂) (.var 1)))) =
        .sigma .zero (interpIPoly I D_root D Pa₂ (.var 1 :: env₂))
          (.sigma .zero
            (.eqTy (rename (· + 1) Sig₂)
              (.pair .zero (.box P_k .unitTy) (rename (liftRen (· + 1)) B_ty₂) (.var 2) (.var 0))
              (rename (· + 1) vP))
            (allIPoly I D_root D (rename (· + 2) Pa₂) (.var 3 :: shiftEnv 2 env₂) (rename (liftRen (liftRen (· + 2))) M₂) (.var 1))) := by
      have hSig_s : psubst (liftSub (consSub (.var 1) varSub)) (rename (· + 2) Sig₂) = rename (· + 1) Sig₂ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext Sig₂ (fun _ => rfl)
      have hB_s : psubst (liftSub (liftSub (consSub (.var 1) varSub))) (rename (liftRen (· + 2)) B_ty₂) =
          rename (liftRen (· + 1)) B_ty₂ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext B_ty₂ (fun | 0 => rfl | _ + 1 => rfl)
      have hvP_s : psubst (liftSub (consSub (.var 1) varSub)) (rename (· + 2) vP) = rename (· + 1) vP := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext vP (fun _ => rfl)
      simp only [subst0, psubst, psubst_allIPoly, List.map_cons, consSub, liftSub, rename,
        hSig_s, hB_s, hvP_s, psubst_lift2_shiftEnv (.var 1) env₂, psubst_liftc2_shift (.var 1) Pa₂, psubst_lift2_M2 (.var 1) M₂]
      rw [← subst0, hB₂_sub]
    have hSub1_wf := hSub1_eq ▸ qtt_type_subst_zero hCod1_wf hv1_zero
    obtain ⟨_, _, hB1_wf, hCod2_wf⟩ := sigma_type_inv hSub1_wf
    have hSub2_eq : subst0 (.var 0)
        (.sigma .zero
          (.eqTy (rename (· + 1) Sig₂)
            (.pair .zero (.box P_k .unitTy) (rename (liftRen (· + 1)) B_ty₂) (.var 2) (.var 0))
            (rename (· + 1) vP))
          (allIPoly I D_root D (rename (· + 2) Pa₂) (.var 3 :: shiftEnv 2 env₂) (rename (liftRen (liftRen (· + 2))) M₂) (.var 1))) =
        .sigma .zero (.eqTy Sig₂ vP vP)
          (allIPoly I D_root D (rename (· + 1) Pa₂) (.var 2 :: shiftEnv 1 env₂) (rename (liftRen (liftRen (· + 1))) M₂) (.var 1)) := by
      have hB_s : psubst (liftSub (consSub (.var 0) varSub)) (rename (liftRen (· + 1)) B_ty₂) = B_ty₂ := by
        rw [psubst_rename]; exact psubst_eq_id B_ty₂ (fun | 0 => rfl | _ + 1 => rfl)
      simp only [subst0, psubst, psubst_allIPoly, List.map_cons, consSub, liftSub, rename, varSub,
        hB_s, psubst_lift1_shiftEnv (.var 0) env₂, psubst_liftc1_shift (.var 0) Pa₂, psubst_lift_M2 (.var 0) M₂]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one]
    have hSub2_wf := hSub2_eq ▸ qtt_type_subst_zero hCod2_wf hv0_zero
    obtain ⟨_, _, hEqP_wf, hCod3_wf⟩ := sigma_type_inv hSub2_wf
    have hSub3_eq : subst0 (.refl vP)
        (allIPoly I D_root D (rename (· + 1) Pa₂) (.var 2 :: shiftEnv 1 env₂) (rename (liftRen (liftRen (· + 1))) M₂) (.var 1)) =
        allIPoly I D_root D Pa₂ (.var 1 :: env₂) M₂ (.var 0) := by
      simp only [subst0, psubst_allIPoly, List.map_cons, psubst, consSub, varSub,
        subst0_shiftEnv_one, psubst_lift2_rename2, psubst_cons_rename_one]
    have hf2 : HasQTypeM σ Γ₂ (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: .zero :: γ_f))
        (rename (· + 2) f) (.pi .zero (.box I .unitTy) (.pi .one (.ibox I D_root (rename (· + 1) Pa₂) (.var 0)) M₂)) := by
      have hw := hasQTypeM_weaken_prefix [B_ty, .box P_k .unitTy] hf
      simpa [List.length_cons, List.length_nil, zeroVec, List.cons_append, List.nil_append,
        rename, liftRen, scaleVec, M₂, Pa₂, rename_lift1_shift] using hw
    have hlift := ih (by simp [Γ₂, hlen_f]) hwf hPa₂ (EnvTyped.cons hv1_zero henv₂) hM₂ hf2 hv0_one
    have hm_vec : addVec (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: .zero :: γ_f))
        (Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length) =
        Grade.mul σ.toGrade .one :: .zero :: scaleVec (Grade.mul σ.toGrade .omega) γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 2; rw [← hlen_f, ← scaleVec_length (Grade.mul σ.toGrade .omega) γ_f]; exact addVec_zero
    rw [hm_vec] at hlift
    have hP3 := HasQTypeM.pair (σ := σ) (q := .zero) hEqP_wf hCod3_wf
      (HasQTypeM.refl hSig₂_wf hvP_ty) (hSub3_eq.symm ▸ hlift)
    have hP2 := HasQTypeM.pair (σ := σ) (q := .zero) hB1_wf hCod2_wf
      (hasZero_to_mulZero hv0_zero) (hSub2_eq.symm ▸ hP3)
    have hP1 := HasQTypeM.pair (σ := σ) (q := .zero) hPk_wf hCod1_wf
      (hasZero_to_mulZero hv1_zero) (hSub1_eq.symm ▸ hP2)
    have hP_vec : addVec (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec Γ₂.length))
        (addVec (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec Γ₂.length))
          (addVec (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec Γ₂.length))
            (Grade.mul σ.toGrade .one :: .zero :: scaleVec (Grade.mul σ.toGrade .omega) γ_f))) =
        Grade.mul σ.toGrade .one :: Grade.mul (Grade.mul σ.toGrade .one) .zero ::
          scaleVec (Grade.mul σ.toGrade .omega) γ_f := by
      simp only [Grade.mul_zero, scaleVec_zero, zeroVec_length, Γ₂, List.length_cons]
      have hlen_r : (Grade.mul σ.toGrade .one :: .zero ::
          scaleVec (Grade.mul σ.toGrade .omega) γ_f).length = Γ.length + 1 + 1 := by simp [hlen_f]
      rw [← hlen_r, zero_addVec, zero_addVec, zero_addVec]
    rw [hP_vec] at hP1
    change HasQTypeM σ Γ₂ _ _ (allIPoly I D_root (.existsIdx P_k D) Pa₂ env₂ M₂ vP) at hP1
    rw [← pairMotive_allIPoly_exists] at hP1
    have hlet := HasQTypeM.letPair (by decide : Grade.one ≠ .zero) (HasQTypeM.box HasQTypeM.unitTy) hB hC hv hP1
    rw [subst0_allIPoly_var0] at hlet
    have hsc : scaleVec (Grade.mul σ.toGrade .one) γ_v = γ_v := by
      cases σ
      · rw [zero_mode_usage hv]; simp [Mode.toGrade, Grade.mul]
      · simp [Mode.toGrade]
    rw [hsc, addVec_comm (by simp [hasQTypeM_length hv, hlen_f])] at hlet
    exact hlet
  | guardEq lhs rhs D ih =>
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    rcases hwf with ⟨⟨hl, hr⟩, hD⟩
    dsimp only [liftAllIPoly]
    let Eq_ty := Term.eqTy (.box I .unitTy) (evalPolyValExpr env I lhs) (evalPolyValExpr env I rhs)
    let B_ty := interpIPoly I D_root D (rename (· + 1) Pa) (shiftEnv 1 env)
    let M₁ := rename (liftRen (liftRen (· + 1))) M
    let M₂ := rename (liftRen (liftRen (· + 2))) M
    let env₂ := shiftEnv 2 env
    let Pa₂ := rename (· + 2) Pa
    let Eq_ty₂ := Term.eqTy (.box I .unitTy) (evalPolyValExpr env₂ I lhs) (evalPolyValExpr env₂ I rhs)
    let B_ty₂ := interpIPoly I D_root D (rename (· + 1) Pa₂) (shiftEnv 1 env₂)
    let Sig₂ := Term.sigma .zero Eq_ty₂ B_ty₂
    let vP := Term.pair .zero Eq_ty₂ B_ty₂ (.var 1) (.var 0)
    have hEq_ty : HasZeroType Γ Eq_ty (.univ 0) :=
      HasQTypeM.eqTy (HasQTypeM.box HasQTypeM.unitTy) (checkPolyBox_sound henv hl) (checkPolyBox_sound henv hr)
    have hB : HasZeroType (Eq_ty :: Γ) B_ty (.univ l) :=
      interpIPoly_wf_level hwf_root hD (hasQTypeM_weaken0 hPa) (EnvTyped.weaken0 henv)
    have hSig : HasZeroType Γ (.sigma .zero Eq_ty B_ty) (.univ l) := by
      simpa [uMax] using HasQTypeM.sigma hEq_ty hB
    have hC : HasZeroType (.sigma .zero Eq_ty B_ty :: Γ)
        (allIPoly I D_root (.guardEq lhs rhs D) (rename (· + 1) Pa) (shiftEnv 1 env) M₁ (.var 0)) (.univ l) := by
      have hv0 : HasZeroType (.sigma .zero Eq_ty B_ty :: Γ) (.var 0)
          (interpIPoly I D_root (.guardEq lhs rhs D) (rename (· + 1) Pa) (shiftEnv 1 env)) := by
        have hvar := HasQTypeM.var (σ := .zero) (Γ := .sigma .zero Eq_ty B_ty :: Γ) (i := 0)
          (A₀ := .sigma .zero Eq_ty B_ty) rfl (hasQTypeM_weaken0 hSig)
        have hren : rename (· + 1) (.sigma .zero Eq_ty B_ty) =
            interpIPoly I D_root (.guardEq lhs rhs D) (rename (· + 1) Pa) (shiftEnv 1 env) := by
          have hl : (shiftEnv 1 env).map (rename (liftRen (· + 1))) = shiftEnv 1 (shiftEnv 1 env) := by
            simp only [shiftEnv, List.map_map]
            apply List.map_congr_left; intro t _; dsimp only [Function.comp_def]
            rw [rename_rename, rename_rename]; exact rename_ext t (fun i => by simp [liftRen])
          dsimp only [interpIPoly, Eq_ty, B_ty, rename]
          rw [rename_evalPolyValExpr, rename_evalPolyValExpr, rename_interpIPoly, rename_lift1_shift, hl]
          rfl
        simpa [HasZeroType, Mode.toGrade, unitVec_zero_eq_zeroVec, hren] using hvar
      exact allIPoly_wf hwf_root (by simp [wfIPolyDesc, hl, hr, hD]) (hasQTypeM_weaken0 hPa) (EnvTyped.weaken0 henv)
        (by simpa [HasZeroType, M₁, zeroVec, rename, liftRen, rename_lift1_shift] using
          hasQTypeM_weaken_under2 (W := .sigma .zero Eq_ty B_ty) hM) hv0
    let Γ₂ := B_ty :: Eq_ty :: Γ
    have hM₂ : HasZeroType (.ibox I D_root (rename (· + 1) Pa₂) (.var 0) :: .box I .unitTy :: Γ₂) M₂ (.univ l) := by
      simpa [HasZeroType, Γ₂, M₂, zeroVec, rename, liftRen, rename_lift1_shift] using
        hasQTypeM_weaken_under2_prefix [B_ty, Eq_ty] hM
    have henv₂ : EnvTyped Γ₂ envTy env₂ := EnvTyped.weaken_prefix [B_ty, Eq_ty] henv
    have hPa₂ : HasZeroType Γ₂ Pa₂ (.univ l) := hasQTypeM_weaken_prefix [B_ty, Eq_ty] hPa
    have hEq_ty₂_eq : rename (· + 2) Eq_ty = Eq_ty₂ := by
      dsimp only [Eq_ty, Eq_ty₂, rename]; rw [rename_evalPolyValExpr, rename_evalPolyValExpr]; rfl
    have hEq_ty₂ : HasZeroType Γ₂ Eq_ty₂ (.univ 0) :=
      hEq_ty₂_eq ▸ hasQTypeM_weaken_prefix [B_ty, Eq_ty] hEq_ty
    have hv1_zero : HasZeroType Γ₂ (.var 1) Eq_ty₂ :=
      HasZeroType.varAt rfl hEq_ty₂_eq hEq_ty₂
    have hB₂_wf : HasZeroType (Eq_ty₂ :: Γ₂) B_ty₂ (.univ l) :=
      interpIPoly_wf_level hwf_root hD (hasQTypeM_weaken0 hPa₂) (EnvTyped.weaken0 henv₂)
    have hSig₂_wf : HasZeroType Γ₂ Sig₂ (.univ l) := by
      simpa [Sig₂, uMax] using HasQTypeM.sigma hEq_ty₂ hB₂_wf
    have hB_ren1 : rename (· + 1) B_ty = interpIPoly I D_root D Pa₂ env₂ := by
      have hl : (shiftEnv 1 env).map (rename (· + 1)) = shiftEnv 2 env := by
        simp only [shiftEnv, List.map_map]
        apply List.map_congr_left; intro t _; dsimp only [Function.comp_def]; rw [rename_rename]
      dsimp only [B_ty]; rw [rename_interpIPoly, rename_rename, hl]
    have hv0_one : HasQTypeM σ Γ₂ (Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length)
        (.var 0) (interpIPoly I D_root D Pa₂ env₂) := by
      have hvar := HasQTypeM.var (σ := σ) (Γ := Γ₂) (i := 0) (A₀ := B_ty) rfl (hasQTypeM_weaken0 hB)
      have huv : unitVec Γ₂.length 0 σ.toGrade = Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length := by
        cases σ <;> rfl
      rw [hB_ren1, huv] at hvar; exact hvar
    have hv0_zero : HasZeroType Γ₂ (.var 0) (interpIPoly I D_root D Pa₂ env₂) := demote_to_zero hv0_one
    have hB₂_sub : subst0 (.var 1) B_ty₂ = interpIPoly I D_root D Pa₂ env₂ := by
      dsimp only [B_ty₂]; rw [subst0, psubst_interpIPoly, subst0_shiftEnv_one, psubst_cons_rename_one]
    have hvP_ty : HasZeroType Γ₂ vP Sig₂ := by
      have hp := HasQTypeM.pair (σ := .zero) (q := .zero) hEq_ty₂ hB₂_wf hv1_zero
        (hB₂_sub.symm ▸ hv0_zero)
      simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero, addVec_zeroVec] using hp
    have hAllP_wf := allIPoly_wf (D := .guardEq lhs rhs D) hwf_root (by simp [wfIPolyDesc, hl, hr, hD]) hPa₂ henv₂ hM₂ hvP_ty
    obtain ⟨_, _, hEq2_wf, hCod1_wf⟩ := sigma_type_inv hAllP_wf
    have hSub1_eq : subst0 (.var 1)
        (.sigma .zero B_ty₂
          (.sigma .zero
            (.eqTy (rename (· + 2) Sig₂)
              (.pair .zero (rename (· + 2) Eq_ty₂) (rename (liftRen (· + 2)) B_ty₂) (.var 1) (.var 0))
              (rename (· + 2) vP))
            (allIPoly I D_root D (rename (· + 3) Pa₂) (shiftEnv 3 env₂) (rename (liftRen (liftRen (· + 3))) M₂) (.var 1)))) =
        .sigma .zero (interpIPoly I D_root D Pa₂ env₂)
          (.sigma .zero
            (.eqTy (rename (· + 1) Sig₂)
              (.pair .zero (rename (· + 1) Eq_ty₂) (rename (liftRen (· + 1)) B_ty₂) (.var 2) (.var 0))
              (rename (· + 1) vP))
            (allIPoly I D_root D (rename (· + 2) Pa₂) (shiftEnv 2 env₂) (rename (liftRen (liftRen (· + 2))) M₂) (.var 1))) := by
      have hSig_s : psubst (liftSub (consSub (.var 1) varSub)) (rename (· + 2) Sig₂) = rename (· + 1) Sig₂ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext Sig₂ (fun _ => rfl)
      have hEq_s : psubst (liftSub (consSub (.var 1) varSub)) (rename (· + 2) Eq_ty₂) = rename (· + 1) Eq_ty₂ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext Eq_ty₂ (fun _ => rfl)
      have hB_s : psubst (liftSub (liftSub (consSub (.var 1) varSub))) (rename (liftRen (· + 2)) B_ty₂) =
          rename (liftRen (· + 1)) B_ty₂ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext B_ty₂ (fun | 0 => rfl | _ + 1 => rfl)
      have hvP_s : psubst (liftSub (consSub (.var 1) varSub)) (rename (· + 2) vP) = rename (· + 1) vP := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext vP (fun _ => rfl)
      simp only [subst0, psubst, psubst_allIPoly, consSub, liftSub, rename,
        hSig_s, hEq_s, hB_s, hvP_s, psubst_lift2_shiftEnv (.var 1) env₂, psubst_liftc2_shift (.var 1) Pa₂, psubst_lift2_M2 (.var 1) M₂]
      rw [← subst0, hB₂_sub]
    have hSub1_wf := hSub1_eq ▸ qtt_type_subst_zero hCod1_wf hv1_zero
    obtain ⟨_, _, hB1_wf, hCod2_wf⟩ := sigma_type_inv hSub1_wf
    have hSub2_eq : subst0 (.var 0)
        (.sigma .zero
          (.eqTy (rename (· + 1) Sig₂)
            (.pair .zero (rename (· + 1) Eq_ty₂) (rename (liftRen (· + 1)) B_ty₂) (.var 2) (.var 0))
            (rename (· + 1) vP))
          (allIPoly I D_root D (rename (· + 2) Pa₂) (shiftEnv 2 env₂) (rename (liftRen (liftRen (· + 2))) M₂) (.var 1))) =
        .sigma .zero (.eqTy Sig₂ vP vP)
          (allIPoly I D_root D (rename (· + 1) Pa₂) (shiftEnv 1 env₂) (rename (liftRen (liftRen (· + 1))) M₂) (.var 1)) := by
      have hB_s : psubst (liftSub (consSub (.var 0) varSub)) (rename (liftRen (· + 1)) B_ty₂) = B_ty₂ := by
        rw [psubst_rename]; exact psubst_eq_id B_ty₂ (fun | 0 => rfl | _ + 1 => rfl)
      simp only [subst0, psubst, psubst_allIPoly, consSub, liftSub, rename, varSub,
        hB_s, psubst_lift1_shiftEnv (.var 0) env₂, psubst_liftc1_shift (.var 0) Pa₂, psubst_lift_M2 (.var 0) M₂]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one]
    have hSub2_wf := hSub2_eq ▸ qtt_type_subst_zero hCod2_wf hv0_zero
    obtain ⟨_, _, hEqP_wf, hCod3_wf⟩ := sigma_type_inv hSub2_wf
    have hSub3_eq : subst0 (.refl vP)
        (allIPoly I D_root D (rename (· + 1) Pa₂) (shiftEnv 1 env₂) (rename (liftRen (liftRen (· + 1))) M₂) (.var 1)) =
        allIPoly I D_root D Pa₂ env₂ M₂ (.var 0) := by
      simp only [subst0, psubst_allIPoly, psubst, consSub, varSub,
        subst0_shiftEnv_one, psubst_lift2_rename2, psubst_cons_rename_one]
    have hf2 : HasQTypeM σ Γ₂ (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: .zero :: γ_f))
        (rename (· + 2) f) (.pi .zero (.box I .unitTy) (.pi .one (.ibox I D_root (rename (· + 1) Pa₂) (.var 0)) M₂)) := by
      have hw := hasQTypeM_weaken_prefix [B_ty, Eq_ty] hf
      simpa [List.length_cons, List.length_nil, zeroVec, List.cons_append, List.nil_append,
        rename, liftRen, scaleVec, M₂, Pa₂, rename_lift1_shift] using hw
    have hlift := ih (by simp [Γ₂, hlen_f]) hD hPa₂ henv₂ hM₂ hf2 hv0_one
    have hm_vec : addVec (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: .zero :: γ_f))
        (Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length) =
        Grade.mul σ.toGrade .one :: .zero :: scaleVec (Grade.mul σ.toGrade .omega) γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 2; rw [← hlen_f, ← scaleVec_length (Grade.mul σ.toGrade .omega) γ_f]; exact addVec_zero
    rw [hm_vec] at hlift
    have hP3 := HasQTypeM.pair (σ := σ) (q := .zero) hEqP_wf hCod3_wf
      (HasQTypeM.refl hSig₂_wf hvP_ty) (hSub3_eq.symm ▸ hlift)
    have hP2 := HasQTypeM.pair (σ := σ) (q := .zero) hB1_wf hCod2_wf
      (hasZero_to_mulZero hv0_zero) (hSub2_eq.symm ▸ hP3)
    have hP1 := HasQTypeM.pair (σ := σ) (q := .zero) hEq2_wf hCod1_wf
      (hasZero_to_mulZero hv1_zero) (hSub1_eq.symm ▸ hP2)
    have hP_vec : addVec (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec Γ₂.length))
        (addVec (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec Γ₂.length))
          (addVec (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec Γ₂.length))
            (Grade.mul σ.toGrade .one :: .zero :: scaleVec (Grade.mul σ.toGrade .omega) γ_f))) =
        Grade.mul σ.toGrade .one :: Grade.mul (Grade.mul σ.toGrade .one) .zero ::
          scaleVec (Grade.mul σ.toGrade .omega) γ_f := by
      simp only [Grade.mul_zero, scaleVec_zero, zeroVec_length, Γ₂, List.length_cons]
      have hlen_r : (Grade.mul σ.toGrade .one :: .zero ::
          scaleVec (Grade.mul σ.toGrade .omega) γ_f).length = Γ.length + 1 + 1 := by simp [hlen_f]
      rw [← hlen_r, zero_addVec, zero_addVec, zero_addVec]
    rw [hP_vec] at hP1
    change HasQTypeM σ Γ₂ _ _ (allIPoly I D_root (.guardEq lhs rhs D) Pa₂ env₂ M₂ vP) at hP1
    rw [← pairMotive_allIPoly_guard] at hP1
    have hlet := HasQTypeM.letPair (by decide : Grade.one ≠ .zero) hEq_ty hB hC hv hP1
    rw [subst0_allIPoly_var0] at hlet
    have hsc : scaleVec (Grade.mul σ.toGrade .one) γ_v = γ_v := by
      cases σ
      · rw [zero_mode_usage hv]; simp [Mode.toGrade, Grade.mul]
      · simp [Mode.toGrade]
    rw [hsc, addVec_comm (by simp [hasQTypeM_length hv, hlen_f])] at hlet
    exact hlet
  | sum D₁ D₂ ih₁ ih₂ =>
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    rcases hwf with ⟨hwf₁, hwf₂⟩
    dsimp only [liftAllIPoly]
    let A₁ := interpIPoly I D_root D₁ Pa env
    let A₂ := interpIPoly I D_root D₂ Pa env
    let env₁ := shiftEnv 1 env
    let Pa₁ := rename (· + 1) Pa
    let M₁ := rename (liftRen (liftRen (· + 1))) M
    let A₁₁ := interpIPoly I D_root D₁ Pa₁ env₁
    let A₂₁ := interpIPoly I D_root D₂ Pa₁ env₁
    let S₁ := Term.sumTy A₁₁ A₂₁
    let vL := Term.inl A₁₁ A₂₁ (.var 0)
    let vR := Term.inr A₁₁ A₂₁ (.var 0)
    have hA₁ : HasZeroType Γ A₁ (.univ l) := interpIPoly_wf_level hwf_root hwf₁ hPa henv
    have hA₂ : HasZeroType Γ A₂ (.univ l) := interpIPoly_wf_level hwf_root hwf₂ hPa henv
    have hS : HasZeroType Γ (.sumTy A₁ A₂) (.univ l) := by simpa [uMax] using HasQTypeM.sumTy hA₁ hA₂
    have hC : HasZeroType (.sumTy A₁ A₂ :: Γ) (allIPoly I D_root (.sum D₁ D₂) Pa₁ env₁ M₁ (.var 0)) (.univ l) := by
      have hv0 : HasZeroType (.sumTy A₁ A₂ :: Γ) (.var 0) (.sumTy A₁₁ A₂₁) := by
        have hvar := HasQTypeM.var (σ := .zero) (Γ := .sumTy A₁ A₂ :: Γ) (i := 0)
          (A₀ := .sumTy A₁ A₂) rfl (hasQTypeM_weaken0 hS)
        simpa [HasZeroType, Mode.toGrade, unitVec_zero_eq_zeroVec, A₁, A₂, A₁₁, A₂₁, env₁, shiftEnv,
          rename, rename_interpIPoly] using hvar
      exact allIPoly_wf hwf_root (by simp [wfIPolyDesc, hwf₁, hwf₂]) (hasQTypeM_weaken0 hPa) (EnvTyped.weaken0 henv)
        (by simpa [HasZeroType, M₁, zeroVec, rename, liftRen, rename_lift1_shift] using
          hasQTypeM_weaken_under2 (W := .sumTy A₁ A₂) hM) hv0
    have hmap_vec : addVec (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: γ_f))
        (Grade.mul σ.toGrade .one :: zeroVec Γ.length) =
        Grade.mul σ.toGrade .one :: scaleVec (Grade.mul σ.toGrade .omega) γ_f := by
      simp only [scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
      congr 1; rw [← hlen_f, ← scaleVec_length (Grade.mul σ.toGrade .omega) γ_f]; exact addVec_zero
    have hL_vec : ∀ W : Term, addVec (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec (W :: Γ).length))
        (addVec (scaleVec (Grade.mul σ.toGrade .zero) (zeroVec (W :: Γ).length))
          (Grade.mul σ.toGrade .one :: scaleVec (Grade.mul σ.toGrade .omega) γ_f)) =
        Grade.mul σ.toGrade .one :: scaleVec (Grade.mul σ.toGrade .omega) γ_f := by
      intro W
      simp only [Grade.mul_zero, scaleVec_zero, zeroVec_length, List.length_cons]
      have hlen_r : (Grade.mul σ.toGrade .one :: scaleVec (Grade.mul σ.toGrade .omega) γ_f).length =
          Γ.length + 1 := by simp [hlen_f]
      rw [← hlen_r, zero_addVec, zero_addVec]
    -- Left branch in `A₁ :: Γ`
    have henv₁L : EnvTyped (A₁ :: Γ) envTy env₁ := EnvTyped.weaken0 henv
    have hPa₁L : HasZeroType (A₁ :: Γ) Pa₁ (.univ l) := hasQTypeM_weaken0 hPa
    have hM₁L : HasZeroType (.ibox I D_root (rename (· + 1) Pa₁) (.var 0) :: .box I .unitTy :: A₁ :: Γ) M₁ (.univ l) := by
      simpa [HasZeroType, M₁, zeroVec, rename, liftRen, rename_lift1_shift] using hasQTypeM_weaken_under2 (W := A₁) hM
    have hA₁₁L := interpIPoly_wf_level hwf_root hwf₁ hPa₁L henv₁L
    have hA₂₁L := interpIPoly_wf_level hwf_root hwf₂ hPa₁L henv₁L
    have hS₁L : HasZeroType (A₁ :: Γ) S₁ (.univ l) := by simpa [HasZeroType, S₁, uMax] using HasQTypeM.sumTy hA₁₁L hA₂₁L
    have hx0L_one : HasQTypeM σ (A₁ :: Γ) (Grade.mul σ.toGrade .one :: zeroVec Γ.length) (.var 0) A₁₁ := by
      have hvar := HasQTypeM.var (σ := σ) (Γ := A₁ :: Γ) (i := 0) (A₀ := A₁) rfl (hasQTypeM_weaken0 hA₁)
      have huv : unitVec (Γ.length + 1) 0 σ.toGrade = Grade.mul σ.toGrade .one :: zeroVec Γ.length := by
        cases σ <;> rfl
      simpa [A₁, A₁₁, env₁, shiftEnv, rename_interpIPoly, huv] using hvar
    have hx0L_zero := demote_to_zero hx0L_one
    have hvL_ty : HasZeroType (A₁ :: Γ) vL S₁ := HasQTypeM.inl hA₁₁L hA₂₁L hx0L_zero
    have hAllL_wf := allIPoly_wf (D := .sum D₁ D₂) hwf_root (by simp [wfIPolyDesc, hwf₁, hwf₂]) hPa₁L henv₁L hM₁L hvL_ty
    obtain ⟨_, _, hLSig_wf, hRSig_wf⟩ := sumTy_type_inv hAllL_wf
    obtain ⟨_, _, hA1_wf, hLcod_wf⟩ := sigma_type_inv hLSig_wf
    have hSubL_eq : subst0 (.var 0) (.sigma .zero
        (.eqTy (rename (· + 1) S₁)
          (.inl (rename (· + 1) A₁₁) (rename (· + 1) A₂₁) (.var 0)) (rename (· + 1) vL))
        (allIPoly I D_root D₁ (rename (· + 2) Pa₁) (shiftEnv 2 env₁) (rename (liftRen (liftRen (· + 2))) M₁) (.var 1))) =
        .sigma .zero (.eqTy S₁ vL vL)
          (allIPoly I D_root D₁ (rename (· + 1) Pa₁) (shiftEnv 1 env₁) (rename (liftRen (liftRen (· + 1))) M₁) (.var 1)) := by
      simp only [subst0, psubst, psubst_allIPoly, consSub, liftSub, rename,
        psubst_lift1_shiftEnv (.var 0) env₁, psubst_liftc1_shift (.var 0) Pa₁, psubst_lift_M2 (.var 0) M₁]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one,
        ← subst0, subst0_rename_one]
    have hSubL_wf := hSubL_eq ▸ qtt_type_subst_zero hLcod_wf hx0L_zero
    obtain ⟨_, _, hEqL_wf, hAll1L_cod_wf⟩ := sigma_type_inv hSubL_wf
    have hf1L : HasQTypeM σ (A₁ :: Γ) (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: γ_f))
        (rename (· + 1) f) (.pi .zero (.box I .unitTy) (.pi .one (.ibox I D_root (rename (· + 1) Pa₁) (.var 0)) M₁)) := by
      have hw := hasQTypeM_weaken0 (W := A₁) hf
      simpa [scaleVec, rename, liftRen, M₁, Pa₁, rename_lift1_shift] using hw
    have hliftL := ih₁ (by simp [hlen_f]) hwf₁ hPa₁L henv₁L hM₁L hf1L hx0L_one
    rw [hmap_vec] at hliftL
    have hSubReflL : subst0 (.refl vL)
        (allIPoly I D_root D₁ (rename (· + 1) Pa₁) (shiftEnv 1 env₁) (rename (liftRen (liftRen (· + 1))) M₁) (.var 1)) =
        allIPoly I D_root D₁ Pa₁ env₁ M₁ (.var 0) := by
      simp only [subst0, psubst_allIPoly, psubst, consSub, varSub, subst0_shiftEnv_one, psubst_lift2_rename2, psubst_cons_rename_one]
    have hPairL_in := HasQTypeM.pair (σ := σ) (q := .zero) hEqL_wf hAll1L_cod_wf
      (HasQTypeM.refl hS₁L hvL_ty) (hSubReflL.symm ▸ hliftL)
    have hPairL_out := HasQTypeM.pair (σ := σ) (q := .zero) hA1_wf hLcod_wf
      (hasZero_to_mulZero hx0L_zero) (hSubL_eq.symm ▸ hPairL_in)
    rw [hL_vec A₁] at hPairL_out
    have hLeftBr := HasQTypeM.inl hLSig_wf hRSig_wf hPairL_out
    change HasQTypeM σ (A₁ :: Γ) _ _ (allIPoly I D_root (.sum D₁ D₂) Pa₁ env₁ M₁ vL) at hLeftBr
    rw [← inlMotive_allIPoly] at hLeftBr
    -- Right branch in `A₂ :: Γ`
    have henv₁R : EnvTyped (A₂ :: Γ) envTy env₁ := EnvTyped.weaken0 henv
    have hPa₁R : HasZeroType (A₂ :: Γ) Pa₁ (.univ l) := hasQTypeM_weaken0 hPa
    have hM₁R : HasZeroType (.ibox I D_root (rename (· + 1) Pa₁) (.var 0) :: .box I .unitTy :: A₂ :: Γ) M₁ (.univ l) := by
      simpa [HasZeroType, M₁, zeroVec, rename, liftRen, rename_lift1_shift] using hasQTypeM_weaken_under2 (W := A₂) hM
    have hA₁₁R := interpIPoly_wf_level hwf_root hwf₁ hPa₁R henv₁R
    have hA₂₁R := interpIPoly_wf_level hwf_root hwf₂ hPa₁R henv₁R
    have hS₁R : HasZeroType (A₂ :: Γ) S₁ (.univ l) := by simpa [HasZeroType, S₁, uMax] using HasQTypeM.sumTy hA₁₁R hA₂₁R
    have hx0R_one : HasQTypeM σ (A₂ :: Γ) (Grade.mul σ.toGrade .one :: zeroVec Γ.length) (.var 0) A₂₁ := by
      have hvar := HasQTypeM.var (σ := σ) (Γ := A₂ :: Γ) (i := 0) (A₀ := A₂) rfl (hasQTypeM_weaken0 hA₂)
      have huv : unitVec (Γ.length + 1) 0 σ.toGrade = Grade.mul σ.toGrade .one :: zeroVec Γ.length := by
        cases σ <;> rfl
      simpa [A₂, A₂₁, env₁, shiftEnv, rename_interpIPoly, huv] using hvar
    have hx0R_zero := demote_to_zero hx0R_one
    have hvR_ty : HasZeroType (A₂ :: Γ) vR S₁ := HasQTypeM.inr hA₁₁R hA₂₁R hx0R_zero
    have hAllR_wf := allIPoly_wf (D := .sum D₁ D₂) hwf_root (by simp [wfIPolyDesc, hwf₁, hwf₂]) hPa₁R henv₁R hM₁R hvR_ty
    obtain ⟨_, _, hLSigR_wf, hRSigR_wf⟩ := sumTy_type_inv hAllR_wf
    obtain ⟨_, _, hA2_wf, hRcod_wf⟩ := sigma_type_inv hRSigR_wf
    have hSubR_eq : subst0 (.var 0) (.sigma .zero
        (.eqTy (rename (· + 1) S₁)
          (.inr (rename (· + 1) A₁₁) (rename (· + 1) A₂₁) (.var 0)) (rename (· + 1) vR))
        (allIPoly I D_root D₂ (rename (· + 2) Pa₁) (shiftEnv 2 env₁) (rename (liftRen (liftRen (· + 2))) M₁) (.var 1))) =
        .sigma .zero (.eqTy S₁ vR vR)
          (allIPoly I D_root D₂ (rename (· + 1) Pa₁) (shiftEnv 1 env₁) (rename (liftRen (liftRen (· + 1))) M₁) (.var 1)) := by
      simp only [subst0, psubst, psubst_allIPoly, consSub, liftSub, rename,
        psubst_lift1_shiftEnv (.var 0) env₁, psubst_liftc1_shift (.var 0) Pa₁, psubst_lift_M2 (.var 0) M₁]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one,
        ← subst0, subst0_rename_one]
    have hSubR_wf := hSubR_eq ▸ qtt_type_subst_zero hRcod_wf hx0R_zero
    obtain ⟨_, _, hEqR_wf, hAll2R_cod_wf⟩ := sigma_type_inv hSubR_wf
    have hf1R : HasQTypeM σ (A₂ :: Γ) (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: γ_f))
        (rename (· + 1) f) (.pi .zero (.box I .unitTy) (.pi .one (.ibox I D_root (rename (· + 1) Pa₁) (.var 0)) M₁)) := by
      have hw := hasQTypeM_weaken0 (W := A₂) hf
      simpa [scaleVec, rename, liftRen, M₁, Pa₁, rename_lift1_shift] using hw
    have hliftR := ih₂ (by simp [hlen_f]) hwf₂ hPa₁R henv₁R hM₁R hf1R hx0R_one
    rw [hmap_vec] at hliftR
    have hSubReflR : subst0 (.refl vR)
        (allIPoly I D_root D₂ (rename (· + 1) Pa₁) (shiftEnv 1 env₁) (rename (liftRen (liftRen (· + 1))) M₁) (.var 1)) =
        allIPoly I D_root D₂ Pa₁ env₁ M₁ (.var 0) := by
      simp only [subst0, psubst_allIPoly, psubst, consSub, varSub, subst0_shiftEnv_one, psubst_lift2_rename2, psubst_cons_rename_one]
    have hPairR_in := HasQTypeM.pair (σ := σ) (q := .zero) hEqR_wf hAll2R_cod_wf
      (HasQTypeM.refl hS₁R hvR_ty) (hSubReflR.symm ▸ hliftR)
    have hPairR_out := HasQTypeM.pair (σ := σ) (q := .zero) hA2_wf hRcod_wf
      (hasZero_to_mulZero hx0R_zero) (hSubR_eq.symm ▸ hPairR_in)
    rw [hL_vec A₂] at hPairR_out
    have hRightBr := HasQTypeM.inr hLSigR_wf hRSigR_wf hPairR_out
    change HasQTypeM σ (A₂ :: Γ) _ _ (allIPoly I D_root (.sum D₁ D₂) Pa₁ env₁ M₁ vR) at hRightBr
    rw [← inrMotive_allIPoly] at hRightBr
    have hcase := HasQTypeM.caseSum (by decide : Grade.one ≠ .zero) hA₁ hA₂ hC hv hLeftBr hRightBr
    rw [subst0_allIPoly_var0] at hcase
    have hsc : scaleVec (Grade.mul σ.toGrade .one) γ_v = γ_v := by
      cases σ
      · rw [zero_mode_usage hv]; simp [Mode.toGrade, Grade.mul]
      · simp [Mode.toGrade]
    rw [hsc, addVec_comm (by simp [hasQTypeM_length hv, hlen_f])] at hcase
    exact hcase
  | prod D₁ D₂ ih₁ ih₂ =>
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    rcases hwf with ⟨hwf₁, hwf₂⟩
    dsimp only [liftAllIPoly]
    let A₁ := interpIPoly I D_root D₁ Pa env
    let A₂ := interpIPoly I D_root D₂ Pa env
    let env₁ := shiftEnv 1 env
    let Pa₁ := rename (· + 1) Pa
    let M₁ := rename (liftRen (liftRen (· + 1))) M
    let env₂ := shiftEnv 2 env
    let Pa₂ := rename (· + 2) Pa
    let M₂ := rename (liftRen (liftRen (· + 2))) M
    let A₁₂ := interpIPoly I D_root D₁ Pa₂ env₂
    let A₂₂ := interpIPoly I D_root D₂ Pa₂ env₂
    let Pr₂ := Term.sigma .one A₁₂ (rename (· + 1) A₂₂)
    let vP := Term.pair .one A₁₂ (rename (· + 1) A₂₂) (.var 1) (.var 0)
    have hA₁ : HasZeroType Γ A₁ (.univ l) := interpIPoly_wf_level hwf_root hwf₁ hPa henv
    have hA₂ : HasZeroType Γ A₂ (.univ l) := interpIPoly_wf_level hwf_root hwf₂ hPa henv
    have hPr : HasZeroType Γ (.sigma .one A₁ (rename (· + 1) A₂)) (.univ l) := by
      simpa [uMax] using HasQTypeM.sigma hA₁ (hasQTypeM_weaken0 hA₂)
    have hC : HasZeroType (.sigma .one A₁ (rename (· + 1) A₂) :: Γ)
        (allIPoly I D_root (.prod D₁ D₂) Pa₁ env₁ M₁ (.var 0)) (.univ l) := by
      have hv0 : HasZeroType (.sigma .one A₁ (rename (· + 1) A₂) :: Γ) (.var 0)
          (.sigma .one (interpIPoly I D_root D₁ Pa₁ env₁) (rename (· + 1) (interpIPoly I D_root D₂ Pa₁ env₁))) := by
        have hvar := HasQTypeM.var (σ := .zero) (Γ := .sigma .one A₁ (rename (· + 1) A₂) :: Γ)
          (i := 0) (A₀ := .sigma .one A₁ (rename (· + 1) A₂)) rfl (hasQTypeM_weaken0 hPr)
        have hren : rename (liftRen (· + 1)) (rename (· + 1) A₂) =
            rename (· + 1) (interpIPoly I D_root D₂ Pa₁ env₁) := by
          dsimp only [A₂, env₁, shiftEnv]
          rw [← rename_interpIPoly, rename_rename, rename_rename]
          exact rename_ext _ (fun _ => rfl)
        simpa [HasZeroType, Mode.toGrade, unitVec_zero_eq_zeroVec, A₁, env₁, shiftEnv,
          rename, rename_interpIPoly, hren] using hvar
      exact allIPoly_wf hwf_root (by simp [wfIPolyDesc, hwf₁, hwf₂]) (hasQTypeM_weaken0 hPa) (EnvTyped.weaken0 henv)
        (by simpa [HasZeroType, M₁, zeroVec, rename, liftRen, rename_lift1_shift] using
          hasQTypeM_weaken_under2 (W := .sigma .one A₁ (rename (· + 1) A₂)) hM) hv0
    let Γ₂ := rename (· + 1) A₂ :: A₁ :: Γ
    have henv₂ : EnvTyped Γ₂ envTy env₂ := EnvTyped.weaken_prefix [rename (· + 1) A₂, A₁] henv
    have hPa₂ : HasZeroType Γ₂ Pa₂ (.univ l) := hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hPa
    have hM₂ : HasZeroType (.ibox I D_root (rename (· + 1) Pa₂) (.var 0) :: .box I .unitTy :: Γ₂) M₂ (.univ l) := by
      simpa [HasZeroType, Γ₂, M₂, zeroVec, rename, liftRen, rename_lift1_shift] using
        hasQTypeM_weaken_under2_prefix [rename (· + 1) A₂, A₁] hM
    have hA₁₂ := interpIPoly_wf_level hwf_root hwf₁ hPa₂ henv₂
    have hA₂₂ := interpIPoly_wf_level hwf_root hwf₂ hPa₂ henv₂
    have hPr₂ : HasZeroType Γ₂ Pr₂ (.univ l) := by simpa [Pr₂, uMax] using HasQTypeM.sigma hA₁₂ (hasQTypeM_weaken0 hA₂₂)
    have hv1_one : HasQTypeM σ Γ₂ (.zero :: Grade.mul σ.toGrade .one :: zeroVec Γ.length) (.var 1) A₁₂ := by
      have hvar := HasQTypeM.var (σ := σ) (Γ := Γ₂) (i := 1) (A₀ := A₁) rfl
        (hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hA₁)
      have huv : unitVec Γ₂.length 1 σ.toGrade = .zero :: Grade.mul σ.toGrade .one :: zeroVec Γ.length := by
        cases σ <;> rfl
      simpa [A₁, A₁₂, env₂, shiftEnv, rename_interpIPoly, huv] using hvar
    have hv0_one : HasQTypeM σ Γ₂ (Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length) (.var 0) A₂₂ := by
      have hA₂_sh : rename (· + 1) (rename (· + 1) A₂) = rename (· + 2) A₂ := by rw [rename_rename]
      have hwf0 : HasZeroType Γ₂ (rename (· + 1) (rename (· + 1) A₂)) (.univ l) := by
        rw [hA₂_sh]; exact hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hA₂
      have hvar := HasQTypeM.var (σ := σ) (Γ := Γ₂) (i := 0) (A₀ := rename (· + 1) A₂) rfl hwf0
      have huv : unitVec Γ₂.length 0 σ.toGrade = Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length := by
        cases σ <;> rfl
      rw [hA₂_sh, rename_interpIPoly, huv] at hvar; exact hvar
    have hv1_zero := demote_to_zero hv1_one
    have hv0_zero := demote_to_zero hv0_one
    have hvP_ty : HasZeroType Γ₂ vP Pr₂ := by
      have hp := HasQTypeM.pair (σ := .zero) (q := .one) hA₁₂ (hasQTypeM_weaken0 hA₂₂) hv1_zero
        (by rw [subst0_rename_one]; exact hv0_zero)
      simpa [Mode.toGrade, Grade.mul, scaleVec_zero, addVec_zeroVec] using hp
    have hAllP_wf := allIPoly_wf (D := .prod D₁ D₂) hwf_root (by simp [wfIPolyDesc, hwf₁, hwf₂]) hPa₂ henv₂ hM₂ hvP_ty
    obtain ⟨_, _, hA12_wf, hCod1_wf⟩ := sigma_type_inv hAllP_wf
    have hSub1_eq : subst0 (.var 1)
        (.sigma .zero (rename (· + 1) A₂₂)
          (.sigma .zero
            (.eqTy (rename (· + 2) Pr₂)
              (.pair .one (rename (· + 2) A₁₂) (rename (liftRen (· + 2)) (rename (· + 1) A₂₂))
                (.var 1) (.var 0)) (rename (· + 2) vP))
            (.sigma .one
              (allIPoly I D_root D₁ (rename (· + 3) Pa₂) (shiftEnv 3 env₂) (rename (liftRen (liftRen (· + 3))) M₂) (.var 2))
              (rename (· + 1) (allIPoly I D_root D₂ (rename (· + 3) Pa₂) (shiftEnv 3 env₂) (rename (liftRen (liftRen (· + 3))) M₂) (.var 1)))))) =
        .sigma .zero A₂₂
          (.sigma .zero
            (.eqTy (rename (· + 1) Pr₂)
              (.pair .one (rename (· + 1) A₁₂) (rename (liftRen (· + 1)) (rename (· + 1) A₂₂))
                (.var 2) (.var 0)) (rename (· + 1) vP))
            (.sigma .one
              (allIPoly I D_root D₁ (rename (· + 2) Pa₂) (shiftEnv 2 env₂) (rename (liftRen (liftRen (· + 2))) M₂) (.var 3))
              (rename (· + 1) (allIPoly I D_root D₂ (rename (· + 2) Pa₂) (shiftEnv 2 env₂) (rename (liftRen (liftRen (· + 2))) M₂) (.var 1))))) := by
      have hPr_s : psubst (liftSub (consSub (.var 1) varSub)) (rename (· + 2) Pr₂) = rename (· + 1) Pr₂ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext Pr₂ (fun _ => rfl)
      have hA1_s : psubst (liftSub (consSub (.var 1) varSub)) (rename (· + 2) A₁₂) = rename (· + 1) A₁₂ := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext A₁₂ (fun _ => rfl)
      have hA2_s : psubst (liftSub (liftSub (consSub (.var 1) varSub)))
          (rename (liftRen (· + 2)) (rename (· + 1) A₂₂)) = rename (liftRen (· + 1)) (rename (· + 1) A₂₂) := by
        rw [rename_rename, rename_rename, psubst_rename, rename_eq_psubst]; exact psubst_ext A₂₂ (fun _ => rfl)
      have hvP_s : psubst (liftSub (consSub (.var 1) varSub)) (rename (· + 2) vP) = rename (· + 1) vP := by
        rw [psubst_rename, rename_eq_psubst]; exact psubst_ext vP (fun _ => rfl)
      have hsig_s : psubst (liftSub (liftSub (liftSub (consSub (.var 1) varSub))))
          (rename (· + 1) (allIPoly I D_root D₂ (rename (· + 3) Pa₂) (shiftEnv 3 env₂) (rename (liftRen (liftRen (· + 3))) M₂) (.var 1))) =
          rename (· + 1) (allIPoly I D_root D₂ (rename (· + 2) Pa₂) (shiftEnv 2 env₂) (rename (liftRen (liftRen (· + 2))) M₂) (.var 1)) := by
        rw [psubst_rename]
        have h1 : psubst (fun i => liftSub (liftSub (liftSub (consSub (.var 1) varSub))) (i + 1))
            (allIPoly I D_root D₂ (rename (· + 3) Pa₂) (shiftEnv 3 env₂) (rename (liftRen (liftRen (· + 3))) M₂) (.var 1)) =
            rename (· + 1) (psubst (liftSub (liftSub (consSub (.var 1) varSub)))
              (allIPoly I D_root D₂ (rename (· + 3) Pa₂) (shiftEnv 3 env₂) (rename (liftRen (liftRen (· + 3))) M₂) (.var 1))) := by
          rw [rename_psubst]; rfl
        rw [h1, psubst_allIPoly, psubst_lift2_shiftEnv (.var 1) env₂, psubst_liftc2_shift (.var 1) Pa₂, psubst_lift2_M2 (.var 1) M₂]; rfl
      simp only [subst0, psubst, psubst_allIPoly, consSub, liftSub, rename,
        hPr_s, hA1_s, hA2_s, hvP_s, psubst_lift2_shiftEnv (.var 1) env₂, psubst_liftc2_shift (.var 1) Pa₂, psubst_lift2_M2 (.var 1) M₂]
      rw [← subst0, subst0_rename_one]
      simpa [liftSub] using hsig_s
    have hSub1_wf := hSub1_eq ▸ qtt_type_subst_zero hCod1_wf hv1_zero
    obtain ⟨_, _, hA22_wf, hCod2_wf⟩ := sigma_type_inv hSub1_wf
    have hSub2_eq : subst0 (.var 0)
        (.sigma .zero
          (.eqTy (rename (· + 1) Pr₂)
            (.pair .one (rename (· + 1) A₁₂) (rename (liftRen (· + 1)) (rename (· + 1) A₂₂))
              (.var 2) (.var 0)) (rename (· + 1) vP))
          (.sigma .one
            (allIPoly I D_root D₁ (rename (· + 2) Pa₂) (shiftEnv 2 env₂) (rename (liftRen (liftRen (· + 2))) M₂) (.var 3))
            (rename (· + 1) (allIPoly I D_root D₂ (rename (· + 2) Pa₂) (shiftEnv 2 env₂) (rename (liftRen (liftRen (· + 2))) M₂) (.var 1))))) =
        .sigma .zero (.eqTy Pr₂ vP vP)
          (.sigma .one
            (allIPoly I D_root D₁ (rename (· + 1) Pa₂) (shiftEnv 1 env₂) (rename (liftRen (liftRen (· + 1))) M₂) (.var 2))
            (rename (· + 1) (allIPoly I D_root D₂ (rename (· + 1) Pa₂) (shiftEnv 1 env₂) (rename (liftRen (liftRen (· + 1))) M₂) (.var 1)))) := by
      have hA2_s : psubst (liftSub (consSub (.var 0) varSub))
          (rename (liftRen (· + 1)) (rename (· + 1) A₂₂)) = rename (· + 1) A₂₂ := by
        rw [rename_rename, psubst_rename, rename_eq_psubst]; exact psubst_ext A₂₂ (fun _ => rfl)
      have hsig_s : psubst (liftSub (liftSub (consSub (.var 0) varSub)))
          (rename (· + 1) (allIPoly I D_root D₂ (rename (· + 2) Pa₂) (shiftEnv 2 env₂) (rename (liftRen (liftRen (· + 2))) M₂) (.var 1))) =
          rename (· + 1) (allIPoly I D_root D₂ (rename (· + 1) Pa₂) (shiftEnv 1 env₂) (rename (liftRen (liftRen (· + 1))) M₂) (.var 1)) := by
        rw [psubst_rename]
        have h1 : psubst (fun i => liftSub (liftSub (consSub (.var 0) varSub)) (i + 1))
            (allIPoly I D_root D₂ (rename (· + 2) Pa₂) (shiftEnv 2 env₂) (rename (liftRen (liftRen (· + 2))) M₂) (.var 1)) =
            rename (· + 1) (psubst (liftSub (consSub (.var 0) varSub))
              (allIPoly I D_root D₂ (rename (· + 2) Pa₂) (shiftEnv 2 env₂) (rename (liftRen (liftRen (· + 2))) M₂) (.var 1))) := by
          rw [rename_psubst]; rfl
        rw [h1, psubst_allIPoly, psubst_lift1_shiftEnv (.var 0) env₂, psubst_liftc1_shift (.var 0) Pa₂, psubst_lift_M2 (.var 0) M₂]; rfl
      simp only [subst0, psubst, psubst_allIPoly, consSub, liftSub, rename, varSub,
        hA2_s, psubst_lift1_shiftEnv (.var 0) env₂, psubst_liftc1_shift (.var 0) Pa₂, psubst_lift_M2 (.var 0) M₂]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one]
      congr 2
    have hSub2_wf := hSub2_eq ▸ qtt_type_subst_zero hCod2_wf hv0_zero
    obtain ⟨_, _, hEqP_wf, hCod3_wf⟩ := sigma_type_inv hSub2_wf
    have hSub3_eq : subst0 (.refl vP)
        (.sigma .one
          (allIPoly I D_root D₁ (rename (· + 1) Pa₂) (shiftEnv 1 env₂) (rename (liftRen (liftRen (· + 1))) M₂) (.var 2))
          (rename (· + 1) (allIPoly I D_root D₂ (rename (· + 1) Pa₂) (shiftEnv 1 env₂) (rename (liftRen (liftRen (· + 1))) M₂) (.var 1)))) =
        .sigma .one (allIPoly I D_root D₁ Pa₂ env₂ M₂ (.var 1))
          (rename (· + 1) (allIPoly I D_root D₂ Pa₂ env₂ M₂ (.var 0))) := by
      have hsig_s : psubst (liftSub (consSub (.refl vP) varSub))
          (rename (· + 1) (allIPoly I D_root D₂ (rename (· + 1) Pa₂) (shiftEnv 1 env₂) (rename (liftRen (liftRen (· + 1))) M₂) (.var 1))) =
          rename (· + 1) (allIPoly I D_root D₂ Pa₂ env₂ M₂ (.var 0)) := by
        rw [psubst_rename]
        have h1 : psubst (fun i => liftSub (consSub (.refl vP) varSub) (i + 1))
            (allIPoly I D_root D₂ (rename (· + 1) Pa₂) (shiftEnv 1 env₂) (rename (liftRen (liftRen (· + 1))) M₂) (.var 1)) =
            rename (· + 1) (psubst (consSub (.refl vP) varSub)
              (allIPoly I D_root D₂ (rename (· + 1) Pa₂) (shiftEnv 1 env₂) (rename (liftRen (liftRen (· + 1))) M₂) (.var 1))) := by
          rw [rename_psubst]; rfl
        rw [h1, psubst_allIPoly, subst0_shiftEnv_one, psubst_lift2_rename2, psubst_cons_rename_one]; rfl
      simp only [subst0, psubst, psubst_allIPoly, consSub, varSub, subst0_shiftEnv_one, psubst_lift2_rename2, psubst_cons_rename_one]
      exact congrArg _ hsig_s
    have hSub3_wf := hSub3_eq ▸ qtt_type_subst_zero hCod3_wf (HasQTypeM.refl (σ := .zero) hPr₂ hvP_ty)
    obtain ⟨_, _, hAll1P_wf, hAll2P_cod_wf⟩ := sigma_type_inv hSub3_wf
    have hf2 : HasQTypeM σ Γ₂ (scaleVec (Grade.mul σ.toGrade .omega) (.zero :: .zero :: γ_f))
        (rename (· + 2) f) (.pi .zero (.box I .unitTy) (.pi .one (.ibox I D_root (rename (· + 1) Pa₂) (.var 0)) M₂)) := by
      have hw := hasQTypeM_weaken_prefix [rename (· + 1) A₂, A₁] hf
      simpa [List.length_cons, List.length_nil, zeroVec, List.cons_append, List.nil_append,
        rename, liftRen, scaleVec, M₂, Pa₂, rename_lift1_shift] using hw
    have hlift1 := ih₁ (by simp [Γ₂, hlen_f]) hwf₁ hPa₂ henv₂ hM₂ hf2 hv1_one
    have hlift2 := ih₂ (by simp [Γ₂, hlen_f]) hwf₂ hPa₂ henv₂ hM₂ hf2 hv0_one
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
        (liftAllIPoly I D_root D₁ Pa₂ env₂ M₂ (rename (· + 2) f) (.var 1))
        (allIPoly I D_root D₁ Pa₂ env₂ M₂ (.var 1)) := by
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
    change HasQTypeM σ Γ₂ _ _ (allIPoly I D_root (.prod D₁ D₂) Pa₂ env₂ M₂ vP) at hP1
    rw [← pairMotive_allIPoly_prod] at hP1
    have hlet := HasQTypeM.letPair (by decide : Grade.one ≠ .zero) hA₁ (hasQTypeM_weaken0 hA₂)
      hC hv hP1
    rw [subst0_allIPoly_var0] at hlet
    have hsc : scaleVec (Grade.mul σ.toGrade .one) γ_v = γ_v := by
      cases σ
      · rw [zero_mode_usage hv]; simp [Mode.toGrade, Grade.mul]
      · simp [Mode.toGrade]
    rw [hsc, addVec_comm (by simp [hasQTypeM_length hv, hlen_f])] at hlet
    exact hlet

private theorem subst0_indIBoxStepTy_idx (I : PPolyDesc) (D : IPolyDesc) (Pa M idx' : Term) :
    subst0 idx'
      (.pi .zero (interpIPoly I D D (rename (· + 1) Pa) [.var 0])
        (.pi .one (allIPoly I D D (rename (· + 2) Pa) [.var 1]
            (rename (liftRen (liftRen (· + 2))) M) (.var 0))
          (subst2 (.var 2) (.iroll I D (rename (· + 3) Pa) (.var 2) (.var 1))
            (rename (liftRen (liftRen (· + 3))) M)))) =
    .pi .zero (interpIPoly I D D Pa [idx'])
      (.pi .one (allIPoly I D D (rename (· + 1) Pa) [rename (· + 1) idx']
          (rename (liftRen (liftRen (· + 1))) M) (.var 0))
        (subst2 (rename (· + 2) idx') (.iroll I D (rename (· + 2) Pa) (rename (· + 2) idx') (.var 1))
          (rename (liftRen (liftRen (· + 2))) M))) := by
  simp only [subst0, psubst, psubst_interpIPoly, psubst_allIPoly, psubst_subst2_comm,
    List.map_cons, List.map_nil, consSub, liftSub, rename, psubst_cons_rename_one,
    psubst_liftc1_shift, psubst_liftc2_shift]
  have hM2 : psubst (liftSub (liftSub (liftSub (consSub idx' varSub))))
      (rename (liftRen (liftRen (· + 2))) M) = rename (liftRen (liftRen (· + 1))) M :=
    psubst_lift_M2 idx' M
  have hM3 : psubst (liftSub (liftSub (liftSub (liftSub (consSub idx' varSub)))))
      (rename (liftRen (liftRen (· + 3))) M) = rename (liftRen (liftRen (· + 2))) M :=
    psubst_lift2_M2 idx' M
  have hi2 : rename (· + 1) (rename (· + 1) idx') = rename (· + 2) idx' := by rw [rename_rename]
  rw [hM2, hM3, hi2]

private theorem subst0_indIBoxStepTy_arg (I : PPolyDesc) (D : IPolyDesc) (Pa M idx' v : Term) :
    subst0 v
      (.pi .one (allIPoly I D D (rename (· + 1) Pa) [rename (· + 1) idx']
          (rename (liftRen (liftRen (· + 1))) M) (.var 0))
        (subst2 (rename (· + 2) idx') (.iroll I D (rename (· + 2) Pa) (rename (· + 2) idx') (.var 1))
          (rename (liftRen (liftRen (· + 2))) M))) =
    .pi .one (allIPoly I D D Pa [idx'] M v)
      (rename (· + 1) (subst2 idx' (.iroll I D Pa idx' v) M)) := by
  simp only [subst0, psubst, psubst_allIPoly, List.map_cons, List.map_nil, consSub]
  congr 1
  · rw [psubst_cons_rename_one, psubst_cons_rename_one, psubst_lift2_rename2]
  · rw [psubst_subst2_comm, rename_subst2_comm]
    simp only [psubst, liftSub, consSub, rename]
    have hi2 : psubst (liftSub (consSub v varSub)) (rename (· + 2) idx') = rename (· + 1) idx' := by
      rw [psubst_rename, rename_eq_psubst]; exact psubst_ext idx' (fun _ => rfl)
    have hM2 : psubst (liftSub (liftSub (liftSub (consSub v varSub))))
        (rename (liftRen (liftRen (· + 2))) M) = rename (liftRen (liftRen (· + 1))) M :=
      psubst_lift_M2 v M
    rw [hi2, hM2, psubst_liftc1_shift]

/-! ## Subject Reduction & Exact Linear Conservation (`subject_reduction`) -/

private theorem subst2_ibox_wf {σ : Mode} {Γ : Ctx} {γ : Usage} {I : PPolyDesc} {D : IPolyDesc}
    {Pa M idx t : Term} {l : Nat}
    (hM : HasZeroType (.ibox I D (rename (· + 1) Pa) (.var 0) :: .box I .unitTy :: Γ) M (.univ l))
    (hidx : HasZeroType Γ idx (.box I .unitTy))
    (ht : HasQTypeM σ Γ γ t (.ibox I D Pa idx)) :
    HasZeroType Γ (subst2 idx t M) (.univ l) := by
  have hsub : subst0 idx (.ibox I D (rename (· + 1) Pa) (.var 0)) = .ibox I D Pa idx := by
    show Term.ibox I D (subst0 _ (rename (· + 1) Pa)) _ = _
    rw [subst0_rename_one]; rfl
  exact qtt_type_subst2_zero hM hidx (hsub ▸ ht)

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
  | eqTy | refl | emptyTy | unitTy | star | sumTy | inl | inr
  | box | roll | nuBox | unfoldNu | ibox | iroll | isect
  | isectIntro | compTy => cases hstep
  | subUsage _ _ _ => cases hm
  | subType _ hB hsub ih _ =>
    exact HasQTypeM.subType (ih hstep hm) hB hsub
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
      obtain ⟨_, B₀, _, _, hsub, hA₀, _, hbody, hsubPi⟩ := lam_typing_invM hf0
      obtain ⟨_, hconvDom, hsubCod⟩ := subType_pi_inv hsubPi
      dsimp only [SubUsageM, Mode.toGrade, Grade.zero_mul] at hsub hbody
      subst hsub
      have ha' : HasZeroType Δ a A₀ := HasQTypeM.conv ha0 hA₀ (Conv.symm hconvDom)
      obtain ⟨_, hCod_zero⟩ := hCod_wf
      exact HasQTypeM.subType (qtt_subst0_zero hbody ha') hCod_zero
        (SubType.subst0 (Conv.refl a) hsubCod)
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
      obtain ⟨_, _, _, _, _, hstEq⟩ := refl_typing_invM hp
      obtain ⟨_, hzx, hzy⟩ := subType_eqTy_inv hstEq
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
  | @indBox _ Δ γ_s γ_n P Pa M step scrut lp l hlen_s hPa hM hst hs _ _ _ ihs =>
    subst hm
    have hst0 : HasZeroType Δ step (indBoxStepTy P Pa M) := toZeroType hst
    have hs0 : HasZeroType Δ scrut (.box P Pa) := toZeroType hs
    rw [zero_mode_usage hs]
    simp only [Mode.toGrade, Grade.mul, scaleVec_zero, hlen_s, addVec_zeroVec]
    cases hstep with
    | @indBoxScrut _ _ _ _ _ s' hss =>
      have hs' : HasZeroType Δ s' (.box P Pa) := toZeroType (ihs hss rfl)
      have hst0' : HasQTypeM .zero Δ (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length))
          step (indBoxStepTy P Pa M) := by simpa [Mode.toGrade, Grade.mul] using hst0
      have hres : HasZeroType Δ (.indBox P Pa M step s') (subst0 s' M) := by
        simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero] using
          HasQTypeM.indBox (σ := .zero) (zeroVec_length _) hPa hM hst0' hs'
      exact HasQTypeM.conv hres (qtt_type_subst_zero hM hs0)
        (Conv.subst0 (Conv.symm (nonComp_step_to_conv hs0
          (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hss)) (Conv.refl M))
    | @indBoxBeta _ _ Pb _ _ v =>
      obtain ⟨_, _, _, hv₀, hcBox⟩ := roll_typing_invM hs0
      have hcP : Conv Pb Pa := (box_inj hcBox).2
      have hle₁ : lp ≤ uMax lp l := Nat.le_max_left lp l
      have hle₂ : l ≤ uMax lp l := Nat.le_max_right lp l
      have hBox : HasZeroType Δ (.box P Pa) (.univ lp) := HasQTypeM.box hPa
      have hv : HasZeroType Δ v (interpPoly P Pa (.box P Pa)) :=
        HasQTypeM.conv (demote_to_zero hv₀) (interpPoly_wf_level P hPa hBox)
          (Conv.interpPoly P hcP (Conv.box_cong P hcP))
      have hrec : HasQTypeM .zero Δ
          (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length))
          (.lam .one (.box P Pa) (.indBox P (rename (· + 1) Pa) (rename (liftRen (· + 1)) M) (rename (· + 1) step) (.var 0)))
          (.pi .one (.box P Pa) M) := by
        have hPa₁ : HasZeroType (.box P Pa :: Δ) (rename (· + 1) Pa) (.univ lp) :=
          hasQTypeM_weaken0 hPa
        have hM_wk : HasZeroType (.box P (rename (· + 1) Pa) :: .box P Pa :: Δ) (rename (liftRen (· + 1)) M) (.univ l) := by
          simpa [HasZeroType, rename, zeroVec] using hasQTypeM_weaken_under1 (W := .box P Pa) hM
        have hst_wk : HasQTypeM .zero (.box P Pa :: Δ)
            (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec (.box P Pa :: Δ).length))
            (rename (· + 1) step) (indBoxStepTy P (rename (· + 1) Pa) (rename (liftRen (· + 1)) M)) := by
          have hw := hasQTypeM_weaken0 (W := .box P Pa) hst0
          rw [rename_indBoxStepTy] at hw
          simpa [Mode.toGrade, Grade.mul, zeroVec] using hw
        have hv0_var : HasZeroType (.box P Pa :: Δ) (.var 0) (.box P (rename (· + 1) Pa)) :=
          HasQTypeM.var (σ := .zero) (Γ := .box P Pa :: Δ) (i := 0) (A₀ := .box P Pa) rfl (HasQTypeM.box hPa₁)
        have hib : HasQTypeM .zero (.box P Pa :: Δ)
            (Grade.mul Mode.zero.toGrade .one :: zeroVec Δ.length)
            (.indBox P (rename (· + 1) Pa) (rename (liftRen (· + 1)) M) (rename (· + 1) step) (.var 0)) M := by
          have hib0 := HasQTypeM.indBox (σ := .zero) (zeroVec_length _) hPa₁ hM_wk hst_wk hv0_var
          have hsub0 : subst0 (.var 0) (rename (liftRen (· + 1)) M) = M := by
            rw [subst0, psubst_rename]; exact psubst_eq_id M (fun | 0 => rfl | _ + 1 => rfl)
          rw [hsub0] at hib0
          simpa [HasZeroType, Mode.toGrade, Grade.mul, Grade.add, scaleVec_zero, zeroVec_length,
            addVec, addVec_zeroVec, zeroVec] using hib0
        simpa [Mode.toGrade, Grade.mul, scaleVec_zero] using HasQTypeM.lam hBox hM hib
      have hlift := liftAllPoly_typing P (zeroVec_length _) (HasQTypeM.cumul_le hle₁ hPa)
        (HasQTypeM.cumul_le hle₁ hBox) (HasQTypeM.cumul_le hle₂ hM) hrec hv
      simp only [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, addVec_zeroVec] at hlift
      have happ0 : HasZeroType Δ (.app .zero step v)
          (.pi .one (allPoly P Pa (.box P Pa) M v) (rename (· + 1) (subst0 (.roll P Pa v) M))) := by
        have ha := HasQTypeM.app (σ := .zero) hst0 hv
        rw [subst0_indBoxStepTy_body] at ha
        simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero, addVec_zeroVec] using ha
      have happ1 := HasQTypeM.app (σ := .zero) happ0 hlift
      rw [subst0_rename_one] at happ1
      refine HasQTypeM.conv ?_ (qtt_type_subst_zero hM hs0)
        (Conv.subst0 (Conv.roll_param_cong P hcP.symm v) (Conv.refl M))
      simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero] using happ1
  | @outNu _ Δ _ P Pa t _ hPa ht _ iht =>
    subst hm
    have ht0 : HasZeroType Δ t (.nuBox P Pa) := toZeroType ht
    rw [zero_mode_usage ht]
    cases hstep with
    | outNuScrut hts => exact HasQTypeM.outNu hPa (toZeroType (iht hts rfl))
    | @outNuBeta _ _ Pb S coalg seed =>
      obtain ⟨_, _, lS, _, _, _, hS, hc, hs, hcNu⟩ := unfoldNu_typing_invM ht0
      have hcP : Conv Pb Pa := (nuBox_inj hcNu).2
      obtain ⟨_, hNuTy⟩ := qtt_type_regularity ht0
      obtain ⟨lp, hPa⟩ := nuBox_type_inv hNuTy
      have hle₁ : lp ≤ uMax lp lS := Nat.le_max_left lp lS
      have hle₂ : lS ≤ uMax lp lS := Nat.le_max_right lp lS
      have hPaL := HasQTypeM.cumul_le hle₁ hPa
      have hSL := HasQTypeM.cumul_le hle₂ hS
      have hFS : HasZeroType Δ (interpPoly P Pa S) (.univ (uMax lp lS)) :=
        interpPoly_wf_level P hPaL hSL
      have hPiTy := HasQTypeM.pi (σ := .zero) (q := .one) hS (hasQTypeM_weaken0 (W := S) hFS)
      have hc0 : HasZeroType Δ coalg (.pi .one S (rename (· + 1) (interpPoly P Pa S))) :=
        HasQTypeM.conv (toZeroType hc) hPiTy
          (Conv.map (fun hp => ParRed.pi (ParRed.refl S) hp)
            ((Conv.interpPoly P hcP (Conv.refl S)).rename (· + 1)))
      have hs0 : HasZeroType Δ seed S := toZeroType hs
      have hcs : HasZeroType Δ (.app .one coalg seed) (interpPoly P Pa S) := by
        have ha := HasZeroType.app hc0 hs0
        rwa [subst0_rename_one] at ha
      have hf : HasQTypeM .zero Δ
          (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length))
          (.lam .one S (.unfoldNu P (rename (· + 1) Pa) (rename (· + 1) S) (rename (· + 1) coalg) (.var 0)))
          (.pi .one S (rename (· + 1) (.nuBox P Pa))) := by
        have hS₁ := hasQTypeM_weaken0 (W := S) hS
        have hPa₁ : HasZeroType (S :: Δ) (rename (· + 1) Pa) (.univ lp) := hasQTypeM_weaken0 hPa
        have hc₁ : HasQTypeM .zero (S :: Δ)
            (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec (S :: Δ).length))
            (rename (· + 1) coalg)
            (.pi .one (rename (· + 1) S) (rename (· + 1) (interpPoly P (rename (· + 1) Pa) (rename (· + 1) S)))) := by
          have hw := hasQTypeM_weaken0 (W := S) hc0
          have hren : rename (liftRen (· + 1)) (rename (· + 1) (interpPoly P Pa S)) =
              rename (· + 1) (interpPoly P (rename (· + 1) Pa) (rename (· + 1) S)) := by
            rw [rename_rename, ← rename_interpPoly, rename_rename]
            exact rename_ext _ (fun _ => rfl)
          simpa [Mode.toGrade, Grade.mul, zeroVec, rename, hren] using hw
        have hx0 : HasZeroType (S :: Δ) (.var 0) (rename (· + 1) S) :=
          HasZeroType.varAt rfl rfl hS₁
        have hunf : HasQTypeM .zero (S :: Δ)
            (Grade.mul Mode.zero.toGrade .one :: zeroVec Δ.length)
            (.unfoldNu P (rename (· + 1) Pa) (rename (· + 1) S) (rename (· + 1) coalg) (.var 0)) (.nuBox P (rename (· + 1) Pa)) := by
          have hu := HasQTypeM.unfoldNu (σ := .zero) (zeroVec_length _) hPa₁ hS₁ hc₁ hx0
          have hz : addVec (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec (S :: Δ).length))
              (zeroVec (S :: Δ).length) = Grade.mul Mode.zero.toGrade .one :: zeroVec Δ.length := by
            simp [Mode.toGrade, Grade.mul, addVec_zeroVec]; rfl
          rw [hz] at hu; exact hu
        simpa [Mode.toGrade, Grade.mul, scaleVec_zero, rename] using
          HasQTypeM.lam hS (HasQTypeM.nuBox hPa₁) hunf
      have hmap := mapPoly_typing P (zeroVec_length _) hPaL hSL
        (HasQTypeM.cumul_le hle₁ (HasQTypeM.nuBox hPa)) hf hcs
      simpa [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, addVec_zeroVec] using hmap
  | @indIBox _ Δ γ_s γ_n I D Pa M step idx scrut lp l hlen_s hwf hPa hM hst hidx hs _ _ _ _ ihs =>
    subst hm
    have hst0 : HasZeroType Δ step (indIBoxStepTy I D Pa M) := toZeroType hst
    have hs0 : HasZeroType Δ scrut (.ibox I D Pa idx) := toZeroType hs
    rw [zero_mode_usage hs]
    simp only [Mode.toGrade, Grade.mul, scaleVec_zero, hlen_s, addVec_zeroVec]
    cases hstep with
    | @indIBoxScrut _ _ _ _ _ _ _ s' hss =>
      have hs' : HasZeroType Δ s' (.ibox I D Pa idx) := toZeroType (ihs hss rfl)
      have hst0' : HasQTypeM .zero Δ
          (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length))
          step (indIBoxStepTy I D Pa M) := by simpa [Mode.toGrade, Grade.mul] using hst0
      have hres : HasZeroType Δ (.indIBox I D Pa M step idx s') (subst2 idx s' M) := by
        simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero] using
          HasQTypeM.indIBox (σ := .zero) (zeroVec_length _) hwf hPa hM hst0' hidx hs'
      exact HasQTypeM.conv hres (subst2_ibox_wf hM hidx hs0)
        (Conv.subst2 (Conv.refl idx)
          (Conv.symm (nonComp_step_to_conv hs0 (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hss))
          (Conv.refl M))
    | @indIBoxBeta _ _ _ Pb _ _ _ idx' v =>
      obtain ⟨_, _, _, _, hidx', hv₀, hcIb⟩ := iroll_typing_invM hs0
      have hcP : Conv Pb Pa := (ibox_inj hcIb).2.2.1
      have hcidx : Conv idx' idx := (ibox_inj hcIb).2.2.2
      have hle₁ : lp ≤ uMax lp l := Nat.le_max_left lp l
      have hle₂ : l ≤ uMax lp l := Nat.le_max_right lp l
      have hv : HasZeroType Δ v (interpIPoly I D D Pa [idx']) :=
        HasQTypeM.conv (demote_to_zero hv₀)
          (interpIPoly_wf_level hwf hwf hPa (EnvTyped.singleton hidx'))
          (Conv.interpIPoly_param I D D [idx'] hcP)
      have hrec : HasQTypeM .zero Δ
          (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length))
          (.lam .zero (.box I .unitTy) (.lam .one (.ibox I D (rename (· + 1) Pa) (.var 0))
            (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M) (rename (· + 2) step) (.var 1) (.var 0))))
          (.pi .zero (.box I .unitTy) (.pi .one (.ibox I D (rename (· + 1) Pa) (.var 0)) M)) := by
        let Γ₁ := Term.box I .unitTy :: Δ
        let Γ₂ := Term.ibox I D (rename (· + 1) Pa) (.var 0) :: Γ₁
        have hM_wk : HasZeroType (.ibox I D (rename (· + 1) (rename (· + 2) Pa)) (.var 0) :: .box I .unitTy :: Γ₂)
            (rename (liftRen (liftRen (· + 2))) M) (.univ l) := by
          simpa [HasZeroType, Γ₂, Γ₁, rename, liftRen, zeroVec, rename_lift1_shift] using
            hasQTypeM_weaken_under2_prefix [.ibox I D (rename (· + 1) Pa) (.var 0), .box I .unitTy] hM
        have hst_wk : HasQTypeM .zero Γ₂
            (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Γ₂.length))
            (rename (· + 2) step) (indIBoxStepTy I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M)) := by
          have hw := hasQTypeM_weaken_prefix [.ibox I D (rename (· + 1) Pa) (.var 0), .box I .unitTy] hst0
          rw [rename_indIBoxStepTy] at hw
          dsimp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at hw
          have hz : zeroVec 2 ++ zeroVec Δ.length =
              scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Γ₂.length) := by
            simp [Γ₂, Γ₁, Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec]
          rw [hz] at hw; exact hw
        have hPa₁ : HasZeroType Γ₁ (rename (· + 1) Pa) (.univ lp) := hasQTypeM_weaken0 hPa
        have hPa₂ : HasZeroType Γ₂ (rename (· + 2) Pa) (.univ lp) :=
          hasQTypeM_weaken_prefix [.ibox I D (rename (· + 1) Pa) (.var 0), .box I .unitTy] hPa
        have hren0 : rename (· + 1) (Term.ibox I D (rename (· + 1) Pa) (.var 0)) =
            .ibox I D (rename (· + 2) Pa) (.var 1) := by
          show Term.ibox I D (rename (· + 1) (rename (· + 1) Pa)) (.var 1) = _
          rw [rename_rename]
        have hi1 : HasZeroType Γ₂ (.var 1) (.box I .unitTy) := HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
        have hx0 : HasZeroType Γ₂ (.var 0) (.ibox I D (rename (· + 2) Pa) (.var 1)) :=
          HasZeroType.varAt rfl hren0 (HasQTypeM.ibox hwf hPa₂ hi1)
        have hib : HasQTypeM .zero Γ₂ (Grade.mul Mode.zero.toGrade .one :: zeroVec Γ₁.length)
            (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M) (rename (· + 2) step) (.var 1) (.var 0)) M := by
          have hib0 := HasQTypeM.indIBox (σ := .zero) (zeroVec_length _) hwf hPa₂ hM_wk hst_wk hi1 hx0
          have hsub2 : subst2 (.var 1) (.var 0) (rename (liftRen (liftRen (· + 2))) M) = M := by
            rw [subst2, psubst_rename]; exact psubst_eq_id M (fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)
          rw [hsub2] at hib0
          have hz : addVec (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Γ₂.length)) (zeroVec Γ₂.length) =
              Grade.mul Mode.zero.toGrade .one :: zeroVec Γ₁.length := by
            simp [Γ₂, Γ₁, Mode.toGrade, Grade.mul, addVec_zeroVec]
            rfl
          rw [hz] at hib0; exact hib0
        have hi0_1 : HasZeroType Γ₁ (.var 0) (.box I .unitTy) := HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
        have hIb1 : HasZeroType Γ₁ (.ibox I D (rename (· + 1) Pa) (.var 0)) (.univ lp) :=
          HasQTypeM.ibox hwf hPa₁ hi0_1
        have hlam1 : HasZeroType Γ₁ (.lam .one (.ibox I D (rename (· + 1) Pa) (.var 0))
            (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M) (rename (· + 2) step) (.var 1) (.var 0)))
            (.pi .one (.ibox I D (rename (· + 1) Pa) (.var 0)) M) :=
          HasQTypeM.lam hIb1 hM hib
        have hPi1 := HasQTypeM.pi (σ := .zero) (q := .one) hIb1 hM
        simpa [Mode.toGrade, Grade.mul, scaleVec_zero] using
          HasQTypeM.lam (HasQTypeM.box HasQTypeM.unitTy) hPi1 hlam1
      have hlift := liftAllIPoly_typing (zeroVec_length _) hwf hwf (HasQTypeM.cumul_le hle₁ hPa)
        (EnvTyped.singleton hidx') (HasQTypeM.cumul_le hle₂ hM) hrec hv
      simp only [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, addVec_zeroVec] at hlift
      have happ0 : HasZeroType Δ (.app .zero step idx')
          (.pi .zero (interpIPoly I D D Pa [idx'])
            (.pi .one (allIPoly I D D (rename (· + 1) Pa) [rename (· + 1) idx'] (rename (liftRen (liftRen (· + 1))) M) (.var 0))
              (subst2 (rename (· + 2) idx') (.iroll I D (rename (· + 2) Pa) (rename (· + 2) idx') (.var 1))
                (rename (liftRen (liftRen (· + 2))) M)))) := by
        have ha := HasZeroType.app hst0 hidx'
        rwa [subst0_indIBoxStepTy_idx] at ha
      have happ1 : HasZeroType Δ (.app .zero (.app .zero step idx') v)
          (.pi .one (allIPoly I D D Pa [idx'] M v)
            (rename (· + 1) (subst2 idx' (.iroll I D Pa idx' v) M))) := by
        have ha := HasZeroType.app happ0 hv
        rwa [subst0_indIBoxStepTy_arg] at ha
      have happ2 := HasZeroType.app happ1 hlift
      rw [subst0_rename_one] at happ2
      exact HasQTypeM.conv happ2 (subst2_ibox_wf hM hidx hs0)
        (Conv.subst2 hcidx
          (Conv.map (fun hp => ParRed.iroll hp (ParRed.refl idx') (ParRed.refl v)) hcP.symm)
          (Conv.refl M))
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
      obtain ⟨_, _, _, hv₀, hstComp⟩ := ret_typing_invM hm0
      have hv : HasZeroType Δ v Dom :=
        HasQTypeM.subType (demote_to_zero hv₀) hDom (subType_comp_inv hstComp)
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
  | eqTy | refl | emptyTy | unitTy | star | sumTy | inl | inr
  | box | roll | nuBox | unfoldNu | ibox | iroll | isect
  | isectIntro | compTy => cases hstep
  | subUsage _ hsub ih => exact HasQTypeM.subUsage (ih hstep rfl) hsub
  | subType _ hB hsub ih _ => exact HasQTypeM.subType (ih hstep hm) hB hsub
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
      obtain ⟨γ₁', B₀, _, _, hsub₁, hA₀, _, hbody, hsubPi⟩ := lam_typing_inv hf
      obtain ⟨_, hconvDom, hsubCod⟩ := subType_pi_inv hsubPi
      have ha' : HasQTypeM (Mode.ofGrade q) Δ γ₂ a A₀ :=
        HasQTypeM.conv ha hA₀ (Conv.symm hconvDom)
      obtain ⟨_, hCod_zero⟩ := hCod_wf
      exact HasQTypeM.subUsage
        (HasQTypeM.subType (qtt_substitution hbody ha') hCod_zero
          (SubType.subst0 (Conv.refl a) hsubCod))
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
      obtain ⟨_, _, _, _, _, hstEq⟩ := refl_typing_invM hp
      obtain ⟨_, hzx, hzy⟩ := subType_eqTy_inv hstEq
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
  | @indBox _ Δ γ_s γ_n P Pa M step scrut lp l hlen_s hPa hM hst hs _ _ _ ihs =>
    subst hm
    simp only [Mode.toGrade, Grade.one_mul] at hst ⊢
    cases hstep with
    | @indBoxScrut _ _ _ _ _ s' hss =>
      have hres : HasQType Δ (addVec (scaleVec .omega γ_s) γ_n)
          (.indBox P Pa M step s') (subst0 s' M) := by
        simpa [Mode.toGrade, Grade.one_mul] using
          HasQTypeM.indBox (σ := .one) hlen_s hPa hM
            (by simpa [Mode.toGrade, Grade.one_mul] using hst) (ihs hss rfl)
      exact HasQTypeM.conv hres (qtt_type_subst_zero hM hs)
        (Conv.subst0 (Conv.symm (nonComp_step_to_conv hs
          (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hss)) (Conv.refl M))
    | @indBoxBeta _ _ Pb _ _ v =>
      obtain ⟨γ_v, hsub_v, _, hv₀, hcBox⟩ := roll_typing_invM hs
      have hcP : Conv Pb Pa := (box_inj hcBox).2
      have hle₁ : lp ≤ uMax lp l := Nat.le_max_left lp l
      have hle₂ : l ≤ uMax lp l := Nat.le_max_right lp l
      have hBox : HasZeroType Δ (.box P Pa) (.univ lp) := HasQTypeM.box hPa
      have hv : HasQType Δ γ_v v (interpPoly P Pa (.box P Pa)) :=
        HasQTypeM.conv hv₀ (interpPoly_wf_level P hPa hBox)
          (Conv.interpPoly P hcP (Conv.box_cong P hcP))
      have hrec : HasQTypeM .one Δ (scaleVec (Grade.mul Mode.one.toGrade .omega) γ_s)
          (.lam .one (.box P Pa) (.indBox P (rename (· + 1) Pa) (rename (liftRen (· + 1)) M) (rename (· + 1) step) (.var 0)))
          (.pi .one (.box P Pa) M) := by
        have hPa₁ : HasZeroType (.box P Pa :: Δ) (rename (· + 1) Pa) (.univ lp) :=
          hasQTypeM_weaken0 hPa
        have hM_wk : HasZeroType (.box P (rename (· + 1) Pa) :: .box P Pa :: Δ) (rename (liftRen (· + 1)) M) (.univ l) := by
          simpa [HasZeroType, rename, zeroVec] using hasQTypeM_weaken_under1 (W := .box P Pa) hM
        have hst_wk : HasQTypeM .one (.box P Pa :: Δ)
            (scaleVec (Grade.mul Mode.one.toGrade .omega) (.zero :: γ_s))
            (rename (· + 1) step) (indBoxStepTy P (rename (· + 1) Pa) (rename (liftRen (· + 1)) M)) := by
          have hw := hasQTypeM_weaken0 (W := .box P Pa) hst
          rw [rename_indBoxStepTy] at hw
          simpa [Mode.toGrade, scaleVec] using hw
        have hv0_var : HasQType (.box P Pa :: Δ) (.one :: zeroVec Δ.length) (.var 0)
            (.box P (rename (· + 1) Pa)) :=
          HasQTypeM.var (σ := .one) (Γ := .box P Pa :: Δ) (i := 0) (A₀ := .box P Pa) rfl (HasQTypeM.box hPa₁)
        have hib := HasQTypeM.indBox (σ := .one) (by simp [hlen_s]) hPa₁ hM_wk hst_wk hv0_var
        have hsub0 : subst0 (.var 0) (rename (liftRen (· + 1)) M) = M := by
          rw [subst0, psubst_rename]; exact psubst_eq_id M (fun | 0 => rfl | _ + 1 => rfl)
        rw [hsub0] at hib
        have hib_vec : addVec (scaleVec (Grade.mul Mode.one.toGrade .omega) (.zero :: γ_s))
            (.one :: zeroVec Δ.length) =
            Grade.mul Mode.one.toGrade .one :: scaleVec .omega γ_s := by
          simp only [Mode.toGrade, Grade.one_mul, scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
          congr 1; rw [← hlen_s, ← scaleVec_length .omega γ_s]; exact addVec_zero
        rw [hib_vec] at hib
        exact HasQTypeM.lam hBox hM hib
      have hlift := liftAllPoly_typing P hlen_s (HasQTypeM.cumul_le hle₁ hPa)
        (HasQTypeM.cumul_le hle₁ hBox) (HasQTypeM.cumul_le hle₂ hM) hrec hv
      simp only [Mode.toGrade, Grade.one_mul] at hlift
      have happ0 : HasQType Δ (scaleVec .omega γ_s) (.app .zero step v)
          (.pi .one (allPoly P Pa (.box P Pa) M v) (rename (· + 1) (subst0 (.roll P Pa v) M))) := by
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
      exact HasQTypeM.subUsage
        (HasQTypeM.conv happ1 (qtt_type_subst_zero hM hs)
          (Conv.subst0 (Conv.roll_param_cong P hcP.symm v) (Conv.refl M)))
        (addVec_mono (subUsage_refl _) hsub_v)
  | @outNu _ Δ _ P Pa t _ hPa ht _ iht =>
    subst hm
    cases hstep with
    | outNuScrut hts => exact HasQTypeM.outNu hPa (iht hts rfl)
    | @outNuBeta _ _ Pb S coalg seed =>
      obtain ⟨γ_c, γ_s, lS, hlen_c, hsub_u, _, hS, hc₀, hs, hcNu⟩ := unfoldNu_typing_invM ht
      have hcP : Conv Pb Pa := (nuBox_inj hcNu).2
      obtain ⟨_, hNuTy⟩ := qtt_type_regularity ht
      obtain ⟨lp, hPa⟩ := nuBox_type_inv hNuTy
      have hle₁ : lp ≤ uMax lp lS := Nat.le_max_left lp lS
      have hle₂ : lS ≤ uMax lp lS := Nat.le_max_right lp lS
      have hPaL := HasQTypeM.cumul_le hle₁ hPa
      have hSL := HasQTypeM.cumul_le hle₂ hS
      have hFS : HasZeroType Δ (interpPoly P Pa S) (.univ (uMax lp lS)) :=
        interpPoly_wf_level P hPaL hSL
      have hPiTy := HasQTypeM.pi (σ := .zero) (q := .one) hS (hasQTypeM_weaken0 (W := S) hFS)
      have hc := HasQTypeM.conv hc₀ hPiTy
        (Conv.map (fun hp => ParRed.pi (ParRed.refl S) hp)
          ((Conv.interpPoly P hcP (Conv.refl S)).rename (· + 1)))
      simp only [Mode.toGrade, Grade.one_mul] at hc hsub_u
      have hcs : HasQType Δ (addVec (scaleVec .omega γ_c) γ_s) (.app .one coalg seed) (interpPoly P Pa S) := by
        have ha := HasQTypeM.app (σ := .one) hc hs
        simp only [Mode.toGrade, Grade.one_mul, scaleVec_one, subst0_rename_one] at ha
        exact ha
      have hf : HasQTypeM .one Δ (scaleVec (Grade.mul Mode.one.toGrade .omega) γ_c)
          (.lam .one S (.unfoldNu P (rename (· + 1) Pa) (rename (· + 1) S) (rename (· + 1) coalg) (.var 0)))
          (.pi .one S (rename (· + 1) (.nuBox P Pa))) := by
        have hS₁ := hasQTypeM_weaken0 (W := S) hS
        have hPa₁ : HasZeroType (S :: Δ) (rename (· + 1) Pa) (.univ lp) := hasQTypeM_weaken0 hPa
        have hc₁ : HasQTypeM .one (S :: Δ)
            (scaleVec (Grade.mul Mode.one.toGrade .omega) (.zero :: γ_c))
            (rename (· + 1) coalg)
            (.pi .one (rename (· + 1) S) (rename (· + 1) (interpPoly P (rename (· + 1) Pa) (rename (· + 1) S)))) := by
          have hw := hasQTypeM_weaken0 (W := S) hc
          have hren : rename (liftRen (· + 1)) (rename (· + 1) (interpPoly P Pa S)) =
              rename (· + 1) (interpPoly P (rename (· + 1) Pa) (rename (· + 1) S)) := by
            rw [rename_rename, ← rename_interpPoly, rename_rename]
            exact rename_ext _ (fun _ => rfl)
          simpa [Mode.toGrade, scaleVec, rename, hren] using hw
        have hx0 : HasQType (S :: Δ) (.one :: zeroVec Δ.length) (.var 0) (rename (· + 1) S) :=
          HasQTypeM.var (σ := .one) (Γ := S :: Δ) (i := 0) (A₀ := S) rfl hS₁
        have hunf := HasQTypeM.unfoldNu (σ := .one) (by simp [hlen_c]) hPa₁ hS₁ hc₁ hx0
        have hunf_vec : addVec (scaleVec (Grade.mul Mode.one.toGrade .omega) (.zero :: γ_c))
            (.one :: zeroVec Δ.length) =
            Grade.mul Mode.one.toGrade .one :: scaleVec .omega γ_c := by
          simp only [Mode.toGrade, Grade.one_mul, scaleVec, addVec, Grade.mul_zero, Grade.zero_add]
          congr 1; rw [← hlen_c, ← scaleVec_length .omega γ_c]; exact addVec_zero
        rw [hunf_vec] at hunf
        exact HasQTypeM.lam hS (HasQTypeM.nuBox hPa₁) hunf
      have hmap := mapPoly_typing P hlen_c hPaL hSL
        (HasQTypeM.cumul_le hle₁ (HasQTypeM.nuBox hPa)) hf hcs
      simp only [Mode.toGrade, Grade.one_mul] at hmap
      have hlen_s := hasQTypeM_length hs
      have hvec : addVec (scaleVec .omega γ_c) (addVec (scaleVec .omega γ_c) γ_s) =
          addVec (scaleVec .omega γ_c) γ_s := by
        rw [← addVec_assoc rfl (by simp [hlen_c, hlen_s]), omega_addVec_idem]
      rw [hvec] at hmap
      exact HasQTypeM.subUsage hmap hsub_u
  | @indIBox _ Δ γ_s γ_n I D Pa M step idx scrut lp l hlen_s hwf hPa hM hst hidx hs _ _ _ _ ihs =>
    subst hm
    simp only [Mode.toGrade, Grade.one_mul] at hst ⊢
    cases hstep with
    | @indIBoxScrut _ _ _ _ _ _ _ s' hss =>
      have hres : HasQType Δ (addVec (scaleVec .omega γ_s) γ_n)
          (.indIBox I D Pa M step idx s') (subst2 idx s' M) := by
        simpa [Mode.toGrade, Grade.one_mul] using
          HasQTypeM.indIBox (σ := .one) hlen_s hwf hPa hM
            (by simpa [Mode.toGrade, Grade.one_mul] using hst) hidx (ihs hss rfl)
      exact HasQTypeM.conv hres (subst2_ibox_wf hM hidx hs)
        (Conv.subst2 (Conv.refl idx)
          (Conv.symm (nonComp_step_to_conv hs (fun D hc => nomatch conv_typeHead_eq hc rfl rfl) hss))
          (Conv.refl M))
    | @indIBoxBeta _ _ _ Pb _ _ _ idx' v =>
      obtain ⟨γ_v, hsub_v, _, _, hidx', hv₀, hcIb⟩ := iroll_typing_invM hs
      have hcP : Conv Pb Pa := (ibox_inj hcIb).2.2.1
      have hcidx : Conv idx' idx := (ibox_inj hcIb).2.2.2
      have hle₁ : lp ≤ uMax lp l := Nat.le_max_left lp l
      have hle₂ : l ≤ uMax lp l := Nat.le_max_right lp l
      have hv : HasQType Δ γ_v v (interpIPoly I D D Pa [idx']) :=
        HasQTypeM.conv hv₀ (interpIPoly_wf_level hwf hwf hPa (EnvTyped.singleton hidx'))
          (Conv.interpIPoly_param I D D [idx'] hcP)
      have hrec : HasQTypeM .one Δ (scaleVec (Grade.mul Mode.one.toGrade .omega) γ_s)
          (.lam .zero (.box I .unitTy) (.lam .one (.ibox I D (rename (· + 1) Pa) (.var 0))
            (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M) (rename (· + 2) step) (.var 1) (.var 0))))
          (.pi .zero (.box I .unitTy) (.pi .one (.ibox I D (rename (· + 1) Pa) (.var 0)) M)) := by
        let Γ₁ := Term.box I .unitTy :: Δ
        let Γ₂ := Term.ibox I D (rename (· + 1) Pa) (.var 0) :: Γ₁
        have hM_wk : HasZeroType (.ibox I D (rename (· + 1) (rename (· + 2) Pa)) (.var 0) :: .box I .unitTy :: Γ₂)
            (rename (liftRen (liftRen (· + 2))) M) (.univ l) := by
          simpa [HasZeroType, Γ₂, Γ₁, rename, liftRen, zeroVec, rename_lift1_shift] using
            hasQTypeM_weaken_under2_prefix [.ibox I D (rename (· + 1) Pa) (.var 0), .box I .unitTy] hM
        have hst_wk : HasQTypeM .one Γ₂
            (scaleVec (Grade.mul Mode.one.toGrade .omega) (.zero :: .zero :: γ_s))
            (rename (· + 2) step) (indIBoxStepTy I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M)) := by
          have hw := hasQTypeM_weaken_prefix [.ibox I D (rename (· + 1) Pa) (.var 0), .box I .unitTy] hst
          rw [rename_indIBoxStepTy] at hw
          simpa [Γ₂, Γ₁, Mode.toGrade, scaleVec, zeroVec] using hw
        have hPa₁ : HasZeroType Γ₁ (rename (· + 1) Pa) (.univ lp) := hasQTypeM_weaken0 hPa
        have hPa₂ : HasZeroType Γ₂ (rename (· + 2) Pa) (.univ lp) :=
          hasQTypeM_weaken_prefix [.ibox I D (rename (· + 1) Pa) (.var 0), .box I .unitTy] hPa
        have hren0 : rename (· + 1) (Term.ibox I D (rename (· + 1) Pa) (.var 0)) =
            .ibox I D (rename (· + 2) Pa) (.var 1) := by
          show Term.ibox I D (rename (· + 1) (rename (· + 1) Pa)) (.var 1) = _
          rw [rename_rename]
        have hi1 : HasZeroType Γ₂ (.var 1) (.box I .unitTy) := HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
        have hx0 : HasQType Γ₂ (.one :: .zero :: zeroVec Δ.length) (.var 0) (.ibox I D (rename (· + 2) Pa) (.var 1)) :=
          HasQType.varAt rfl hren0 (HasQTypeM.ibox hwf hPa₂ hi1)
        have hib := HasQTypeM.indIBox (σ := .one) (by simp [Γ₂, Γ₁, hlen_s]) hwf hPa₂ hM_wk hst_wk hi1 hx0
        have hsub2 : subst2 (.var 1) (.var 0) (rename (liftRen (liftRen (· + 2))) M) = M := by
          rw [subst2, psubst_rename]; exact psubst_eq_id M (fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)
        rw [hsub2] at hib
        have hib_vec : addVec (scaleVec (Grade.mul Mode.one.toGrade .omega) (.zero :: .zero :: γ_s))
            (.one :: .zero :: zeroVec Δ.length) =
            Grade.mul Mode.one.toGrade .one :: Grade.mul Mode.one.toGrade .zero :: scaleVec .omega γ_s := by
          simp only [Mode.toGrade, Grade.one_mul, Grade.mul_zero, scaleVec, addVec, Grade.zero_add]
          congr 2; rw [← hlen_s, ← scaleVec_length .omega γ_s]; exact addVec_zero
        rw [hib_vec] at hib
        have hi0_1 : HasZeroType Γ₁ (.var 0) (.box I .unitTy) := HasZeroType.varAt rfl rfl (HasQTypeM.box HasQTypeM.unitTy)
        have hIb1 : HasZeroType Γ₁ (.ibox I D (rename (· + 1) Pa) (.var 0)) (.univ lp) :=
          HasQTypeM.ibox hwf hPa₁ hi0_1
        have hlam1 := HasQTypeM.lam hIb1 hM hib
        have hPi1 := HasQTypeM.pi (σ := .zero) (q := .one) hIb1 hM
        exact HasQTypeM.lam (HasQTypeM.box HasQTypeM.unitTy) hPi1 hlam1
      have hlift := liftAllIPoly_typing hlen_s hwf hwf (HasQTypeM.cumul_le hle₁ hPa)
        (EnvTyped.singleton hidx') (HasQTypeM.cumul_le hle₂ hM) hrec hv
      simp only [Mode.toGrade, Grade.one_mul] at hlift
      have hsc0 : addVec (scaleVec .omega γ_s)
          (scaleVec (Grade.mul Mode.one.toGrade .zero) (zeroVec Δ.length)) =
          scaleVec .omega γ_s := by
        simp only [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length]
        rw [← hlen_s, ← scaleVec_length .omega γ_s]; exact addVec_zero
      have happ0 : HasQType Δ (scaleVec .omega γ_s) (.app .zero step idx')
          (.pi .zero (interpIPoly I D D Pa [idx'])
            (.pi .one (allIPoly I D D (rename (· + 1) Pa) [rename (· + 1) idx'] (rename (liftRen (liftRen (· + 1))) M) (.var 0))
              (subst2 (rename (· + 2) idx') (.iroll I D (rename (· + 2) Pa) (rename (· + 2) idx') (.var 1))
                (rename (liftRen (liftRen (· + 2))) M)))) := by
        have ha := HasQTypeM.app (σ := .one) hst hidx'
        rw [subst0_indIBoxStepTy_idx, hsc0] at ha; exact ha
      have happ1 : HasQType Δ (scaleVec .omega γ_s) (.app .zero (.app .zero step idx') v)
          (.pi .one (allIPoly I D D Pa [idx'] M v)
            (rename (· + 1) (subst2 idx' (.iroll I D Pa idx' v) M))) := by
        have ha := HasQTypeM.app (σ := .one) happ0 (demote_to_zero hv)
        rw [subst0_indIBoxStepTy_arg, hsc0] at ha; exact ha
      have happ2 := HasQTypeM.app (σ := .one) happ1 hlift
      simp only [Mode.toGrade, Grade.one_mul, scaleVec_one, subst0_rename_one] at happ2
      have hlen_v := hasQTypeM_length hv
      have hvec : addVec (scaleVec .omega γ_s) (addVec (scaleVec .omega γ_s) γ_v) =
          addVec (scaleVec .omega γ_s) γ_v := by
        rw [← addVec_assoc rfl (by simp [hlen_s, hlen_v]), omega_addVec_idem]
      rw [hvec] at happ2
      have hconv := HasQTypeM.conv happ2 (subst2_ibox_wf hM hidx hs)
        (Conv.subst2 hcidx
          (Conv.map (fun hp => ParRed.iroll hp (ParRed.refl idx') (ParRed.refl v)) hcP.symm)
          (Conv.refl M))
      exact HasQTypeM.subUsage hconv (addVec_mono (subUsage_refl _) hsub_v)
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
      obtain ⟨γ_v, A₀, hsub_v, hv₀, hstComp⟩ := ret_typing_inv hm_ty
      have hv : HasQType Δ γ_v v Dom := HasQTypeM.subType hv₀ hDom (subType_comp_inv hstComp)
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
