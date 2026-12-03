/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.LogicalRel

/-!
# Constructive Logical Consistency, Operational Canonicity, & Universal Linearity (`DisplayedSelf.Core.Consistency`)

The fundamental lemma interprets open typing derivations under realizing substitutions.
For closed data it yields pure evaluation to constructor heads. Further observations of
their fields determine a unique numeral or reified polynomial value up to conversion.
`closed_bool_whnf_boundary` exhibits the precise limit of whole-term weak-head evaluation.

The same interpretation proves equality reflection and excludes closed inhabitants of
the empty type. The linearity theorems quantify over every universe level, and
`universal_linear_id_apply` computes the result on arbitrary open type and term arguments.
-/

namespace DisplayedSelf.Core.Consistency

universe u v

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.FunctorialBox (reifyLayer reifyMu reifyMu_mk reifyMu_typed reifyMu_conv_iff)
open DisplayedSelf.Functorial.Desc (Mu Interp fmap)
open DisplayedSelf.Functorial.Dilemma (PolyDesc polyNat)

/-! ## 1. Open Environments & Fundamental Operational Reducibility Lemma -/

/-- Semantic environment satisfaction `SemEnv Φ Γ σ` across all universe levels. -/
def SemEnv (Φ : Nat → Option (Term → Prop)) (Γ : Ctx) (σ : Nat → Term) : Prop :=
  ∀ (i : Nat) (A₀ : Term), lookupCtx Γ i = some A₀ →
    ∃ PA : Term → Prop, SemType Φ (psubst σ (rename (· + (i + 1)) A₀)) PA ∧ PA (σ i)

theorem semEnv_nil (Φ : Nat → Option (Term → Prop)) (σ : Nat → Term) : SemEnv Φ [] σ :=
  fun i _ hlk => by cases i <;> cases hlk

theorem semEnv_cons {Φ : Nat → Option (Term → Prop)} {Γ : Ctx} {σ : Nat → Term}
    {A a : Term} {PA : Term → Prop}
    (hΓ : SemEnv Φ Γ σ) (hA : SemType Φ (psubst σ A) PA) (ha : PA a) :
    SemEnv Φ (A :: Γ) (consSub a σ) := by
  intro i A₀ hlk
  cases i with
  | zero =>
    simp only [lookupCtx, Option.some.injEq] at hlk; subst hlk
    have hsh : psubst (consSub a σ) (rename (· + 1) A) = psubst σ A := by
      rw [psubst_rename]; exact psubst_ext A (fun _ => rfl)
    rw [hsh]; exact ⟨PA, hA, ha⟩
  | succ j =>
    simp only [lookupCtx] at hlk
    obtain ⟨PJ, hPJ, hj⟩ := hΓ j A₀ hlk
    have hsh : psubst (consSub a σ) (rename (· + (j + 2)) A₀) =
        psubst σ (rename (· + (j + 1)) A₀) := by
      rw [psubst_rename, psubst_rename]; exact psubst_ext A₀ (fun _ => rfl)
    rw [hsh]; exact ⟨PJ, hPJ, hj⟩

private theorem stepTy_sub1 (I : PPolyDesc) (D : IPolyDesc) (Pa i : Term) :
    subst0 i (interpIPoly I D D (rename (· + 1) Pa) [.var 0]) = interpIPoly I D D Pa [i] := by
  dsimp only [subst0]
  rw [psubst_interpIPoly]
  simp only [List.map_cons, List.map_nil, psubst, consSub, psubst_cons_rename_one]

private theorem stepTy_sub2 (I : PPolyDesc) (D : IPolyDesc) (Pa M i v : Term) :
    psubst (consSub v (consSub i varSub))
        (allIPoly I D D (rename (· + 2) Pa) [.var 1]
          (rename (liftRen (liftRen (· + 2))) M) (.var 0)) =
      allIPoly I D D Pa [i] M v := by
  rw [psubst_allIPoly, psubst_cons2_rename_two, psubst_lift2_cons2_renameLift2]
  rfl

private theorem stepTy_sub3 (I : PPolyDesc) (D : IPolyDesc) (Pa M i v ih : Term) :
    psubst (consSub ih (consSub v (consSub i varSub)))
        (subst2 (.var 2) (.iroll I D (rename (· + 3) Pa) (.var 2) (.var 1))
          (rename (liftRen (liftRen (· + 3))) M)) =
      subst2 i (.iroll I D Pa i v) M := by
  rw [psubst_subst2_comm]
  have hPa : psubst (consSub ih (consSub v (consSub i varSub))) (rename (· + 3) Pa) = Pa := by
    rw [psubst_rename]; exact (psubst_ext Pa (fun _ => rfl)).trans (psubst_varSub Pa)
  have hM : psubst (liftSub (liftSub (consSub ih (consSub v (consSub i varSub)))))
      (rename (liftRen (liftRen (· + 3))) M) = M := by
    rw [psubst_rename]
    refine (psubst_ext M (σ₂ := varSub) ?_).trans (psubst_varSub M)
    intro j
    match j with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  dsimp only [psubst]
  rw [hPa, hM]
  rfl

private theorem semIBox_idx_valid {I : PPolyDesc} {D : IPolyDesc} {Pa : Term} {PPa : Term → Prop}
    {i x : Term} (h : SemIBox I D Pa PPa i x) :
    ∃ i', Conv i' i ∧ SemBox I .unitTy (fun u => PureSteps u .star) i' ∧
      SemIBox I D Pa PPa i' x := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => exact hn.elim
  | succ n =>
    obtain ⟨Pb, i', v, hr, hc, hi, hI, hv⟩ := hn
    exact ⟨i', hi, hI, n + 1, Pb, i', v, hr, hc, Conv.refl _, hI, hv⟩

/-- **Fundamental Operational Reducibility Lemma (`fundamental_lemma`)**:
Every well-typed `λ_GDS` judgment `Γ ; γ ⊢^σ_m t : T` (at any universe level `l : Nat`, including
dependent `indBox` elimination, `cumul`, `isect`, and `fixComp`) maps every semantically valid
environment `σ` into a semantic inhabitant of `psubst σ T`. -/
theorem fundamental_lemma {Φ : Nat → Option (Term → Prop)}
    (hΦ : ∀ k P, Φ k = some P → PredStepClosed P)
    {σ_m : Mode} {Γ : Ctx} {γ : Usage} {t T : Term}
    (ht : HasQTypeM σ_m Γ γ t T) :
    ∀ {σ : Nat → Term}, SemEnv Φ Γ σ →
      ∃ PT : Term → Prop, SemType Φ (psubst σ T) PT ∧ PT (psubst σ t) := by
  induction ht with
  | var hlk _ _ => intro _ henv; exact henv _ _ hlk
  | univ l => intro _ _; exact univ_semType_intro (l + 1) (interpLevel_univ Φ l)
  | @pi _ _ q A B l₁ l₂ _ _ ihA ihB =>
    intro σ henv
    obtain ⟨PU₁, hU₁, hA_in⟩ := ihA henv; obtain ⟨PA, hPA⟩ := univ_semType_extract l₁ hU₁ hA_in
    let lm := uMax l₁ l₂
    have hB_ex : ∀ a, PA a → ∃ PB, InterpLevel Φ lm (subst0 a (psubst (liftSub σ) B)) PB := by
      intro a ha; obtain ⟨PU₂, hU₂, hB_in⟩ := ihB (semEnv_cons henv ⟨l₁, hPA⟩ ha)
      rw [psubst_consSub_eq_subst0] at hB_in
      obtain ⟨PB, hPB⟩ := univ_semType_extract l₂ hU₂ hB_in
      exact ⟨PB, interpLevel_mono (Nat.le_max_right l₁ l₂) hPB⟩
    exact univ_semType_intro lm (InterpLayer.pi (Conv.refl _)
      (interpLevel_mono (Nat.le_max_left l₁ l₂) hPA) (mkFamilyLevel lm hB_ex) (fun _ => Iff.rfl))
  | @lam _ _ _ q A B body l₁ l₂ _ _ _ ihA ihB ihbody =>
    intro σ henv
    obtain ⟨PU₁, hU₁, hA_in⟩ := ihA henv; obtain ⟨PA, hPA⟩ := univ_semType_extract l₁ hU₁ hA_in
    let lm := uMax l₁ l₂
    let B' := psubst (liftSub σ) B; let body' := psubst (liftSub σ) body
    have hB_ex : ∀ a, PA a → ∃ PB, InterpLevel Φ lm (subst0 a B') PB := by
      intro a ha; obtain ⟨PU₂, hU₂, hB_in⟩ := ihB (semEnv_cons henv ⟨l₁, hPA⟩ ha)
      rw [psubst_consSub_eq_subst0] at hB_in
      obtain ⟨PB, hPB⟩ := univ_semType_extract l₂ hU₂ hB_in
      exact ⟨PB, interpLevel_mono (Nat.le_max_right l₁ l₂) hPB⟩
    let FB : Term → Term → Prop := fun a u => ∃ Pb, InterpLevel Φ lm (subst0 a B') Pb ∧ Pb u
    have hFB := mkFamilyLevel lm hB_ex
    refine ⟨fun f => ∀ a, PA a → FB a (.app q f a),
      ⟨lm, InterpLayer.pi (Conv.refl _) (interpLevel_mono (Nat.le_max_left l₁ l₂) hPA) hFB (fun _ => Iff.rfl)⟩,
      fun a ha => ?_⟩
    obtain ⟨PB_body, hSB_body, hval_body⟩ := ihbody (semEnv_cons henv ⟨l₁, hPA⟩ ha)
    rw [psubst_consSub_eq_subst0] at hSB_body hval_body
    exact interpLevel_pred_step hΦ (hFB a ha) (PureSteps.single PureStep.appBeta)
      ((semType_det hSB_body ⟨lm, hFB a ha⟩ (Conv.refl _) _).mp hval_body)
  | @app _ _ _ _ q A B f a _ _ ihf iha =>
    intro σ henv
    obtain ⟨PF, ⟨lf, hSF⟩, hf_val⟩ := ihf henv
    obtain ⟨PA_arg, hSA, ha_val⟩ := iha henv
    dsimp only [psubst] at hSF hf_val ⊢
    cases hSF with
    | pi hcPi hPA hFB hiff =>
      obtain ⟨hq, hcA, hcB⟩ := pi_inj hcPi; subst hq
      have ha_in := (semType_det hSA ⟨lf, hPA⟩ hcA _).mp ha_val
      rw [psubst_subst0_comm]
      exact ⟨_, ⟨lf, interpLayer_conv (Conv.subst0 (Conv.refl _) hcB) (hFB _ ha_in)⟩,
        ((hiff _).mp hf_val) (psubst σ a) ha_in⟩
    | tvar hcVar _ _ => exact False.elim (conv_var_ne_typeHead (Conv.symm hcVar) rfl)
    | univ _ hc0 _ | empty hc0 _ | unit hc0 _ | eqTy hc0 _ | box hc0 _ _ | nuBox hc0 _ _ | ibox hc0 _ _
    | comp hc0 _ | sumTy hc0 _ _ _ | sigma hc0 _ _ _ | isect hc0 _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq hc0 rfl rfl)
  | @sigma _ _ q A B l₁ l₂ _ _ ihA ihB =>
    intro σ henv
    obtain ⟨PU₁, hU₁, hA_in⟩ := ihA henv; obtain ⟨PA, hPA⟩ := univ_semType_extract l₁ hU₁ hA_in
    let lm := uMax l₁ l₂
    have hB_ex : ∀ a, PA a → ∃ PB, InterpLevel Φ lm (subst0 a (psubst (liftSub σ) B)) PB := by
      intro a ha; obtain ⟨PU₂, hU₂, hB_in⟩ := ihB (semEnv_cons henv ⟨l₁, hPA⟩ ha)
      rw [psubst_consSub_eq_subst0] at hB_in
      obtain ⟨PB, hPB⟩ := univ_semType_extract l₂ hU₂ hB_in
      exact ⟨PB, interpLevel_mono (Nat.le_max_right l₁ l₂) hPB⟩
    exact univ_semType_intro lm (InterpLayer.sigma (Conv.refl _)
      (interpLevel_mono (Nat.le_max_left l₁ l₂) hPA) (mkFamilyLevel lm hB_ex) (fun _ => Iff.rfl))
  | @pair _ _ _ _ q A B a b l₁ l₂ _ _ _ _ ihA ihB iha ihb =>
    intro σ henv
    obtain ⟨PU₁, hU₁, hA_in⟩ := ihA henv; obtain ⟨PA, hPA⟩ := univ_semType_extract l₁ hU₁ hA_in
    let lm := uMax l₁ l₂; let B' := psubst (liftSub σ) B
    have hB_ex : ∀ x, PA x → ∃ PB, InterpLevel Φ lm (subst0 x B') PB := by
      intro x hx; obtain ⟨PU₂, hU₂, hB_in⟩ := ihB (semEnv_cons henv ⟨l₁, hPA⟩ hx)
      rw [psubst_consSub_eq_subst0] at hB_in
      obtain ⟨PB, hPB⟩ := univ_semType_extract l₂ hU₂ hB_in
      exact ⟨PB, interpLevel_mono (Nat.le_max_right l₁ l₂) hPB⟩
    let FB : Term → Term → Prop := fun x u => ∃ Pb, InterpLevel Φ lm (subst0 x B') Pb ∧ Pb u
    have hFB := mkFamilyLevel lm hB_ex
    obtain ⟨PA_a, hSA_a, ha_val⟩ := iha henv
    have ha_in : PA (psubst σ a) := (semType_det hSA_a ⟨l₁, hPA⟩ (Conv.refl _) _).mp ha_val
    obtain ⟨PB_b, hSB_b, hb_val⟩ := ihb henv
    rw [psubst_subst0_comm] at hSB_b
    exact ⟨_, ⟨lm, InterpLayer.sigma (Conv.refl _) (interpLevel_mono (Nat.le_max_left l₁ l₂) hPA) hFB (fun _ => Iff.rfl)⟩,
      ⟨psubst σ A, B', psubst σ a, psubst σ b, PureSteps.refl _, Conv.refl _, Conv.refl _, ha_in,
        (semType_det hSB_b ⟨lm, hFB _ ha_in⟩ (Conv.refl _) _).mp hb_val⟩⟩
  | @letPair _ _ _ _ q r Dom Cod C scrut body l₁ l₂ l₃ _ _ _ _ _ _ ihDom ihCod ihC ihs ihb =>
    intro σ henv
    let Dom' := psubst σ Dom; let Cod' := psubst (liftSub σ) Cod
    let C' := psubst (liftSub σ) C; let scrut' := psubst σ scrut
    let body' := psubst (liftSub (liftSub σ)) body
    obtain ⟨PSig, ⟨ls, hSig⟩, hs_val⟩ := ihs henv
    dsimp only [psubst] at hSig
    cases hSig with
    | sigma hcSig hPA hFB hiff =>
      obtain ⟨hq, hcDom, hcCod⟩ := sigma_inj hcSig; subst hq
      obtain ⟨A₀, B₀, a, b, hps, hcA₀, hcB₀, ha, hb⟩ := (hiff scrut').mp hs_val
      obtain ⟨PU₁, hU₁, hDom_in⟩ := ihDom henv; obtain ⟨PA_Dom, hPADom⟩ := univ_semType_extract l₁ hU₁ hDom_in
      have ha_Dom : PA_Dom a := (semType_det ⟨ls, hPA⟩ ⟨l₁, hPADom⟩ (Conv.symm hcDom) a).mp ha
      obtain ⟨PU₂, hU₂, hCod_in⟩ := ihCod (semEnv_cons henv ⟨l₁, hPADom⟩ ha_Dom)
      rw [psubst_consSub_eq_subst0] at hCod_in
      obtain ⟨PB_Cod, hPBCod⟩ := univ_semType_extract l₂ hU₂ hCod_in
      have hb_Cod : PB_Cod b :=
        (semType_det ⟨ls, hFB a ha⟩ ⟨l₂, hPBCod⟩ (Conv.subst0 (Conv.refl a) (Conv.symm hcCod)) b).mp hb
      have hEnv2 := semEnv_cons (semEnv_cons henv ⟨l₁, hPADom⟩ ha_Dom)
        (by rw [psubst_consSub_eq_subst0]; exact ⟨l₂, hPBCod⟩) hb_Cod
      obtain ⟨PC_pair, hSC_pair, hbody_val⟩ := ihb hEnv2
      rw [psubst_pairMotive] at hSC_pair; rw [psubst_consSub2_eq_subst2] at hbody_val
      have hSigDom : SemType Φ (.sigma q Dom' Cod') PSig :=
        ⟨ls, interpLayer_conv hcSig (InterpLayer.sigma (Conv.refl _) hPA hFB hiff)⟩
      obtain ⟨PUC, hUC, hC_scrut⟩ := ihC (semEnv_cons henv hSigDom hs_val)
      rw [psubst_consSub_eq_subst0] at hC_scrut
      obtain ⟨PC_scrut, hPC_scrut⟩ := univ_semType_extract l₃ hUC hC_scrut
      have hcPair : Conv scrut' (.pair q Dom' Cod' a b) :=
        Conv.trans (pureSteps_to_conv hps)
          (Conv.pair_types (Conv.trans hcA₀ (Conv.symm hcDom)) (Conv.trans hcB₀ (Conv.symm hcCod)))
      rw [psubst_subst0_comm]
      exact ⟨PC_scrut, ⟨l₃, hPC_scrut⟩, interpLevel_pred_step hΦ hPC_scrut
        (PureSteps.trans (PureSteps.letPairScrut hps) (PureSteps.single PureStep.letPairBeta))
        ((semType_det hSC_pair ⟨l₃, hPC_scrut⟩ (Conv.subst0 (Conv.symm hcPair) (Conv.refl C')) _).mp hbody_val)⟩
    | tvar hcVar _ _ => exact False.elim (conv_var_ne_typeHead (Conv.symm hcVar) rfl)
    | univ _ hc0 _ | empty hc0 _ | unit hc0 _ | eqTy hc0 _ | box hc0 _ _ | nuBox hc0 _ _ | ibox hc0 _ _
    | comp hc0 _ | sumTy hc0 _ _ _ | pi hc0 _ _ _ | isect hc0 _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq hc0 rfl rfl)
  | @eqTy _ _ A x y l _ _ _ _ _ _ =>
    intro _ _; exact univ_semType_intro l (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
  | @refl _ _ A x _ _ _ _ _ =>
    intro σ _
    exact ⟨SemEq (psubst σ x) (psubst σ x), ⟨0, InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)⟩,
      ⟨psubst σ x, PureSteps.refl _, Conv.refl _, Conv.refl _⟩⟩
  | @eqElim _ _ _ A C r x y p l₁ l₂ _ _ _ _ _ _ ihA ihC ihr _ ihy ihp =>
    intro σ henv
    let A' := psubst σ A; let C' := psubst (liftSub σ) C
    let r' := psubst σ r; let x' := psubst σ x; let y' := psubst σ y; let p' := psubst σ p
    obtain ⟨PEq, hSEq, hp_val⟩ := ihp henv
    dsimp only [psubst] at hSEq
    obtain ⟨z, hpz, hxz, hyz⟩ :=
      (semType_det hSEq ⟨0, InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)⟩ (Conv.refl _) p').mp hp_val
    obtain ⟨PUA, hUA, hA_in⟩ := ihA henv; obtain ⟨PA, hPA⟩ := univ_semType_extract l₁ hUA hA_in
    obtain ⟨PY_in, hSY, hy_val⟩ := ihy henv
    have hy_PA : PA y' := (semType_det hSY ⟨l₁, hPA⟩ (Conv.refl _) y').mp hy_val
    obtain ⟨PUC, hUC, hCy⟩ := ihC (semEnv_cons henv ⟨l₁, hPA⟩ hy_PA)
    rw [psubst_consSub_eq_subst0] at hCy
    obtain ⟨Py, hPy⟩ := univ_semType_extract l₂ hUC hCy
    obtain ⟨Pr, hSr, hr_val⟩ := ihr henv; rw [psubst_subst0_comm] at hSr
    rw [psubst_subst0_comm]
    exact ⟨Py, ⟨l₂, hPy⟩, interpLevel_pred_step hΦ hPy
      (PureSteps.trans (pureSteps_eqElimScrut hpz) (PureSteps.single PureStep.eqElimBeta))
      ((semType_det hSr ⟨l₂, hPy⟩ (Conv.subst0 (Conv.trans hxz (Conv.symm hyz)) (Conv.refl C')) r').mp hr_val)⟩
  | emptyTy => intro _ _; exact univ_semType_intro 0 (InterpLayer.empty (Conv.refl _) (fun _ => Iff.rfl))
  | absurd _ _ _ ihe =>
    intro _ henv; obtain ⟨_, hSE, he_val⟩ := ihe henv
    exact False.elim ((semType_det hSE ⟨0, InterpLayer.empty (Conv.refl _) (fun _ => Iff.rfl)⟩ (Conv.refl _) _).mp he_val)
  | unitTy => intro _ _; exact univ_semType_intro 0 (InterpLayer.unit (Conv.refl _) (fun _ => Iff.rfl))
  | star =>
    intro _ _; exact ⟨fun u => PureSteps u .star, ⟨0, InterpLayer.unit (Conv.refl _) (fun _ => Iff.rfl)⟩, PureSteps.refl _⟩
  | @unitElim _ _ _ _ C u body l _ _ _ ihC ihu ihb =>
    intro σ henv
    let C' := psubst (liftSub σ) C; let u' := psubst σ u; let b' := psubst σ body
    have hUnit : InterpLevel Φ 0 .unitTy (fun v => PureSteps v .star) := InterpLayer.unit (Conv.refl _) (fun _ => Iff.rfl)
    obtain ⟨_, hSU, hu_val⟩ := ihu henv
    have hu_star : PureSteps u' .star := (semType_det hSU ⟨0, hUnit⟩ (Conv.refl _) u').mp hu_val
    obtain ⟨PUC, hUC, hCu⟩ := ihC (semEnv_cons henv ⟨0, hUnit⟩ hu_star)
    rw [psubst_consSub_eq_subst0] at hCu
    obtain ⟨Pu, hPu⟩ := univ_semType_extract l hUC hCu
    obtain ⟨_, hSb, hb_val⟩ := ihb henv; rw [psubst_subst0_comm] at hSb
    rw [psubst_subst0_comm]
    exact ⟨Pu, ⟨l, hPu⟩, interpLevel_pred_step hΦ hPu
      (PureSteps.trans (PureSteps.unitElimScrut hu_star) (PureSteps.single PureStep.unitElimBeta))
      ((semType_det hSb ⟨l, hPu⟩ (Conv.subst0 (Conv.symm (pureSteps_to_conv hu_star)) (Conv.refl C')) b').mp hb_val)⟩
  | @sumTy _ _ A B l₁ l₂ _ _ ihA ihB =>
    intro _ henv
    obtain ⟨PU₁, hU₁, hA_in⟩ := ihA henv; obtain ⟨PA, hPA⟩ := univ_semType_extract l₁ hU₁ hA_in
    obtain ⟨PU₂, hU₂, hB_in⟩ := ihB henv; obtain ⟨PB, hPB⟩ := univ_semType_extract l₂ hU₂ hB_in
    exact univ_semType_intro (uMax l₁ l₂) (InterpLayer.sumTy (Conv.refl _)
      (interpLevel_mono (Nat.le_max_left l₁ l₂) hPA)
      (interpLevel_mono (Nat.le_max_right l₁ l₂) hPB) (fun _ => Iff.rfl))
  | @inl _ _ _ A B a l₁ l₂ _ _ _ ihA ihB iha =>
    intro σ henv
    obtain ⟨PU₁, hU₁, hA_in⟩ := ihA henv; obtain ⟨PA, hPA⟩ := univ_semType_extract l₁ hU₁ hA_in
    obtain ⟨PU₂, hU₂, hB_in⟩ := ihB henv; obtain ⟨PB, hPB⟩ := univ_semType_extract l₂ hU₂ hB_in
    obtain ⟨_, hSA, ha_val⟩ := iha henv
    exact ⟨_, ⟨uMax l₁ l₂, InterpLayer.sumTy (Conv.refl _)
      (interpLevel_mono (Nat.le_max_left l₁ l₂) hPA)
      (interpLevel_mono (Nat.le_max_right l₁ l₂) hPB) (fun _ => Iff.rfl)⟩,
      Or.inl ⟨psubst σ A, psubst σ B, psubst σ a, PureSteps.refl _, Conv.refl _, Conv.refl _,
        (semType_det hSA ⟨l₁, hPA⟩ (Conv.refl _) _).mp ha_val⟩⟩
  | @inr _ _ _ A B b l₁ l₂ _ _ _ ihA ihB ihb =>
    intro σ henv
    obtain ⟨PU₁, hU₁, hA_in⟩ := ihA henv; obtain ⟨PA, hPA⟩ := univ_semType_extract l₁ hU₁ hA_in
    obtain ⟨PU₂, hU₂, hB_in⟩ := ihB henv; obtain ⟨PB, hPB⟩ := univ_semType_extract l₂ hU₂ hB_in
    obtain ⟨_, hSB, hb_val⟩ := ihb henv
    exact ⟨_, ⟨uMax l₁ l₂, InterpLayer.sumTy (Conv.refl _)
      (interpLevel_mono (Nat.le_max_left l₁ l₂) hPA)
      (interpLevel_mono (Nat.le_max_right l₁ l₂) hPB) (fun _ => Iff.rfl)⟩,
      Or.inr ⟨psubst σ A, psubst σ B, psubst σ b, PureSteps.refl _, Conv.refl _, Conv.refl _,
        (semType_det hSB ⟨l₂, hPB⟩ (Conv.refl _) _).mp hb_val⟩⟩
  | @caseSum _ _ _ _ r C A B scrut l_br r_br l₁ l₂ l₃ _ _ _ _ _ _ _ ihA ihB ihC ihs ihl ihr =>
    intro σ henv
    let A' := psubst σ A; let B' := psubst σ B; let C' := psubst (liftSub σ) C
    let scrut' := psubst σ scrut; let l' := psubst (liftSub σ) l_br; let r' := psubst (liftSub σ) r_br
    obtain ⟨PU₁, hU₁, hA_in⟩ := ihA henv; obtain ⟨PA, hPA⟩ := univ_semType_extract l₁ hU₁ hA_in
    obtain ⟨PU₂, hU₂, hB_in⟩ := ihB henv; obtain ⟨PB, hPB⟩ := univ_semType_extract l₂ hU₂ hB_in
    let lm := uMax l₁ l₂
    have hSum : InterpLevel Φ lm (.sumTy A' B')
        (fun s => (∃ A₀ B₀ x, PureSteps s (.inl A₀ B₀ x) ∧ Conv A₀ A' ∧ Conv B₀ B' ∧ PA x) ∨
                  (∃ A₀ B₀ y, PureSteps s (.inr A₀ B₀ y) ∧ Conv A₀ A' ∧ Conv B₀ B' ∧ PB y)) :=
      InterpLayer.sumTy (Conv.refl _) (interpLevel_mono (Nat.le_max_left l₁ l₂) hPA)
        (interpLevel_mono (Nat.le_max_right l₁ l₂) hPB) (fun _ => Iff.rfl)
    obtain ⟨_, hSSum, hs_val⟩ := ihs henv
    have hs_in := (semType_det hSSum ⟨lm, hSum⟩ (Conv.refl _) scrut').mp hs_val
    obtain ⟨PUC, hUC, hCs⟩ := ihC (semEnv_cons henv ⟨lm, hSum⟩ hs_in)
    rw [psubst_consSub_eq_subst0] at hCs
    obtain ⟨Ps, hPs⟩ := univ_semType_extract l₃ hUC hCs
    rw [psubst_subst0_comm]
    refine ⟨Ps, ⟨l₃, hPs⟩, ?_⟩
    rcases hs_in with ⟨A₀, B₀, a, hps, hcA₀, hcB₀, ha⟩ | ⟨A₀, B₀, b, hps, hcA₀, hcB₀, hb⟩
    · obtain ⟨_, hSl, hl_val⟩ := ihl (semEnv_cons henv ⟨l₁, hPA⟩ ha)
      rw [psubst_inlMotive] at hSl; rw [psubst_consSub_eq_subst0] at hl_val
      have hcInl := Conv.trans (pureSteps_to_conv hps) (Conv.inl_types hcA₀ hcB₀)
      exact interpLevel_pred_step hΦ hPs
        (PureSteps.trans (PureSteps.caseSumScrut hps) (PureSteps.single PureStep.caseSumInl))
        ((semType_det hSl ⟨l₃, hPs⟩ (Conv.subst0 (Conv.symm hcInl) (Conv.refl C')) _).mp hl_val)
    · obtain ⟨_, hSr, hr_val⟩ := ihr (semEnv_cons henv ⟨l₂, hPB⟩ hb)
      rw [psubst_inrMotive] at hSr; rw [psubst_consSub_eq_subst0] at hr_val
      have hcInr := Conv.trans (pureSteps_to_conv hps) (Conv.inr_types hcA₀ hcB₀)
      exact interpLevel_pred_step hΦ hPs
        (PureSteps.trans (PureSteps.caseSumScrut hps) (PureSteps.single PureStep.caseSumInr))
        ((semType_det hSr ⟨l₃, hPs⟩ (Conv.subst0 (Conv.symm hcInr) (Conv.refl C')) _).mp hr_val)
  | @box _ _ P Pa l _ ihPa =>
    intro σ henv
    obtain ⟨PU, hU, hPa_in⟩ := ihPa henv; obtain ⟨PPa, hPPa⟩ := univ_semType_extract l hU hPa_in
    exact univ_semType_intro l (InterpLayer.box (Conv.refl _) hPPa (fun _ => Iff.rfl))
  | @roll _ _ _ P Pa arg l _ _ ihPa iha =>
    intro σ henv
    obtain ⟨PU, hU, hPa_in⟩ := ihPa henv; obtain ⟨PPa, hPPa⟩ := univ_semType_extract l hU hPa_in
    obtain ⟨_, hSA, ha_val⟩ := iha henv
    rw [psubst_interpPoly] at hSA; dsimp only [psubst] at hSA ⊢
    have hBox : InterpLevel Φ l (.box P (psubst σ Pa)) (SemBox P (psubst σ Pa) PPa) :=
      InterpLayer.box (Conv.refl _) hPPa (fun _ => Iff.rfl)
    obtain ⟨h, hpoly_h⟩ := semPoly_semBox_bounded P P
      ((semType_det hSA ⟨l, interpLevel_interpPoly P hPPa hBox⟩ (Conv.refl _) _).mp ha_val)
    exact ⟨_, ⟨l, hBox⟩, ⟨h + 1, psubst σ Pa, psubst σ arg, PureSteps.refl _, Conv.refl _, hpoly_h⟩⟩
  | @indBox _ _ _ _ P Pa M step scrut lp l _ _ _ _ _ ihPa ihM ihst ihs =>
    intro σ henv
    let L := uMax lp l
    let Pa' := psubst σ Pa
    let M' := psubst (liftSub σ) M; let step' := psubst σ step; let scrut' := psubst σ scrut
    obtain ⟨PU, hU, hPa_in⟩ := ihPa henv; obtain ⟨PPa, hPPa₀⟩ := univ_semType_extract lp hU hPa_in
    have hPPa : InterpLevel Φ L Pa' PPa := interpLevel_mono (Nat.le_max_left lp l) hPPa₀
    have hBox : InterpLevel Φ L (.box P Pa') (SemBox P Pa' PPa) :=
      InterpLayer.box (Conv.refl _) hPPa (fun _ => Iff.rfl)
    have hM_ex : ∀ x, SemBox P Pa' PPa x → ∃ Px, InterpLevel Φ L (subst0 x M') Px := by
      intro x hx; obtain ⟨PU, hU, hMx⟩ := ihM (semEnv_cons henv ⟨L, hBox⟩ hx)
      rw [psubst_consSub_eq_subst0] at hMx
      obtain ⟨Px, hPx⟩ := univ_semType_extract l hU hMx
      exact ⟨Px, interpLevel_mono (Nat.le_max_right lp l) hPx⟩
    let FM : Term → Term → Prop := fun x u => ∃ Px, InterpLevel Φ L (subst0 x M') Px ∧ Px u
    have hFM := mkFamilyLevel L hM_ex
    let AllPred : Term → Term → Prop := fun v u =>
      ∃ PAll, InterpLevel Φ L (allPoly P Pa' (.box P Pa') M' v) PAll ∧ PAll u
    have hAllPred : ∀ v, SemPoly P Pa' (.box P Pa') PPa (SemBox P Pa' PPa) v →
        InterpLevel Φ L (allPoly P Pa' (.box P Pa') M' v) (AllPred v) := by
      intro v hv; obtain ⟨P₀, hP₀⟩ := interpLevel_allPoly_ex P hPPa hBox hFM v hv
      refine interpLayer_ext hP₀ fun u => ⟨fun hu => ⟨P₀, hP₀, hu⟩, ?_⟩
      rintro ⟨P₁, hP₁, hu⟩; exact (interpLayer_det hP₁ hP₀ (Conv.refl _) u).mp hu
    have hStepPi : InterpLevel Φ L (indBoxStepTy P Pa' M')
        (fun f => ∀ v, SemPoly P Pa' (.box P Pa') PPa (SemBox P Pa' PPa) v →
          ∀ ih_u, AllPred v ih_u → FM (.roll P Pa' v) (.app .one (.app .zero f v) ih_u)) := by
      refine InterpLayer.pi (Conv.refl _) (interpLevel_interpPoly P hPPa hBox)
        (FB := fun v g => ∀ ih_u, AllPred v ih_u → FM (.roll P Pa' v) (.app .one g ih_u)) ?_ (fun _ => Iff.rfl)
      intro v hv
      have hSubAll : subst0 v (allPoly P (rename (· + 1) Pa') (.box P (rename (· + 1) Pa'))
          (rename (liftRen (· + 1)) M') (.var 0)) = allPoly P Pa' (.box P Pa') M' v := by
        have hM0 : psubst (liftSub (consSub v varSub)) (rename (liftRen (· + 1)) M') = M' := by
          have := psubst_liftN_renameLiftAdd 0 v M'; simpa [liftSubN, rename_id] using this
        dsimp only [subst0]; rw [psubst_allPoly, hM0]
        dsimp only [psubst]; rw [psubst_cons_rename_one]; rfl
      have hSubRoll : ∀ ih_u, subst0 ih_u (psubst (liftSub (consSub v varSub))
          (subst0 (.roll P (rename (· + 2) Pa') (.var 1)) (rename (liftRen (· + 2)) M'))) =
            subst0 (.roll P Pa' v) M' := by
        intro ih_u; dsimp only [subst0]; rw [psubst_psubst, psubst_psubst, psubst_rename]
        apply psubst_ext; intro i
        cases i with
        | zero =>
          dsimp only [liftRen, consSub, liftSub, psubst]
          rw [psubst_rename, psubst_cons_rename_one]
          exact congrArg (fun z => Term.roll P z v)
            ((psubst_ext Pa' (fun _ => rfl)).trans (psubst_varSub Pa'))
        | succ _ => rfl
      change InterpLevel Φ L (.pi .one (subst0 v _)
        (psubst (liftSub (consSub v varSub))
          (subst0 (.roll P (rename (· + 2) Pa') (.var 1)) (rename (liftRen (· + 2)) M')))) _
      rw [hSubAll]
      refine InterpLayer.pi (Conv.refl _) (hAllPred v hv) (FB := fun _ => FM (.roll P Pa' v)) ?_ (fun _ => Iff.rfl)
      intro ih_u _; rw [hSubRoll ih_u]
      obtain ⟨h_v, hv_h⟩ := semPoly_semBox_bounded P P hv
      exact hFM (.roll P Pa' v) ⟨h_v + 1, Pa', v, PureSteps.refl _, Conv.refl _, hv_h⟩
    obtain ⟨_, hSSt, hst_val⟩ := ihst henv
    rw [psubst_indBoxStepTy] at hSSt
    have hstep_sem := (semType_det hSSt ⟨L, hStepPi⟩ (Conv.refl _) step').mp hst_val
    obtain ⟨_, hSSc, hs_val⟩ := ihs henv
    obtain ⟨h, hs_h⟩ := (semType_det hSSc ⟨L, hBox⟩ (Conv.refl _) scrut').mp hs_val
    have hind_h : ∀ (k : Nat) (x : Term), SemBoxAt P Pa' PPa k x →
        FM x (.indBox P Pa' M' step' x) := by
      intro k; induction k with
      | zero => intro _ hx; exact False.elim hx
      | succ k ih_k =>
        intro x ⟨Pb, v, hpsx, hcPb, hv⟩
        let f_rec := Term.lam .one (.box P Pa')
          (.indBox P (rename (· + 1) Pa') (rename (liftRen (· + 1)) M') (rename (· + 1) step') (.var 0))
        have hf_rec : ∀ y, SemBoxAt P Pa' PPa k y → FM y (.app .one f_rec y) := by
          intro y hy
          have hM0 : psubst (liftSub (consSub y varSub)) (rename (liftRen (· + 1)) M') = M' := by
            have := psubst_liftN_renameLiftAdd 0 y M'; simpa [liftSubN, rename_id] using this
          exact interpLevel_pred_step hΦ (hFM y ⟨k, hy⟩)
            (PureSteps.step PureStep.appBeta (by
              dsimp only [subst0, psubst, consSub]
              rw [hM0, psubst_cons_rename_one, psubst_cons_rename_one]; exact PureSteps.refl _))
            (ih_k y hy)
        have hv_box : SemPoly P Pa' (.box P Pa') PPa (SemBox P Pa' PPa) v :=
          semPoly_mono P Pa' (.box P Pa') (fun y hy => ⟨k, hy⟩) v hv
        have happ_roll := hstep_sem v hv_box _
          (semPoly_liftAllPoly hΦ P hPPa hBox hFM (fun y hy => ⟨k, hy⟩) hf_rec v hv (hAllPred v hv_box))
        have hx_box : SemBox P Pa' PPa x := ⟨k + 1, Pb, v, hpsx, hcPb, hv⟩
        have happ_x : FM x _ :=
          (interpLayer_det (hFM (.roll P Pa' v) ⟨k + 1, Pa', v, PureSteps.refl _, Conv.refl _, hv⟩)
            (hFM x hx_box)
            (Conv.subst0 ((Conv.roll_param_cong P hcPb v).symm.trans
              (Conv.symm (pureSteps_to_conv hpsx))) (Conv.refl M')) _).mp happ_roll
        exact interpLevel_pred_step hΦ (hFM x hx_box)
          (PureSteps.trans (PureSteps.indBoxScrut hpsx) (PureSteps.single PureStep.indBoxBeta)) happ_x
    rw [psubst_subst0_comm]
    exact ⟨FM scrut', ⟨L, hFM scrut' ⟨h, hs_h⟩⟩, hind_h h scrut' hs_h⟩
  | @nuBox _ _ P Pa l _ ihPa =>
    intro σ henv
    obtain ⟨PU, hU, hPa_in⟩ := ihPa henv; obtain ⟨PPa, hPPa⟩ := univ_semType_extract l hU hPa_in
    exact univ_semType_intro l (InterpLayer.nuBox (Conv.refl _) hPPa (fun _ => Iff.rfl))
  | @unfoldNu _ _ _ _ P Pa S coalg seed lp l _ _ _ _ _ ihPa ihS ihc ihs =>
    intro σ henv
    let L := uMax lp l
    obtain ⟨PU, hU, hPa_in⟩ := ihPa henv; obtain ⟨PPa, hPPa₀⟩ := univ_semType_extract lp hU hPa_in
    obtain ⟨PU', hU', hS_in⟩ := ihS henv; obtain ⟨PS, hPS₀⟩ := univ_semType_extract l hU' hS_in
    have hPPa : InterpLevel Φ L (psubst σ Pa) PPa := interpLevel_mono (Nat.le_max_left lp l) hPPa₀
    have hPS : InterpLevel Φ L (psubst σ S) PS := interpLevel_mono (Nat.le_max_right lp l) hPS₀
    have hCoalgTy : InterpLevel Φ L (psubst σ (.pi .one S (rename (· + 1) (interpPoly P Pa S))))
        (fun f => ∀ a, PS a → SemPoly P (psubst σ Pa) (psubst σ S) PPa PS (.app .one f a)) := by
      refine InterpLayer.pi (Conv.refl _) hPS
        (FB := fun _ => SemPoly P (psubst σ Pa) (psubst σ S) PPa PS) ?_ (fun _ => Iff.rfl)
      intro a _
      rw [psubst_lift1_shift, subst0_rename_one, psubst_interpPoly]
      exact interpLevel_interpPoly P hPPa hPS
    obtain ⟨_, hSC, hc_val⟩ := ihc henv
    have hc_sem := (semType_det hSC ⟨L, hCoalgTy⟩ (Conv.refl _) _).mp hc_val
    obtain ⟨_, hSS, hs_val⟩ := ihs henv
    have hs_sem : PS (psubst σ seed) := (semType_det hSS ⟨L, hPS⟩ (Conv.refl _) _).mp hs_val
    have hclPPa : PredStepClosed PPa := interpLevel_pred_step hΦ hPPa
    let R : Term → Prop := fun x =>
      ∃ Pb s, PureSteps x (.unfoldNu P Pb (psubst σ S) (psubst σ coalg) s) ∧ PS s
    have hclR : PredStepClosed R := fun h ⟨Pb, s, h', hs⟩ => ⟨Pb, s, PureSteps.trans h h', hs⟩
    refine ⟨_, ⟨L, InterpLayer.nuBox (Conv.refl _) hPPa (fun _ => Iff.rfl)⟩,
      ⟨R, ⟨_, _, PureSteps.refl _, hs_sem⟩, ?_⟩⟩
    rintro x ⟨Pb, s, hxs, hs⟩ Pa'' hcPa
    refine semPoly_step P hclPPa hclR
      (PureSteps.trans (PureSteps.outNuScrut hxs) (PureSteps.single PureStep.outNuBeta)) ?_
    refine semPoly_mapPoly P hcPa (Conv.nuBox_cong P hcPa) ?_ _ (hc_sem s hs)
    intro y hy
    refine ⟨Pa'', y, PureSteps.single ?_, hy⟩
    have hsub : subst0 y (.unfoldNu P (rename (· + 1) Pa'') (rename (· + 1) (psubst σ S))
        (rename (· + 1) (psubst σ coalg)) (.var 0)) =
          .unfoldNu P Pa'' (psubst σ S) (psubst σ coalg) y := by
      dsimp only [subst0, psubst]
      rw [psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one]; rfl
    rw [← hsub]; exact PureStep.appBeta
  | @outNu _ _ _ P Pa t l _ _ ihPa iht =>
    intro σ henv
    obtain ⟨PU, hU, hPa_in⟩ := ihPa henv; obtain ⟨PPa, hPPa⟩ := univ_semType_extract l hU hPa_in
    have hNu : InterpLevel Φ l (.nuBox P (psubst σ Pa)) (SemNu P (psubst σ Pa) PPa) :=
      InterpLayer.nuBox (Conv.refl _) hPPa (fun _ => Iff.rfl)
    obtain ⟨_, hST, ht_val⟩ := iht henv
    have ht_sem := (semType_det hST ⟨l, hNu⟩ (Conv.refl _) _).mp ht_val
    rw [psubst_interpPoly]
    exact ⟨_, ⟨l, interpLevel_interpPoly P hPPa hNu⟩, semNu_out ht_sem (Conv.refl _)⟩
  | @ibox _ _ I D Pa idx l _ _ _ ihPa _ =>
    intro σ henv
    obtain ⟨PU, hU, hPa_in⟩ := ihPa henv; obtain ⟨PPa, hPPa⟩ := univ_semType_extract l hU hPa_in
    exact univ_semType_intro l (InterpLayer.ibox (Conv.refl _) hPPa (fun _ => Iff.rfl))
  | @iroll _ _ _ I D Pa idx arg l _ _ _ _ ihPa ihIdx iha =>
    intro σ henv
    obtain ⟨PU, hU, hPa_in⟩ := ihPa henv; obtain ⟨PPa, hPPa⟩ := univ_semType_extract l hU hPa_in
    obtain ⟨_, hSidx, hidx_val⟩ := ihIdx henv
    have hidx_sem : SemBox I .unitTy (fun u => PureSteps u .star) (psubst σ idx) :=
      (semType_det hSidx ⟨l, interpLevel_boxUnit Φ l I⟩ (Conv.refl _) _).mp hidx_val
    obtain ⟨_, hSA, ha_val⟩ := iha henv
    rw [psubst_interpIPoly] at hSA
    obtain ⟨h, hpoly_h⟩ := semIPoly_semIBox_bounded I D D
      ((semType_det hSA ⟨l, interpLevel_interpIPoly I D D hPPa _⟩ (Conv.refl _) _).mp ha_val)
    exact ⟨_, ⟨l, InterpLayer.ibox (Conv.refl _) hPPa (fun _ => Iff.rfl)⟩,
      ⟨h + 1, psubst σ Pa, psubst σ idx, psubst σ arg, PureSteps.refl _, Conv.refl _, Conv.refl _,
        hidx_sem, hpoly_h⟩⟩
  | @indIBox _ Γ' _ _ I D Pa M step idx scrut lp l _ _ _ _ _ _ _ ihPa ihM ihst _ ihs =>
    intro σ henv
    let L := uMax lp l
    let Pa' := psubst σ Pa
    let M' := psubst (liftSub (liftSub σ)) M
    let step' := psubst σ step; let scrut' := psubst σ scrut
    obtain ⟨PU, hU, hPa_in⟩ := ihPa henv; obtain ⟨PPa, hPPa₀⟩ := univ_semType_extract lp hU hPa_in
    have hPPa : InterpLevel Φ L Pa' PPa := interpLevel_mono (Nat.le_max_left lp l) hPPa₀
    have hIB : ∀ i, InterpLevel Φ L (.ibox I D Pa' i) (SemIBox I D Pa' PPa i) :=
      fun i => InterpLayer.ibox (Conv.refl _) hPPa (fun _ => Iff.rfl)
    have hBoxU := interpLevel_boxUnit Φ L I
    have henv2 : ∀ i x, SemBox I .unitTy (fun u => PureSteps u .star) i →
        SemIBox I D Pa' PPa i x →
        SemEnv Φ (.ibox I D (rename (· + 1) Pa) (.var 0) :: .box I .unitTy :: Γ')
          (consSub x (consSub i σ)) := by
      intro i x hi hx
      have h1 := semEnv_cons (A := .box I .unitTy) henv ⟨L, hBoxU⟩ hi
      have hsh : psubst (consSub i σ) (rename (· + 1) Pa) = Pa' := by
        rw [psubst_rename]; exact psubst_ext Pa (fun _ => rfl)
      have hA2 : SemType Φ (psubst (consSub i σ) (.ibox I D (rename (· + 1) Pa) (.var 0)))
          (SemIBox I D Pa' PPa i) := by
        dsimp only [psubst]; rw [hsh]; exact ⟨L, hIB i⟩
      exact semEnv_cons h1 hA2 hx
    have hM_ex : ∀ i x, SemIBox I D Pa' PPa i x → ∃ Px, InterpLevel Φ L (subst2 i x M') Px := by
      intro i x hx
      obtain ⟨i', hci, hi', hx'⟩ := semIBox_idx_valid hx
      obtain ⟨PU, hU, hMx⟩ := ihM (henv2 i' x hi' hx')
      rw [psubst_consSub2_eq_subst2] at hMx
      obtain ⟨Px, hPx⟩ := univ_semType_extract l hU hMx
      exact ⟨Px, interpLayer_conv (Conv.subst2 (Conv.symm hci) (Conv.refl x) (Conv.refl M'))
        (interpLevel_mono (Nat.le_max_right lp l) hPx)⟩
    let FM : Term → Term → Term → Prop := fun i x u =>
      ∃ Px, InterpLevel Φ L (subst2 i x M') Px ∧ Px u
    have hFM : ∀ i x, SemIBox I D Pa' PPa i x → InterpLevel Φ L (subst2 i x M') (FM i x) := by
      intro i x hx
      obtain ⟨Px, hPx⟩ := hM_ex i x hx
      refine interpLayer_ext hPx fun u => ⟨fun hu => ⟨Px, hPx, hu⟩, ?_⟩
      rintro ⟨P₁, hP₁, hu⟩; exact (interpLayer_det hP₁ hPx (Conv.refl _) u).mp hu
    let AllPred : Term → Term → Term → Prop := fun i v u =>
      ∃ PAll, InterpLevel Φ L (allIPoly I D D Pa' [i] M' v) PAll ∧ PAll u
    have hAllPred : ∀ i v, SemIPoly I D D Pa' [i] PPa (SemIBox I D Pa' PPa) v →
        InterpLevel Φ L (allIPoly I D D Pa' [i] M' v) (AllPred i v) := by
      intro i v hv; obtain ⟨P₀, hP₀⟩ := interpLevel_allIPoly_ex I D D hPPa hFM [i] v hv
      refine interpLayer_ext hP₀ fun u => ⟨fun hu => ⟨P₀, hP₀, hu⟩, ?_⟩
      rintro ⟨P₁, hP₁, hu⟩; exact (interpLayer_det hP₁ hP₀ (Conv.refl _) u).mp hu
    have hStepPi : InterpLevel Φ L (indIBoxStepTy I D Pa' M')
        (fun f => ∀ i, SemBox I .unitTy (fun u => PureSteps u .star) i →
          ∀ v, SemIPoly I D D Pa' [i] PPa (SemIBox I D Pa' PPa) v →
            ∀ ih_u, AllPred i v ih_u →
              FM i (.iroll I D Pa' i v) (.app .one (.app .zero (.app .zero f i) v) ih_u)) := by
      refine InterpLayer.pi (Conv.refl _) hBoxU
        (FB := fun i g => ∀ v, SemIPoly I D D Pa' [i] PPa (SemIBox I D Pa' PPa) v →
          ∀ ih_u, AllPred i v ih_u →
            FM i (.iroll I D Pa' i v) (.app .one (.app .zero g v) ih_u)) ?_ (fun _ => Iff.rfl)
      intro i hi
      change InterpLevel Φ L (.pi .zero (subst0 i _) _) _
      rw [stepTy_sub1]
      refine InterpLayer.pi (Conv.refl _) (interpLevel_interpIPoly I D D hPPa [i])
        (FB := fun v g => ∀ ih_u, AllPred i v ih_u →
          FM i (.iroll I D Pa' i v) (.app .one g ih_u)) ?_ (fun _ => Iff.rfl)
      intro v hv
      change InterpLevel Φ L (subst0 v (psubst (liftSub (consSub i varSub)) (.pi .one _ _))) _
      rw [← psubst_consSub_eq_subst0]
      change InterpLevel Φ L (.pi .one (psubst (consSub v (consSub i varSub)) _) _) _
      rw [stepTy_sub2]
      refine InterpLayer.pi (Conv.refl _) (hAllPred i v hv)
        (FB := fun _ => FM i (.iroll I D Pa' i v)) ?_ (fun _ => Iff.rfl)
      intro ih_u _
      rw [← psubst_consSub_eq_subst0, stepTy_sub3]
      obtain ⟨h_v, hv_h⟩ := semIPoly_semIBox_bounded I D D hv
      exact hFM i (.iroll I D Pa' i v)
        ⟨h_v + 1, Pa', i, v, PureSteps.refl _, Conv.refl _, Conv.refl _, hi, hv_h⟩
    obtain ⟨_, hSSt, hst_val⟩ := ihst henv
    rw [psubst_indIBoxStepTy] at hSSt
    have hstep_sem := (semType_det hSSt ⟨L, hStepPi⟩ (Conv.refl _) step').mp hst_val
    obtain ⟨_, hSSc, hs_val⟩ := ihs henv
    obtain ⟨h, hs_h⟩ := (semType_det hSSc ⟨L, hIB (psubst σ idx)⟩ (Conv.refl _) scrut').mp hs_val
    let f_rec := Term.lam .zero (.box I .unitTy)
      (.lam .one (.ibox I D (rename (· + 1) Pa') (.var 0))
        (.indIBox I D (rename (· + 2) Pa') (rename (liftRen (liftRen (· + 2))) M')
          (rename (· + 2) step') (.var 1) (.var 0)))
    have hbeta_eq : ∀ j y : Term,
        subst0 y (psubst (liftSub (consSub j varSub))
          (Term.indIBox I D (rename (· + 2) Pa') (rename (liftRen (liftRen (· + 2))) M')
            (rename (· + 2) step') (.var 1) (.var 0))) = .indIBox I D Pa' M' step' j y := by
      intro j y
      rw [← psubst_consSub_eq_subst0]
      dsimp only [psubst]
      rw [psubst_cons2_rename_two, psubst_cons2_rename_two, psubst_lift2_cons2_renameLift2]
      rfl
    have hbeta : ∀ j y : Term, PureSteps (.app .one (.app .zero f_rec j) y)
        (.indIBox I D Pa' M' step' j y) := by
      intro j y
      refine PureSteps.trans (PureSteps.appFun (PureSteps.single PureStep.appBeta))
        (PureSteps.step PureStep.appBeta ?_)
      change PureSteps (subst0 y (psubst (liftSub (consSub j varSub))
        (Term.indIBox I D (rename (· + 2) Pa') (rename (liftRen (liftRen (· + 2))) M')
          (rename (· + 2) step') (.var 1) (.var 0)))) _
      rw [hbeta_eq]; exact PureSteps.refl _
    have hind_h : ∀ (k : Nat) (i x : Term), SemIBoxAt I D Pa' PPa k i x →
        FM i x (.indIBox I D Pa' M' step' i x) := by
      intro k; induction k with
      | zero => intro _ _ hx; exact False.elim hx
      | succ k ih_k =>
        intro i x ⟨Pb, i', v, hpsx, hcPb, hci', hi', hv⟩
        have hf_rec : ∀ j y, SemIBoxAt I D Pa' PPa k j y →
            FM j y (.app .one (.app .zero f_rec j) y) := fun j y hy =>
          interpLevel_pred_step hΦ (hFM j y ⟨k, hy⟩) (hbeta j y) (ih_k j y hy)
        have hv_box : SemIPoly I D D Pa' [i'] PPa (SemIBox I D Pa' PPa) v :=
          semIPoly_mono I D D Pa' (fun j t ht => ⟨k, ht⟩) [i'] v hv
        have hall := semIPoly_liftAllIPoly hΦ I D D hPPa hFM (fun j y hy => ⟨k, hy⟩) hf_rec
          [i'] v hv (hAllPred i' v hv_box)
        have happ_roll := hstep_sem i' hi' v hv_box _ hall
        have hx_ib : SemIBox I D Pa' PPa i x := ⟨k + 1, Pb, i', v, hpsx, hcPb, hci', hi', hv⟩
        have hcI : Conv (.iroll I D Pa' i' v) (.iroll I D Pb i' v) :=
          Conv.map (f := fun A => Term.iroll I D A i' v)
            (fun hp => ParRed.iroll hp (.refl _) (.refl _)) (Conv.symm hcPb)
        have hconv : Conv (subst2 i' (.iroll I D Pa' i' v) M') (subst2 i x M') :=
          Conv.subst2 hci' (hcI.trans (Conv.symm (pureSteps_to_conv hpsx))) (Conv.refl M')
        have happ_x : FM i x _ :=
          (interpLayer_det
            (hFM i' (.iroll I D Pa' i' v)
              ⟨k + 1, Pa', i', v, PureSteps.refl _, Conv.refl _, Conv.refl _, hi', hv⟩)
            (hFM i x hx_ib) hconv _).mp happ_roll
        exact interpLevel_pred_step hΦ (hFM i x hx_ib)
          (PureSteps.trans (PureSteps.indIBoxScrut hpsx) (PureSteps.single PureStep.indIBoxBeta))
          happ_x
    rw [psubst_subst2_comm]
    exact ⟨FM (psubst σ idx) scrut', ⟨L, hFM _ _ ⟨h, hs_h⟩⟩, hind_h h _ _ hs_h⟩
  | @isect _ _ A B l₁ l₂ _ _ ihA ihB =>
    intro σ henv
    obtain ⟨PU₁, hU₁, hA_in⟩ := ihA henv; obtain ⟨PA, hPA⟩ := univ_semType_extract l₁ hU₁ hA_in
    let lm := uMax l₁ l₂
    have hB_ex : ∀ a, PA a → ∃ PB, InterpLevel Φ lm (subst0 a (psubst (liftSub σ) B)) PB := by
      intro a ha; obtain ⟨PU₂, hU₂, hB_in⟩ := ihB (semEnv_cons henv ⟨l₁, hPA⟩ ha)
      rw [psubst_consSub_eq_subst0] at hB_in
      obtain ⟨PB, hPB⟩ := univ_semType_extract l₂ hU₂ hB_in
      exact ⟨PB, interpLevel_mono (Nat.le_max_right l₁ l₂) hPB⟩
    exact univ_semType_intro lm (InterpLayer.isect (Conv.refl _)
      (interpLevel_mono (Nat.le_max_left l₁ l₂) hPA) (mkFamilyLevel lm hB_ex) (fun _ => Iff.rfl))
  | @isectIntro _ _ _ A B w p l₁ l₂ _ _ _ _ _ ihA ihB ihw ihp =>
    intro σ henv
    obtain ⟨PU₁, hU₁, hA_in⟩ := ihA henv; obtain ⟨PA, hPA⟩ := univ_semType_extract l₁ hU₁ hA_in
    let lm := uMax l₁ l₂
    have hPA_m := interpLevel_mono (Nat.le_max_left l₁ l₂) hPA
    let B' := psubst (liftSub σ) B; let w' := psubst σ w; let p' := psubst σ p
    have hB_ex : ∀ a, PA a → ∃ PB, InterpLevel Φ lm (subst0 a B') PB := by
      intro a ha; obtain ⟨PU₂, hU₂, hB_in⟩ := ihB (semEnv_cons henv ⟨l₁, hPA⟩ ha)
      rw [psubst_consSub_eq_subst0] at hB_in
      obtain ⟨PB, hPB⟩ := univ_semType_extract l₂ hU₂ hB_in
      exact ⟨PB, interpLevel_mono (Nat.le_max_right l₁ l₂) hPB⟩
    let FB : Term → Term → Prop := fun a u => ∃ Pb, InterpLevel Φ lm (subst0 a B') Pb ∧ Pb u
    have hFB := mkFamilyLevel lm hB_ex
    obtain ⟨_, hSW, hw_val⟩ := ihw henv
    have hw_PA : PA w' := (semType_det hSW ⟨l₁, hPA⟩ (Conv.refl _) w').mp hw_val
    obtain ⟨_, hSP, hp_val⟩ := ihp henv; rw [psubst_subst0_comm] at hSP
    have hp_FB : FB w' p' := (semType_det hSP ⟨lm, hFB w' hw_PA⟩ (Conv.refl _) p').mp hp_val
    let m_tm := Term.isectIntro (psubst σ A) B' w' p'
    have hpsBase : PureSteps (.isectBase m_tm) w' := PureSteps.single PureStep.isectBaseBeta
    have hbase_PA : PA (.isectBase m_tm) := interpLevel_pred_step hΦ hPA_m hpsBase hw_PA
    have hp_FB_base : FB (.isectBase m_tm) p' :=
      (interpLayer_det (hFB w' hw_PA) (hFB (.isectBase m_tm) hbase_PA)
        (Conv.subst0 (Conv.symm (pureSteps_to_conv hpsBase)) (Conv.refl B')) p').mp hp_FB
    exact ⟨fun m => PA (.isectBase m) ∧ FB (.isectBase m) (.isectFiber m),
      ⟨lm, InterpLayer.isect (Conv.refl _) hPA_m hFB (fun _ => Iff.rfl)⟩,
      ⟨hbase_PA, interpLevel_pred_step hΦ (hFB (.isectBase m_tm) hbase_PA)
        (PureSteps.single PureStep.isectFiberBeta) hp_FB_base⟩⟩
  | isectBase _ ihm =>
    intro σ henv
    obtain ⟨_, ⟨lm, hSIs⟩, hm_val⟩ := ihm henv
    dsimp only [psubst] at hSIs hm_val ⊢
    cases hSIs with
    | isect hcIs hPA _ hiff =>
      obtain ⟨hcA, _⟩ := isect_inj hcIs
      exact ⟨_, ⟨lm, interpLayer_conv hcA hPA⟩, ((hiff _).mp hm_val).1⟩
    | tvar hcVar _ _ => exact False.elim (conv_var_ne_typeHead (Conv.symm hcVar) rfl)
    | univ _ hc0 _ | empty hc0 _ | unit hc0 _ | eqTy hc0 _ | box hc0 _ _ | nuBox hc0 _ _ | ibox hc0 _ _
    | comp hc0 _ | sumTy hc0 _ _ _ | pi hc0 _ _ _ | sigma hc0 _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq hc0 rfl rfl)
  | isectFiber _ ihm =>
    intro σ henv
    obtain ⟨_, ⟨lm, hSIs⟩, hm_val⟩ := ihm henv
    dsimp only [psubst] at hSIs hm_val ⊢
    cases hSIs with
    | isect hcIs _ hFB hiff =>
      obtain ⟨_, hcB⟩ := isect_inj hcIs
      obtain ⟨ha, hb⟩ := (hiff _).mp hm_val
      rw [psubst_subst0_comm]
      exact ⟨_, ⟨lm, interpLayer_conv (Conv.subst0 (Conv.refl _) hcB) (hFB _ ha)⟩, hb⟩
    | tvar hcVar _ _ => exact False.elim (conv_var_ne_typeHead (Conv.symm hcVar) rfl)
    | univ _ hc0 _ | empty hc0 _ | unit hc0 _ | eqTy hc0 _ | box hc0 _ _ | nuBox hc0 _ _ | ibox hc0 _ _
    | comp hc0 _ | sumTy hc0 _ _ _ | pi hc0 _ _ _ | sigma hc0 _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq hc0 rfl rfl)
  | @compTy _ _ _ l _ _ => intro _ _; exact univ_semType_intro l (InterpLayer.comp (Conv.refl _) (fun _ => Iff.rfl))
  | ret _ _ _ _ => intro _ _; exact ⟨fun _ => True, ⟨0, InterpLayer.comp (Conv.refl _) (fun _ => Iff.rfl)⟩, trivial⟩
  | bindComp _ _ _ _ _ _ _ _ _ => intro _ _; exact ⟨fun _ => True, ⟨0, InterpLayer.comp (Conv.refl _) (fun _ => Iff.rfl)⟩, trivial⟩
  | fixComp _ _ _ _ _ => intro _ _; exact ⟨fun _ => True, ⟨0, InterpLayer.comp (Conv.refl _) (fun _ => Iff.rfl)⟩, trivial⟩
  | subUsage _ _ ih => intro _ henv; exact ih henv
  | @subType _ _ _ _ _ _ l _ _ hsub iht ihB =>
    intro _ henv
    obtain ⟨PA, ⟨la, hPA⟩, ht_val⟩ := iht henv
    obtain ⟨PUB, hUB, hB_in⟩ := ihB henv
    obtain ⟨PB, hPB⟩ := univ_semType_extract l hUB hB_in
    exact ⟨PB, ⟨l, hPB⟩, interpLevel_subType (interpLevel_mono (Nat.le_max_left la l) hPA)
      (interpLevel_mono (Nat.le_max_right la l) hPB) hsub.psubst_right _ ht_val⟩

private def emptyOracle : Nat → Option (Term → Prop) := fun _ => none
private theorem emptyOracle_closed : ∀ k P, emptyOracle k = some P → PredStepClosed P :=
  fun _ _ h => nomatch h

/-- Instantiating a typing judgment in a realizing environment satisfies every
interpretation of its instantiated type, including open neutral-variable interpretations. -/
theorem realizes_subst {Φ : Nat → Option (Term → Prop)} {σ Γ γ t T θ} {P : Term → Prop}
    (hΦ : ∀ k p, Φ k = some p → PredStepClosed p) (hΓ : SemEnv Φ Γ θ)
    (ht : HasQTypeM σ Γ γ t T) (hP : SemType Φ (psubst θ T) P) : P (psubst θ t) := by
  obtain ⟨Q, hQ, h⟩ := fundamental_lemma hΦ ht hΓ
  exact (semType_det hQ hP (Conv.refl _) _).mp h

private theorem realizes {Φ : Nat → Option (Term → Prop)} {σ Γ γ t T} {P : Term → Prop}
    (hΦ : ∀ k p, Φ k = some p → PredStepClosed p) (hΓ : SemEnv Φ Γ varSub)
    (ht : HasQTypeM σ Γ γ t T) (hP : SemType Φ T P) : P t := by
  simpa only [psubst_varSub] using realizes_subst hΦ hΓ ht (P := P) (by rwa [psubst_varSub])

/-! ## 2. Logical Consistency, Closed Canonicity, & Non-Surjectivity -/

/-- **Constructive Logical Consistency (`logical_consistency`)**:
No term `t` in either compile-time mode (`0`) or runtime mode (`1`) can inhabit `.empty`
in the empty typing context. -/
theorem logical_consistency (σ : Mode) (γ : Usage) (t : Term) :
    ¬ HasQTypeM σ [] γ t .empty := fun ht =>
  realizes (P := fun _ => False) emptyOracle_closed (semEnv_nil _ _) ht
    ⟨0, InterpLayer.empty (Conv.refl _) (fun _ => Iff.rfl)⟩

theorem no_closed_empty_inhabitant (σ : Mode) (γ : Usage) :
    ¬ ∃ t : Term, HasQTypeM σ [] γ t .empty :=
  fun ⟨t, ht⟩ => logical_consistency σ γ t ht

theorem not_hasQType_empty (t : Term) : ¬ HasQType [] [] t .empty :=
  logical_consistency .one [] t

/-- **Operational Closed `Unit` Canonicity (`closed_unit_canonicity_steps`)**. -/
theorem closed_unit_canonicity_steps (σ : Mode) (γ : Usage) (t : Term)
    (ht : HasQTypeM σ [] γ t .unitTy) : Steps t .star :=
  pureSteps_to_steps (realizes (P := fun u => PureSteps u .star) emptyOracle_closed (semEnv_nil _ _) ht
    ⟨0, InterpLayer.unit (Conv.refl _) (fun _ => Iff.rfl)⟩)

/-- A closed proof exposes reflexivity, with both endpoints convertible to the very same witness. -/
theorem closed_eq_canonicity_steps (σ : Mode) (γ : Usage) (A x y p : Term)
    (hp : HasQTypeM σ [] γ p (.eqTy A x y)) : SemEq x y p :=
  realizes (P := SemEq x y) emptyOracle_closed (semEnv_nil _ _) hp
    ⟨0, InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)⟩

/-- **Closed Equality Reflection (`closed_eq_reflection`)**. -/
theorem closed_eq_reflection (σ : Mode) (γ : Usage) (A x y p : Term)
    (hp : HasQTypeM σ [] γ p (.eqTy A x y)) : Conv x y := by
  obtain ⟨_, _, hx, hy⟩ := closed_eq_canonicity_steps σ γ A x y p hp
  exact hx.trans hy.symm

/-- Every closed inhabitant of the erased boolean refinement has a true base. -/
theorem closed_selfTrue_base {σ γ t} (ht : HasQTypeM σ [] γ t DependentIsect.SelfTrueBool) :
    Conv (.isectBase t) trueB :=
  closed_eq_reflection .zero [] _ _ _ _ (DependentIsect.trueEvidence_typed ht)

/-- A closed equality of numerals is inhabited exactly when its two indices agree
and the empty context supplies the empty usage vector. -/
theorem closed_nat_eq_iff (σ : Mode) (γ : Usage) (m n : Nat) :
    (∃ p, HasQTypeM σ [] γ p (.eqTy natTy (natLit m) (natLit n))) ↔ γ = [] ∧ m = n := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨List.eq_nil_of_length_eq_zero (hasQTypeM_length hp),
      (natLit_conv_iff m n).mp (closed_eq_reflection σ γ _ _ _ p hp)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, HasQTypeM.refl HasQTypeM.natTy_wf (HasQTypeM.natLit_typed _)⟩

/-- The unit payload predicate interpreting the trivial parameter `.unitTy`. -/
abbrev starPred : Term → Prop := fun u => PureSteps u .star

theorem semPoly_to_interp (P Q : PolyDesc) {PX : Term → Prop}
    (hrec : ∀ t, PX t → ∃ m : Mu P.toDesc, Conv t (reifyMu P m)) :
    ∀ v, SemPoly (ofPolyDesc Q) .unitTy (.box (ofPolyDesc P) .unitTy) starPred PX v →
      ∃ xs : Interp Q.toDesc (Mu P.toDesc),
        Conv v (reifyLayer Q (fmap Q.toDesc (reifyMu P) xs) (.box (ofPolyDesc P) .unitTy)) := by
  induction Q with
  | void => intro _ hv; exact False.elim hv
  | unit => intro _ hv; exact ⟨⟨⟩, pureSteps_to_conv hv⟩
  | recVar => intro v hv; exact hrec v hv
  | sum Q₁ Q₂ ih₁ ih₂ =>
    intro _ hv
    rcases hv with ⟨_, _, a, hps, hcA, hcB, ha⟩ | ⟨_, _, b, hps, hcA, hcB, hb⟩
    · obtain ⟨x, hca⟩ := ih₁ a ha
      exact ⟨.inl x, (pureSteps_to_conv hps).trans (Conv.inl_cong hcA hcB hca)⟩
    · obtain ⟨y, hcb⟩ := ih₂ b hb
      exact ⟨.inr y, (pureSteps_to_conv hps).trans (Conv.inr_cong hcA hcB hcb)⟩
  | prod Q₁ Q₂ ih₁ ih₂ =>
    intro _ ⟨_, _, a, b, hps, hcA, hcB, ha, hb⟩
    obtain ⟨x, hca⟩ := ih₁ a ha; obtain ⟨y, hcb⟩ := ih₂ b hb
    exact ⟨(x, y), (pureSteps_to_conv hps).trans (Conv.pair_cong hcA hcB hca hcb)⟩

theorem semBoxAt_to_mu (P : PolyDesc) :
    ∀ (h : Nat) (t : Term), SemBoxAt (ofPolyDesc P) .unitTy starPred h t →
      ∃ m : Mu P.toDesc, Conv t (reifyMu P m)
  | 0, _, ht => False.elim ht
  | h + 1, t, ⟨Pb, v, hps, hcPb, hv⟩ => by
    obtain ⟨xs, hcv⟩ := semPoly_to_interp P P (semBoxAt_to_mu P h) v hv
    refine ⟨Mu.mk xs, ?_⟩
    rw [reifyMu_mk]
    exact (pureSteps_to_conv hps).trans
      ((Conv.roll_param_cong _ hcPb v).trans (Conv.roll_cong _ hcv))

/-- Any realizing substitution exposes a roll and a finite observation of its layer. -/
theorem box_canonicity_under_subst {Φ : Nat → Option (Term → Prop)} {σ Γ γ t θ} {P : PPolyDesc}
    (hΦ : ∀ k p, Φ k = some p → PredStepClosed p) (hΓ : SemEnv Φ Γ θ)
    (ht : HasQTypeM σ Γ γ t (.box P .unitTy)) :
    ∃ Pb v h, PureSteps (psubst θ t) (.roll P Pb v) ∧ Conv Pb .unitTy ∧
      SemPoly P .unitTy (.box P .unitTy) starPred (SemBoxAt P .unitTy starPred h) v := by
  obtain ⟨h, hh⟩ := realizes_subst hΦ hΓ ht (P := SemBox P .unitTy starPred)
    ⟨0, interpLevel_boxUnit Φ 0 P⟩
  cases h with
  | zero => exact False.elim hh
  | succ h => obtain ⟨Pb, v, hr, hc, hv⟩ := hh; exact ⟨Pb, v, h, hr, hc, hv⟩

/-- The finite operational layer reached by a closed inhabitant. The height bounds
the recursive observations under the outer roll. -/
theorem closed_box_canonicity_steps (σ : Mode) (γ : Usage) (P : PPolyDesc) (t : Term)
    (ht : HasQTypeM σ [] γ t (.box P .unitTy)) :
    ∃ Pb v h, PureSteps t (.roll P Pb v) ∧ Conv Pb .unitTy ∧
      SemPoly P .unitTy (.box P .unitTy) starPred (SemBoxAt P .unitTy starPred h) v := by
  simpa only [psubst_varSub] using box_canonicity_under_subst emptyOracle_closed (semEnv_nil _ varSub) ht

/-- A dependent eliminator on a closed box reaches its displayed algebra at the observed layer. -/
theorem closed_indBox_canonicity_steps {σ γ} {P : PPolyDesc} {t}
    (ht : HasQTypeM σ [] γ t (.box P .unitTy)) (M step : Term) :
    ∃ Pb v, PureSteps t (.roll P Pb v) ∧ PureSteps (.indBox P .unitTy M step t)
      (.app .one (.app .zero step v)
        (liftAllPoly P .unitTy (.box P .unitTy) M (FunctorialBox.elimBoxTerm P .unitTy M step) v)) := by
  obtain ⟨Pb, v, _, hr, _⟩ := closed_box_canonicity_steps σ γ P t ht
  exact ⟨Pb, v, hr, (PureSteps.indBoxScrut hr).trans (.single .indBoxBeta)⟩

/-- The derived fold reaches its algebra on the same weak-head layer. -/
theorem closed_foldBox_canonicity_steps {σ γ} {P : PPolyDesc} {t}
    (ht : HasQTypeM σ [] γ t (.box P .unitTy)) (R step : Term) :
    ∃ Pb v, PureSteps t (.roll P Pb v) ∧ PureSteps (foldBox P .unitTy R step t)
      (.app .one step (forgetAllPoly P .unitTy (.box P .unitTy) R v
        (liftAllPoly P .unitTy (.box P .unitTy) (rename (· + 1) R)
          (.lam .one (.box P .unitTy)
            (foldBox P .unitTy (rename (· + 1) R) (rename (· + 1) step) (.var 0))) v))) := by
  obtain ⟨Pb, v, _, hr, _⟩ := closed_box_canonicity_steps σ γ P t ht
  exact ⟨Pb, v, hr, (PureSteps.indBoxScrut hr).trans (foldBox_roll_pureSteps P _ Pb R step v)⟩

/-- Weak-head evaluation exposes the tag and the unit payload in separate evaluations.
The same tag determines the boolean to which the entire term converts. -/
theorem closed_bool_canonicity_steps (σ : Mode) (γ : Usage) (t : Term)
    (ht : HasQTypeM σ [] γ t boolTy) :
    ∃ Pb v A B u, PureSteps t (.roll ppolyBool Pb v) ∧ Conv Pb .unitTy ∧ Conv A .unitTy ∧
      Conv B .unitTy ∧ PureSteps u .star ∧
      ((PureSteps v (.inl A B u) ∧ Conv t trueB) ∨ (PureSteps v (.inr A B u) ∧ Conv t falseB)) := by
  obtain ⟨Pb, v, _, hr, hPb, hv⟩ := closed_box_canonicity_steps σ γ ppolyBool t ht
  rcases hv with ⟨A, B, u, htag, hA, hB, hu⟩ | ⟨A, B, u, htag, hA, hB, hu⟩
  · refine ⟨Pb, v, A, B, u, hr, hPb, hA, hB, hu, .inl ⟨htag, ?_⟩⟩
    exact (pureSteps_to_conv hr).trans ((Conv.roll_param_cong _ hPb v).trans
      (Conv.roll_cong _ ((pureSteps_to_conv htag).trans
        (Conv.inl_cong hA hB (pureSteps_to_conv hu)))))
  · refine ⟨Pb, v, A, B, u, hr, hPb, hA, hB, hu, .inr ⟨htag, ?_⟩⟩
    exact (pureSteps_to_conv hr).trans ((Conv.roll_param_cong _ hPb v).trans
      (Conv.roll_cong _ ((pureSteps_to_conv htag).trans
        (Conv.inr_cong hA hB (pureSteps_to_conv hu)))))

/-- A closed boolean may already be in weak-head normal form while its payload still computes. -/
theorem closed_bool_whnf_boundary :
    ∃ t, HasQType [] [] t boolTy ∧ ¬ Steps t trueB ∧ ¬ Steps t falseB := by
  refine ⟨.roll ppolyBool .unitTy (.inl .unitTy .unitTy (.unitElim .unitTy .star .star)), ?_, ?_, ?_⟩
  · exact HasQTypeM.roll HasQTypeM.unitTy (HasQTypeM.inl HasQTypeM.unitTy HasQTypeM.unitTy
      (HasQTypeM.unitElim (γ_u := []) (γ_b := []) HasQTypeM.unitTy HasQTypeM.star HasQTypeM.star))
  all_goals intro h; cases h with | step hs _ => cases hs

/-- Evaluating a numeral follows its rolls and tags one at a time. Tags carry
convertible annotations, and the zero payload itself evaluates to unit. -/
def NatObservation : Nat → Term → Prop
  | 0, t => ∃ Pb v A B u, PureSteps t (.roll ppolyNat Pb v) ∧ Conv Pb .unitTy ∧ Conv A .unitTy ∧
      Conv B natTy ∧ PureSteps v (.inl A B u) ∧ PureSteps u .star
  | n + 1, t => ∃ Pb v A B u, PureSteps t (.roll ppolyNat Pb v) ∧ Conv Pb .unitTy ∧
      Conv A .unitTy ∧ Conv B natTy ∧ PureSteps v (.inr A B u) ∧ NatObservation n u

private theorem natObservation_of_semBoxAt :
    ∀ {h t}, SemBoxAt ppolyNat .unitTy starPred h t → ∃ n, NatObservation n t
  | 0, _, ht => False.elim ht
  | h + 1, _, ⟨Pb, v, hr, hPb, hv⟩ => by
    rcases hv with ⟨A, B, u, hv, hA, hB, hu⟩ | ⟨A, B, u, hv, hA, hB, hu⟩
    · exact ⟨0, Pb, v, A, B, u, hr, hPb, hA, hB, hv, hu⟩
    · obtain ⟨n, hn⟩ := natObservation_of_semBoxAt (h := h) hu
      exact ⟨n + 1, Pb, v, A, B, u, hr, hPb, hA, hB, hv, hn⟩

/-- Reading the finite spine by weak-head evaluation determines full conversion to its numeral. -/
theorem NatObservation.conv : ∀ {n t}, NatObservation n t → Conv t (natLit n)
  | 0, _, ⟨_, _, _, _, _, hr, hPb, hA, hB, hv, hu⟩ =>
    (pureSteps_to_conv hr).trans ((Conv.roll_param_cong _ hPb _).trans
      (Conv.roll_cong _ ((pureSteps_to_conv hv).trans
        (Conv.inl_cong hA hB (pureSteps_to_conv hu)))))
  | _ + 1, _, ⟨_, _, _, _, _, hr, hPb, hA, hB, hv, hu⟩ =>
    (pureSteps_to_conv hr).trans ((Conv.roll_param_cong _ hPb _).trans
      (Conv.roll_cong _ ((pureSteps_to_conv hv).trans
        (Conv.inr_cong hA hB hu.conv))))

/-- Two complete operational readings of a term give the same numeral. -/
theorem NatObservation.unique {m n : Nat} {t : Term} (hm : NatObservation m t) (hn : NatObservation n t) :
    m = n := (natLit_conv_iff m n).mp (hm.conv.symm.trans hn.conv)

theorem closed_nat_canonicity_steps (σ : Mode) (γ : Usage) (t : Term)
    (ht : HasQTypeM σ [] γ t natTy) : ∃ n, NatObservation n t := by
  obtain ⟨Pb, v, h, hr, hPb, hv⟩ := closed_box_canonicity_steps σ γ ppolyNat t ht
  exact natObservation_of_semBoxAt (h := h + 1) ⟨Pb, v, hr, hPb, hv⟩

/-- Both typing modes admit full conversion to a reified initial-algebra value. -/
theorem closed_box_canonicity_mu (σ : Mode) (γ : Usage) (P : PolyDesc) (t : Term)
    (ht : HasQTypeM σ [] γ t (.box (ofPolyDesc P) .unitTy)) :
    ∃ m : Mu P.toDesc, Conv t (reifyMu P m) := by
  obtain ⟨Pb, v, h, hr, hPb, hv⟩ := closed_box_canonicity_steps σ γ (ofPolyDesc P) t ht
  exact semBoxAt_to_mu P (h + 1) t ⟨Pb, v, hr, hPb, hv⟩

/-- Closed dependent pairs in either mode expose their constructor, retaining the grade. -/
theorem closed_sigma_canonicity_steps {σ γ q A B t} (ht : HasQTypeM σ [] γ t (.sigma q A B)) :
    ∃ A' B' a b, PureSteps t (.pair q A' B' a b) ∧ Conv A' A ∧ Conv B' B := by
  obtain ⟨_, ht', hv⟩ := fundamental_lemma emptyOracle_closed ht (semEnv_nil _ varSub)
  rw [psubst_varSub] at ht' hv
  exact semType_sigma_head ht' hv

/-- Internal linear duplication evaluates every closed box to two copies of the input up to
conversion, including inputs with redexes below their outer roll. -/
theorem closed_box_duplication_steps {σ γ} {P : PolyDesc} {t}
    (ht : HasQTypeM σ [] γ t (.box (ofPolyDesc P) .unitTy)) :
    ∃ A B a b, PureSteps (.app .one (FunctorialBox.dupBox (ofPolyDesc P)) t) (.pair .one A B a b) ∧
      Conv A (.box (ofPolyDesc P) .unitTy) ∧ Conv B (.box (ofPolyDesc P) .unitTy) ∧
      Conv a t ∧ Conv b t := by
  obtain ⟨m, hm⟩ := closed_box_canonicity_mu σ γ P t ht
  obtain rfl : γ = [] := List.eq_nil_of_length_eq_zero (hasQTypeM_length ht)
  have app : HasQTypeM σ [] [] (.app .one (FunctorialBox.dupBox (ofPolyDesc P)) t)
      (.sigma .one (.box (ofPolyDesc P) .unitTy) (.box (ofPolyDesc P) .unitTy)) := by
    cases σ with
    | zero => exact HasQTypeM.app (demote_to_zero (FunctorialBox.linear_dup_box (ofPolyDesc P))) ht
    | one => exact HasQTypeM.app (FunctorialBox.linear_dup_box (ofPolyDesc P)) ht
  obtain ⟨A, B, a, b, h, hA, hB⟩ := closed_sigma_canonicity_steps app
  have hc := (pureSteps_to_conv h).symm.trans ((Conv.app_right _ hm).trans
    (pureSteps_to_conv (FunctorialBox.dupBox_reifyMu_pureSteps P m)))
  obtain ⟨ha, hb⟩ := pair_components_inj hc
  exact ⟨A, B, a, b, h, hA, hB, ha.trans hm.symm, hb.trans hm.symm⟩

/-- The initial-algebra representative of a closed box is unique up to equality. -/
theorem closed_box_canonicity_unique (σ : Mode) (γ : Usage) (P : PolyDesc) (t : Term)
    (ht : HasQTypeM σ [] γ t (.box (ofPolyDesc P) .unitTy)) :
    ∃ m : Mu P.toDesc, Conv t (reifyMu P m) ∧ ∀ m', Conv t (reifyMu P m') → m' = m := by
  obtain ⟨m, hm⟩ := closed_box_canonicity_mu σ γ P t ht
  exact ⟨m, hm, fun m' hm' => (reifyMu_conv_iff P m' m).mp (hm'.symm.trans hm)⟩

theorem closed_bool_canonicity (σ : Mode) (γ : Usage) (t : Term)
    (ht : HasQTypeM σ [] γ t boolTy) : Conv t trueB ∨ Conv t falseB := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, tag⟩ := closed_bool_canonicity_steps σ γ t ht
  exact tag.imp And.right And.right

theorem closed_nat_canonicity (σ : Mode) (γ : Usage) (t : Term)
    (ht : HasQTypeM σ [] γ t natTy) : ∃ n : Nat, Conv t (natLit n) := by
  obtain ⟨n, hn⟩ := closed_nat_canonicity_steps σ γ t ht
  exact ⟨n, hn.conv⟩

/-- A conversion-respecting evaluator on closed boxes cannot cover a function space
whose input maps onto the naturals and whose output has two distinguishable values. -/
theorem no_surjection_closed_box_to_fun (σ : Mode) (γ : Usage) (P : PolyDesc)
    {X : Type u} {Y : Type v} (index : X → Nat) (onto : Function.Surjective index)
    (y₀ y₁ : Y) [DecidablePred (· = y₀)] (hne : y₀ ≠ y₁)
    (evalFn : {t : Term // HasQTypeM σ [] γ t (.box (ofPolyDesc P) .unitTy)} → X → Y)
    (hresp : ∀ {a b}, Conv a.val b.val → evalFn a = evalFn b) : ¬ Function.Surjective evalFn := by
  intro hsurj
  obtain ⟨⟨_, ht⟩, _⟩ := hsurj (fun _ => y₀)
  obtain rfl : γ = [] := List.eq_nil_of_length_eq_zero (hasQTypeM_length ht)
  have reifyTyped (m : Mu P.toDesc) :
      HasQTypeM σ [] [] (reifyMu P m) (.box (ofPolyDesc P) .unitTy) := by
    cases σ with
    | zero => exact demote_to_zero (reifyMu_typed P m)
    | one => exact reifyMu_typed P m
  apply DisplayedSelf.Functorial.Dilemma.no_surjection_desc_adt_to_fun P.toDesc index onto y₀ y₁ hne
    (fun m => evalFn ⟨reifyMu P m, reifyTyped m⟩)
  intro f
  obtain ⟨⟨t, ht⟩, he⟩ := hsurj f
  obtain ⟨m, hc⟩ := closed_box_canonicity_mu σ [] P t ht
  exact ⟨m, (hresp (a := ⟨t, ht⟩) (b := ⟨_, reifyTyped m⟩) hc).symm.trans he⟩

/-- The Cantor-space specialization, for either typing mode and any usage vector. -/
theorem no_surjection_closed_box_to_nat_bool (P : PolyDesc) {σ : Mode} {γ : Usage}
    (evalFn : {t : Term // HasQTypeM σ [] γ t (.box (ofPolyDesc P) .unitTy)} → Nat → Bool)
    (hresp : ∀ {a b}, Conv a.val b.val → evalFn a = evalFn b) : ¬ Function.Surjective evalFn :=
  no_surjection_closed_box_to_fun σ γ P id (fun n => ⟨n, rfl⟩) false true Bool.false_ne_true evalFn hresp

/-! ## Universal linearity and parametricity -/

private abbrev linCtx (l : Nat) : Ctx := [.var 0, .univ l]

private def linOracle : Nat → Option (Term → Prop)
  | 1 => some (fun w => PureSteps w (.var 0))
  | _ => none

private theorem linOracle_closed : ∀ k P, linOracle k = some P → PredStepClosed P := by
  intro k P hk
  match k with
  | 1 => simp only [linOracle, Option.some.injEq] at hk; subst hk; intro _ _ hps ht₂; exact PureSteps.trans hps ht₂
  | 0 | _ + 2 => cases hk

private theorem semEnv_linCtx {l : Nat} : SemEnv linOracle (linCtx l) varSub := by
  intro i A₀ hlk
  match i with
  | 0 =>
    simp only [lookupCtx, Option.some.injEq] at hlk; subst hlk
    exact ⟨fun w => PureSteps w (.var 0), ⟨0, InterpLayer.tvar (Conv.refl (.var 1)) rfl (fun _ => Iff.rfl)⟩, PureSteps.refl _⟩
  | 1 =>
    simp only [lookupCtx, Option.some.injEq] at hlk; subst hlk
    exact ⟨fun A => ∃ P, InterpLevel linOracle l A P, ⟨l + 1, interpLevel_univ linOracle l⟩,
      ⟨fun w => PureSteps w (.var 0), InterpLayer.tvar (Conv.refl (.var 1)) rfl (fun _ => Iff.rfl)⟩⟩
  | _ + 2 => simp only [lookupCtx] at hlk; cases hlk

private theorem linCtx_var1 {l : Nat} : HasZeroType (linCtx l) (.var 1) (.univ l) :=
  HasQTypeM.var (σ := .zero) (Γ := linCtx l) (i := 1) (A₀ := .univ l) rfl (HasQTypeM.univ l)

private theorem linCtx_var0_one {l : Nat} : HasQType (linCtx l) [.one, .zero] (.var 0) (.var 1) :=
  HasQTypeM.var (σ := .one) (Γ := linCtx l) (i := 0) (A₀ := .var 0) rfl linCtx_var1

private theorem linCtx_var0_zero {l : Nat} : HasZeroType (linCtx l) (.var 0) (.var 1) :=
  HasQTypeM.var (σ := .zero) (Γ := linCtx l) (i := 0) (A₀ := .var 0) rfl linCtx_var1

private theorem linCtx_inst_one {l : Nat} {t R R' : Term}
    (ht : HasQType [] [] t (.pi .zero (.univ l) (.pi .one (.var 0) R)))
    (hR : rename (· + 2) (.pi .zero (.univ l) (.pi .one (.var 0) R)) =
            .pi .zero (.univ l) (.pi .one (.var 0) R))
    (hR' : subst0 (.var 0) (psubst (liftSub (consSub (.var 1) varSub)) R) = R') :
    HasQType (linCtx l) [.one, .zero]
      (.app .one (.app .zero (rename (· + 2) t) (.var 1)) (.var 0)) R' := by
  have hw := hasQTypeM_weaken_prefix (linCtx l) ht
  change HasQType (linCtx l) [.zero, .zero] (rename (· + 2) t) (rename (· + 2) _) at hw
  rw [hR] at hw
  have hu := HasQTypeM.app (σ := .one) (HasQTypeM.app (σ := .one) hw linCtx_var1) linCtx_var0_one
  simp only [Mode.toGrade, Grade.mul, scaleVec, subst0] at hu
  change HasQType (linCtx l) [.one, .zero] _ (subst0 (.var 0) (psubst (liftSub (consSub (.var 1) varSub)) R)) at hu
  rwa [hR'] at hu

private theorem var0_usage_inv {Γ : Ctx} {γ : Usage} {T : Term}
    (h : HasQType Γ γ (.var 0) T) : Grade.SubGrade .one (lookupGrade γ 0) := by
  dsimp only [HasQType] at h
  generalize hm : Mode.one = m at h; generalize ht : Term.var 0 = tm at h
  induction h with
  | @var _ Δ i _ _ hlk _ =>
    subst hm; injection ht with hi; subst hi
    cases Δ with
    | nil => cases hlk
    | cons _ _ => simp only [List.length_cons, unitVec, lookupGrade, Mode.toGrade]; exact Grade.subGrade_refl .one
  | subUsage _ hsub ih => exact Grade.subGrade_trans (ih rfl ht) (lookupGrade_subUsage hsub 0)
  | subType _ _ _ ih _ => exact ih hm ht
  | _ => cases ht

/-- **Universal Non-Duplicability (`universal_linear_no_contraction`)**:
At every universe level, no term inhabits `Π (X :^0 U_l), X ⊸ X ⊗^1 X`. -/
theorem universal_linear_no_contraction (l : Nat) (t : Term) :
    ¬ HasQType [] [] t (.pi .zero (.univ l) (.pi .one (.var 0) (.sigma .one (.var 1) (.var 2)))) := by
  intro ht
  have hu2 := linCtx_inst_one ht rfl (R' := .sigma .one (.var 1) (.var 2)) rfl
  let PX : Term → Prop := fun w => PureSteps w (.var 0)
  have hPX : InterpLevel linOracle 0 (.var 1) PX := InterpLayer.tvar (Conv.refl _) rfl (fun _ => Iff.rfl)
  have hSig : SemType linOracle (.sigma .one (.var 1) (.var 2))
      (fun s => ∃ A₀ B₀ a b, PureSteps s (.pair .one A₀ B₀ a b) ∧
        Conv A₀ (.var 1) ∧ Conv B₀ (.var 2) ∧ PX a ∧ PX b) :=
    ⟨0, InterpLayer.sigma (Conv.refl _) hPX (FB := fun _ => PX) (fun _ _ => hPX) (fun _ => Iff.rfl)⟩
  obtain ⟨_, _, a, b, hps_u, _, _, hps_a, hps_b⟩ := realizes linOracle_closed semEnv_linCtx hu2 hSig
  obtain ⟨γ₁, γ₂, _, _, hsub, _, _, ha, hb, _⟩ :=
    pair_typing_inv (subject_reduction_and_linear_conservation hu2 (pureSteps_to_steps hps_u))
  have hg1 := var0_usage_inv (subject_reduction_and_linear_conservation ha (pureSteps_to_steps hps_a))
  have hg2 := var0_usage_inv (subject_reduction_and_linear_conservation hb (pureSteps_to_steps hps_b))
  have hsum := lookupGrade_subUsage hsub 0
  rw [lookupGrade_addVec _ _ (by simp [hasQTypeM_length ha, hasQTypeM_length hb]), lookupGrade_scaleVec] at hsum
  simp only [lookupGrade, Grade.one_mul] at hsum
  exact Grade.not_two_sub_one (Grade.subGrade_trans (Grade.add_mono hg1 hg2) hsum)

/-- **Universal Non-Discardability into `Unit` (`universal_linear_no_weakening`)**. -/
theorem universal_linear_no_weakening (l : Nat) (t : Term) :
    ¬ HasQType [] [] t (.pi .zero (.univ l) (.pi .one (.var 0) .unitTy)) := by
  intro ht
  have hu2 := linCtx_inst_one ht rfl (R' := .unitTy) rfl
  have hps_u : PureSteps _ .star :=
    realizes (P := fun w => PureSteps w .star) linOracle_closed semEnv_linCtx hu2 ⟨0, InterpLayer.unit (Conv.refl _) (fun _ => Iff.rfl)⟩
  have h0 := lookupGrade_subUsage
    (star_typing_invM (subject_reduction_and_linear_conservation hu2 (pureSteps_to_steps hps_u))).1 0
  simp only [linCtx, List.length_cons, List.length_nil, zeroVec, lookupGrade] at h0; cases h0

private theorem semPoly_zero_usage {Γ : Ctx} {P Q : PPolyDesc} {PX : Term → Prop}
    (hrec : ∀ {w γ T}, PX w → HasQType Γ γ w T → SubUsage (zeroVec Γ.length) γ) :
    ∀ {v γ T}, SemPoly Q .unitTy (.box P .unitTy) starPred PX v → HasQType Γ γ v T →
      SubUsage (zeroVec Γ.length) γ := by
  induction Q with
  | void => intro _ _ _ hv _; exact False.elim hv
  | unit | param =>
    intro _ _ _ hv hty
    exact (star_typing_invM (subject_reduction_and_linear_conservation hty (pureSteps_to_steps hv))).1
  | recVar => intro _ _ _ hv hty; exact hrec hv hty
  | sum Q₁ Q₂ ih₁ ih₂ =>
    intro _ _ _ hv hty
    rcases hv with ⟨_, _, a, hps, _, _, ha⟩ | ⟨_, _, b, hps, _, _, hb⟩
    · obtain ⟨_, _, _, hsub, _, _, ha_ty, _⟩ :=
        inl_typing_invM (subject_reduction_and_linear_conservation hty (pureSteps_to_steps hps))
      exact subUsage_trans (ih₁ ha ha_ty) hsub
    · obtain ⟨_, _, _, hsub, _, _, hb_ty, _⟩ :=
        inr_typing_invM (subject_reduction_and_linear_conservation hty (pureSteps_to_steps hps))
      exact subUsage_trans (ih₂ hb hb_ty) hsub
  | prod Q₁ Q₂ ih₁ ih₂ =>
    intro _ _ _ ⟨_, _, a, b, hps, _, _, ha, hb⟩ hty
    obtain ⟨γ₁, γ₂, _, _, hsub, _, _, ha_ty, hb_ty, _⟩ :=
      pair_typing_inv (subject_reduction_and_linear_conservation hty (pureSteps_to_steps hps))
    rw [scaleVec_one] at hsub
    exact subUsage_trans ((addVec_zeroVec Γ.length) ▸ addVec_mono (ih₁ ha ha_ty) (ih₂ hb hb_ty)) hsub

private theorem semBoxAt_zero_usage {Γ : Ctx} {P : PPolyDesc} :
    ∀ {h : Nat} {u : Term} {γ : Usage} {T : Term},
      SemBoxAt P .unitTy starPred h u → HasQType Γ γ u T → SubUsage (zeroVec Γ.length) γ
  | 0, _, _, _, hu, _ => False.elim hu
  | h + 1, _, _, _, ⟨_, _, hps, _, hv⟩, hty => by
    obtain ⟨_, hsub, _, hv_ty, _⟩ :=
      roll_typing_invM (subject_reduction_and_linear_conservation hty (pureSteps_to_steps hps))
    exact subUsage_trans (semPoly_zero_usage (semBoxAt_zero_usage (h := h)) hv hv_ty) hsub

/-- **Universal Non-Discardability into Any Polynomial Initial Algebra (`universal_linear_no_box_discard`)**. -/
theorem universal_linear_no_box_discard (l : Nat) (P : PPolyDesc) (t : Term) :
    ¬ HasQType [] [] t (.pi .zero (.univ l) (.pi .one (.var 0) (.box P .unitTy))) := by
  intro ht
  have hu2 := linCtx_inst_one ht rfl (R' := .box P .unitTy) rfl
  obtain ⟨_, hbox⟩ :=
    realizes linOracle_closed semEnv_linCtx hu2 ⟨0, interpLevel_boxUnit linOracle 0 P⟩
  have h0 := lookupGrade_subUsage (semBoxAt_zero_usage hbox hu2) 0
  simp only [linCtx, List.length_cons, List.length_nil, zeroVec, lookupGrade] at h0; cases h0

/-- **Universal Non-Discardability into `boolTy` (`universal_linear_no_bool_discard`)**. -/
theorem universal_linear_no_bool_discard (l : Nat) (t : Term) :
    ¬ HasQType [] [] t (.pi .zero (.univ l) (.pi .one (.var 0) boolTy)) :=
  universal_linear_no_box_discard l ppolyBool t

/-- **Universal Non-Promotion from Linear `1` to Unrestricted `ω` (`universal_linear_no_omega_promotion`)**. -/
theorem universal_linear_no_omega_promotion (l : Nat) (t : Term) :
    ¬ HasQType [] [] t (.pi .zero (.univ l) (.pi .one (.var 0) (.sigma .omega (.var 1) .unitTy))) := by
  intro ht
  have hu2 := linCtx_inst_one ht rfl (R' := .sigma .omega (.var 1) .unitTy) rfl
  let PX : Term → Prop := fun w => PureSteps w (.var 0)
  have hPX : InterpLevel linOracle 0 (.var 1) PX := InterpLayer.tvar (Conv.refl _) rfl (fun _ => Iff.rfl)
  have hSig : SemType linOracle (.sigma .omega (.var 1) .unitTy)
      (fun s => ∃ A₀ B₀ a b, PureSteps s (.pair .omega A₀ B₀ a b) ∧
        Conv A₀ (.var 1) ∧ Conv B₀ .unitTy ∧ PX a ∧ PureSteps b .star) :=
    ⟨0, InterpLayer.sigma (Conv.refl _) hPX (FB := fun _ u => PureSteps u .star)
      (fun _ _ => InterpLayer.unit (Conv.refl _) (fun _ => Iff.rfl)) (fun _ => Iff.rfl)⟩
  obtain ⟨_, _, a, _, hps_u, _, _, hps_a, _⟩ := realizes linOracle_closed semEnv_linCtx hu2 hSig
  obtain ⟨γ₁, γ₂, _, _, hsub, _, _, ha, hb, _⟩ :=
    pair_typing_inv (subject_reduction_and_linear_conservation hu2 (pureSteps_to_steps hps_u))
  have hg1 := var0_usage_inv (subject_reduction_and_linear_conservation ha (pureSteps_to_steps hps_a))
  have hsum := lookupGrade_subUsage hsub 0
  rw [lookupGrade_addVec _ _ (by simp [hasQTypeM_length ha, hasQTypeM_length hb]), lookupGrade_scaleVec] at hsum
  simp only [lookupGrade] at hsum
  have bad := Grade.subGrade_trans
    (Grade.add_mono (Grade.mul_mono (Grade.subGrade_refl .omega) hg1)
      (Grade.subGrade_refl (lookupGrade γ₂ 0))) hsum
  cases h : lookupGrade γ₂ 0 <;> rw [h] at bad <;> cases bad

/-- **Universal Erasure Isolation (`universal_zero_no_unbox`)**. -/
theorem universal_zero_no_unbox (l : Nat) (t : Term) :
    ¬ HasQType [] [] t (.pi .zero (.univ l) (.pi .zero (.var 0) (.var 1))) := by
  intro ht
  have hw := hasQTypeM_weaken_prefix (linCtx l) ht
  change HasQType (linCtx l) [.zero, .zero] (rename (· + 2) t)
    (.pi .zero (.univ l) (.pi .zero (.var 0) (.var 1))) at hw
  have hu2 : HasQType (linCtx l) [.zero, .zero]
      (.app .zero (.app .zero (rename (· + 2) t) (.var 1)) (.var 0)) (.var 1) := by
    simpa [HasQType, linCtx, zeroVec, Mode.toGrade, Grade.mul, scaleVec, addVec, Grade.add,
      subst0, psubst, consSub, liftSub, varSub, rename] using
      HasQTypeM.app (σ := .one) (HasQTypeM.app (σ := .one) hw linCtx_var1) linCtx_var0_zero
  have hX : SemType linOracle (.var 1) (fun w => PureSteps w (.var 0)) :=
    ⟨0, InterpLayer.tvar (Conv.refl _) rfl (fun _ => Iff.rfl)⟩
  have hps_u : PureSteps _ (.var 0) := realizes (P := fun w => PureSteps w (.var 0)) linOracle_closed semEnv_linCtx hu2 hX
  have hg := var0_usage_inv (subject_reduction_and_linear_conservation hu2 (pureSteps_to_steps hps_u))
  simp only [lookupGrade] at hg; cases hg

private theorem linear_id_generic (l : Nat) (t : Term)
    (ht : HasQType [] [] t (.pi .zero (.univ l) (.pi .one (.var 0) (.var 1)))) :
    PureSteps (.app .one (.app .zero (rename (· + 2) t) (.var 1)) (.var 0)) (.var 0) := by
  have hu2 := linCtx_inst_one ht rfl (R' := .var 1) rfl
  have hX : SemType linOracle (.var 1) (fun w => PureSteps w (.var 0)) :=
    ⟨0, InterpLayer.tvar (Conv.refl _) rfl (fun _ => Iff.rfl)⟩
  exact realizes (P := fun w => PureSteps w (.var 0)) linOracle_closed semEnv_linCtx hu2 hX

/-- Every instantiation of a polymorphic linear endomorphism evaluates to its argument.
Both the type and the argument may be open. -/
theorem universal_linear_id_apply (l : Nat) (t : Term)
    (ht : HasQType [] [] t (.pi .zero (.univ l) (.pi .one (.var 0) (.var 1)))) (X x : Term) :
    PureSteps (.app .one (.app .zero t X) x) x := by
  let θ := consSub x (consSub X varSub)
  have cancel : psubst θ (rename (· + 2) t) = t := by
    rw [psubst_rename]
    exact (psubst_ext t (fun _ => rfl)).trans (psubst_varSub t)
  simpa only [psubst, cancel, θ, consSub] using (linear_id_generic l t ht).psubst θ

/-- The generic identity instance evaluates to its linear argument in the two-variable context. -/
theorem universal_linear_id_steps (l : Nat) (t : Term)
    (ht : HasQType [] [] t (.pi .zero (.univ l) (.pi .one (.var 0) (.var 1)))) :
    Steps (.app .one (.app .zero t (.var 1)) (.var 0)) (.var 0) :=
  pureSteps_to_steps (universal_linear_id_apply l t ht (.var 1) (.var 0))

/-- **Universal Linear Resource Safety Summary (`universal_linear_metatheory_summary`)**. -/
theorem universal_linear_metatheory_summary :
    (type_of% universal_linear_no_contraction) ∧ (type_of% universal_linear_no_weakening) ∧
    (type_of% universal_linear_no_box_discard) ∧ (type_of% universal_linear_no_omega_promotion) ∧
    (type_of% universal_zero_no_unbox) ∧ (type_of% universal_linear_id_apply) :=
  ⟨universal_linear_no_contraction, universal_linear_no_weakening, universal_linear_no_box_discard,
    universal_linear_no_omega_promotion, universal_zero_no_unbox, universal_linear_id_apply⟩

end DisplayedSelf.Core.Consistency
