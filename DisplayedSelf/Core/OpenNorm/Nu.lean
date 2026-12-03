/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.Poly

/-!
# Semantics of coinductive observation and coiteration (`outNu`, `unfoldNu`, `mapPoly`)
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

theorem nu_wn_interpPoly (Q : PPolyDesc) {Pa X : Term} (hPa : WN Pa) (hX : WN X) :
    WN (interpPoly Q Pa X) := by
  induction Q with
  | void => exact wn_of_isNf rfl
  | unit => exact wn_of_isNf rfl
  | param => exact hPa
  | recVar => exact hX
  | sum Q₁ Q₂ ih₁ ih₂ => exact wn_sumTy ih₁ ih₂
  | prod Q₁ Q₂ ih₁ ih₂ => exact wn_sigma ih₁ (ih₂.rename _)

theorem nu_caseSum_inl_steps {r : Grade} {C A B s l b A₀ B₀ a : Term}
    (hs : ParSteps s (.inl A₀ B₀ a)) : ParSteps (.caseSum r C A B s l b) (subst0 a l) :=
  (parSteps_map (f := fun x => .caseSum r C A B x l b)
    (fun hp => ParRed.caseSumCong (.refl _) (.refl _) (.refl _) hp (.refl _) (.refl _)) hs).trans
    (parSteps_single (ParRed.caseSumInl (.refl a) (.refl l)))

theorem nu_caseSum_inr_steps {r : Grade} {C A B s l b A₀ B₀ a : Term}
    (hs : ParSteps s (.inr A₀ B₀ a)) : ParSteps (.caseSum r C A B s l b) (subst0 a b) :=
  (parSteps_map (f := fun x => .caseSum r C A B x l b)
    (fun hp => ParRed.caseSumCong (.refl _) (.refl _) (.refl _) hp (.refl _) (.refl _)) hs).trans
    (parSteps_single (ParRed.caseSumInr (.refl a) (.refl b)))

theorem nu_letPair_steps {q r : Grade} {C s body A₀ B₀ a b : Term}
    (hs : ParSteps s (.pair q A₀ B₀ a b)) :
    ParSteps (.letPair q r C s body) (subst2 a b body) :=
  (parSteps_map (f := fun x => .letPair q r C x body)
    (fun hp => ParRed.letPairCong (.refl _) hp (.refl _)) hs).trans
    (parSteps_single (ParRed.letPairBeta (.refl a) (.refl b) (.refl body)))

/-- Semantic action of `mapPoly`: a Kripke-semantic map `f` from `PX` to `PY` lifts through every
polynomial layer. The target `Y`/`PY` is abstract. -/
theorem sem_mapPoly (Q : PPolyDesc) :
    ∀ {Pa X Y f v : Term} {PPa PX PY : (Nat → Nat) → Term → Prop},
    WN Pa → WN X → WN Y →
    (∀ ξ {t}, WNe t → PPa ξ t) →
    (∀ ξ {t}, PPa ξ t → WN t) →
    (∀ ξ {t t'}, ParSteps t t' → PPa ξ t' → PPa ξ t) →
    (∀ ξ {t}, WNe t → PX ξ t) →
    (∀ ξ {t}, WNe t → PY ξ t) →
    (∀ ξ {t}, PY ξ t → WN t) →
    (∀ ξ {t t'}, ParSteps t t' → PY ξ t' → PY ξ t) →
    (∀ ξ t, PX ξ t → PY ξ (.app .one (rename ξ f) t)) →
    SemPolyOpen Q Pa X (PPa id) (PX id) v →
    SemPolyOpen Q Pa Y (PPa id) (PY id) (mapPoly Q Pa X Y f v) := by
  induction Q with
  | void => intro Pa X Y f v PPa PX PY _ _ _ _ _ _ _ _ _ _ _ hv; exact hv
  | unit => intro Pa X Y f v PPa PX PY _ _ _ _ _ _ _ _ _ _ _ hv; exact hv
  | param => intro Pa X Y f v PPa PX PY _ _ _ _ _ _ _ _ _ _ _ hv; exact hv
  | recVar =>
    intro Pa X Y f v PPa PX PY _ _ _ _ _ _ _ _ _ _ hf hv
    have := hf id v hv
    rw [rename_id'] at this; exact this
  | sum Q₁ Q₂ ih₁ ih₂ =>
    intro Pa X Y f v PPa PX PY wPa wX wY nPa wnPa bPa nX nY wnY bY hf hv
    have wY₁ : WN (rename (· + 1) Y) := wY.rename _
    have wPa₁ : WN (rename (· + 1) Pa) := wPa.rename _
    have hl : WN (mapPoly Q₁ (rename (· + 1) Pa) (rename (· + 1) X) (rename (· + 1) Y) (rename (· + 1) f) (.var 0)) :=
      semPoly_wn Q₁ _ _ (fun h => wnPa (· + 1) h) (fun h => wnY (· + 1) h)
        (ih₁ (PPa := fun ξ => PPa (fun i => ξ (i + 1))) (PX := fun ξ => PX (fun i => ξ (i + 1))) (PY := fun ξ => PY (fun i => ξ (i + 1)))
          (wPa.rename _) (wX.rename _) wY₁ (fun ξ _ h => nPa _ h) (fun ξ _ h => wnPa _ h) (fun ξ _ _ hs h => bPa _ hs h) (fun ξ _ h => nX _ h) (fun ξ _ h => nY _ h) (fun ξ _ h => wnY _ h)
          (fun ξ _ _ hs h => bY _ hs h)
          (fun ξ t ht => by rw [rename_rename]; exact hf _ t ht)
          (semPoly_ne Q₁ _ _ (fun h => nPa (· + 1) h) (fun h => nX (· + 1) h) (wne_var 0)))
    have hr : WN (mapPoly Q₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (· + 1) Y) (rename (· + 1) f) (.var 0)) :=
      semPoly_wn Q₂ _ _ (fun h => wnPa (· + 1) h) (fun h => wnY (· + 1) h)
        (ih₂ (PPa := fun ξ => PPa (fun i => ξ (i + 1))) (PX := fun ξ => PX (fun i => ξ (i + 1))) (PY := fun ξ => PY (fun i => ξ (i + 1)))
          (wPa.rename _) (wX.rename _) wY₁ (fun ξ _ h => nPa _ h) (fun ξ _ h => wnPa _ h) (fun ξ _ _ hs h => bPa _ hs h) (fun ξ _ h => nX _ h) (fun ξ _ h => nY _ h) (fun ξ _ h => wnY _ h)
          (fun ξ _ _ hs h => bY _ hs h)
          (fun ξ t ht => by rw [rename_rename]; exact hf _ t ht)
          (semPoly_ne Q₂ _ _ (fun h => nPa (· + 1) h) (fun h => nX (· + 1) h) (wne_var 0)))
    simp only [mapPoly]
    rcases hv with h | ⟨A₀, B₀, a, hs, _, _, _, _, ha⟩ | ⟨A₀, B₀, a, hs, _, _, _, _, ha⟩
    · exact .inl (wne_caseSum (nu_wn_interpPoly (.sum Q₁ Q₂) wPa₁ wY₁) (nu_wn_interpPoly Q₁ wPa wX)
        (nu_wn_interpPoly Q₂ wPa wX) h
        (wn_inl (nu_wn_interpPoly Q₁ wPa₁ wY₁) (nu_wn_interpPoly Q₂ wPa₁ wY₁) hl)
        (wn_inr (nu_wn_interpPoly Q₁ wPa₁ wY₁) (nu_wn_interpPoly Q₂ wPa₁ wY₁) hr))
    · have e : subst0 a (.inl (interpPoly Q₁ (rename (· + 1) Pa) (rename (· + 1) Y)) (interpPoly Q₂ (rename (· + 1) Pa) (rename (· + 1) Y))
            (mapPoly Q₁ (rename (· + 1) Pa) (rename (· + 1) X) (rename (· + 1) Y) (rename (· + 1) f) (.var 0))) =
          .inl (interpPoly Q₁ Pa Y) (interpPoly Q₂ Pa Y) (mapPoly Q₁ Pa X Y f a) := by
        simp only [subst0, psubst, psubst_interpPoly, psubst_mapPoly, psubst_cons_rename_one,
          consSub]
      refine semPoly_back (.sum Q₁ Q₂) Pa Y (fun hs h => bPa id hs h) (fun hs h => bY id hs h) (nu_caseSum_inl_steps hs) ?_
      rw [e]
      exact .inr (.inl ⟨_, _, _, .refl _, nu_wn_interpPoly Q₁ wPa wY, nu_wn_interpPoly Q₂ wPa wY,
        .refl _, .refl _, ih₁ wPa wX wY nPa wnPa bPa nX nY wnY bY hf ha⟩)
    · have e : subst0 a (.inr (interpPoly Q₁ (rename (· + 1) Pa) (rename (· + 1) Y)) (interpPoly Q₂ (rename (· + 1) Pa) (rename (· + 1) Y))
            (mapPoly Q₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (· + 1) Y) (rename (· + 1) f) (.var 0))) =
          .inr (interpPoly Q₁ Pa Y) (interpPoly Q₂ Pa Y) (mapPoly Q₂ Pa X Y f a) := by
        simp only [subst0, psubst, psubst_interpPoly, psubst_mapPoly, psubst_cons_rename_one,
          consSub]
      refine semPoly_back (.sum Q₁ Q₂) Pa Y (fun hs h => bPa id hs h) (fun hs h => bY id hs h) (nu_caseSum_inr_steps hs) ?_
      rw [e]
      exact .inr (.inr ⟨_, _, _, .refl _, nu_wn_interpPoly Q₁ wPa wY, nu_wn_interpPoly Q₂ wPa wY,
        .refl _, .refl _, ih₂ wPa wX wY nPa wnPa bPa nX nY wnY bY hf ha⟩)
  | prod Q₁ Q₂ ih₁ ih₂ =>
    intro Pa X Y f v PPa PX PY wPa wX wY nPa wnPa bPa nX nY wnY bY hf hv
    have wY₂ : WN (rename (· + 2) Y) := wY.rename _
    have wPa₂ : WN (rename (· + 2) Pa) := wPa.rename _
    have h₁ : WN (mapPoly Q₁ (rename (· + 2) Pa) (rename (· + 2) X) (rename (· + 2) Y) (rename (· + 2) f) (.var 1)) :=
      semPoly_wn Q₁ _ _ (fun h => wnPa (· + 2) h) (fun h => wnY (· + 2) h)
        (ih₁ (PPa := fun ξ => PPa (fun i => ξ (i + 2))) (PX := fun ξ => PX (fun i => ξ (i + 2))) (PY := fun ξ => PY (fun i => ξ (i + 2)))
          (wPa.rename _) (wX.rename _) wY₂ (fun ξ _ h => nPa _ h) (fun ξ _ h => wnPa _ h) (fun ξ _ _ hs h => bPa _ hs h) (fun ξ _ h => nX _ h) (fun ξ _ h => nY _ h) (fun ξ _ h => wnY _ h)
          (fun ξ _ _ hs h => bY _ hs h)
          (fun ξ t ht => by rw [rename_rename]; exact hf _ t ht)
          (semPoly_ne Q₁ _ _ (fun h => nPa (· + 2) h) (fun h => nX (· + 2) h) (wne_var 1)))
    have h₂ : WN (mapPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (· + 2) Y) (rename (· + 2) f) (.var 0)) :=
      semPoly_wn Q₂ _ _ (fun h => wnPa (· + 2) h) (fun h => wnY (· + 2) h)
        (ih₂ (PPa := fun ξ => PPa (fun i => ξ (i + 2))) (PX := fun ξ => PX (fun i => ξ (i + 2))) (PY := fun ξ => PY (fun i => ξ (i + 2)))
          (wPa.rename _) (wX.rename _) wY₂ (fun ξ _ h => nPa _ h) (fun ξ _ h => wnPa _ h) (fun ξ _ _ hs h => bPa _ hs h) (fun ξ _ h => nX _ h) (fun ξ _ h => nY _ h) (fun ξ _ h => wnY _ h)
          (fun ξ _ _ hs h => bY _ hs h)
          (fun ξ t ht => by rw [rename_rename]; exact hf _ t ht)
          (semPoly_ne Q₂ _ _ (fun h => nPa (· + 2) h) (fun h => nX (· + 2) h) (wne_var 0)))
    simp only [mapPoly]
    rcases hv with h | ⟨A₀, B₀, a, b, hs, _, _, _, _, ha, hb⟩
    · exact .inl (wne_letPair (nu_wn_interpPoly (.prod Q₁ Q₂) (wPa.rename _) (wY.rename _)) h
        (wn_pair (nu_wn_interpPoly Q₁ wPa₂ wY₂) ((nu_wn_interpPoly Q₂ wPa₂ wY₂).rename _) h₁ h₂))
    · have e : subst2 a b (.pair .one (interpPoly Q₁ (rename (· + 2) Pa) (rename (· + 2) Y))
            (rename (· + 1) (interpPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) Y)))
            (mapPoly Q₁ (rename (· + 2) Pa) (rename (· + 2) X) (rename (· + 2) Y) (rename (· + 2) f) (.var 1))
            (mapPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (· + 2) Y) (rename (· + 2) f) (.var 0))) =
          .pair .one (interpPoly Q₁ Pa Y) (rename (· + 1) (interpPoly Q₂ Pa Y))
            (mapPoly Q₁ Pa X Y f a) (mapPoly Q₂ Pa X Y f b) := by
        simp only [subst2, psubst, psubst_shift_lift, psubst_interpPoly, psubst_mapPoly,
          psubst_cons2_rename_two, consSub]
      refine semPoly_back (.prod Q₁ Q₂) Pa Y (fun hs h => bPa id hs h) (fun hs h => bY id hs h) (nu_letPair_steps hs) ?_
      rw [e]
      exact .inr ⟨_, _, _, _, .refl _, nu_wn_interpPoly Q₁ wPa wY,
        (nu_wn_interpPoly Q₂ wPa wY).rename _, .refl _, .refl _,
        ih₁ wPa wX wY nPa wnPa bPa nX nY wnY bY hf ha, ih₂ wPa wX wY nPa wnPa bPa nX nY wnY bY hf hb⟩

/-- One observation of a semantic element of `nuBox P Pa` is a semantic layer. -/
theorem sem_outNu (P : PPolyDesc) (Pa : Term) {PPa : Term → Prop}
    (hB : ∀ {t t'}, ParSteps t t' → PPa t' → PPa t)
    (hF : ∀ {t t'}, ParSteps t t' → PPa t → PPa t') {t : Term}
    (ht : SemNuOpen P Pa PPa t) :
    SemPolyOpen P Pa (.nuBox P Pa) PPa (SemNuOpen P Pa PPa) (.outNu P Pa t) :=
  semPoly_forall P P Pa _ hB hF fun d => (ht (d + 1)).2

/-- Coiteration from a semantic seed along a semantic coalgebra is a semantic element of
`nuBox P Pa`, whatever normalizing parameter annotation the coiterator carries. -/
theorem sem_unfoldNu (P : PPolyDesc) {l : Nat} {Pa Pb S c s : Term} {PPa PS Pc : Term → Prop}
    (hPa : KInterpLevel l Pa PPa) (hPb : WN Pb) (hS : KInterpLevel l S PS)
    (hcTy : KInterpLevel l (.pi .one S (rename (· + 1) (interpPoly P Pa S))) Pc) (hc : Pc c)
    (hs : PS s) :
    SemNuOpen P Pa PPa (.unfoldNu P Pb S c s) := by
  obtain ⟨PA, FB, hA, hB, hiff⟩ := kinterp_pi_inv hcTy
  have hc' := (hiff c).mp hc
  have hPr : ∀ ξ, KInterpLevel l (rename ξ Pa) (Canon l (rename ξ Pa)) := fun ξ =>
    let ⟨_, h, _⟩ := kinterpLevel_rename l hPa ξ; canon_spec h
  have wPa : WN Pa := kinterpLevel_wn_type hPa
  have nCan : ∀ ζ {t}, WNe t → Canon l (rename ζ Pa) t := fun ζ t h =>
    ⟨_, hPr ζ, kinterpLevel_ne (hPr ζ) h⟩
  have wCan : ∀ ζ {t}, Canon l (rename ζ Pa) t → WN t := fun ζ t ⟨_, hP', ht⟩ =>
    kinterpLevel_wn hP' ht
  have bCan : ∀ ζ {t t'}, ParSteps t t' → Canon l (rename ζ Pa) t' → Canon l (rename ζ Pa) t :=
    fun ζ t t' hs ⟨_, hP', ht⟩ => ⟨_, hP', kinterpLevel_back hP' hs ht⟩
  have happ : ∀ ξ a, PA ξ a →
      SemPolyOpen P (rename ξ Pa) (rename ξ S) (Canon l (rename ξ Pa)) (PA ξ)
        (.app .one (rename ξ c) a) := by
    intro ξ a ha
    have h₁ := hB ξ a ha
    rw [subst0_lift_shift, rename_interpPoly] at h₁
    exact (KInterpLayer.det h₁ (kinterp_interpPoly P (hPr ξ) (hA ξ)) (Conv.refl _) _).mp
      (hc'.2 ξ a ha)
  have key : ∀ d ξ Pb' s', WN Pb' → PA ξ s' →
      SemNuAtOpen P (rename ξ Pa) (Canon l (rename ξ Pa)) d
        (.unfoldNu P Pb' (rename ξ S) (rename ξ c) s') := by
    intro d
    induction d with
    | zero =>
      intro ξ Pb' s' hPb' hs'
      exact wn_unfoldNu hPb' (kinterpLevel_wn_type (hA ξ)) (hc'.1.rename ξ)
        (kinterpLevel_wn (hA ξ) hs')
    | succ d ih =>
      intro ξ Pb' s' hPb' hs'
      refine ⟨wn_unfoldNu hPb' (kinterpLevel_wn_type (hA ξ)) (hc'.1.rename ξ)
        (kinterpLevel_wn (hA ξ) hs'), ?_⟩
      refine semPoly_back P (rename ξ Pa) _ (fun hs h => bCan ξ hs h)
        (fun hs h => semNuAt_back P (rename ξ Pa) (fun hs h => bCan ξ hs h) d hs h)
        (parSteps_single (ParRed.outNuBeta (.refl _) (.refl _) (.refl _) (.refl _))) ?_
      refine sem_mapPoly P (Pa := rename ξ Pa) (X := rename ξ S) (Y := .nuBox P (rename ξ Pa))
        (PPa := fun ζ => Canon l (rename (fun i => ζ (ξ i)) Pa))
        (PX := fun ζ => PA (fun i => ζ (ξ i)))
        (PY := fun ζ => SemNuAtOpen P (rename (fun i => ζ (ξ i)) Pa)
          (Canon l (rename (fun i => ζ (ξ i)) Pa)) d)
        (wPa.rename ξ) (kinterpLevel_wn_type (hA ξ)) (wn_nuBox (wPa.rename ξ))
        (fun ζ _ h => nCan _ h) (fun ζ _ h => wCan _ h) (fun ζ _ _ hs h => bCan _ hs h)
        (fun ζ _ h => kinterpLevel_ne (hA _) h)
        (fun ζ _ h => semNuAt_ne P _ (wPa.rename _) (fun h => nCan _ h) d h)
        (fun ζ _ h => semNuAt_wn P _ _ d h)
        (fun ζ _ _ hs h => semNuAt_back P _ (fun hs h => bCan _ hs h) d hs h)
        (fun ζ t ht => ?_) (happ ξ s' hs')
      have e : subst0 t (.unfoldNu P
            (rename (liftRen ζ) (rename (· + 1) (rename ξ Pa)))
            (rename (liftRen ζ) (rename (· + 1) (rename ξ S)))
            (rename (liftRen ζ) (rename (· + 1) (rename ξ c))) (.var 0)) =
          .unfoldNu P (rename (fun i => ζ (ξ i)) Pa) (rename (fun i => ζ (ξ i)) S)
            (rename (fun i => ζ (ξ i)) c) t := by
        show Term.unfoldNu P (subst0 t _) (subst0 t _) (subst0 t _) t = _
        rw [subst0_lift_shift, subst0_lift_shift, subst0_lift_shift, rename_rename, rename_rename,
          rename_rename]
      refine semNuAt_back P _ (fun hs h => bCan _ hs h) d
        (parSteps_single (ParRed.appBeta (.refl _) (.refl t))) ?_
      show SemNuAtOpen P _ _ d (subst0 t (.unfoldNu P
            (rename (liftRen ζ) (rename (· + 1) (rename ξ Pa)))
            (rename (liftRen ζ) (rename (· + 1) (rename ξ S)))
            (rename (liftRen ζ) (rename (· + 1) (rename ξ c))) (.var 0)))
      rw [e]
      exact ih _ _ t ((wPa.rename ξ).rename ζ |>.conv (by rw [rename_rename]; exact Conv.refl _)) ht
  intro d
  have hA0 := hA id
  rw [rename_id'] at hA0
  have hs0 : PA id s := (kinterpLevel_det hS hA0 (Conv.refl _) s).mp hs
  have := key d id Pb s hPb hs0
  rw [rename_id', rename_id', rename_id'] at this
  exact semNuAt_congr P (fun t h => (canon_iff hPa t).mp h) d this

end DisplayedSelf.Core.OpenNorm
