/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.FundBase

/-!
# Fundamental lemma, part 2: functions, pairs, sums, equality, intersections, computations
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

theorem fund_lam {Γ : Ctx} {q : Grade} {A B body : Term} {l₁ l₂ : Nat}
    (hA : Fund Γ A (.univ l₁)) (hB : Fund (A :: Γ) B (.univ l₂)) (hb : Fund (A :: Γ) body B) :
    Fund Γ (.lam q A body) (.pi q A B) := fun ρ hρ => by
  obtain ⟨Q, hQ⟩ := ex_pi_ih (q := q) hρ hA hB
  refine ⟨uMax l₁ l₂, Q, hQ, ?_⟩
  obtain ⟨PA, FB, hPA, hFB, hiff⟩ := kinterp_pi_inv hQ
  have hA' := ex_mono (le_uMax_left l₁ l₂) (ih_ty hA hρ)
  have wA := ex_wn hA'
  have hbody : ∀ ξ a, PA ξ a → FB ξ a (psubst (kσ ξ a) (psubst (liftSub ρ) body)) := by
    intro ξ a ha
    have hca : Canon (uMax l₁ l₂) (rename ξ (psubst ρ A)) a := ⟨_, hPA ξ, ha⟩
    have hρ' := env_ext' hρ hca
    obtain ⟨lb, hcb⟩ := hb _ hρ'
    rw [body_inst, body_inst] at hcb
    have h2 := hFB ξ a ha
    rw [subst0_ren] at h2
    exact canon_lvl h2 hcb
  refine (hiff _).mpr ⟨?_, fun ξ a ha => ?_⟩
  · have hρ1 := env_lift' hρ hA'
    obtain ⟨lb, hcb⟩ := hb _ hρ1
    exact wn_lam wA hcb.wn
  · have e := hbody ξ a ha
    have h2 := hFB ξ a ha
    refine kinterpLevel_back h2 (t' := psubst (kσ ξ a) (psubst (liftSub ρ) body)) ?_ e
    rw [← subst0_ren]
    exact parSteps_single (ParRed.appBeta (.refl _) (.refl _))

theorem fund_app {Γ : Ctx} {q : Grade} {A B f a : Term}
    (hf : Fund Γ f (.pi q A B)) (ha : Fund Γ a A) : Fund Γ (.app q f a) (subst0 a B) :=
  fun ρ hρ => by
  obtain ⟨lf, Pf, hPf, hfm⟩ := hf ρ hρ
  have hPf' : KInterpLevel lf (.pi q (psubst ρ A) (psubst (liftSub ρ) B)) Pf := hPf
  obtain ⟨PA, FB, hA, hB, hiff⟩ := kinterp_pi_inv hPf'
  have hA0 := hA id; rw [rename_id'] at hA0
  have ca := ih_canon ha hρ ⟨_, hA0⟩
  have ha' : PA id (psubst ρ a) := canon_lvl hA0 ca
  have hfun := ((hiff _).mp hfm).2 id _ ha'
  have hB0 := hB id _ ha'
  rw [rename_liftRen_id] at hB0
  rw [rename_id'] at hfun
  refine ⟨lf, _, ?_, hfun⟩
  rw [psubst_subst0_comm]
  exact hB0

theorem fund_pair {Γ : Ctx} {q : Grade} {A B a b : Term} {l₁ l₂ : Nat}
    (hA : Fund Γ A (.univ l₁)) (hB : Fund (A :: Γ) B (.univ l₂))
    (ha : Fund Γ a A) (hb : Fund Γ b (subst0 a B)) : Fund Γ (.pair q A B a b) (.sigma q A B) :=
  fun ρ hρ => by
  obtain ⟨Q, hQ⟩ := ex_sigma_ih (q := q) hρ hA hB
  have hA' := ex_mono (le_uMax_left l₁ l₂) (ih_ty hA hρ)
  have ca := ih_canon ha hρ hA'
  have hBa : ∃ P, KInterpLevel (uMax l₁ l₂) (psubst ρ (subst0 a B)) P := by
    rw [psubst_subst0_comm]; exact sigma_cod_ex ⟨_, hQ⟩ ca
  have cb := ih_canon hb hρ hBa
  rw [psubst_subst0_comm] at cb
  exact ⟨_, canon_pair ⟨_, hQ⟩ ca cb⟩

theorem fund_refl {Γ : Ctx} {A x : Term} {l : Nat}
    (hA : Fund Γ A (.univ l)) (hx : Fund Γ x A) : Fund Γ (.refl x) (.eqTy A x x) :=
  fun ρ hρ => by
  have hT := ih_ty hA hρ
  have cx := ih_canon hx hρ hT
  exact ⟨l, canon_refl (eqTy_ex (ex_wn hT) cx.wn cx.wn) cx.wn (Conv.refl _) (Conv.refl _)⟩

theorem fund_absurd {Γ : Ctx} {A e : Term} {l : Nat}
    (hA : Fund Γ A (.univ l)) (he : Fund Γ e .empty) : Fund Γ (.absurd A e) A :=
  fun ρ hρ => by
  have hT := ih_ty hA hρ
  obtain ⟨le, P, hP, hep⟩ := he ρ hρ
  have hne : WNe (psubst ρ e) := (kinterp_empty_inv hP _).mp hep
  exact ⟨l, canon_ne hT (wne_absurd (ex_wn hT) hne)⟩

theorem fund_inl {Γ : Ctx} {A B a : Term} {l₁ l₂ : Nat}
    (hA : Fund Γ A (.univ l₁)) (hB : Fund Γ B (.univ l₂)) (ha : Fund Γ a A) :
    Fund Γ (.inl A B a) (.sumTy A B) := fun ρ hρ => by
  obtain ⟨_, hPA⟩ := ex_mono (le_uMax_left l₁ l₂) (ih_ty hA hρ)
  obtain ⟨_, hPB⟩ := ex_mono (le_uMax_right l₁ l₂) (ih_ty hB hρ)
  have hS : ∃ P, KInterpLevel (uMax l₁ l₂) (.sumTy (psubst ρ A) (psubst ρ B)) P :=
    ⟨_, .sumTy (.refl _) hPA hPB (fun _ => Iff.rfl)⟩
  exact ⟨_, canon_inl hS (ih_canon ha hρ ⟨_, hPA⟩)⟩

theorem fund_inr {Γ : Ctx} {A B b : Term} {l₁ l₂ : Nat}
    (hA : Fund Γ A (.univ l₁)) (hB : Fund Γ B (.univ l₂)) (hb : Fund Γ b B) :
    Fund Γ (.inr A B b) (.sumTy A B) := fun ρ hρ => by
  obtain ⟨_, hPA⟩ := ex_mono (le_uMax_left l₁ l₂) (ih_ty hA hρ)
  obtain ⟨_, hPB⟩ := ex_mono (le_uMax_right l₁ l₂) (ih_ty hB hρ)
  have hS : ∃ P, KInterpLevel (uMax l₁ l₂) (.sumTy (psubst ρ A) (psubst ρ B)) P :=
    ⟨_, .sumTy (.refl _) hPA hPB (fun _ => Iff.rfl)⟩
  exact ⟨_, canon_inr hS (ih_canon hb hρ ⟨_, hPB⟩)⟩

theorem fund_ret {Γ : Ctx} {A e : Term} {l : Nat}
    (hA : Fund Γ A (.univ l)) (he : Fund Γ e A) : Fund Γ (.ret e) (.comp A) :=
  fun ρ hρ => by
  obtain ⟨_, hP⟩ := ih_ty hA hρ
  obtain ⟨_, c⟩ := he ρ hρ
  refine ⟨l, _, .comp (.refl _) hP (fun _ => Iff.rfl), .inr ⟨_, .refl _, ?_⟩⟩
  exact canon_lvl hP (canon_to ⟨_, hP⟩ c)

theorem fund_fixComp {Γ : Ctx} {A body : Term} {l : Nat}
    (hA : Fund Γ A (.univ l)) (hb : Fund (.comp A :: Γ) body (.comp (rename (· + 1) A))) :
    Fund Γ (.fixComp A body) (.comp A) := fun ρ hρ => by
  obtain ⟨_, hP⟩ := ih_ty hA hρ
  have hC : ∃ P, KInterpLevel l (psubst ρ (.comp A)) P :=
    ⟨_, .comp (.refl _) hP (fun _ => Iff.rfl)⟩
  obtain ⟨lb, hcb⟩ := hb _ (env_lift' hρ hC)
  exact ⟨l, canon_ne hC (wne_fixComp (ex_wn ⟨_, hP⟩) hcb.wn)⟩

theorem fund_isectBase {Γ : Ctx} {A B m : Term} (hm : Fund Γ m (.isect A B)) :
    Fund Γ (.isectBase m) A := fun ρ hρ => by
  obtain ⟨lm, Pm, hPm, hmm⟩ := hm ρ hρ
  have hPm' : KInterpLevel lm (.isect (psubst ρ A) (psubst (liftSub ρ) B)) Pm := hPm
  obtain ⟨PA, FB, hA, hB, hiff⟩ := kinterp_isect_inv hPm'
  have hA0 := hA id; rw [rename_id'] at hA0
  have h := ((hiff _).mp hmm).2 id
  rw [rename_id'] at h
  exact ⟨lm, _, hA0, h.1⟩

theorem fund_isectFiber {Γ : Ctx} {A B m : Term} (hm : Fund Γ m (.isect A B)) :
    Fund Γ (.isectFiber m) (subst0 (.isectBase m) B) := fun ρ hρ => by
  obtain ⟨lm, Pm, hPm, hmm⟩ := hm ρ hρ
  have hPm' : KInterpLevel lm (.isect (psubst ρ A) (psubst (liftSub ρ) B)) Pm := hPm
  obtain ⟨PA, FB, hA, hB, hiff⟩ := kinterp_isect_inv hPm'
  have h := ((hiff _).mp hmm).2 id
  rw [rename_id'] at h
  have hB0 := hB id _ h.1
  rw [rename_liftRen_id] at hB0
  refine ⟨lm, _, ?_, h.2⟩
  rw [psubst_subst0_comm]
  exact hB0

theorem fund_isectIntro {Γ : Ctx} {A B w p : Term} {l₁ l₂ : Nat}
    (hA : Fund Γ A (.univ l₁)) (hB : Fund (A :: Γ) B (.univ l₂))
    (hw : Fund Γ w A) (hp : Fund Γ p (subst0 w B)) :
    Fund Γ (.isectIntro A B w p) (.isect A B) := fun ρ hρ => by
  obtain ⟨Q, hQ⟩ := ex_isect_ih hρ hA hB
  refine ⟨uMax l₁ l₂, Q, hQ, ?_⟩
  obtain ⟨PA, FB, hPA, hFB, hiff⟩ := kinterp_isect_inv hQ
  have hA' := ex_mono (le_uMax_left l₁ l₂) (ih_ty hA hρ)
  have cw := ih_canon hw hρ hA'
  have hBw : ∃ P, KInterpLevel (uMax l₁ l₂) (psubst ρ (subst0 w B)) P := by
    rw [psubst_subst0_comm]
    obtain ⟨Q', hQ'⟩ := ih_ty hB (env_cons' hρ cw)
    rw [psubst_cons_eq] at hQ'
    exact ⟨Q', kinterpLevel_mono (le_uMax_right l₁ l₂) hQ'⟩
  have cp := ih_canon hp hρ hBw
  rw [psubst_subst0_comm] at cp
  have wB : WN (psubst (liftSub ρ) B) := by
    obtain ⟨Q', hQ'⟩ := ih_ty hB (env_lift' hρ hA')
    exact kinterpLevel_wn_type hQ'
  refine (hiff _).mpr ⟨wn_isectIntro (ex_wn hA') wB cw.wn cp.wn, fun ξ => ?_⟩
  have sb : ParSteps (.isectBase (rename ξ (.isectIntro (psubst ρ A) (psubst (liftSub ρ) B)
      (psubst ρ w) (psubst ρ p)))) (rename ξ (psubst ρ w)) :=
    parSteps_single (ParRed.isectBaseBeta (.refl _))
  have sf : ParSteps (.isectFiber (rename ξ (.isectIntro (psubst ρ A) (psubst (liftSub ρ) B)
      (psubst ρ w) (psubst ρ p)))) (rename ξ (psubst ρ p)) :=
    parSteps_single (ParRed.isectFiberBeta (.refl _))
  have cwξ := canon_rename ξ cw
  have hAξ := hPA ξ
  have pw : PA ξ (rename ξ (psubst ρ w)) := canon_lvl hAξ cwξ
  have hBξ := hFB ξ _ pw
  have cpξ := canon_rename ξ cp
  have e : rename ξ (subst0 (psubst ρ w) (psubst (liftSub ρ) B)) =
      subst0 (rename ξ (psubst ρ w)) (rename (liftRen ξ) (psubst (liftSub ρ) B)) :=
    rename_subst0_comm ξ _ _
  rw [e] at cpξ
  have pp : FB ξ (rename ξ (psubst ρ w)) (rename ξ (psubst ρ p)) := canon_lvl hBξ cpξ
  have pb := kinterpLevel_back hAξ sb pw
  have hd := KInterpLayer.det (hFB ξ _ pb) (hFB ξ _ pw)
    (Conv.subst0 (parSteps_to_conv sb) (Conv.refl _))
  exact ⟨pb, kinterpLevel_back (hFB ξ _ pb) sf ((hd _).mpr pp)⟩

end DisplayedSelf.Core.OpenNorm
