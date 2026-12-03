/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.FundRules

/-!
# Fundamental lemma, part 3: eliminators of pairs, sums, units, equalities, and computations
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

theorem psubst_cons2 (ρ : Nat → Term) (a b t : Term) :
    psubst (consSub b (consSub a ρ)) t = subst2 a b (psubst (liftSub (liftSub ρ)) t) := by
  simp only [subst2]
  rw [psubst_psubst]
  apply psubst_ext; intro i
  match i with
  | 0 => rfl
  | 1 => rfl
  | j + 2 =>
    change ρ j = psubst _ (rename (· + 1) (rename (· + 1) (ρ j)))
    rw [psubst_rename, psubst_rename]
    exact (psubst_varSub (ρ j)).symm

theorem psubst_inlMotive (ρ : Nat → Term) (a A B C : Term) :
    psubst (consSub a ρ) (inlMotive A B C) =
      subst0 (.inl (psubst ρ A) (psubst ρ B) a) (psubst (liftSub ρ) C) := by
  simp only [inlMotive, subst0]
  rw [psubst_psubst, psubst_psubst]
  apply psubst_ext; intro i
  cases i with
  | zero =>
    show Term.inl (psubst (consSub a ρ) (rename (· + 1) A)) (psubst (consSub a ρ) (rename (· + 1) B)) a =
      Term.inl (psubst ρ A) (psubst ρ B) a
    rw [psubst_shift_cons, psubst_shift_cons]
  | succ j =>
    change ρ j = psubst _ (rename (· + 1) (ρ j))
    rw [psubst_shift_cons]
    exact (psubst_varSub (ρ j)).symm

theorem psubst_inrMotive (ρ : Nat → Term) (b A B C : Term) :
    psubst (consSub b ρ) (inrMotive A B C) =
      subst0 (.inr (psubst ρ A) (psubst ρ B) b) (psubst (liftSub ρ) C) := by
  simp only [inrMotive, subst0]
  rw [psubst_psubst, psubst_psubst]
  apply psubst_ext; intro i
  cases i with
  | zero =>
    show Term.inr (psubst (consSub b ρ) (rename (· + 1) A)) (psubst (consSub b ρ) (rename (· + 1) B)) b =
      Term.inr (psubst ρ A) (psubst ρ B) b
    rw [psubst_shift_cons, psubst_shift_cons]
  | succ j =>
    change ρ j = psubst _ (rename (· + 1) (ρ j))
    rw [psubst_shift_cons]
    exact (psubst_varSub (ρ j)).symm

theorem psubst_pairMotive (ρ : Nat → Term) (a b : Term) (q : Grade) (A B C : Term) :
    psubst (consSub b (consSub a ρ)) (pairMotive q A B C) =
      subst0 (.pair q (psubst ρ A) (psubst (liftSub ρ) B) a b) (psubst (liftSub ρ) C) := by
  simp only [pairMotive, subst0]
  rw [psubst_psubst, psubst_psubst]
  apply psubst_ext; intro i
  cases i with
  | zero =>
    show Term.pair q (psubst (consSub b (consSub a ρ)) (rename (· + 2) A))
      (psubst (liftSub (consSub b (consSub a ρ))) (rename (liftRen (· + 2)) B)) a b =
      Term.pair q (psubst ρ A) (psubst (liftSub ρ) B) a b
    have e1 : psubst (consSub b (consSub a ρ)) (rename (· + 2) A) = psubst ρ A := by
      rw [psubst_rename]; exact psubst_ext A (fun _ => rfl)
    have e2 : psubst (liftSub (consSub b (consSub a ρ))) (rename (liftRen (· + 2)) B) =
        psubst (liftSub ρ) B := by
      rw [psubst_rename]; apply psubst_ext; intro i
      cases i with
      | zero => rfl
      | succ k => rfl
    rw [e1, e2]
  | succ j =>
    change ρ j = psubst _ (rename (· + 1) (ρ j))
    rw [psubst_shift_cons]
    exact (psubst_varSub (ρ j)).symm

theorem fund_unitElim {Γ : Ctx} {C u body : Term} {l : Nat}
    (hC : Fund (.unitTy :: Γ) C (.univ l)) (hu : Fund Γ u .unitTy)
    (hb : Fund Γ body (subst0 .star C)) : Fund Γ (.unitElim C u body) (subst0 u C) :=
  fun ρ hρ => by
  have hU : ∃ P, KInterpLevel 0 (psubst ρ .unitTy) P := ⟨_, .unit (.refl _) (fun _ => Iff.rfl)⟩
  have wC : WN (psubst (liftSub ρ) C) :=
    let ⟨_, h⟩ := ih_ty hC (env_lift' hρ hU); kinterpLevel_wn_type h
  obtain ⟨lu, hcu⟩ := hu ρ hρ
  have hT : ∃ P, KInterpLevel l (subst0 (psubst ρ u) (psubst (liftSub ρ) C)) P := by
    obtain ⟨Q, hQ⟩ := ih_ty hC (env_cons' hρ hcu)
    rw [psubst_cons_eq] at hQ; exact ⟨Q, hQ⟩
  obtain ⟨lb, hcb⟩ := hb ρ hρ
  rw [psubst_subst0_comm] at hcb
  have wb := hcb.wn
  obtain ⟨Pu, hPu, hup⟩ := hcu
  have hPu' : KInterpLevel lu .unitTy Pu := hPu
  rw [psubst_subst0_comm]
  rcases (kinterp_unit_inv hPu' _).mp hup with hne | hs
  · exact ⟨l, canon_ne hT (wne_unitElim wC hne wb)⟩
  · have hcb' := Canon.conv (Conv.subst0 (parSteps_to_conv hs) (Conv.refl _)) hcb
    refine ⟨l, Canon.back ?_ (canon_to hT hcb')⟩
    exact ParSteps.trans
      (ps3 (f := fun x y z => .unitElim x y z) ParRed.unitElimCong (.refl _) hs (.refl _))
      (parSteps_single (ParRed.unitElimBeta (.refl _)))

theorem fund_caseSum {Γ : Ctx} {r : Grade} {C A B s lb rb : Term} {l₁ l₂ l₃ : Nat}
    (hA : Fund Γ A (.univ l₁)) (hB : Fund Γ B (.univ l₂))
    (hC : Fund (.sumTy A B :: Γ) C (.univ l₃)) (hs : Fund Γ s (.sumTy A B))
    (hl : Fund (A :: Γ) lb (inlMotive A B C)) (hr : Fund (B :: Γ) rb (inrMotive A B C)) :
    Fund Γ (.caseSum r C A B s lb rb) (subst0 s C) := fun ρ hρ => by
  have hAx := ex_mono (le_uMax_left l₁ l₂) (ih_ty hA hρ)
  have hBx := ex_mono (le_uMax_right l₁ l₂) (ih_ty hB hρ)
  obtain ⟨_, hPA⟩ := hAx
  obtain ⟨_, hPB⟩ := hBx
  have hS : ∃ P, KInterpLevel (uMax l₁ l₂) (.sumTy (psubst ρ A) (psubst ρ B)) P :=
    ⟨_, .sumTy (.refl _) hPA hPB (fun _ => Iff.rfl)⟩
  have wC : WN (psubst (liftSub ρ) C) :=
    let ⟨_, h⟩ := ih_ty hC (env_lift' hρ hS); kinterpLevel_wn_type h
  have wl : WN (psubst (liftSub ρ) lb) :=
    let ⟨_, c⟩ := hl _ (env_lift' hρ ⟨_, hPA⟩); c.wn
  have wr : WN (psubst (liftSub ρ) rb) :=
    let ⟨_, c⟩ := hr _ (env_lift' hρ ⟨_, hPB⟩); c.wn
  obtain ⟨ls, hcs⟩ := hs ρ hρ
  have hT : ∃ P, KInterpLevel l₃ (subst0 (psubst ρ s) (psubst (liftSub ρ) C)) P := by
    obtain ⟨Q, hQ⟩ := ih_ty hC (env_cons' hρ hcs)
    rw [psubst_cons_eq] at hQ; exact ⟨Q, hQ⟩
  obtain ⟨Ps, hPs, hsp⟩ := hcs
  have hPs' : KInterpLevel ls (.sumTy (psubst ρ A) (psubst ρ B)) Ps := hPs
  obtain ⟨PA, PB, hPA', hPB', hiff⟩ := kinterp_sumTy_inv hPs'
  rw [psubst_subst0_comm]
  rcases (hiff _).mp hsp with hne | ⟨A₀, B₀, a, hs', wA₀, wB₀, cA, cB, ha⟩ |
      ⟨A₀, B₀, b, hs', wA₀, wB₀, cA, cB, hb⟩
  · exact ⟨l₃, canon_ne hT (wne_caseSum wC (ex_wn ⟨_, hPA⟩) (ex_wn ⟨_, hPB⟩) hne wl wr)⟩
  · have ca : Canon ls (psubst ρ A) a := ⟨_, hPA', ha⟩
    obtain ⟨ll, hcl⟩ := hl _ (env_cons' hρ ca)
    rw [psubst_inlMotive, psubst_cons_eq] at hcl
    have hcv : Conv (psubst ρ s) (.inl (psubst ρ A) (psubst ρ B) a) :=
      (parSteps_to_conv hs').trans (Conv.inl_types cA cB)
    have hcl' := Canon.conv (Conv.subst0 hcv (Conv.refl _)) hcl
    refine ⟨l₃, Canon.back ?_ (canon_to hT hcl')⟩
    exact ParSteps.trans
      (ps6 (f := fun a b c d e g => .caseSum r a b c d e g) ParRed.caseSumCong
        (.refl _) (.refl _) (.refl _) hs' (.refl _) (.refl _))
      (parSteps_single (ParRed.caseSumInl (.refl _) (.refl _)))
  · have cb : Canon ls (psubst ρ B) b := ⟨_, hPB', hb⟩
    obtain ⟨lr, hcr⟩ := hr _ (env_cons' hρ cb)
    rw [psubst_inrMotive, psubst_cons_eq] at hcr
    have hcv : Conv (psubst ρ s) (.inr (psubst ρ A) (psubst ρ B) b) :=
      (parSteps_to_conv hs').trans (Conv.inr_types cA cB)
    have hcr' := Canon.conv (Conv.subst0 hcv (Conv.refl _)) hcr
    refine ⟨l₃, Canon.back ?_ (canon_to hT hcr')⟩
    exact ParSteps.trans
      (ps6 (f := fun a b c d e g => .caseSum r a b c d e g) ParRed.caseSumCong
        (.refl _) (.refl _) (.refl _) hs' (.refl _) (.refl _))
      (parSteps_single (ParRed.caseSumInr (.refl _) (.refl _)))

theorem fund_letPair {Γ : Ctx} {q r : Grade} {A B C s body : Term} {l₁ l₂ l₃ : Nat}
    (hA : Fund Γ A (.univ l₁)) (hB : Fund (A :: Γ) B (.univ l₂))
    (hC : Fund (.sigma q A B :: Γ) C (.univ l₃)) (hs : Fund Γ s (.sigma q A B))
    (hb : Fund (B :: A :: Γ) body (pairMotive q A B C)) :
    Fund Γ (.letPair q r C s body) (subst0 s C) := fun ρ hρ => by
  have hAx := ex_mono (le_uMax_left l₁ l₂) (ih_ty hA hρ)
  obtain ⟨QS, hQS⟩ := ex_sigma_ih (q := q) hρ hA hB
  have hρA := env_lift' hρ hAx
  have hBx := ih_ty hB (env_lift' hρ (ex_mono (le_uMax_left l₁ l₂) (ih_ty hA hρ)))
  have wC : WN (psubst (liftSub ρ) C) :=
    let ⟨_, h⟩ := ih_ty hC (env_lift' hρ ⟨_, hQS⟩); kinterpLevel_wn_type h
  have wb : WN (psubst (liftSub (liftSub ρ)) body) :=
    let ⟨_, c⟩ := hb _ (env_lift' hρA hBx); c.wn
  obtain ⟨ls, hcs⟩ := hs ρ hρ
  have hT : ∃ P, KInterpLevel l₃ (subst0 (psubst ρ s) (psubst (liftSub ρ) C)) P := by
    obtain ⟨Q, hQ⟩ := ih_ty hC (env_cons' hρ hcs)
    rw [psubst_cons_eq] at hQ; exact ⟨Q, hQ⟩
  obtain ⟨Ps, hPs, hsp⟩ := hcs
  have hPs' : KInterpLevel ls (.sigma q (psubst ρ A) (psubst (liftSub ρ) B)) Ps := hPs
  obtain ⟨PA, FB, hPA, hFB, hiff⟩ := kinterp_sigma_inv hPs'
  rw [psubst_subst0_comm]
  rcases (hiff _).mp hsp with hne | ⟨A₀, B₀, a, b, hs', wA₀, wB₀, cA, cB, ha, hb'⟩
  · exact ⟨l₃, canon_ne hT (wne_letPair wC hne wb)⟩
  · have hA0 := hPA id; rw [rename_id'] at hA0
    have ca : Canon ls (psubst ρ A) a := ⟨_, hA0, ha⟩
    have hB0 := hFB id a ha; rw [rename_liftRen_id] at hB0
    have cb : Canon ls (psubst (consSub a ρ) B) b := by
      rw [psubst_cons_eq]; exact ⟨_, hB0, hb'⟩
    obtain ⟨lb, hcb⟩ := hb _ (env_cons' (env_cons' hρ ca) cb)
    rw [psubst_pairMotive, psubst_cons2] at hcb
    have hcv : Conv (psubst ρ s) (.pair q (psubst ρ A) (psubst (liftSub ρ) B) a b) :=
      (parSteps_to_conv hs').trans (Conv.pair_types cA cB)
    have hcb' := Canon.conv (Conv.subst0 hcv (Conv.refl _)) hcb
    refine ⟨l₃, Canon.back ?_ (canon_to hT hcb')⟩
    exact ParSteps.trans
      (ps3 (f := fun x y z => .letPair q r x y z) ParRed.letPairCong (.refl _) hs' (.refl _))
      (parSteps_single (ParRed.letPairBeta (.refl _) (.refl _) (.refl _)))

theorem fund_eqElim {Γ : Ctx} {A C r x y p : Term} {l₁ l₂ : Nat}
    (hA : Fund Γ A (.univ l₁)) (hC : Fund (A :: Γ) C (.univ l₂)) (hr : Fund Γ r (subst0 x C))
    (hx : Fund Γ x A) (hy : Fund Γ y A) (hp : Fund Γ p (.eqTy A x y)) :
    Fund Γ (.eqElim A C r x y p) (subst0 y C) := fun ρ hρ => by
  have hAx := ih_ty hA hρ
  have cy := ih_canon hy hρ hAx
  have cx := ih_canon hx hρ hAx
  have hT : ∃ P, KInterpLevel l₂ (subst0 (psubst ρ y) (psubst (liftSub ρ) C)) P := by
    obtain ⟨Q, hQ⟩ := ih_ty hC (env_cons' hρ cy)
    rw [psubst_cons_eq] at hQ; exact ⟨Q, hQ⟩
  have wC : WN (psubst (liftSub ρ) C) :=
    let ⟨_, h⟩ := ih_ty hC (env_lift' hρ hAx); kinterpLevel_wn_type h
  obtain ⟨lr, hcr⟩ := hr ρ hρ
  rw [psubst_subst0_comm] at hcr
  obtain ⟨lp, Pp, hPp, hpp⟩ := hp ρ hρ
  have hPp' : KInterpLevel lp (.eqTy (psubst ρ A) (psubst ρ x) (psubst ρ y)) Pp := hPp
  rw [psubst_subst0_comm]
  rcases (kinterp_eqTy_inv hPp' _).mp hpp with hne | ⟨z, hz, wz, cxz, cyz⟩
  · exact ⟨l₂, canon_ne hT (wne_eqElim (ex_wn hAx) wC hcr.wn cx.wn cy.wn hne)⟩
  · have hcr' := Canon.conv (Conv.subst0 (cyz.trans cxz.symm) (Conv.refl _)) hcr
    refine ⟨l₂, Canon.back ?_ (canon_to hT hcr')⟩
    exact ParSteps.trans
      (ps6 (f := fun a b c d e g => .eqElim a b c d e g) ParRed.eqElimCong
        (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) hz)
      (parSteps_single (ParRed.eqElimBeta (.refl _)))

theorem fund_bindComp {Γ : Ctx} {q : Grade} {A B m k : Term} {l₁ l₂ : Nat}
    (hA : Fund Γ A (.univ l₁)) (hB : Fund Γ B (.univ l₂)) (hm : Fund Γ m (.comp A))
    (hk : Fund (A :: Γ) k (.comp (rename (· + 1) B))) : Fund Γ (.bindComp q m k) (.comp B) :=
  fun ρ hρ => by
  obtain ⟨_, hPB⟩ := ih_ty hB hρ
  have hCB : ∃ P, KInterpLevel l₂ (.comp (psubst ρ B)) P := ⟨_, .comp (.refl _) hPB (fun _ => Iff.rfl)⟩
  have wk : WN (psubst (liftSub ρ) k) :=
    let ⟨_, c⟩ := hk _ (env_lift' hρ (ih_ty hA hρ)); c.wn
  obtain ⟨lm, Pm, hPm, hmp⟩ := hm ρ hρ
  have hPm' : KInterpLevel lm (.comp (psubst ρ A)) Pm := hPm
  obtain ⟨PA, hPA, hiff⟩ := kinterp_comp_inv hPm'
  rcases (hiff _).mp hmp with hne | ⟨v, hs, hv⟩
  · exact ⟨l₂, canon_ne hCB (wne_bindComp hne wk)⟩
  · have cv : Canon lm (psubst ρ A) v := ⟨_, hPA, hv⟩
    obtain ⟨lk, hck⟩ := hk _ (env_cons' hρ cv)
    have e : psubst (consSub v ρ) (Term.comp (rename (· + 1) B)) = .comp (psubst ρ B) := by
      show Term.comp (psubst (consSub v ρ) (rename (· + 1) B)) = _
      rw [psubst_shift_cons]
    rw [e, psubst_cons_eq] at hck
    refine ⟨l₂, Canon.back ?_ (canon_to hCB hck)⟩
    exact ParSteps.trans
      (ps2 (f := fun x y => .bindComp q x y) ParRed.bindCong hs (.refl _))
      (parSteps_single (ParRed.bindRet (.refl _) (.refl _)))

theorem fund_subType {Γ : Ctx} {t A B : Term} {l : Nat} (ht : Fund Γ t A)
    (hB : Fund Γ B (.univ l)) (hsub : SubType A B) : Fund Γ t B := fun ρ hρ => by
  obtain ⟨la, Pa, hPa, hta⟩ := ht ρ hρ
  obtain ⟨Q, hQ⟩ := ih_ty hB hρ
  exact ⟨l, Q, hQ, kinterpLevel_subType hsub.psubst_right hPa hQ _ hta⟩

end DisplayedSelf.Core.OpenNorm
