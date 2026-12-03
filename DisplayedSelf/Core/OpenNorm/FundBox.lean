/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.FundElim
import DisplayedSelf.Core.OpenNorm.Nu

/-!
# Fundamental lemma, part 4: parameterized inductive and coinductive fixed points
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

theorem fund_roll {Γ : Ctx} {P : PPolyDesc} {Pa arg : Term} {l : Nat}
    (hPa : Fund Γ Pa (.univ l)) (harg : Fund Γ arg (interpPoly P Pa (.box P Pa))) :
    Fund Γ (.roll P Pa arg) (.box P Pa) := fun ρ hρ => by
  obtain ⟨PPa, hP⟩ := ih_ty hPa hρ
  have hbox := kinterp_box_gen l P hP
  have hI := kinterp_interpPoly P hP hbox
  obtain ⟨_, c⟩ := harg ρ hρ
  rw [psubst_interpPoly] at c
  have hv := canon_lvl hI c
  exact ⟨l, _, hbox, semBox_roll P PPa (kinterpLevel_wn_type hP) (Conv.refl _) hv⟩

theorem fund_indBox {Γ : Ctx} {P : PPolyDesc} {Pa M step s : Term} {lp lM : Nat}
    (_hPa : Fund Γ Pa (.univ lp)) (hM : Fund (.box P Pa :: Γ) M (.univ lM))
    (hstep : Fund Γ step (indBoxStepTy P Pa M)) (hs : Fund Γ s (.box P Pa)) :
    Fund Γ (.indBox P Pa M step s) (subst0 s M) := fun ρ hρ => by
  obtain ⟨lst, hcst⟩ := hstep ρ hρ
  rw [psubst_indBoxStepTy] at hcst
  obtain ⟨ls, Pbx, hPbx, hsp⟩ := hs ρ hρ
  have hPbx' : KInterpLevel ls (.box P (psubst ρ Pa)) Pbx := hPbx
  obtain ⟨PPa, hP, hiff⟩ := kinterp_box_inv hPbx'
  let L := Nat.max (Nat.max ls lM) lst
  have hLs : ls ≤ L := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hLM : lM ≤ L := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hLst : lst ≤ L := Nat.le_max_right _ _
  have hPL := kinterpLevel_mono hLs hP
  have hFam : Fam L (.box P (psubst ρ Pa)) (psubst (liftSub ρ) M) := by
    intro ξ t ht
    obtain ⟨Q, hQ⟩ := ih_ty hM (env_ext' (A := .box P Pa) hρ ht)
    rw [body_inst] at hQ
    exact ⟨Q, kinterpLevel_mono hLM hQ⟩
  obtain ⟨Ps, hPs, hps⟩ := hcst
  obtain ⟨Q, hQ, hq⟩ := sem_indBox P hPL hFam (kinterpLevel_mono hLst hPs) hps ((hiff _).mp hsp)
  rw [psubst_subst0_comm]
  exact ⟨L, Q, hQ, hq⟩

theorem fund_unfoldNu {Γ : Ctx} {P : PPolyDesc} {Pa S c s : Term} {lp l : Nat}
    (hPa : Fund Γ Pa (.univ lp)) (hS : Fund Γ S (.univ l))
    (hc : Fund Γ c (.pi .one S (rename (· + 1) (interpPoly P Pa S))))
    (hs : Fund Γ s S) : Fund Γ (.unfoldNu P Pa S c s) (.nuBox P Pa) := fun ρ hρ => by
  obtain ⟨PPa, hP⟩ := ih_ty hPa hρ
  obtain ⟨PS, hSt⟩ := ih_ty hS hρ
  obtain ⟨lc, hcc⟩ := hc ρ hρ
  obtain ⟨Pn, sP, hn⟩ := kinterpLevel_wn_type hP
  have e : psubst ρ (.pi .one S (rename (· + 1) (interpPoly P Pa S))) =
      .pi .one (psubst ρ S) (rename (· + 1) (interpPoly P (psubst ρ Pa) (psubst ρ S))) := by
    show Term.pi .one _ (psubst (liftSub ρ) _) = _
    rw [psubst_lift1_shift, psubst_interpPoly]
  rw [e] at hcc
  obtain ⟨Pc, hPc, hcp⟩ := hcc
  let L := Nat.max (Nat.max lp l) lc
  have hLp : lp ≤ L := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hLl : l ≤ L := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hLc : lc ≤ L := Nat.le_max_right _ _
  have hPn := KInterpLayer.fwd (kinterpLevel_mono hLp hP) sP
  have hPc' := KInterpLayer.fwd (kinterpLevel_mono hLc hPc)
    (parSteps_map (f := fun x => .pi .one (psubst ρ S) (rename (· + 1) (interpPoly P x (psubst ρ S))))
      (fun hp => ParRed.pi (ParRed.refl _) (ParRed.rename _ (ParRed.interpPoly P hp (ParRed.refl _)))) sP)
  have hseed := ih_canon hs hρ ⟨_, hSt⟩
  have hnu := sem_unfoldNu P hPn (kinterpLevel_wn_type hP) (kinterpLevel_mono hLl hSt) hPc' hcp
    (canon_lvl (kinterpLevel_mono hLl hSt) (canon_mono hLl hseed))
  have hbox : Canon L (.nuBox P Pn) (.unfoldNu P (psubst ρ Pa) (psubst ρ S) (psubst ρ c) (psubst ρ s)) :=
    ⟨_, kinterp_nuBox L P hn hPn, hnu⟩
  exact ⟨L, Canon.conv (Conv.nuBox_cong P (parSteps_to_conv sP)) hbox⟩

end DisplayedSelf.Core.OpenNorm
