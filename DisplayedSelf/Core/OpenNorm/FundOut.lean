/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.Fwd
import DisplayedSelf.Core.OpenNorm.FundIBox

/-!
# Fundamental lemma, part 6: observation of coinductive fixed points
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

theorem fund_outNu {Γ : Ctx} {P : PPolyDesc} {Pa t : Term} {l : Nat}
    (_hPa : Fund Γ Pa (.univ l)) (ht : Fund Γ t (.nuBox P Pa)) :
    Fund Γ (.outNu P Pa t) (interpPoly P Pa (.nuBox P Pa)) := fun ρ hρ => by
  obtain ⟨lt, Pt, hPt, htp⟩ := ht ρ hρ
  have hPt' : KInterpLevel lt (.nuBox P (psubst ρ Pa)) Pt := hPt
  obtain ⟨Pn, PPa, sP, hn, hPn, hiff⟩ := kinterp_nuBox_inv hPt'
  have hso := sem_outNu P Pn (fun hs h => kinterpLevel_back hPn hs h)
    (fun hs h => kinterpLevel_efwd hPn hs h) ((hiff _).mp htp)
  have hc : Canon lt (interpPoly P Pn (.nuBox P Pn)) (.outNu P Pn (psubst ρ t)) :=
    ⟨_, kinterp_interpPoly P hPn (kinterp_nuBox lt P hn hPn), hso⟩
  have hs : ParSteps (.outNu P (psubst ρ Pa) (psubst ρ t)) (.outNu P Pn (psubst ρ t)) :=
    parSteps_map (f := fun x => .outNu P x (psubst ρ t)) (fun hp => ParRed.outNuCong hp (.refl _)) sP
  have hconv : Conv (interpPoly P (psubst ρ Pa) (.nuBox P (psubst ρ Pa)))
      (interpPoly P Pn (.nuBox P Pn)) :=
    Conv.interpPoly P (parSteps_to_conv sP) (Conv.nuBox_cong P (parSteps_to_conv sP))
  rw [psubst_interpPoly]
  exact ⟨lt, Canon.conv hconv (Canon.back hs hc)⟩

end DisplayedSelf.Core.OpenNorm
