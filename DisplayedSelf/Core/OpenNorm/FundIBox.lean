/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.FundBox

/-!
# Fundamental lemma, part 5: parameterized indexed inductive families
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

theorem canon_boxU {m : Nat} {I : PPolyDesc} {i : Term} (hi : SemBoxU I i) :
    Canon m (.box I .unitTy) i := ⟨_, kinterp_boxU m I, hi⟩

theorem semBoxU_of_canon {m : Nat} {I : PPolyDesc} {i : Term} (c : Canon m (.box I .unitTy) i) :
    SemBoxU I i :=
  let ⟨_, hP, ht⟩ := c; (kinterp_boxU_inv hP i).mp ht

theorem inst2_eq (ξ : Nat → Nat) (ρ : Nat → Term) (i t X : Term) :
    psubst (consSub t (consSub i (fun j => rename ξ (ρ j)))) X =
      subst2 i t (rename (liftRen (liftRen ξ)) (psubst (liftSub (liftSub ρ)) X)) := by
  simp only [subst2]
  rw [psubst_rename, psubst_psubst]
  apply psubst_ext; intro k
  match k with
  | 0 => rfl
  | 1 => rfl
  | j + 2 =>
    change rename ξ (ρ j) = psubst _ (rename (· + 1) (rename (· + 1) (ρ j)))
    rw [psubst_rename, psubst_rename, rename_eq_psubst]
    exact psubst_ext _ (fun _ => rfl)

theorem fund_ibox {Γ : Ctx} {I : PPolyDesc} {D : IPolyDesc} {Pa idx : Term} {l : Nat}
    (hPa : Fund Γ Pa (.univ l)) (hidx : Fund Γ idx (.box I .unitTy)) :
    Fund Γ (.ibox I D Pa idx) (.univ l) := fun ρ hρ => by
  obtain ⟨_, hP⟩ := ih_ty hPa hρ
  obtain ⟨_, ci⟩ := hidx ρ hρ
  exact canon_univ_of ⟨_, kinterp_ibox_gen l I D hP (semBoxU_wn I (semBoxU_of_canon ci))⟩

theorem fund_iroll {Γ : Ctx} {I : PPolyDesc} {D : IPolyDesc} {Pa idx arg : Term} {l : Nat}
    (hwf : wfIPolyDesc I [I] D = true)
    (hPa : Fund Γ Pa (.univ l)) (hidx : Fund Γ idx (.box I .unitTy))
    (harg : Fund Γ arg (interpIPoly I D D Pa [idx])) :
    Fund Γ (.iroll I D Pa idx arg) (.ibox I D Pa idx) := fun ρ hρ => by
  obtain ⟨PPa, hP⟩ := ih_ty hPa hρ
  obtain ⟨_, ci⟩ := hidx ρ hρ
  have hi := semBoxU_of_canon ci
  have hI := kinterp_interpIPoly_root I D hwf ⟨_, hP⟩ hi
  obtain ⟨_, c⟩ := harg ρ hρ
  rw [psubst_interpIPoly] at c
  have hv := canon_lvl hI c
  have hc := canon_spec hP
  exact ⟨l, _, kinterp_ibox_gen l I D hc (semBoxU_wn I hi),
    semIBox_iroll I D (kinterpLevel_wn_type hP) (Conv.refl _) hi hv⟩

theorem fund_indIBox {Γ : Ctx} {I : PPolyDesc} {D : IPolyDesc} {Pa M step idx s : Term}
    {lp lM : Nat} (hwf : wfIPolyDesc I [I] D = true)
    (_hPa : Fund Γ Pa (.univ lp))
    (hM : Fund (.ibox I D (rename (· + 1) Pa) (.var 0) :: .box I .unitTy :: Γ) M (.univ lM))
    (hstep : Fund Γ step (indIBoxStepTy I D Pa M)) (hidx : Fund Γ idx (.box I .unitTy))
    (hs : Fund Γ s (.ibox I D Pa idx)) :
    Fund Γ (.indIBox I D Pa M step idx s) (subst2 idx s M) := fun ρ hρ => by
  obtain ⟨lst, hcst⟩ := hstep ρ hρ
  rw [psubst_indIBoxStepTy] at hcst
  obtain ⟨li, ci⟩ := hidx ρ hρ
  have hi := semBoxU_of_canon ci
  obtain ⟨ls, Pib, hPib, hsp⟩ := hs ρ hρ
  have hPib' : KInterpLevel ls (.ibox I D (psubst ρ Pa) (psubst ρ idx)) Pib := hPib
  obtain ⟨PPa, hP, hiff⟩ := kinterp_ibox_inv hPib'
  let L := Nat.max (Nat.max ls lM) lst
  have hLs : ls ≤ L := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hLM : lM ≤ L := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hLst : lst ≤ L := Nat.le_max_right _ _
  have hPL := kinterpLevel_mono hLs hP
  have hMot : MotOK I D L (psubst ρ Pa) (psubst (liftSub (liftSub ρ)) M) := by
    intro ξ i t hi' ht
    have hPξ : ∃ P, KInterpLevel L (rename ξ (psubst ρ Pa)) P :=
      ex_rename ⟨_, hPL⟩ ξ
    obtain ⟨Pξ, hPξ'⟩ := hPξ
    have hct : Canon L (.ibox I D (rename ξ (psubst ρ Pa)) i) t :=
      ⟨_, kinterp_ibox_gen L I D (canon_spec hPξ') (semBoxU_wn I hi'), ht⟩
    have hρ1 := env_ext' (A := .box I .unitTy) (ξ := ξ) hρ (canon_boxU (m := L) hi')
    have hρ2 := env_cons' (A := .ibox I D (rename (· + 1) Pa) (.var 0)) hρ1 (m := L) (a := t) (by
      have e : psubst (consSub i (fun j => rename ξ (ρ j))) (Term.ibox I D (rename (· + 1) Pa) (.var 0)) =
          .ibox I D (rename ξ (psubst ρ Pa)) i := by
        show Term.ibox I D (psubst _ (rename (· + 1) Pa)) i = _
        rw [psubst_rename, rename_psubst]
        rfl
      rw [e]; exact hct)
    obtain ⟨Q, hQ⟩ := ih_ty hM hρ2
    rw [inst2_eq] at hQ
    exact ⟨Q, kinterpLevel_mono hLM hQ⟩
  obtain ⟨Ps, hPs, hps⟩ := hcst
  obtain ⟨Q, hQ, hq⟩ := sem_indIBox I D hwf hPL hMot ⟨_, kinterpLevel_mono hLst hPs⟩ hps hi
    ((hiff _).mp hsp)
  rw [psubst_subst2_comm]
  exact ⟨L, Q, hQ, hq⟩

end DisplayedSelf.Core.OpenNorm
