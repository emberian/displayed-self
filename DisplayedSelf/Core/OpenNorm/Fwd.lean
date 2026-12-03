/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.FwdIBox

/-!
# Forward closure of interpretations

Every interpretation predicate is closed under reduction of the element.
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

/-- Elements of an interpretation stay in it under reduction. -/
theorem kinterpLevel_efwd {l : Nat} {T : Term} {P : Term → Prop} (h : KInterpLevel l T P) :
    ∀ {t t' : Term}, ParSteps t t' → P t → P t' := by
  induction h with
  | neutralTy hn hiff => intro t t' hs ht; exact (hiff t').mpr (((hiff t).mp ht).fwd hs)
  | univ hlt hc hiff =>
    intro t t' hs ht
    obtain ⟨Q, hQ⟩ := (hiff t).mp ht
    exact (hiff t').mpr ⟨Q, kinterpBelow_iff.mpr ⟨hlt, (kinterpBelow_iff.mp hQ).2.fwd hs⟩⟩
  | empty hc hiff => intro t t' hs ht; exact (hiff t').mpr (((hiff t).mp ht).fwd hs)
  | unit hc hiff =>
    intro t t' hs ht; exact (hiff t').mpr (semUnit_fwd hs ((hiff t).mp ht))
  | eqTy hc wA wx wy hiff =>
    intro t t' hs ht; exact (hiff t').mpr (semEq_fwd hs ((hiff t).mp ht))
  | box hc hn _ hiff ihP =>
    intro t t' hs ht
    exact (hiff t').mpr (semBox_fwd _ _ (fun hs' h' => ihP hs' h') hs ((hiff t).mp ht))
  | nuBox hc hn _ hiff ihP =>
    intro t t' hs ht
    exact (hiff t').mpr (semNu_fwd _ _ (fun hs' h' => ihP hs' h') hs ((hiff t).mp ht))
  | ibox hc hn _ wi hiff ihP =>
    intro t t' hs ht
    exact (hiff t').mpr (semIBox_fwd _ _ _ (fun hs' h' => ihP hs' h') hs ((hiff t).mp ht))
  | comp hc _ hiff ihA =>
    intro t t' hs ht
    refine (hiff t').mpr ?_
    rcases (hiff t).mp ht with h | ⟨v, hv, r⟩
    · exact .inl (h.fwd hs)
    · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hv hs
      obtain ⟨v', rfl, sv⟩ := parSteps_ret_inv h₁
      exact .inr ⟨v', h₂, ihA sv r⟩
  | sumTy hc _ _ hiff ihA ihB =>
    intro t t' hs ht
    refine (hiff t').mpr ?_
    rcases (hiff t).mp ht with h | ⟨A₀, B₀, a, hv, wA, wB, cA, cB, r⟩ | ⟨A₀, B₀, a, hv, wA, wB, cA, cB, r⟩
    · exact .inl (h.fwd hs)
    · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hv hs
      obtain ⟨A', B', a', rfl, sA, sB, sa⟩ := parSteps_inl_inv h₁
      exact .inr (.inl ⟨A', B', a', h₂, wA.fwd sA, wB.fwd sB,
        (parSteps_to_conv sA).symm.trans cA, (parSteps_to_conv sB).symm.trans cB, ihA sa r⟩)
    · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hv hs
      obtain ⟨A', B', a', rfl, sA, sB, sa⟩ := parSteps_inr_inv h₁
      exact .inr (.inr ⟨A', B', a', h₂, wA.fwd sA, wB.fwd sB,
        (parSteps_to_conv sA).symm.trans cA, (parSteps_to_conv sB).symm.trans cB, ihB sa r⟩)
  | pi hc _ _ hiff ihA ihB =>
    intro t t' hs ht
    refine (hiff t').mpr ?_
    have h := (hiff t).mp ht
    exact ⟨h.1.fwd hs, fun ξ a ha => ihB ξ a ha
      (parSteps_map (f := fun x => .app _ x a) (fun hp => ParRed.appCong hp (.refl _))
        (parSteps_rename ξ hs)) (h.2 ξ a ha)⟩
  | @sigma T q A B PA FB Out hc _ hB hiff ihA ihB =>
    intro t t' hs ht
    refine (hiff t').mpr ?_
    rcases (hiff t).mp ht with h | ⟨A₀, B₀, a, b, hv, wA, wB, cA, cB, ha, hb⟩
    · exact .inl (h.fwd hs)
    · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hv hs
      obtain ⟨A', B', a', b', rfl, sA, sB, sa, sb⟩ := parSteps_pair_inv h₁
      have ha' := ihA id sa ha
      have hd := KInterpLayer.det (hB id a ha) (hB id a' ha')
        (Conv.subst0 (parSteps_to_conv sa) (Conv.refl _))
      exact .inr ⟨A', B', a', b', h₂, wA.fwd sA, wB.fwd sB,
        (parSteps_to_conv sA).symm.trans cA, (parSteps_to_conv sB).symm.trans cB, ha',
        (hd _).mp (ihB id a ha sb hb)⟩
  | @isect T A B PA FB Out hc _ hB hiff ihA ihB =>
    intro t t' hs ht
    refine (hiff t').mpr ?_
    have h := (hiff t).mp ht
    refine ⟨h.1.fwd hs, fun ξ => ?_⟩
    have sb : ParSteps (.isectBase (rename ξ t)) (.isectBase (rename ξ t')) :=
      parSteps_map (f := fun x => .isectBase x) ParRed.isectBaseCong (parSteps_rename ξ hs)
    have sf : ParSteps (.isectFiber (rename ξ t)) (.isectFiber (rename ξ t')) :=
      parSteps_map (f := fun x => .isectFiber x) ParRed.isectFiberCong (parSteps_rename ξ hs)
    have ha := ihA ξ sb (h.2 ξ).1
    have hd := KInterpLayer.det (hB ξ _ (h.2 ξ).1) (hB ξ _ ha)
      (Conv.subst0 (parSteps_to_conv sb) (Conv.refl _))
    exact ⟨ha, (hd _).mp (ihB ξ _ (h.2 ξ).1 sf (h.2 ξ).2)⟩

end DisplayedSelf.Core.OpenNorm
