/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.Env

/-!
# Interpretation of polynomial layers `interpPoly Q Pa X`
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

theorem semPoly_iff (Q : PPolyDesc) (Pa X : Term) {PPa PPa' P₁ P₂ : Term → Prop}
    (hP : ∀ t, PPa t ↔ PPa' t) (h : ∀ t, P₁ t ↔ P₂ t)
    (t : Term) : SemPolyOpen Q Pa X PPa P₁ t ↔ SemPolyOpen Q Pa X PPa' P₂ t :=
  ⟨semPoly_mono Q Pa X (fun t => (hP t).mp) (fun t => (h t).mp),
   semPoly_mono Q Pa X (fun t => (hP t).mpr) (fun t => (h t).mpr)⟩

theorem subst0_lift_shift (ξ : Nat → Nat) (a t : Term) :
    subst0 a (rename (liftRen ξ) (rename (· + 1) t)) = rename ξ t := by
  rw [rename_lift_shift, subst0_rename_one]

/-- `interpPoly Q Pa X` is interpreted by `SemPolyOpen Q Pa X PPa PX` whenever `Pa` and `X` are
interpreted by `PPa` and `PX`. -/
theorem kinterp_interpPoly (Q : PPolyDesc) {l : Nat} : ∀ {Pa X : Term} {PPa PX : Term → Prop},
    KInterpLevel l Pa PPa → KInterpLevel l X PX →
    KInterpLevel l (interpPoly Q Pa X) (SemPolyOpen Q Pa X PPa PX) := by
  induction Q with
  | void => intro Pa X PPa PX _ _; exact .empty (.refl _) (fun _ => Iff.rfl)
  | unit => intro Pa X PPa PX _ _; exact .unit (.refl _) (fun _ => Iff.rfl)
  | param => intro Pa X PPa PX hPa _; exact hPa
  | recVar => intro Pa X PPa PX _ hX; exact hX
  | sum Q₁ Q₂ ih₁ ih₂ =>
    intro Pa X PPa PX hPa hX
    exact .sumTy (.refl _) (ih₁ hPa hX) (ih₂ hPa hX) (fun _ => Iff.rfl)
  | prod Q₁ Q₂ ih₁ ih₂ =>
    intro Pa X PPa PX hPa hX
    have hXr : ∀ ξ, KInterpLevel l (rename ξ X) (Canon l (rename ξ X)) := fun ξ =>
      let ⟨_, h, _⟩ := kinterpLevel_rename l hX ξ; canon_spec h
    have hPr : ∀ ξ, KInterpLevel l (rename ξ Pa) (Canon l (rename ξ Pa)) := fun ξ =>
      let ⟨_, h, _⟩ := kinterpLevel_rename l hPa ξ; canon_spec h
    refine .sigma (q := .one)
      (PA := fun ξ => SemPolyOpen Q₁ (rename ξ Pa) (rename ξ X)
        (Canon l (rename ξ Pa)) (Canon l (rename ξ X)))
      (FB := fun ξ _ => SemPolyOpen Q₂ (rename ξ Pa) (rename ξ X)
        (Canon l (rename ξ Pa)) (Canon l (rename ξ X)))
      (.refl _) (fun ξ => ?_) (fun ξ a _ => ?_) (fun s => ?_)
    · rw [rename_interpPoly]; exact ih₁ (hPr ξ) (hXr ξ)
    · rw [subst0_lift_shift, rename_interpPoly]; exact ih₂ (hPr ξ) (hXr ξ)
    · have e : ∀ t, Canon l (rename id X) t ↔ PX t := fun t => by
        rw [rename_id']; exact canon_iff hX t
      have eP : ∀ t, Canon l (rename id Pa) t ↔ PPa t := fun t => by
        rw [rename_id']; exact canon_iff hPa t
      show SemPolyOpen (.prod Q₁ Q₂) Pa X PPa PX s ↔ _
      simp only [SemPolyOpen, SigOut, rename_id']
      rw [rename_id'] at e eP
      constructor
      · rintro (h | ⟨A₀, B₀, a, b, hs, wA, wB, cA, cB, ha, hb⟩)
        · exact .inl h
        · exact .inr ⟨A₀, B₀, a, b, hs, wA, wB, cA, cB,
            (semPoly_iff Q₁ Pa X (fun t => (eP t).symm) (fun t => (e t).symm) a).mp ha,
            (semPoly_iff Q₂ Pa X (fun t => (eP t).symm) (fun t => (e t).symm) b).mp hb⟩
      · rintro (h | ⟨A₀, B₀, a, b, hs, wA, wB, cA, cB, ha, hb⟩)
        · exact .inl h
        · exact .inr ⟨A₀, B₀, a, b, hs, wA, wB, cA, cB,
            (semPoly_iff Q₁ Pa X (fun t => (eP t).symm) (fun t => (e t).symm) a).mpr ha,
            (semPoly_iff Q₂ Pa X (fun t => (eP t).symm) (fun t => (e t).symm) b).mpr hb⟩

theorem kinterp_box (l : Nat) (P : PPolyDesc) {Pa : Term} {PPa : Term → Prop}
    (hn : isNf Pa = true) (hPa : KInterpLevel l Pa PPa) :
    KInterpLevel l (.box P Pa) (SemBoxOpen P Pa PPa) :=
  .box (.refl _) hn hPa (fun _ => Iff.rfl)

theorem kinterp_nuBox (l : Nat) (P : PPolyDesc) {Pa : Term} {PPa : Term → Prop}
    (hn : isNf Pa = true) (hPa : KInterpLevel l Pa PPa) :
    KInterpLevel l (.nuBox P Pa) (SemNuOpen P Pa PPa) :=
  .nuBox (.refl _) hn hPa (fun _ => Iff.rfl)

/-- `box P Pa` is interpreted by `SemBoxOpen P Pa PPa` for an arbitrary interpretable parameter. -/
theorem kinterp_box_gen (l : Nat) (P : PPolyDesc) {Pa : Term} {PPa : Term → Prop}
    (hPa : KInterpLevel l Pa PPa) : KInterpLevel l (.box P Pa) (SemBoxOpen P Pa PPa) := by
  obtain ⟨Pa', sP, hn⟩ := kinterpLevel_wn_type hPa
  exact .box (parSteps_map (f := fun x => .box P x) ParRed.box sP) hn (KInterpLayer.fwd hPa sP)
    (fun t => ⟨semBox_conv P (parSteps_to_conv sP) (fun _ x => x),
      semBox_conv P (parSteps_to_conv sP).symm (fun _ x => x)⟩)

end DisplayedSelf.Core.OpenNorm
