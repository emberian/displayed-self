/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.Rel

/-!
# Head inversions, family packaging, subtyping soundness, and semantic environments
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

/-! ## Canonical predicate of an interpretable type -/

/-- The interpretation of `T` at level `l`, packaged without choosing a witness. -/
def Canon (l : Nat) (T : Term) (t : Term) : Prop := ∃ P, KInterpLevel l T P ∧ P t

theorem canon_iff {l : Nat} {T : Term} {P : Term → Prop} (h : KInterpLevel l T P) (t : Term) :
    Canon l T t ↔ P t :=
  ⟨fun ⟨_, hP', ht⟩ => (KInterpLayer.det hP' h (Conv.refl _) t).mp ht, fun ht => ⟨P, h, ht⟩⟩

theorem canon_spec {l : Nat} {T : Term} {P : Term → Prop} (h : KInterpLevel l T P) :
    KInterpLevel l T (Canon l T) :=
  h.ext fun t => (canon_iff h t).symm

theorem kinterp_pi_intro {l : Nat} {q : Grade} {A B : Term}
    (hA : ∀ ξ, ∃ P, KInterpLevel l (rename ξ A) P)
    (hB : ∀ ξ a, Canon l (rename ξ A) a → ∃ Q, KInterpLevel l (subst0 a (rename (liftRen ξ) B)) Q) :
    KInterpLevel l (.pi q A B) (PiOut q (fun ξ => Canon l (rename ξ A))
      (fun ξ a => Canon l (subst0 a (rename (liftRen ξ) B)))) :=
  .pi (.refl _) (fun ξ => let ⟨_, h⟩ := hA ξ; canon_spec h)
    (fun ξ a ha => let ⟨_, h⟩ := hB ξ a ha; canon_spec h) (fun _ => Iff.rfl)

theorem kinterp_sigma_intro {l : Nat} {q : Grade} {A B : Term}
    (hA : ∀ ξ, ∃ P, KInterpLevel l (rename ξ A) P)
    (hB : ∀ ξ a, Canon l (rename ξ A) a → ∃ Q, KInterpLevel l (subst0 a (rename (liftRen ξ) B)) Q) :
    KInterpLevel l (.sigma q A B) (SigOut q A B (Canon l (rename id A))
      (fun a => Canon l (subst0 a (rename (liftRen id) B)))) :=
  .sigma (PA := fun ξ => Canon l (rename ξ A))
    (FB := fun ξ a => Canon l (subst0 a (rename (liftRen ξ) B))) (.refl _)
    (fun ξ => let ⟨_, h⟩ := hA ξ; canon_spec h)
    (fun ξ a ha => let ⟨_, h⟩ := hB ξ a ha; canon_spec h) (fun _ => Iff.rfl)

theorem kinterp_isect_intro {l : Nat} {A B : Term}
    (hA : ∀ ξ, ∃ P, KInterpLevel l (rename ξ A) P)
    (hB : ∀ ξ a, Canon l (rename ξ A) a → ∃ Q, KInterpLevel l (subst0 a (rename (liftRen ξ) B)) Q) :
    KInterpLevel l (.isect A B) (IsectOut (fun ξ => Canon l (rename ξ A))
      (fun ξ a => Canon l (subst0 a (rename (liftRen ξ) B)))) :=
  .isect (.refl _) (fun ξ => let ⟨_, h⟩ := hA ξ; canon_spec h)
    (fun ξ a ha => let ⟨_, h⟩ := hB ξ a ha; canon_spec h) (fun _ => Iff.rfl)

/-- Renaming transports elements along the canonical family. -/
theorem canon_rename {l : Nat} {T : Term} {t : Term} (ξ : Nat → Nat) (h : Canon l T t) :
    Canon l (rename ξ T) (rename ξ t) :=
  let ⟨_, hP, ht⟩ := h
  let ⟨P', hP', himp⟩ := kinterpLevel_rename l hP ξ
  ⟨P', hP', himp _ ht⟩

/-! ## Inversion at literal heads -/

theorem lit_clash {H₁ H₂ : Term} {a b : TypeHeadTag} (h : ParSteps H₁ H₂)
    (e₁ : typeHead? H₁ = some a) (e₂ : typeHead? H₂ = some b) (hne : a ≠ b) : False := by
  have := parSteps_preserves_typeHead h e₁
  rw [e₂] at this; exact hne (Option.some.inj this).symm

section Inv
variable {l : Nat}

theorem kinterp_univ_inv {k : Nat} {P : Term → Prop} (h : KInterpLevel l (.univ k) P) :
    k < l ∧ ∀ A, P A ↔ ∃ Q, KInterpLevel k A Q := by
  cases h with
  | univ hlt hc hiff =>
    have := parSteps_eq_of_isNf (t := .univ k) rfl hc; cases this
    exact ⟨hlt, fun A => (hiff A).trans
      ⟨fun ⟨Q, hQ⟩ => ⟨Q, (kinterpBelow_iff.mp hQ).2⟩,
       fun ⟨Q, hQ⟩ => ⟨Q, kinterpBelow_iff.mpr ⟨hlt, hQ⟩⟩⟩⟩
  | neutralTy hn _ => exact (hn.not_canon (.refl _) rfl).elim
  | _ => exact (lit_clash ‹ParSteps (Term.univ k) _› rfl rfl (by intro h; cases h)).elim

theorem kinterp_empty_inv {P : Term → Prop} (h : KInterpLevel l .empty P) :
    ∀ t, P t ↔ WNe t := by
  cases h with
  | empty _ hiff => exact hiff
  | neutralTy hn _ => exact (hn.not_canon (.refl _) rfl).elim
  | _ => exact (lit_clash ‹ParSteps Term.empty _› rfl rfl (by intro h; cases h)).elim

theorem kinterp_unit_inv {P : Term → Prop} (h : KInterpLevel l .unitTy P) :
    ∀ t, P t ↔ WNe t ∨ ParSteps t .star := by
  cases h with
  | unit _ hiff => exact hiff
  | neutralTy hn _ => exact (hn.not_canon (.refl _) rfl).elim
  | _ => exact (lit_clash ‹ParSteps Term.unitTy _› rfl rfl (by intro h; cases h)).elim

theorem kinterp_eqTy_inv {A x y : Term} {P : Term → Prop} (h : KInterpLevel l (.eqTy A x y) P) :
    ∀ t, P t ↔ SemEqOpen x y t := by
  cases h with
  | eqTy hc _ _ _ hiff =>
    obtain ⟨A', x', y', he, _, sx, sy⟩ := parSteps_eqTy_inv hc
    cases he
    exact fun t => (hiff t).trans
      ⟨semEq_conv (parSteps_to_conv sx).symm (parSteps_to_conv sy).symm,
       semEq_conv (parSteps_to_conv sx) (parSteps_to_conv sy)⟩
  | neutralTy hn _ => exact (hn.not_canon (.refl _) rfl).elim
  | _ => exact (lit_clash ‹ParSteps (Term.eqTy A x y) _› rfl rfl (by intro h; cases h)).elim

theorem kinterp_box_inv {Q : PPolyDesc} {Pa : Term} {P : Term → Prop}
    (h : KInterpLevel l (.box Q Pa) P) :
    ∃ PPa, KInterpLevel l Pa PPa ∧ ∀ t, P t ↔ SemBoxOpen Q Pa PPa t := by
  cases h with
  | box hc hn hP hiff =>
    obtain ⟨Pa', he, sP⟩ := parSteps_box_inv hc
    cases he
    exact ⟨_, KInterpLayer.back sP hP, fun t => (hiff t).trans
      ⟨semBox_conv _ (parSteps_to_conv sP).symm (fun _ x => x),
       semBox_conv _ (parSteps_to_conv sP) (fun _ x => x)⟩⟩
  | neutralTy hn _ => exact (hn.not_canon (.refl _) rfl).elim
  | _ => exact (lit_clash ‹ParSteps (Term.box Q Pa) _› rfl rfl (by intro h; cases h)).elim

theorem kinterp_nuBox_inv {Q : PPolyDesc} {Pa : Term} {P : Term → Prop}
    (h : KInterpLevel l (.nuBox Q Pa) P) :
    ∃ Pa' PPa, ParSteps Pa Pa' ∧ isNf Pa' = true ∧ KInterpLevel l Pa' PPa ∧
      ∀ t, P t ↔ SemNuOpen Q Pa' PPa t := by
  cases h with
  | nuBox hc hn hP hiff =>
    obtain ⟨Pa', he, sP⟩ := parSteps_nuBox_inv hc
    cases he
    exact ⟨_, _, sP, hn, hP, hiff⟩
  | neutralTy hn _ => exact (hn.not_canon (.refl _) rfl).elim
  | _ => exact (lit_clash ‹ParSteps (Term.nuBox Q Pa) _› rfl rfl (by intro h; cases h)).elim

theorem kinterp_ibox_inv {I : PPolyDesc} {D : IPolyDesc} {Pa i : Term} {P : Term → Prop}
    (h : KInterpLevel l (.ibox I D Pa i) P) :
    ∃ PPa, KInterpLevel l Pa PPa ∧ ∀ t, P t ↔ SemIBoxOpen I D Pa PPa i t := by
  cases h with
  | ibox hc hn hP wi hiff =>
    obtain ⟨Pa', i', he, sP, si⟩ := parSteps_ibox_inv hc
    cases he
    exact ⟨_, KInterpLayer.back sP hP, fun t => (hiff t).trans
      ⟨fun h => semIBox_conv _ _ _ _ (parSteps_to_conv si).symm
          (semIBox_convP I D (parSteps_to_conv sP).symm (fun _ x => x) h),
       fun h => semIBox_convP I D (parSteps_to_conv sP) (fun _ x => x)
          (semIBox_conv _ _ _ _ (parSteps_to_conv si) h)⟩⟩
  | neutralTy hn _ => exact (hn.not_canon (.refl _) rfl).elim
  | _ => exact (lit_clash ‹ParSteps (Term.ibox I D Pa i) _› rfl rfl (by intro h; cases h)).elim

theorem kinterp_boxU_inv {Q : PPolyDesc} {P : Term → Prop}
    (h : KInterpLevel l (.box Q .unitTy) P) : ∀ t, P t ↔ SemBoxU Q t := by
  obtain ⟨PPa, hU, hiff⟩ := kinterp_box_inv h
  have hu := kinterp_unit_inv hU
  intro t
  exact (hiff t).trans
    ⟨semBox_conv _ (Conv.refl _) (fun a ha => (hu a).mp ha),
     semBox_conv _ (Conv.refl _) (fun a ha => (hu a).mpr ha)⟩

theorem kinterp_comp_inv {A : Term} {P : Term → Prop} (h : KInterpLevel l (.comp A) P) :
    ∃ PA, KInterpLevel l A PA ∧ ∀ m, P m ↔ CompOut PA m := by
  cases h with
  | comp hc hA hiff =>
    obtain ⟨A', he, sA⟩ := parSteps_comp_inv hc
    cases he
    exact ⟨_, hA.back sA, hiff⟩
  | neutralTy hn _ => exact (hn.not_canon (.refl _) rfl).elim
  | _ => exact (lit_clash ‹ParSteps (Term.comp A) _› rfl rfl (by intro h; cases h)).elim

theorem kinterp_sumTy_inv {A B : Term} {P : Term → Prop} (h : KInterpLevel l (.sumTy A B) P) :
    ∃ PA PB, KInterpLevel l A PA ∧ KInterpLevel l B PB ∧ ∀ s, P s ↔ SumOut A B PA PB s := by
  cases h with
  | sumTy hc hA hB hiff =>
    obtain ⟨A', B', he, sA, sB⟩ := parSteps_sumTy_inv hc
    cases he
    have cA := parSteps_to_conv sA; have cB := parSteps_to_conv sB
    exact ⟨_, _, hA.back sA, hB.back sB, fun s => (hiff s).trans
      ⟨sumOut_imp cA.symm cB.symm (fun _ h => h) (fun _ h => h),
       sumOut_imp cA cB (fun _ h => h) (fun _ h => h)⟩⟩
  | neutralTy hn _ => exact (hn.not_canon (.refl _) rfl).elim
  | _ => exact (lit_clash ‹ParSteps (Term.sumTy A B) _› rfl rfl (by intro h; cases h)).elim

theorem kinterp_pi_inv {q : Grade} {A B : Term} {P : Term → Prop}
    (h : KInterpLevel l (.pi q A B) P) :
    ∃ PA FB, (∀ ξ, KInterpLevel l (rename ξ A) (PA ξ)) ∧
      (∀ ξ a, PA ξ a → KInterpLevel l (subst0 a (rename (liftRen ξ) B)) (FB ξ a)) ∧
      ∀ f, P f ↔ PiOut q PA FB f := by
  cases h with
  | pi hc hA hB hiff =>
    obtain ⟨A', B', he, sA, sB⟩ := parSteps_pi_inv hc
    cases he
    exact ⟨_, _, fun ξ => (hA ξ).back (parSteps_rename ξ sA),
      fun ξ a ha => (hB ξ a ha).back (parSteps_subst0 (.refl a) (parSteps_rename _ sB)), hiff⟩
  | neutralTy hn _ => exact (hn.not_canon (.refl _) rfl).elim
  | _ => exact (lit_clash ‹ParSteps (Term.pi q A B) _› rfl rfl (by intro h; cases h)).elim

theorem kinterp_sigma_inv {q : Grade} {A B : Term} {P : Term → Prop}
    (h : KInterpLevel l (.sigma q A B) P) :
    ∃ (PA : (Nat → Nat) → Term → Prop) (FB : (Nat → Nat) → Term → Term → Prop),
      (∀ ξ, KInterpLevel l (rename ξ A) (PA ξ)) ∧
      (∀ ξ a, PA ξ a → KInterpLevel l (subst0 a (rename (liftRen ξ) B)) (FB ξ a)) ∧
      ∀ s, P s ↔ SigOut q A B (PA id) (FB id) s := by
  cases h with
  | sigma hc hA hB hiff =>
    obtain ⟨A', B', he, sA, sB⟩ := parSteps_sigma_inv hc
    cases he
    have cA := parSteps_to_conv sA; have cB := parSteps_to_conv sB
    exact ⟨_, _, fun ξ => (hA ξ).back (parSteps_rename ξ sA),
      fun ξ a ha => (hB ξ a ha).back (parSteps_subst0 (.refl a) (parSteps_rename _ sB)),
      fun s => (hiff s).trans
        ⟨sigOut_imp cA.symm cB.symm (fun _ h => h) (fun _ _ _ h => h),
         sigOut_imp cA cB (fun _ h => h) (fun _ _ _ h => h)⟩⟩
  | neutralTy hn _ => exact (hn.not_canon (.refl _) rfl).elim
  | _ => exact (lit_clash ‹ParSteps (Term.sigma q A B) _› rfl rfl (by intro h; cases h)).elim

theorem kinterp_isect_inv {A B : Term} {P : Term → Prop}
    (h : KInterpLevel l (.isect A B) P) :
    ∃ PA FB, (∀ ξ, KInterpLevel l (rename ξ A) (PA ξ)) ∧
      (∀ ξ a, PA ξ a → KInterpLevel l (subst0 a (rename (liftRen ξ) B)) (FB ξ a)) ∧
      ∀ m, P m ↔ IsectOut PA FB m := by
  cases h with
  | isect hc hA hB hiff =>
    obtain ⟨A', B', he, sA, sB⟩ := parSteps_isect_inv hc
    cases he
    exact ⟨_, _, fun ξ => (hA ξ).back (parSteps_rename ξ sA),
      fun ξ a ha => (hB ξ a ha).back (parSteps_subst0 (.refl a) (parSteps_rename _ sB)), hiff⟩
  | neutralTy hn _ => exact (hn.not_canon (.refl _) rfl).elim
  | _ => exact (lit_clash ‹ParSteps (Term.isect A B) _› rfl rfl (by intro h; cases h)).elim

end Inv

/-! ## Subtyping soundness -/

theorem subType_wne_left {A B : Term} (h : SubType A B) (hn : WNe A) : Conv A B := by
  induction h with
  | conv hc => exact hc
  | univ _ => exact (hn.not_canon (.refl _) rfl).elim
  | pi _ _ => exact (hn.not_canon (.refl _) rfl).elim
  | comp _ => exact (hn.not_canon (.refl _) rfl).elim
  | eqTy _ _ _ => exact (hn.not_canon (.refl _) rfl).elim
  | trans _ _ ih₁ ih₂ =>
    have c := ih₁ hn
    exact c.trans (ih₂ (hn.conv c))

theorem kinterpLayer_subType {l : Nat} {A : Term} {PA : Term → Prop}
    (h₁ : KInterpLevel l A PA) : ∀ {B : Term} {PB : Term → Prop}, KInterpLevel l B PB →
      SubType A B → ∀ t, PA t → PB t := by
  induction h₁ with
  | neutralTy hn hiff =>
    intro B PB h₂ hsub t
    exact (KInterpLayer.det (.neutralTy hn hiff) h₂ (subType_wne_left hsub hn) t).mp
  | @univ T k Out hlt hc hiff =>
    intro B PB h₂ hsub t ht
    obtain ⟨k₂, cB, hle⟩ := subType_from_univ hsub (parSteps_to_conv hc)
    cases h₂ with
    | univ hlt₂ hc₂ hiff₂ =>
      have := univ_inj (heads_conv hc₂ cB (.refl _)); subst this
      obtain ⟨Q, hQ⟩ := (hiff t).mp ht
      exact (hiff₂ t).mpr ⟨Q, kinterpBelow_iff.mpr
        ⟨hlt₂, kinterpLevel_mono hle (kinterpBelow_iff.mp hQ).2⟩⟩
    | neutralTy hn _ => exact (ne_clash hn cB (.refl _) rfl).elim
    | _ => exact (head_clash ‹ParSteps B _› cB (.refl _) rfl rfl (by intro h; cases h)).elim
  | empty hc hiff =>
    intro B PB h₂ hsub t
    have c := (subType_rigid_left hsub (H := .empty) rfl rfl (parSteps_to_conv hc)).symm
    exact (KInterpLayer.det (.empty hc hiff) h₂ ((parSteps_to_conv hc).trans c) t).mp
  | unit hc hiff =>
    intro B PB h₂ hsub t
    have c := (subType_rigid_left hsub (H := .unitTy) rfl rfl (parSteps_to_conv hc)).symm
    exact (KInterpLayer.det (.unit hc hiff) h₂ ((parSteps_to_conv hc).trans c) t).mp
  | @eqTy T A₁ x y Out hc wA wx wy hiff =>
    intro B PB h₂ hsub t ht
    obtain ⟨A₂, x₂, y₂, cB, _, cx, cy⟩ := subType_from_eqTy hsub (parSteps_to_conv hc)
    cases h₂ with
    | eqTy hc₂ _ _ _ hiff₂ =>
      obtain ⟨_, cx', cy'⟩ := eqTy_inj (heads_conv hc₂ cB (.refl _))
      exact (hiff₂ t).mpr (semEq_conv (cx.trans cx'.symm) (cy.trans cy'.symm) ((hiff t).mp ht))
    | neutralTy hn _ => exact (ne_clash hn cB (.refl _) rfl).elim
    | _ => exact (head_clash ‹ParSteps B _› cB (.refl _) rfl rfl (by intro h; cases h)).elim
  | @box T P Pa PPa Out hc hn hPa hiff _ =>
    intro B PB h₂ hsub t
    have c := (subType_rigid_left hsub (H := .box P Pa) rfl rfl (parSteps_to_conv hc)).symm
    exact (KInterpLayer.det (.box hc hn hPa hiff) h₂ ((parSteps_to_conv hc).trans c) t).mp
  | @nuBox T P Pa PPa Out hc hn hPa hiff _ =>
    intro B PB h₂ hsub t
    have c := (subType_rigid_left hsub (H := .nuBox P Pa) rfl rfl (parSteps_to_conv hc)).symm
    exact (KInterpLayer.det (.nuBox hc hn hPa hiff) h₂ ((parSteps_to_conv hc).trans c) t).mp
  | @ibox T I D Pa i PPa Out hc hn hPa wi hiff _ =>
    intro B PB h₂ hsub t
    have c := (subType_rigid_left hsub (H := .ibox I D Pa i) rfl rfl (parSteps_to_conv hc)).symm
    exact (KInterpLayer.det (.ibox hc hn hPa wi hiff) h₂ ((parSteps_to_conv hc).trans c) t).mp
  | @comp T A₁ PA₁ Out hc hA hiff ihA =>
    intro B PB h₂ hsub t ht
    obtain ⟨A₂, cB, hsA⟩ := subType_from_comp hsub (parSteps_to_conv hc)
    cases h₂ with
    | comp hc₂ hA₂ hiff₂ =>
      have cA := comp_inj (heads_conv hc₂ cB (.refl _))
      exact (hiff₂ t).mpr (compOut_imp (ihA hA₂ (SubType.trans hsA (SubType.conv cA.symm)))
        ((hiff t).mp ht))
    | neutralTy hn _ => exact (ne_clash hn cB (.refl _) rfl).elim
    | _ => exact (head_clash ‹ParSteps B _› cB (.refl _) rfl rfl (by intro h; cases h)).elim
  | @sumTy T A₁ B₁ PA₁ PB₁ Out hc hA hB hiff _ _ =>
    intro B PB h₂ hsub t
    have c := (subType_rigid_left hsub (H := .sumTy A₁ B₁) rfl rfl (parSteps_to_conv hc)).symm
    exact (KInterpLayer.det (.sumTy hc hA hB hiff) h₂ ((parSteps_to_conv hc).trans c) t).mp
  | @sigma T q A₁ B₁ PA₁ FB₁ Out hc hA hB hiff _ _ =>
    intro B PB h₂ hsub t
    have c := (subType_rigid_left hsub (H := .sigma q A₁ B₁) rfl rfl (parSteps_to_conv hc)).symm
    exact (KInterpLayer.det (.sigma hc hA hB hiff) h₂ ((parSteps_to_conv hc).trans c) t).mp
  | @isect T A₁ B₁ PA₁ FB₁ Out hc hA hB hiff _ _ =>
    intro B PB h₂ hsub t
    have c := (subType_rigid_left hsub (H := .isect A₁ B₁) rfl rfl (parSteps_to_conv hc)).symm
    exact (KInterpLayer.det (.isect hc hA hB hiff) h₂ ((parSteps_to_conv hc).trans c) t).mp
  | @pi T q A₁ B₁ PA₁ FB₁ Out hc hA hB hiff _ ihB =>
    intro B PB h₂ hsub t ht
    obtain ⟨A₂, B₂, cB, cA, hsB⟩ := subType_from_pi hsub (parSteps_to_conv hc)
    cases h₂ with
    | pi hc₂ hA₂ hB₂ hiff₂ =>
      obtain ⟨rfl, cA', cB'⟩ := pi_inj (heads_conv hc₂ cB (.refl _))
      have hAeq := fun ξ => KInterpLayer.det (hA ξ) (hA₂ ξ) ((cA.trans cA'.symm).rename ξ)
      refine (hiff₂ t).mpr (piOut_imp (fun ξ a h => (hAeq ξ a).mpr h) (fun ξ a u h hu => ?_)
        ((hiff t).mp ht))
      exact ihB ξ a ((hAeq ξ a).mpr h) (hB₂ ξ a h)
        (SubType.subst0 (Conv.refl a)
          ((SubType.trans hsB (SubType.conv cB'.symm)).rename (liftRen ξ))) u hu
    | neutralTy hn _ => exact (ne_clash hn cB (.refl _) rfl).elim
    | _ => exact (head_clash ‹ParSteps B _› cB (.refl _) rfl rfl (by intro h; cases h)).elim

/-- Soundness of `SubType`: the interpretation of a subtype is included in that of the supertype. -/
theorem kinterpLevel_subType {l₁ l₂ : Nat} {A B : Term} {PA PB : Term → Prop}
    (hsub : SubType A B) (hA : KInterpLevel l₁ A PA) (hB : KInterpLevel l₂ B PB) :
    ∀ t, PA t → PB t :=
  kinterpLayer_subType (kinterpLevel_mono (Nat.le_max_left l₁ l₂) hA)
    (kinterpLevel_mono (Nat.le_max_right l₁ l₂) hB) hsub

/-! ## Level-free semantic types -/

/-- `T` is interpretable at some universe level with element predicate `P`. -/
def SemTy (T : Term) (P : Term → Prop) : Prop := ∃ l, KInterpLevel l T P

theorem semTy_det {T₁ T₂ : Term} {P₁ P₂ : Term → Prop} (h₁ : SemTy T₁ P₁) (h₂ : SemTy T₂ P₂)
    (hc : Conv T₁ T₂) : ∀ t, P₁ t ↔ P₂ t :=
  let ⟨_, h₁⟩ := h₁; let ⟨_, h₂⟩ := h₂; kinterpLevel_det h₁ h₂ hc

theorem SemTy.conv {T T' : Term} {P : Term → Prop} (hc : Conv T' T) (h : SemTy T P) :
    SemTy T' P := let ⟨l, h⟩ := h; ⟨l, h.conv hc⟩

theorem SemTy.wn {T : Term} {P : Term → Prop} (h : SemTy T P) {t : Term} (ht : P t) : WN t :=
  let ⟨_, h⟩ := h; kinterpLevel_wn h ht

theorem SemTy.wn_type {T : Term} {P : Term → Prop} (h : SemTy T P) : WN T :=
  let ⟨_, h⟩ := h; kinterpLevel_wn_type h

theorem SemTy.ne {T : Term} {P : Term → Prop} (h : SemTy T P) {t : Term} (ht : WNe t) : P t :=
  let ⟨_, h⟩ := h; kinterpLevel_ne h ht

theorem SemTy.back {T : Term} {P : Term → Prop} (h : SemTy T P) {t t' : Term}
    (hs : ParSteps t t') (ht : P t') : P t :=
  let ⟨_, h⟩ := h; kinterpLevel_back h hs ht

theorem SemTy.rename {T : Term} {P : Term → Prop} (h : SemTy T P) (ξ : Nat → Nat) :
    ∃ P', SemTy (rename ξ T) P' ∧ ∀ t, P t → P' (rename ξ t) :=
  let ⟨l, h⟩ := h; let ⟨P', h', himp⟩ := kinterpLevel_rename l h ξ; ⟨P', ⟨l, h'⟩, himp⟩

theorem semTy_univ_intro {k : Nat} {A : Term} {Q : Term → Prop} (h : KInterpLevel k A Q) :
    ∃ P, SemTy (.univ k) P ∧ P A :=
  ⟨fun A => ∃ Q, KInterpBelow (k + 1) k A Q,
    ⟨k + 1, .univ (Nat.lt_succ_self k) (.refl _) (fun _ => Iff.rfl)⟩,
    ⟨Q, kinterpBelow_iff.mpr ⟨Nat.lt_succ_self k, h⟩⟩⟩

theorem semTy_univ_elim {k : Nat} {A : Term} {P : Term → Prop} (h : SemTy (.univ k) P)
    (hA : P A) : ∃ Q, KInterpLevel k A Q :=
  let ⟨_, h⟩ := h; ((kinterp_univ_inv h).2 A).mp hA

/-! ## Semantic environments -/

/-- `ρ` is a semantic environment for `Γ`. -/
def KSemEnv (Γ : Ctx) (ρ : Nat → Term) : Prop :=
  ∀ (i : Nat) (A₀ : Term), lookupCtx Γ i = some A₀ →
    ∃ P, SemTy (psubst ρ (rename (· + (i + 1)) A₀)) P ∧ P (ρ i)

theorem kSemEnv_nil (ρ : Nat → Term) : KSemEnv [] ρ :=
  fun i _ hlk => by cases i <;> cases hlk

theorem kSemEnv_cons {Γ : Ctx} {ρ : Nat → Term} {A a : Term} {PA : Term → Prop}
    (hΓ : KSemEnv Γ ρ) (hA : SemTy (psubst ρ A) PA) (ha : PA a) :
    KSemEnv (A :: Γ) (consSub a ρ) := by
  intro i A₀ hlk
  cases i with
  | zero =>
    simp only [lookupCtx, Option.some.injEq] at hlk; subst hlk
    have hsh : psubst (consSub a ρ) (rename (· + 1) A) = psubst ρ A := by
      rw [psubst_rename]; exact psubst_ext A (fun _ => rfl)
    rw [hsh]; exact ⟨PA, hA, ha⟩
  | succ j =>
    simp only [lookupCtx] at hlk
    have hsh : psubst (consSub a ρ) (rename (· + (j + 1 + 1)) A₀) =
        psubst ρ (rename (· + (j + 1)) A₀) := by
      rw [psubst_rename, psubst_rename]; exact psubst_ext A₀ (fun _ => rfl)
    rw [hsh]; exact hΓ j A₀ hlk

theorem kSemEnv_rename {Γ : Ctx} {ρ : Nat → Term} (hΓ : KSemEnv Γ ρ) (ξ : Nat → Nat) :
    KSemEnv Γ (fun i => rename ξ (ρ i)) := by
  intro i A₀ hlk
  obtain ⟨P, hP, hi⟩ := hΓ i A₀ hlk
  obtain ⟨P', hP', himp⟩ := hP.rename ξ
  rw [rename_psubst] at hP'
  exact ⟨P', hP', himp _ hi⟩

/-- Extending a renamed environment by a related argument. -/
theorem kSemEnv_ext {Γ : Ctx} {ρ : Nat → Term} {A a : Term} {PA : Term → Prop}
    (hΓ : KSemEnv Γ ρ) (ξ : Nat → Nat) (hA : SemTy (rename ξ (psubst ρ A)) PA) (ha : PA a) :
    KSemEnv (A :: Γ) (consSub a (fun i => rename ξ (ρ i))) :=
  kSemEnv_cons (kSemEnv_rename hΓ ξ) (by rw [← rename_psubst]; exact hA) ha

theorem liftSub_eq_cons (ρ : Nat → Term) :
    liftSub ρ = consSub (.var 0) (fun i => rename (· + 1) (ρ i)) :=
  funext fun i => by cases i <;> rfl

theorem kSemEnv_lift {Γ : Ctx} {ρ : Nat → Term} {A : Term} {PA : Term → Prop}
    (hΓ : KSemEnv Γ ρ) (hA : SemTy (psubst ρ A) PA) : KSemEnv (A :: Γ) (liftSub ρ) := by
  obtain ⟨P', hP', _⟩ := hA.rename (· + 1)
  rw [liftSub_eq_cons]
  exact kSemEnv_ext hΓ _ hP' (hP'.ne (wne_var 0))

/-! ## Substitution algebra for Kripke instantiation -/

theorem psubst_cons_ren (ξ : Nat → Nat) (ρ : Nat → Term) (a t : Term) :
    psubst (consSub a (fun i => rename ξ (ρ i))) t =
      subst0 a (rename (liftRen ξ) (psubst (liftSub ρ) t)) := by
  simp only [subst0]
  rw [rename_psubst, psubst_psubst]
  apply psubst_ext; intro i
  cases i with
  | zero => rfl
  | succ j =>
    simp only [consSub, liftSub]
    rw [rename_rename, psubst_rename, rename_eq_psubst]
    exact psubst_ext _ (fun _ => rfl)

theorem psubst_cons_eq (ρ : Nat → Term) (a t : Term) :
    psubst (consSub a ρ) t = subst0 a (psubst (liftSub ρ) t) := by
  simp only [subst0]
  rw [psubst_psubst]
  apply psubst_ext; intro i
  cases i with
  | zero => rfl
  | succ j => simp only [consSub, liftSub]; exact (subst0_rename_one a (ρ j)).symm

theorem psubst_shift_cons (ρ : Nat → Term) (a t : Term) :
    psubst (consSub a ρ) (rename (· + 1) t) = psubst ρ t := by
  rw [psubst_rename]; exact psubst_ext t (fun _ => rfl)

theorem psubst_shift_lift (ρ : Nat → Term) (t : Term) :
    psubst (liftSub ρ) (rename (· + 1) t) = rename (· + 1) (psubst ρ t) := by
  rw [psubst_rename, rename_psubst]; exact psubst_ext t (fun _ => rfl)

end DisplayedSelf.Core.OpenNorm
