/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.Sem

/-!
# Kripke logical relation for open normalization and its candidate properties
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

/-! ## Element predicates of the compound type formers -/

/-- Elements of a `pi`: weakly normalizing, and mapping related arguments to related results
in every renamed world. -/
def PiOut (q : Grade) (PA : (Nat → Nat) → Term → Prop) (FB : (Nat → Nat) → Term → Term → Prop)
    (f : Term) : Prop :=
  WN f ∧ ∀ ξ a, PA ξ a → FB ξ a (.app q (rename ξ f) a)

/-- Elements of a `sigma`: neutrals, or pairs of related components. -/
def SigOut (q : Grade) (A B : Term) (PA : Term → Prop) (FB : Term → Term → Prop)
    (s : Term) : Prop :=
  WNe s ∨ ∃ A₀ B₀ a b, ParSteps s (.pair q A₀ B₀ a b) ∧ WN A₀ ∧ WN B₀ ∧
    Conv A₀ A ∧ Conv B₀ B ∧ PA a ∧ FB a b

/-- Elements of an `isect`: weakly normalizing, with related projections in every world. -/
def IsectOut (PA : (Nat → Nat) → Term → Prop) (FB : (Nat → Nat) → Term → Term → Prop)
    (m : Term) : Prop :=
  WN m ∧ ∀ ξ, PA ξ (.isectBase (rename ξ m)) ∧
    FB ξ (.isectBase (rename ξ m)) (.isectFiber (rename ξ m))

/-- Elements of a `sumTy`: neutrals or injections of related payloads. -/
def SumOut (A B : Term) (PA PB : Term → Prop) (s : Term) : Prop :=
  WNe s ∨
  (∃ A₀ B₀ a, ParSteps s (.inl A₀ B₀ a) ∧ WN A₀ ∧ WN B₀ ∧ Conv A₀ A ∧ Conv B₀ B ∧ PA a) ∨
  (∃ A₀ B₀ b, ParSteps s (.inr A₀ B₀ b) ∧ WN A₀ ∧ WN B₀ ∧ Conv A₀ A ∧ Conv B₀ B ∧ PB b)

/-- Elements of a `comp`: neutrals or returns of related values. -/
def CompOut (PA : Term → Prop) (m : Term) : Prop :=
  WNe m ∨ ∃ v, ParSteps m (.ret v) ∧ PA v

theorem piOut_imp {q : Grade} {PA₁ PA₂ : (Nat → Nat) → Term → Prop}
    {FB₁ FB₂ : (Nat → Nat) → Term → Term → Prop} {f : Term}
    (hA : ∀ ξ a, PA₂ ξ a → PA₁ ξ a) (hB : ∀ ξ a t, PA₂ ξ a → FB₁ ξ a t → FB₂ ξ a t)
    (h : PiOut q PA₁ FB₁ f) : PiOut q PA₂ FB₂ f :=
  ⟨h.1, fun ξ a ha => hB ξ a _ ha (h.2 ξ a (hA ξ a ha))⟩

theorem sigOut_imp {q : Grade} {A A' B B' : Term} {PA PA' : Term → Prop}
    {FB FB' : Term → Term → Prop} {s : Term} (cA : Conv A A') (cB : Conv B B')
    (hA : ∀ a, PA a → PA' a) (hB : ∀ a b, PA a → FB a b → FB' a b)
    (h : SigOut q A B PA FB s) : SigOut q A' B' PA' FB' s := by
  rcases h with h | ⟨A₀, B₀, a, b, hs, wA, wB, c₁, c₂, ha, hb⟩
  · exact .inl h
  · exact .inr ⟨A₀, B₀, a, b, hs, wA, wB, c₁.trans cA, c₂.trans cB, hA a ha, hB a b ha hb⟩

theorem isectOut_imp {PA₁ PA₂ : (Nat → Nat) → Term → Prop}
    {FB₁ FB₂ : (Nat → Nat) → Term → Term → Prop} {m : Term}
    (hA : ∀ ξ a, PA₁ ξ a → PA₂ ξ a) (hB : ∀ ξ a t, PA₁ ξ a → FB₁ ξ a t → FB₂ ξ a t)
    (h : IsectOut PA₁ FB₁ m) : IsectOut PA₂ FB₂ m :=
  ⟨h.1, fun ξ => ⟨hA ξ _ (h.2 ξ).1, hB ξ _ _ (h.2 ξ).1 (h.2 ξ).2⟩⟩

theorem sumOut_imp {A A' B B' : Term} {PA PA' PB PB' : Term → Prop} {s : Term}
    (cA : Conv A A') (cB : Conv B B') (hA : ∀ a, PA a → PA' a) (hB : ∀ a, PB a → PB' a)
    (h : SumOut A B PA PB s) : SumOut A' B' PA' PB' s := by
  rcases h with h | ⟨A₀, B₀, a, hs, wA, wB, c₁, c₂, ha⟩ | ⟨A₀, B₀, a, hs, wA, wB, c₁, c₂, ha⟩
  · exact .inl h
  · exact .inr (.inl ⟨A₀, B₀, a, hs, wA, wB, c₁.trans cA, c₂.trans cB, hA a ha⟩)
  · exact .inr (.inr ⟨A₀, B₀, a, hs, wA, wB, c₁.trans cA, c₂.trans cB, hB a ha⟩)

theorem compOut_imp {PA PA' : Term → Prop} {m : Term} (hA : ∀ a, PA a → PA' a)
    (h : CompOut PA m) : CompOut PA' m := by
  rcases h with h | ⟨v, hs, hv⟩
  · exact .inl h
  · exact .inr ⟨v, hs, hA v hv⟩

/-! ## The relation -/

/-- One universe layer of the Kripke logical relation. Every head is anchored by `ParSteps`,
neutral types are interpreted by neutral terms, and the binding formers quantify over all
renamings. -/
inductive KInterpLayer (l : Nat) (Below : Nat → Term → (Term → Prop) → Prop) :
    Term → (Term → Prop) → Prop where
  | neutralTy {T : Term} {Out : Term → Prop} :
      WNe T → (∀ t, Out t ↔ WNe t) → KInterpLayer l Below T Out
  | univ {T : Term} {k : Nat} {Out : Term → Prop} :
      k < l → ParSteps T (.univ k) → (∀ A, Out A ↔ ∃ P, Below k A P) → KInterpLayer l Below T Out
  | empty {T : Term} {Out : Term → Prop} :
      ParSteps T .empty → (∀ t, Out t ↔ WNe t) → KInterpLayer l Below T Out
  | unit {T : Term} {Out : Term → Prop} :
      ParSteps T .unitTy → (∀ t, Out t ↔ WNe t ∨ ParSteps t .star) → KInterpLayer l Below T Out
  | eqTy {T A x y : Term} {Out : Term → Prop} :
      ParSteps T (.eqTy A x y) → WN A → WN x → WN y →
      (∀ t, Out t ↔ SemEqOpen x y t) → KInterpLayer l Below T Out
  | box {T : Term} {P : PPolyDesc} {Pa : Term} {PPa Out : Term → Prop} :
      ParSteps T (.box P Pa) → isNf Pa = true → KInterpLayer l Below Pa PPa →
      (∀ t, Out t ↔ SemBoxOpen P Pa PPa t) → KInterpLayer l Below T Out
  | nuBox {T : Term} {P : PPolyDesc} {Pa : Term} {PPa Out : Term → Prop} :
      ParSteps T (.nuBox P Pa) → isNf Pa = true → KInterpLayer l Below Pa PPa →
      (∀ t, Out t ↔ SemNuOpen P Pa PPa t) → KInterpLayer l Below T Out
  | ibox {T : Term} {I : PPolyDesc} {D : IPolyDesc} {Pa i : Term} {PPa Out : Term → Prop} :
      ParSteps T (.ibox I D Pa i) → isNf Pa = true → KInterpLayer l Below Pa PPa → WN i →
      (∀ t, Out t ↔ SemIBoxOpen I D Pa PPa i t) → KInterpLayer l Below T Out
  | comp {T A : Term} {PA Out : Term → Prop} :
      ParSteps T (.comp A) →
      KInterpLayer l Below A PA →
      (∀ m, Out m ↔ CompOut PA m) →
      KInterpLayer l Below T Out
  | sumTy {T A B : Term} {PA PB Out : Term → Prop} :
      ParSteps T (.sumTy A B) →
      KInterpLayer l Below A PA → KInterpLayer l Below B PB →
      (∀ s, Out s ↔ SumOut A B PA PB s) →
      KInterpLayer l Below T Out
  | pi {T : Term} {q : Grade} {A B : Term} {PA : (Nat → Nat) → Term → Prop}
      {FB : (Nat → Nat) → Term → Term → Prop} {Out : Term → Prop} :
      ParSteps T (.pi q A B) →
      (∀ ξ, KInterpLayer l Below (rename ξ A) (PA ξ)) →
      (∀ ξ a, PA ξ a → KInterpLayer l Below (subst0 a (rename (liftRen ξ) B)) (FB ξ a)) →
      (∀ f, Out f ↔ PiOut q PA FB f) →
      KInterpLayer l Below T Out
  | sigma {T : Term} {q : Grade} {A B : Term} {PA : (Nat → Nat) → Term → Prop}
      {FB : (Nat → Nat) → Term → Term → Prop} {Out : Term → Prop} :
      ParSteps T (.sigma q A B) →
      (∀ ξ, KInterpLayer l Below (rename ξ A) (PA ξ)) →
      (∀ ξ a, PA ξ a → KInterpLayer l Below (subst0 a (rename (liftRen ξ) B)) (FB ξ a)) →
      (∀ s, Out s ↔ SigOut q A B (PA id) (FB id) s) →
      KInterpLayer l Below T Out
  | isect {T A B : Term} {PA : (Nat → Nat) → Term → Prop}
      {FB : (Nat → Nat) → Term → Term → Prop} {Out : Term → Prop} :
      ParSteps T (.isect A B) →
      (∀ ξ, KInterpLayer l Below (rename ξ A) (PA ξ)) →
      (∀ ξ a, PA ξ a → KInterpLayer l Below (subst0 a (rename (liftRen ξ) B)) (FB ξ a)) →
      (∀ m, Out m ↔ IsectOut PA FB m) →
      KInterpLayer l Below T Out

/-- All universe layers strictly below `l`. -/
def KInterpBelow : Nat → Nat → Term → (Term → Prop) → Prop
  | 0,     _, _, _ => False
  | l + 1, k, A, P => if k = l then KInterpLayer l (KInterpBelow l) A P else KInterpBelow l k A P

/-- Type interpretation at universe level `l`. -/
abbrev KInterpLevel (l : Nat) : Term → (Term → Prop) → Prop := KInterpLayer l (KInterpBelow l)

theorem kinterpBelow_iff : ∀ {l k : Nat} {A : Term} {P : Term → Prop},
    KInterpBelow l k A P ↔ k < l ∧ KInterpLevel k A P
  | 0, k, _, _ => ⟨False.elim, fun ⟨hlt, _⟩ => absurd hlt (Nat.not_lt_zero k)⟩
  | l + 1, k, A, P => by
    dsimp only [KInterpBelow]
    split
    · next hkl => subst hkl; exact ⟨fun h => ⟨Nat.lt_succ_self _, h⟩, fun ⟨_, h⟩ => h⟩
    · next hne =>
      rw [kinterpBelow_iff]
      exact ⟨fun ⟨hlt, h⟩ => ⟨Nat.lt_succ_of_lt hlt, h⟩,
             fun ⟨hlt, h⟩ => ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hne, h⟩⟩

/-! ## Extensionality and closure of the interpreted type under reduction -/

section Layer
variable {l : Nat} {Below : Nat → Term → (Term → Prop) → Prop}

theorem KInterpLayer.ext {T : Term} {P P' : Term → Prop}
    (h : KInterpLayer l Below T P) (heq : ∀ t, P t ↔ P' t) : KInterpLayer l Below T P' := by
  cases h with
  | neutralTy hn hiff => exact .neutralTy hn (fun t => (heq t).symm.trans (hiff t))
  | univ hlt hc hiff => exact .univ hlt hc (fun t => (heq t).symm.trans (hiff t))
  | empty hc hiff => exact .empty hc (fun t => (heq t).symm.trans (hiff t))
  | unit hc hiff => exact .unit hc (fun t => (heq t).symm.trans (hiff t))
  | eqTy hc wA wx wy hiff => exact .eqTy hc wA wx wy (fun t => (heq t).symm.trans (hiff t))
  | box hc hn hP hiff => exact .box hc hn hP (fun t => (heq t).symm.trans (hiff t))
  | nuBox hc hn hP hiff => exact .nuBox hc hn hP (fun t => (heq t).symm.trans (hiff t))
  | ibox hc hn hP wi hiff => exact .ibox hc hn hP wi (fun t => (heq t).symm.trans (hiff t))
  | comp hc hA hiff => exact .comp hc hA (fun t => (heq t).symm.trans (hiff t))
  | sumTy hc hA hB hiff => exact .sumTy hc hA hB (fun t => (heq t).symm.trans (hiff t))
  | pi hc hA hB hiff => exact .pi hc hA hB (fun t => (heq t).symm.trans (hiff t))
  | sigma hc hA hB hiff => exact .sigma hc hA hB (fun t => (heq t).symm.trans (hiff t))
  | isect hc hA hB hiff => exact .isect hc hA hB (fun t => (heq t).symm.trans (hiff t))

/-- Backward closure of the interpreted type under reduction. -/
theorem KInterpLayer.back {T T' : Term} {P : Term → Prop} (hs : ParSteps T' T)
    (h : KInterpLayer l Below T P) : KInterpLayer l Below T' P := by
  cases h with
  | neutralTy hn hiff => exact .neutralTy (hn.back hs) hiff
  | univ hlt hc hiff => exact .univ hlt (hs.trans hc) hiff
  | empty hc hiff => exact .empty (hs.trans hc) hiff
  | unit hc hiff => exact .unit (hs.trans hc) hiff
  | eqTy hc wA wx wy hiff => exact .eqTy (hs.trans hc) wA wx wy hiff
  | box hc hn hP hiff => exact .box (hs.trans hc) hn hP hiff
  | nuBox hc hn hP hiff => exact .nuBox (hs.trans hc) hn hP hiff
  | ibox hc hn hP wi hiff => exact .ibox (hs.trans hc) hn hP wi hiff
  | comp hc hA hiff => exact .comp (hs.trans hc) hA hiff
  | sumTy hc hA hB hiff => exact .sumTy (hs.trans hc) hA hB hiff
  | pi hc hA hB hiff => exact .pi (hs.trans hc) hA hB hiff
  | sigma hc hA hB hiff => exact .sigma (hs.trans hc) hA hB hiff
  | isect hc hA hB hiff => exact .isect (hs.trans hc) hA hB hiff

/-- Forward closure of the interpreted type under reduction. -/
theorem KInterpLayer.fwd {T T' : Term} {P : Term → Prop} (h : KInterpLayer l Below T P)
    (hs : ParSteps T T') : KInterpLayer l Below T' P := by
  induction h generalizing T' with
  | neutralTy hn hiff => exact .neutralTy (hn.fwd hs) hiff
  | univ hlt hc hiff =>
    obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hc hs
    have := parSteps_eq_of_isNf (t := .univ _) rfl h₁; subst this
    exact .univ hlt h₂ hiff
  | empty hc hiff =>
    obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hc hs
    have := parSteps_eq_of_isNf (t := .empty) rfl h₁; subst this
    exact .empty h₂ hiff
  | unit hc hiff =>
    obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hc hs
    have := parSteps_eq_of_isNf (t := .unitTy) rfl h₁; subst this
    exact .unit h₂ hiff
  | eqTy hc wA wx wy hiff =>
    obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hc hs
    obtain ⟨A', x', y', rfl, sA, sx, sy⟩ := parSteps_eqTy_inv h₁
    exact .eqTy h₂ (wA.fwd sA) (wx.fwd sx) (wy.fwd sy) fun t => (hiff t).trans
      ⟨semEq_conv (parSteps_to_conv sx) (parSteps_to_conv sy),
       semEq_conv (parSteps_to_conv sx).symm (parSteps_to_conv sy).symm⟩
  | box hc hn hP hiff _ =>
    obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hc hs
    obtain ⟨Pa', rfl, sP⟩ := parSteps_box_inv h₁
    have := parSteps_eq_of_isNf hn sP; subst this
    exact .box h₂ hn hP hiff
  | nuBox hc hn hP hiff _ =>
    obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hc hs
    obtain ⟨Pa', rfl, sP⟩ := parSteps_nuBox_inv h₁
    have := parSteps_eq_of_isNf hn sP; subst this
    exact .nuBox h₂ hn hP hiff
  | ibox hc hn hP wi hiff _ =>
    obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hc hs
    obtain ⟨Pa', i', rfl, sP, si⟩ := parSteps_ibox_inv h₁
    have := parSteps_eq_of_isNf hn sP; subst this
    exact .ibox h₂ hn hP (wi.fwd si) fun t => (hiff t).trans
      ⟨semIBox_conv _ _ _ _ (parSteps_to_conv si), semIBox_conv _ _ _ _ (parSteps_to_conv si).symm⟩
  | comp hc _ hiff ihA =>
    obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hc hs
    obtain ⟨A', rfl, sA⟩ := parSteps_comp_inv h₁
    exact .comp h₂ (ihA sA) hiff
  | sumTy hc _ _ hiff ihA ihB =>
    obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hc hs
    obtain ⟨A', B', rfl, sA, sB⟩ := parSteps_sumTy_inv h₁
    have cA := parSteps_to_conv sA; have cB := parSteps_to_conv sB
    exact .sumTy h₂ (ihA sA) (ihB sB) fun t => (hiff t).trans
      ⟨sumOut_imp cA cB (fun _ h => h) (fun _ h => h),
       sumOut_imp cA.symm cB.symm (fun _ h => h) (fun _ h => h)⟩
  | pi hc _ _ hiff ihA ihB =>
    obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hc hs
    obtain ⟨A', B', rfl, sA, sB⟩ := parSteps_pi_inv h₁
    exact .pi h₂ (fun ξ => ihA ξ (parSteps_rename ξ sA))
      (fun ξ a ha => ihB ξ a ha (parSteps_subst0 (.refl a) (parSteps_rename _ sB))) hiff
  | sigma hc _ _ hiff ihA ihB =>
    obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hc hs
    obtain ⟨A', B', rfl, sA, sB⟩ := parSteps_sigma_inv h₁
    have cA := parSteps_to_conv sA; have cB := parSteps_to_conv sB
    exact .sigma h₂ (fun ξ => ihA ξ (parSteps_rename ξ sA))
      (fun ξ a ha => ihB ξ a ha (parSteps_subst0 (.refl a) (parSteps_rename _ sB)))
      fun t => (hiff t).trans
        ⟨sigOut_imp cA cB (fun _ h => h) (fun _ _ _ h => h),
         sigOut_imp cA.symm cB.symm (fun _ h => h) (fun _ _ _ h => h)⟩
  | isect hc _ _ hiff ihA ihB =>
    obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hc hs
    obtain ⟨A', B', rfl, sA, sB⟩ := parSteps_isect_inv h₁
    exact .isect h₂ (fun ξ => ihA ξ (parSteps_rename ξ sA))
      (fun ξ a ha => ihB ξ a ha (parSteps_subst0 (.refl a) (parSteps_rename _ sB))) hiff

/-- The interpreted type may be replaced by any convertible type. -/
theorem KInterpLayer.conv {T T' : Term} {P : Term → Prop} (hc : Conv T' T)
    (h : KInterpLayer l Below T P) : KInterpLayer l Below T' P :=
  let ⟨_, h₁, h₂⟩ := conv_confluence hc; (h.fwd h₂).back h₁

/-! ## Determinacy -/

theorem head_clash {T₁ T₂ H₁ H₂ : Term} {a b : TypeHeadTag} (h₁ : ParSteps T₁ H₁)
    (hc : Conv T₁ T₂) (h₂ : ParSteps T₂ H₂) (e₁ : typeHead? H₁ = some a)
    (e₂ : typeHead? H₂ = some b) (hne : a ≠ b) : False :=
  hne (conv_typeHead_eq ((parSteps_to_conv h₁).symm.trans (hc.trans (parSteps_to_conv h₂))) e₁ e₂)

theorem ne_clash {T₁ T₂ H₂ : Term} (h₁ : WNe T₁) (hc : Conv T₁ T₂) (h₂ : ParSteps T₂ H₂)
    (e : isCanon H₂ = true) : False :=
  h₁.conv_not_canon (hc.trans (parSteps_to_conv h₂)) e

theorem heads_conv {T₁ T₂ H₁ H₂ : Term} (h₁ : ParSteps T₁ H₁) (hc : Conv T₁ T₂)
    (h₂ : ParSteps T₂ H₂) : Conv H₁ H₂ :=
  (parSteps_to_conv h₁).symm.trans (hc.trans (parSteps_to_conv h₂))

/-- Convertible types have extensionally equal interpretations. -/
theorem KInterpLayer.det {T₁ T₂ : Term} {P₁ P₂ : Term → Prop}
    (h₁ : KInterpLayer l Below T₁ P₁) (h₂ : KInterpLayer l Below T₂ P₂) (hc : Conv T₁ T₂) :
    ∀ t, P₁ t ↔ P₂ t := by
  induction h₁ generalizing T₂ P₂ with
  | neutralTy hn hiff₁ =>
    intro t; cases h₂ with
    | neutralTy _ hiff₂ => exact (hiff₁ t).trans (hiff₂ t).symm
    | _ => exact (ne_clash hn hc ‹ParSteps T₂ _› rfl).elim
  | univ _ hc₁ hiff₁ =>
    intro t; cases h₂ with
    | univ _ hc₂ hiff₂ =>
      have hk := univ_inj (heads_conv hc₁ hc hc₂)
      subst hk; exact (hiff₁ t).trans (hiff₂ t).symm
    | neutralTy hn _ => exact (ne_clash hn hc.symm hc₁ rfl).elim
    | _ => exact (head_clash hc₁ hc ‹ParSteps T₂ _› rfl rfl (by intro h; cases h)).elim
  | empty hc₁ hiff₁ =>
    intro t; cases h₂ with
    | empty _ hiff₂ => exact (hiff₁ t).trans (hiff₂ t).symm
    | neutralTy hn _ => exact (ne_clash hn hc.symm hc₁ rfl).elim
    | _ => exact (head_clash hc₁ hc ‹ParSteps T₂ _› rfl rfl (by intro h; cases h)).elim
  | unit hc₁ hiff₁ =>
    intro t; cases h₂ with
    | unit _ hiff₂ => exact (hiff₁ t).trans (hiff₂ t).symm
    | neutralTy hn _ => exact (ne_clash hn hc.symm hc₁ rfl).elim
    | _ => exact (head_clash hc₁ hc ‹ParSteps T₂ _› rfl rfl (by intro h; cases h)).elim
  | eqTy hc₁ _ _ _ hiff₁ =>
    intro t; cases h₂ with
    | eqTy hc₂ _ _ _ hiff₂ =>
      obtain ⟨_, hx, hy⟩ := eqTy_inj (heads_conv hc₁ hc hc₂)
      exact (hiff₁ t).trans (Iff.trans ⟨semEq_conv hx hy, semEq_conv hx.symm hy.symm⟩ (hiff₂ t).symm)
    | neutralTy hn _ => exact (ne_clash hn hc.symm hc₁ rfl).elim
    | _ => exact (head_clash hc₁ hc ‹ParSteps T₂ _› rfl rfl (by intro h; cases h)).elim
  | box hc₁ hn₁ _ hiff₁ ihP =>
    intro t; cases h₂ with
    | box hc₂ hn₂ hP₂ hiff₂ =>
      obtain ⟨hP, hPa⟩ := box_inj (heads_conv hc₁ hc hc₂)
      subst hP
      have := isNf_conv_eq hn₁ hn₂ hPa; subst this
      have hPP := ihP hP₂ (Conv.refl _)
      exact (hiff₁ t).trans (Iff.trans
        ⟨semBox_conv _ (Conv.refl _) (fun a => (hPP a).mp),
         semBox_conv _ (Conv.refl _) (fun a => (hPP a).mpr)⟩ (hiff₂ t).symm)
    | neutralTy hn _ => exact (ne_clash hn hc.symm hc₁ rfl).elim
    | _ => exact (head_clash hc₁ hc ‹ParSteps T₂ _› rfl rfl (by intro h; cases h)).elim
  | nuBox hc₁ hn₁ _ hiff₁ ihP =>
    intro t; cases h₂ with
    | nuBox hc₂ hn₂ hP₂ hiff₂ =>
      obtain ⟨hP, hPa⟩ := nuBox_inj (heads_conv hc₁ hc hc₂)
      subst hP
      have := isNf_conv_eq hn₁ hn₂ hPa; subst this
      have hPP := ihP hP₂ (Conv.refl _)
      exact (hiff₁ t).trans (Iff.trans
        ⟨semNu_congr _ (fun a => (hPP a).mp), semNu_congr _ (fun a => (hPP a).mpr)⟩
        (hiff₂ t).symm)
    | neutralTy hn _ => exact (ne_clash hn hc.symm hc₁ rfl).elim
    | _ => exact (head_clash hc₁ hc ‹ParSteps T₂ _› rfl rfl (by intro h; cases h)).elim
  | ibox hc₁ hn₁ _ _ hiff₁ ihP =>
    intro t; cases h₂ with
    | ibox hc₂ hn₂ hP₂ _ hiff₂ =>
      obtain ⟨rfl, rfl, hPa, hi⟩ := ibox_inj (heads_conv hc₁ hc hc₂)
      have := isNf_conv_eq hn₁ hn₂ hPa; subst this
      have hPP := ihP hP₂ (Conv.refl _)
      exact (hiff₁ t).trans
        (Iff.trans ⟨fun h => semIBox_convP _ _ (Conv.refl _) (fun a => (hPP a).mp)
            (semIBox_conv _ _ _ _ hi h),
          fun h => semIBox_convP _ _ (Conv.refl _) (fun a => (hPP a).mpr)
            (semIBox_conv _ _ _ _ hi.symm h)⟩ (hiff₂ t).symm)
    | neutralTy hn _ => exact (ne_clash hn hc.symm hc₁ rfl).elim
    | _ => exact (head_clash hc₁ hc ‹ParSteps T₂ _› rfl rfl (by intro h; cases h)).elim
  | comp hc₁ _ hiff₁ ihA =>
    intro t; cases h₂ with
    | comp hc₂ hA₂ hiff₂ =>
      have hA := ihA hA₂ (comp_inj (heads_conv hc₁ hc hc₂))
      exact (hiff₁ t).trans (Iff.trans
        ⟨compOut_imp fun a => (hA a).mp, compOut_imp fun a => (hA a).mpr⟩ (hiff₂ t).symm)
    | neutralTy hn _ => exact (ne_clash hn hc.symm hc₁ rfl).elim
    | _ => exact (head_clash hc₁ hc ‹ParSteps T₂ _› rfl rfl (by intro h; cases h)).elim
  | sumTy hc₁ _ _ hiff₁ ihA ihB =>
    intro t; cases h₂ with
    | sumTy hc₂ hA₂ hB₂ hiff₂ =>
      obtain ⟨cA, cB⟩ := sumTy_inj (heads_conv hc₁ hc hc₂)
      have hA := ihA hA₂ cA; have hB := ihB hB₂ cB
      exact (hiff₁ t).trans (Iff.trans
        ⟨sumOut_imp cA cB (fun a => (hA a).mp) (fun a => (hB a).mp),
         sumOut_imp cA.symm cB.symm (fun a => (hA a).mpr) (fun a => (hB a).mpr)⟩ (hiff₂ t).symm)
    | neutralTy hn _ => exact (ne_clash hn hc.symm hc₁ rfl).elim
    | _ => exact (head_clash hc₁ hc ‹ParSteps T₂ _› rfl rfl (by intro h; cases h)).elim
  | pi hc₁ _ _ hiff₁ ihA ihB =>
    intro t; cases h₂ with
    | pi hc₂ hA₂ hB₂ hiff₂ =>
      obtain ⟨rfl, cA, cB⟩ := pi_inj (heads_conv hc₁ hc hc₂)
      have hA := fun ξ => ihA ξ (hA₂ ξ) (cA.rename ξ)
      have hB := fun ξ a ha₁ ha₂ =>
        ihB ξ a ha₁ (hB₂ ξ a ha₂) (Conv.subst0 (Conv.refl a) (cB.rename (liftRen ξ)))
      exact (hiff₁ t).trans (Iff.trans
        ⟨piOut_imp (fun ξ a h => (hA ξ a).mpr h)
            (fun ξ a t h => (hB ξ a ((hA ξ a).mpr h) h t).mp),
         piOut_imp (fun ξ a h => (hA ξ a).mp h)
            (fun ξ a t h => (hB ξ a h ((hA ξ a).mp h) t).mpr)⟩ (hiff₂ t).symm)
    | neutralTy hn _ => exact (ne_clash hn hc.symm hc₁ rfl).elim
    | _ => exact (head_clash hc₁ hc ‹ParSteps T₂ _› rfl rfl (by intro h; cases h)).elim
  | sigma hc₁ _ _ hiff₁ ihA ihB =>
    intro t; cases h₂ with
    | sigma hc₂ hA₂ hB₂ hiff₂ =>
      obtain ⟨rfl, cA, cB⟩ := sigma_inj (heads_conv hc₁ hc hc₂)
      have hA := fun ξ => ihA ξ (hA₂ ξ) (cA.rename ξ)
      have hB := fun ξ a ha₁ ha₂ =>
        ihB ξ a ha₁ (hB₂ ξ a ha₂) (Conv.subst0 (Conv.refl a) (cB.rename (liftRen ξ)))
      exact (hiff₁ t).trans (Iff.trans
        ⟨sigOut_imp cA cB (fun a h => (hA id a).mp h)
            (fun a b h => (hB id a h ((hA id a).mp h) b).mp),
         sigOut_imp cA.symm cB.symm (fun a h => (hA id a).mpr h)
            (fun a b h => (hB id a ((hA id a).mpr h) h b).mpr)⟩ (hiff₂ t).symm)
    | neutralTy hn _ => exact (ne_clash hn hc.symm hc₁ rfl).elim
    | _ => exact (head_clash hc₁ hc ‹ParSteps T₂ _› rfl rfl (by intro h; cases h)).elim
  | isect hc₁ _ _ hiff₁ ihA ihB =>
    intro t; cases h₂ with
    | isect hc₂ hA₂ hB₂ hiff₂ =>
      obtain ⟨cA, cB⟩ := isect_inj (heads_conv hc₁ hc hc₂)
      have hA := fun ξ => ihA ξ (hA₂ ξ) (cA.rename ξ)
      have hB := fun ξ a ha₁ ha₂ =>
        ihB ξ a ha₁ (hB₂ ξ a ha₂) (Conv.subst0 (Conv.refl a) (cB.rename (liftRen ξ)))
      exact (hiff₁ t).trans (Iff.trans
        ⟨isectOut_imp (fun ξ a h => (hA ξ a).mp h)
            (fun ξ a t h => (hB ξ a h ((hA ξ a).mp h) t).mp),
         isectOut_imp (fun ξ a h => (hA ξ a).mpr h)
            (fun ξ a t h => (hB ξ a ((hA ξ a).mpr h) h t).mpr)⟩ (hiff₂ t).symm)
    | neutralTy hn _ => exact (ne_clash hn hc.symm hc₁ rfl).elim
    | _ => exact (head_clash hc₁ hc ‹ParSteps T₂ _› rfl rfl (by intro h; cases h)).elim

end Layer

/-! ## Cumulativity -/

theorem kinterpLevel_mono {l₁ l₂ : Nat} (hle : l₁ ≤ l₂) {T : Term} {P : Term → Prop}
    (h : KInterpLevel l₁ T P) : KInterpLevel l₂ T P := by
  induction h with
  | neutralTy hn hiff => exact .neutralTy hn hiff
  | univ hlt hc hiff =>
    refine .univ (Nat.lt_of_lt_of_le hlt hle) hc fun A => (hiff A).trans
      ⟨fun ⟨Q, hQ⟩ => ⟨Q, kinterpBelow_iff.mpr
          ⟨Nat.lt_of_lt_of_le hlt hle, (kinterpBelow_iff.mp hQ).2⟩⟩,
       fun ⟨Q, hQ⟩ => ⟨Q, kinterpBelow_iff.mpr ⟨hlt, (kinterpBelow_iff.mp hQ).2⟩⟩⟩
  | empty hc hiff => exact .empty hc hiff
  | unit hc hiff => exact .unit hc hiff
  | eqTy hc wA wx wy hiff => exact .eqTy hc wA wx wy hiff
  | box hc hn _ hiff ihP => exact .box hc hn ihP hiff
  | nuBox hc hn _ hiff ihP => exact .nuBox hc hn ihP hiff
  | ibox hc hn _ wi hiff ihP => exact .ibox hc hn ihP wi hiff
  | comp hc _ hiff ihA => exact .comp hc ihA hiff
  | sumTy hc _ _ hiff ihA ihB => exact .sumTy hc ihA ihB hiff
  | pi hc _ _ hiff ihA ihB => exact .pi hc ihA ihB hiff
  | sigma hc _ _ hiff ihA ihB => exact .sigma hc ihA ihB hiff
  | isect hc _ _ hiff ihA ihB => exact .isect hc ihA ihB hiff

/-- Determinacy across universe levels. -/
theorem kinterpLevel_det {l₁ l₂ : Nat} {T₁ T₂ : Term} {P₁ P₂ : Term → Prop}
    (h₁ : KInterpLevel l₁ T₁ P₁) (h₂ : KInterpLevel l₂ T₂ P₂) (hc : Conv T₁ T₂) :
    ∀ t, P₁ t ↔ P₂ t :=
  KInterpLayer.det (kinterpLevel_mono (Nat.le_max_left l₁ l₂) h₁)
    (kinterpLevel_mono (Nat.le_max_right l₁ l₂) h₂) hc

/-! ## CR1 and CR3 -/

theorem rename_id' (t : Term) : rename id t = t := rename_id t

theorem rename_liftRen_id (t : Term) : rename (liftRen id) t = t :=
  (rename_ext t (fun i => by cases i <;> rfl)).trans (rename_id t)

theorem subst0_var0_lift (B : Term) : subst0 (.var 0) (rename (liftRen (· + 1)) B) = B := by
  have : subst0 (.var 0) (rename (liftRen (· + 1)) B) = psubst varSub B := by
    subst_comm i
    cases i <;> rfl
  rw [this, psubst_varSub]

/-- The interpreted type is weakly normalizing (`kinterpLevel_wn_type`), every element is weakly
normalizing (CR1), and every neutral is an element (CR3). -/
theorem kinterpLevel_props : ∀ (l : Nat) {T : Term} {P : Term → Prop}, KInterpLevel l T P →
    WN T ∧ (∀ t, P t → WN t) ∧ (∀ t, WNe t → P t) := by
  intro l
  induction l using Nat.strongRecOn with
  | _ l ihl =>
  intro T P h
  induction h with
  | neutralTy hn hiff => exact ⟨hn.wn, fun t h => ((hiff t).mp h).wn, fun t h => (hiff t).mpr h⟩
  | univ hlt hc hiff =>
    refine ⟨WN.back hc (wn_of_isNf rfl), fun A hA => ?_, fun A hA => ?_⟩
    · obtain ⟨Q, hQ⟩ := (hiff A).mp hA
      exact (ihl _ hlt (kinterpBelow_iff.mp hQ).2).1
    · exact (hiff A).mpr ⟨WNe, kinterpBelow_iff.mpr ⟨hlt, .neutralTy hA (fun _ => Iff.rfl)⟩⟩
  | empty hc hiff =>
    exact ⟨WN.back hc (wn_of_isNf rfl), fun t h => ((hiff t).mp h).wn, fun t h => (hiff t).mpr h⟩
  | unit hc hiff =>
    exact ⟨WN.back hc (wn_of_isNf rfl),
      fun t h => ((hiff t).mp h).elim WNe.wn (fun h => WN.back h (wn_of_isNf rfl)),
      fun t h => (hiff t).mpr (.inl h)⟩
  | eqTy hc wA wx wy hiff =>
    exact ⟨(wn_eqTy wA wx wy).back hc, fun t h => semEq_wn ((hiff t).mp h),
      fun t h => (hiff t).mpr (.inl h)⟩
  | box hc hn _ hiff ihP =>
    exact ⟨(wn_box ihP.1).back hc, fun t h => semBox_wn _ _ (fun h => ihP.2.1 _ h) ((hiff t).mp h),
      fun t h => (hiff t).mpr (semBox_ne _ _ _ h)⟩
  | nuBox hc hn _ hiff ihP =>
    exact ⟨(wn_nuBox ihP.1).back hc, fun t h => semNu_wn _ _ _ ((hiff t).mp h),
      fun t h => (hiff t).mpr (semNu_ne _ _ ihP.1 (fun h => ihP.2.2 _ h) h)⟩
  | ibox hc hn _ wi hiff ihP =>
    exact ⟨(wn_ibox ihP.1 wi).back hc, fun t h => semIBox_wn _ _ _ (fun h => ihP.2.1 _ h) ((hiff t).mp h),
      fun t h => (hiff t).mpr (semIBox_ne _ _ _ _ h)⟩
  | comp hc _ hiff ihA =>
    refine ⟨(wn_comp ihA.1).back hc, fun t h => ?_, fun t h => (hiff t).mpr (.inl h)⟩
    rcases (hiff t).mp h with h | ⟨v, hs, hv⟩
    · exact h.wn
    · exact (wn_ret (ihA.2.1 v hv)).back hs
  | sumTy hc _ _ hiff ihA ihB =>
    refine ⟨(wn_sumTy ihA.1 ihB.1).back hc, fun t h => ?_, fun t h => (hiff t).mpr (.inl h)⟩
    rcases (hiff t).mp h with h | ⟨A₀, B₀, a, hs, wA, wB, _, _, ha⟩ | ⟨A₀, B₀, a, hs, wA, wB, _, _, ha⟩
    · exact h.wn
    · exact (wn_inl wA wB (ihA.2.1 a ha)).back hs
    · exact (wn_inr wA wB (ihB.2.1 a ha)).back hs
  | @pi T q A B PA FB Out hc _ _ hiff ihA ihB =>
    have wA : WN A := rename_id' A ▸ (ihA id).1
    have wB : WN B := subst0_var0_lift B ▸ (ihB (· + 1) (.var 0) ((ihA _).2.2 _ (wne_var 0))).1
    exact ⟨(wn_pi wA wB).back hc, fun t h => ((hiff t).mp h).1,
      fun t h => (hiff t).mpr ⟨h.wn, fun ξ a ha =>
        (ihB ξ a ha).2.2 _ (wne_app (h.rename ξ) ((ihA ξ).2.1 a ha))⟩⟩
  | @sigma T q A B PA FB Out hc _ _ hiff ihA ihB =>
    have wA : WN A := rename_id' A ▸ (ihA id).1
    have wB : WN B := subst0_var0_lift B ▸ (ihB (· + 1) (.var 0) ((ihA _).2.2 _ (wne_var 0))).1
    refine ⟨(wn_sigma wA wB).back hc, fun t h => ?_, fun t h => (hiff t).mpr (.inl h)⟩
    rcases (hiff t).mp h with h | ⟨A₀, B₀, a, b, hs, wA₀, wB₀, _, _, ha, hb⟩
    · exact h.wn
    · exact (wn_pair wA₀ wB₀ ((ihA id).2.1 a ha) ((ihB id a ha).2.1 b hb)).back hs
  | @isect T A B PA FB Out hc _ _ hiff ihA ihB =>
    have wA : WN A := rename_id' A ▸ (ihA id).1
    have wB : WN B := subst0_var0_lift B ▸ (ihB (· + 1) (.var 0) ((ihA _).2.2 _ (wne_var 0))).1
    exact ⟨(wn_isect wA wB).back hc, fun t h => ((hiff t).mp h).1,
      fun t h => (hiff t).mpr ⟨h.wn, fun ξ =>
        have hb := (ihA ξ).2.2 _ (wne_isectBase (h.rename ξ))
        ⟨hb, (ihB ξ _ hb).2.2 _ (wne_isectFiber (h.rename ξ))⟩⟩⟩

/-- The interpreted type is weakly normalizing. -/
theorem kinterpLevel_wn_type {l : Nat} {T : Term} {P : Term → Prop} (h : KInterpLevel l T P) :
    WN T := (kinterpLevel_props l h).1

/-- CR1: every element of an interpretation is weakly normalizing. -/
theorem kinterpLevel_wn {l : Nat} {T : Term} {P : Term → Prop} (h : KInterpLevel l T P)
    {t : Term} (ht : P t) : WN t := (kinterpLevel_props l h).2.1 t ht

/-- CR3: every neutral belongs to every interpretation. -/
theorem kinterpLevel_ne {l : Nat} {T : Term} {P : Term → Prop} (h : KInterpLevel l T P)
    {t : Term} (ht : WNe t) : P t := (kinterpLevel_props l h).2.2 t ht

/-! ## CR2 -/

/-- CR2: interpretations are closed under backward reduction of the element. -/
theorem kinterpLevel_back {l : Nat} {T : Term} {P : Term → Prop} (h : KInterpLevel l T P) :
    ∀ {t t' : Term}, ParSteps t t' → P t' → P t := by
  induction h with
  | neutralTy hn hiff => intro t t' hs ht; exact (hiff t).mpr (((hiff t').mp ht).back hs)
  | univ hlt hc hiff =>
    intro t t' hs ht
    obtain ⟨Q, hQ⟩ := (hiff t').mp ht
    exact (hiff t).mpr ⟨Q, kinterpBelow_iff.mpr ⟨hlt, (kinterpBelow_iff.mp hQ).2.back hs⟩⟩
  | empty hc hiff => intro t t' hs ht; exact (hiff t).mpr (((hiff t').mp ht).back hs)
  | unit hc hiff =>
    intro t t' hs ht
    exact (hiff t).mpr (((hiff t').mp ht).elim (fun h => .inl (h.back hs)) (fun h => .inr (hs.trans h)))
  | eqTy hc wA wx wy hiff => intro t t' hs ht; exact (hiff t).mpr (semEq_back hs ((hiff t').mp ht))
  | box hc hn _ hiff _ =>
    intro t t' hs ht; exact (hiff t).mpr (semBox_back _ _ _ hs ((hiff t').mp ht))
  | nuBox hc hn _ hiff ihP =>
    intro t t' hs ht; exact (hiff t).mpr (semNu_back _ _ (fun hs h => ihP hs h) hs ((hiff t').mp ht))
  | ibox hc hn _ wi hiff _ =>
    intro t t' hs ht; exact (hiff t).mpr (semIBox_back _ _ _ _ hs ((hiff t').mp ht))
  | comp hc _ hiff _ =>
    intro t t' hs ht
    rcases (hiff t').mp ht with h | ⟨v, hv, r⟩
    · exact (hiff t).mpr (.inl (h.back hs))
    · exact (hiff t).mpr (.inr ⟨v, hs.trans hv, r⟩)
  | sumTy hc _ _ hiff _ _ =>
    intro t t' hs ht
    rcases (hiff t').mp ht with h | ⟨A₀, B₀, a, hv, r⟩ | ⟨A₀, B₀, a, hv, r⟩
    · exact (hiff t).mpr (.inl (h.back hs))
    · exact (hiff t).mpr (.inr (.inl ⟨A₀, B₀, a, hs.trans hv, r⟩))
    · exact (hiff t).mpr (.inr (.inr ⟨A₀, B₀, a, hs.trans hv, r⟩))
  | pi hc _ _ hiff _ ihB =>
    intro t t' hs ht
    have h := (hiff t').mp ht
    exact (hiff t).mpr ⟨h.1.back hs, fun ξ a ha => ihB ξ a ha
      (parSteps_map (f := fun x => .app _ x a) (fun hp => ParRed.appCong hp (.refl _))
        (parSteps_rename ξ hs)) (h.2 ξ a ha)⟩
  | sigma hc _ _ hiff _ _ =>
    intro t t' hs ht
    rcases (hiff t').mp ht with h | ⟨A₀, B₀, a, b, hv, r⟩
    · exact (hiff t).mpr (.inl (h.back hs))
    · exact (hiff t).mpr (.inr ⟨A₀, B₀, a, b, hs.trans hv, r⟩)
  | @isect T A B PA FB Out hc _ hB hiff ihA ihB =>
    intro t t' hs ht
    have h := (hiff t').mp ht
    refine (hiff t).mpr ⟨h.1.back hs, fun ξ => ?_⟩
    have sb : ParSteps (.isectBase (rename ξ t)) (.isectBase (rename ξ t')) :=
      parSteps_map (f := fun x => .isectBase x) ParRed.isectBaseCong (parSteps_rename ξ hs)
    have sf : ParSteps (.isectFiber (rename ξ t)) (.isectFiber (rename ξ t')) :=
      parSteps_map (f := fun x => .isectFiber x) ParRed.isectFiberCong (parSteps_rename ξ hs)
    have ha := ihA ξ sb (h.2 ξ).1
    have hd := KInterpLayer.det (hB ξ _ ha) (hB ξ _ (h.2 ξ).1)
      (Conv.subst0 (parSteps_to_conv sb) (Conv.refl _))
    exact ⟨ha, ihB ξ _ ha sf ((hd _).mpr (h.2 ξ).2)⟩

/-! ## CR4 -/

/-- CR4: interpretations are stable under renaming. -/
theorem kinterpLevel_rename : ∀ (l : Nat) {T : Term} {P : Term → Prop}, KInterpLevel l T P →
    ∀ ξ : Nat → Nat, ∃ P', KInterpLevel l (rename ξ T) P' ∧ ∀ t, P t → P' (rename ξ t) := by
  intro l
  induction l using Nat.strongRecOn with
  | _ l ihl =>
  intro T P h
  induction h with
  | neutralTy hn hiff =>
    intro ξ
    exact ⟨WNe, .neutralTy (hn.rename ξ) (fun _ => Iff.rfl), fun t h => ((hiff t).mp h).rename ξ⟩
  | @univ T k Out hlt hc hiff =>
    intro ξ
    refine ⟨fun A => ∃ Q, KInterpBelow l k A Q, .univ hlt (parSteps_rename ξ hc) (fun _ => Iff.rfl),
      fun A hA => ?_⟩
    obtain ⟨Q, hQ⟩ := (hiff A).mp hA
    obtain ⟨Q', hQ', _⟩ := ihl _ hlt (kinterpBelow_iff.mp hQ).2 ξ
    exact ⟨Q', kinterpBelow_iff.mpr ⟨hlt, hQ'⟩⟩
  | empty hc hiff =>
    intro ξ
    exact ⟨WNe, .empty (parSteps_rename ξ hc) (fun _ => Iff.rfl),
      fun t h => ((hiff t).mp h).rename ξ⟩
  | unit hc hiff =>
    intro ξ
    exact ⟨_, .unit (parSteps_rename ξ hc) (fun _ => Iff.rfl), fun t h =>
      ((hiff t).mp h).elim (fun h => .inl (h.rename ξ)) (fun h => .inr (parSteps_rename ξ h))⟩
  | eqTy hc wA wx wy hiff =>
    intro ξ
    exact ⟨_, .eqTy (parSteps_rename ξ hc) (wA.rename ξ) (wx.rename ξ) (wy.rename ξ)
      (fun _ => Iff.rfl), fun t h => semEq_rename ξ ((hiff t).mp h)⟩
  | box hc hn _ hiff ihP =>
    intro ξ
    obtain ⟨PPa', hP', himp⟩ := ihP ξ
    exact ⟨_, .box (parSteps_rename ξ hc) (isNf_rename ξ hn) hP' (fun _ => Iff.rfl),
      fun t h => semBox_rename _ _ ξ himp ((hiff t).mp h)⟩
  | nuBox hc hn _ hiff ihP =>
    intro ξ
    obtain ⟨PPa', hP', himp⟩ := ihP ξ
    exact ⟨_, .nuBox (parSteps_rename ξ hc) (isNf_rename ξ hn) hP' (fun _ => Iff.rfl),
      fun t h => semNu_rename _ _ ξ himp ((hiff t).mp h)⟩
  | ibox hc hn _ wi hiff ihP =>
    intro ξ
    obtain ⟨PPa', hP', himp⟩ := ihP ξ
    exact ⟨_, .ibox (parSteps_rename ξ hc) (isNf_rename ξ hn) hP' (wi.rename ξ) (fun _ => Iff.rfl),
      fun t h => semIBox_rename _ _ _ ξ himp ((hiff t).mp h)⟩
  | comp hc _ hiff ihA =>
    intro ξ
    obtain ⟨PA', hA', himp⟩ := ihA ξ
    refine ⟨CompOut PA', .comp (parSteps_rename ξ hc) hA' (fun _ => Iff.rfl), fun t h => ?_⟩
    rcases (hiff t).mp h with h | ⟨v, hs, hv⟩
    · exact .inl (h.rename ξ)
    · exact .inr ⟨_, parSteps_rename ξ hs, himp v hv⟩
  | sumTy hc _ _ hiff ihA ihB =>
    intro ξ
    obtain ⟨PA', hA', himpA⟩ := ihA ξ
    obtain ⟨PB', hB', himpB⟩ := ihB ξ
    refine ⟨_, .sumTy (parSteps_rename ξ hc) hA' hB' (fun _ => Iff.rfl), fun t h => ?_⟩
    rcases (hiff t).mp h with h | ⟨A₀, B₀, a, hs, wA, wB, c₁, c₂, ha⟩ | ⟨A₀, B₀, a, hs, wA, wB, c₁, c₂, ha⟩
    · exact .inl (h.rename ξ)
    · exact .inr (.inl ⟨_, _, _, parSteps_rename ξ hs, wA.rename ξ, wB.rename ξ, c₁.rename ξ,
        c₂.rename ξ, himpA a ha⟩)
    · exact .inr (.inr ⟨_, _, _, parSteps_rename ξ hs, wA.rename ξ, wB.rename ξ, c₁.rename ξ,
        c₂.rename ξ, himpB a ha⟩)
  | @pi T q A B PA FB Out hc hA hB hiff _ _ =>
    intro ξ
    refine ⟨PiOut q (fun ξ' => PA (fun i => ξ' (ξ i))) (fun ξ' => FB (fun i => ξ' (ξ i))),
      .pi (parSteps_rename ξ hc) (fun ξ' => ?_) (fun ξ' a ha => ?_) (fun _ => Iff.rfl),
      fun t h => ?_⟩
    · rw [rename_rename]; exact hA _
    · rw [rename_rename, liftRen_comp]; exact hB _ a ha
    · have h := (hiff t).mp h
      refine ⟨h.1.rename ξ, fun ξ' a ha => ?_⟩
      rw [rename_rename]; exact h.2 _ a ha
  | @isect T A B PA FB Out hc hA hB hiff _ _ =>
    intro ξ
    refine ⟨IsectOut (fun ξ' => PA (fun i => ξ' (ξ i))) (fun ξ' => FB (fun i => ξ' (ξ i))),
      .isect (parSteps_rename ξ hc) (fun ξ' => ?_) (fun ξ' a ha => ?_) (fun _ => Iff.rfl),
      fun t h => ?_⟩
    · rw [rename_rename]; exact hA _
    · rw [rename_rename, liftRen_comp]; exact hB _ a ha
    · have h := (hiff t).mp h
      refine ⟨h.1.rename ξ, fun ξ' => ?_⟩
      rw [rename_rename]; exact h.2 _
  | @sigma T q A B PA FB Out hc hA hB hiff ihA ihB =>
    intro ξ
    refine ⟨SigOut q (rename ξ A) (rename (liftRen ξ) B) (PA ξ) (FB ξ),
      .sigma (PA := fun ξ' => PA (fun i => ξ' (ξ i))) (FB := fun ξ' => FB (fun i => ξ' (ξ i)))
        (parSteps_rename ξ hc) (fun ξ' => ?_) (fun ξ' a ha => ?_) (fun _ => Iff.rfl),
      fun t h => ?_⟩
    · rw [rename_rename]; exact hA _
    · rw [rename_rename, liftRen_comp]; exact hB _ a ha
    · rcases (hiff t).mp h with h | ⟨A₀, B₀, a, b, hs, wA, wB, c₁, c₂, ha, hb⟩
      · exact .inl (h.rename ξ)
      · obtain ⟨PA', hA', himpA⟩ := ihA id ξ
        rw [rename_id'] at hA'
        have ha' : PA ξ (rename ξ a) := (KInterpLayer.det hA' (hA ξ) (Conv.refl _) _).mp (himpA a ha)
        obtain ⟨PB', hB', himpB⟩ := ihB id a ha ξ
        rw [rename_liftRen_id, rename_subst0_comm] at hB'
        have hb' : FB ξ (rename ξ a) (rename ξ b) :=
          (KInterpLayer.det hB' (hB ξ _ ha') (Conv.refl _) _).mp (himpB b hb)
        exact .inr ⟨_, _, _, _, parSteps_rename ξ hs, wA.rename ξ, wB.rename _, c₁.rename ξ,
          c₂.rename _, ha', hb'⟩

end DisplayedSelf.Core.OpenNorm
