/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.IBox

/-!
# Fundamental lemma, part 1: environments, type formers, and introduction/elimination forms
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

/-- The fundamental property of `t : A` in context `Γ`: under every semantic environment `ρ`,
`psubst ρ t` is an element of the interpretation of `psubst ρ A`. -/
def Fund (Γ : Ctx) (t A : Term) : Prop :=
  ∀ ρ, KSemEnv Γ ρ → ∃ l, Canon l (psubst ρ A) (psubst ρ t)

theorem canon_lvl {l₁ l₂ : Nat} {T t : Term} {P : Term → Prop} (h : KInterpLevel l₁ T P)
    (c : Canon l₂ T t) : P t :=
  let ⟨_, hQ, ht⟩ := c; (kinterpLevel_det hQ h (Conv.refl _) t).mp ht

theorem canon_to {m l : Nat} {T t : Term} (h : ∃ P, KInterpLevel m T P) (c : Canon l T t) :
    Canon m T t :=
  let ⟨P, hP⟩ := h; ⟨P, hP, canon_lvl hP c⟩

theorem canon_mono {l m : Nat} (hle : l ≤ m) {T t : Term} (c : Canon l T t) : Canon m T t :=
  let ⟨P, hP, ht⟩ := c; ⟨P, kinterpLevel_mono hle hP, ht⟩

theorem ex_mono {l m : Nat} (hle : l ≤ m) {T : Term} (h : ∃ P, KInterpLevel l T P) :
    ∃ P, KInterpLevel m T P :=
  let ⟨P, hP⟩ := h; ⟨P, kinterpLevel_mono hle hP⟩

theorem le_uMax_left (l₁ l₂ : Nat) : l₁ ≤ uMax l₁ l₂ := Nat.le_max_left l₁ l₂
theorem le_uMax_right (l₁ l₂ : Nat) : l₂ ≤ uMax l₁ l₂ := Nat.le_max_right l₁ l₂

theorem ih_ty {Γ : Ctx} {A : Term} {l : Nat} {ρ : Nat → Term} (h : Fund Γ A (.univ l))
    (hρ : KSemEnv Γ ρ) : ∃ Q, KInterpLevel l (psubst ρ A) Q :=
  let ⟨_, _, hP, ha⟩ := h ρ hρ
  semTy_univ_elim (A := psubst ρ A) ⟨_, hP⟩ ha

theorem ih_canon {Γ : Ctx} {t A : Term} {l : Nat} {ρ : Nat → Term} (h : Fund Γ t A)
    (hρ : KSemEnv Γ ρ) (hT : ∃ P, KInterpLevel l (psubst ρ A) P) : Canon l (psubst ρ A) (psubst ρ t) :=
  let ⟨_, c⟩ := h ρ hρ; canon_to hT c

theorem env_ext' {Γ : Ctx} {ρ : Nat → Term} {A a : Term} {ξ : Nat → Nat} {m : Nat}
    (hρ : KSemEnv Γ ρ) (ha : Canon m (rename ξ (psubst ρ A)) a) :
    KSemEnv (A :: Γ) (consSub a (fun i => rename ξ (ρ i))) :=
  let ⟨_, hP, hpa⟩ := ha; kSemEnv_ext hρ ξ ⟨m, hP⟩ hpa

theorem env_cons' {Γ : Ctx} {ρ : Nat → Term} {A a : Term} {m : Nat}
    (hρ : KSemEnv Γ ρ) (ha : Canon m (psubst ρ A) a) : KSemEnv (A :: Γ) (consSub a ρ) :=
  let ⟨_, hP, hpa⟩ := ha; kSemEnv_cons hρ ⟨m, hP⟩ hpa

theorem env_lift' {Γ : Ctx} {ρ : Nat → Term} {A : Term} {m : Nat}
    (hρ : KSemEnv Γ ρ) (h : ∃ P, KInterpLevel m (psubst ρ A) P) : KSemEnv (A :: Γ) (liftSub ρ) :=
  let ⟨_, hP⟩ := h; kSemEnv_lift hρ ⟨m, hP⟩

theorem body_inst (ξ : Nat → Nat) (ρ : Nat → Term) (a t : Term) :
    psubst (consSub a (fun i => rename ξ (ρ i))) t = psubst (kσ ξ a) (psubst (liftSub ρ) t) :=
  (psubst_cons_ren ξ ρ a t).trans (subst0_ren ξ a _)

theorem canon_univ_of {k : Nat} {A : Term} (h : ∃ Q, KInterpLevel k A Q) :
    ∃ l, Canon l (.univ k) A :=
  let ⟨_, hQ⟩ := h; let ⟨P, ⟨l, hl⟩, hp⟩ := semTy_univ_intro hQ; ⟨l, P, hl, hp⟩

/-! ## Type formers -/

theorem ex_pi_ih {Γ : Ctx} {ρ : Nat → Term} {q : Grade} {A B : Term} {l₁ l₂ : Nat}
    (hρ : KSemEnv Γ ρ) (hA : Fund Γ A (.univ l₁)) (hB : Fund (A :: Γ) B (.univ l₂)) :
    ∃ Q, KInterpLevel (uMax l₁ l₂) (.pi q (psubst ρ A) (psubst (liftSub ρ) B)) Q := by
  have hA' := ex_mono (le_uMax_left l₁ l₂) (ih_ty hA hρ)
  refine ⟨_, kinterp_pi_intro (fun ξ => ex_rename hA' ξ) (fun ξ a ha => ?_)⟩
  obtain ⟨Q, hQ⟩ := ih_ty hB (env_ext' hρ ha)
  rw [body_inst, ← subst0_ren] at hQ
  exact ⟨Q, kinterpLevel_mono (le_uMax_right l₁ l₂) hQ⟩

theorem ex_sigma_ih {Γ : Ctx} {ρ : Nat → Term} {q : Grade} {A B : Term} {l₁ l₂ : Nat}
    (hρ : KSemEnv Γ ρ) (hA : Fund Γ A (.univ l₁)) (hB : Fund (A :: Γ) B (.univ l₂)) :
    ∃ Q, KInterpLevel (uMax l₁ l₂) (.sigma q (psubst ρ A) (psubst (liftSub ρ) B)) Q := by
  have hA' := ex_mono (le_uMax_left l₁ l₂) (ih_ty hA hρ)
  refine ⟨_, kinterp_sigma_intro (fun ξ => ex_rename hA' ξ) (fun ξ a ha => ?_)⟩
  obtain ⟨Q, hQ⟩ := ih_ty hB (env_ext' hρ ha)
  rw [body_inst, ← subst0_ren] at hQ
  exact ⟨Q, kinterpLevel_mono (le_uMax_right l₁ l₂) hQ⟩

theorem ex_isect_ih {Γ : Ctx} {ρ : Nat → Term} {A B : Term} {l₁ l₂ : Nat}
    (hρ : KSemEnv Γ ρ) (hA : Fund Γ A (.univ l₁)) (hB : Fund (A :: Γ) B (.univ l₂)) :
    ∃ Q, KInterpLevel (uMax l₁ l₂) (.isect (psubst ρ A) (psubst (liftSub ρ) B)) Q := by
  have hA' := ex_mono (le_uMax_left l₁ l₂) (ih_ty hA hρ)
  refine ⟨_, kinterp_isect_intro (fun ξ => ex_rename hA' ξ) (fun ξ a ha => ?_)⟩
  obtain ⟨Q, hQ⟩ := ih_ty hB (env_ext' hρ ha)
  rw [body_inst, ← subst0_ren] at hQ
  exact ⟨Q, kinterpLevel_mono (le_uMax_right l₁ l₂) hQ⟩

theorem fund_var {Γ : Ctx} {i : Nat} {A₀ : Term} (hlk : lookupCtx Γ i = some A₀) :
    Fund Γ (.var i) (rename (· + (i + 1)) A₀) :=
  fun _ hρ => let ⟨_, ⟨l, hP⟩, hi⟩ := hρ i A₀ hlk; ⟨l, _, hP, hi⟩

theorem fund_univ (Γ : Ctx) (l : Nat) : Fund Γ (.univ l) (.univ (l + 1)) :=
  fun _ _ => canon_univ_of ⟨_, .univ (k := l) (Out := fun A => ∃ Q, KInterpBelow (l + 1) l A Q)
    (Nat.lt_succ_self l) (.refl _) (fun _ => Iff.rfl)⟩

theorem fund_pi {Γ : Ctx} {q : Grade} {A B : Term} {l₁ l₂ : Nat}
    (hA : Fund Γ A (.univ l₁)) (hB : Fund (A :: Γ) B (.univ l₂)) :
    Fund Γ (.pi q A B) (.univ (uMax l₁ l₂)) :=
  fun _ hρ => canon_univ_of (ex_pi_ih hρ hA hB)

theorem fund_sigma {Γ : Ctx} {q : Grade} {A B : Term} {l₁ l₂ : Nat}
    (hA : Fund Γ A (.univ l₁)) (hB : Fund (A :: Γ) B (.univ l₂)) :
    Fund Γ (.sigma q A B) (.univ (uMax l₁ l₂)) :=
  fun _ hρ => canon_univ_of (ex_sigma_ih hρ hA hB)

theorem fund_isect {Γ : Ctx} {A B : Term} {l₁ l₂ : Nat}
    (hA : Fund Γ A (.univ l₁)) (hB : Fund (A :: Γ) B (.univ l₂)) :
    Fund Γ (.isect A B) (.univ (uMax l₁ l₂)) :=
  fun _ hρ => canon_univ_of (ex_isect_ih hρ hA hB)

theorem fund_eqTy {Γ : Ctx} {A x y : Term} {l : Nat}
    (hA : Fund Γ A (.univ l)) (hx : Fund Γ x A) (hy : Fund Γ y A) :
    Fund Γ (.eqTy A x y) (.univ l) := fun _ hρ =>
  let hT := ih_ty hA hρ
  canon_univ_of (eqTy_ex (ex_wn hT) (ih_canon hx hρ hT).wn (ih_canon hy hρ hT).wn)

theorem fund_empty (Γ : Ctx) : Fund Γ .empty (.univ 0) :=
  fun _ _ => canon_univ_of ⟨_, .empty (.refl _) (fun _ => Iff.rfl)⟩

theorem fund_unitTy (Γ : Ctx) : Fund Γ .unitTy (.univ 0) :=
  fun _ _ => canon_univ_of ⟨_, .unit (.refl _) (fun _ => Iff.rfl)⟩

theorem fund_star (Γ : Ctx) : Fund Γ .star .unitTy := fun _ _ =>
  ⟨0, _, .unit (.refl _) (fun _ => Iff.rfl), .inr (.refl _)⟩

theorem fund_sumTy {Γ : Ctx} {A B : Term} {l₁ l₂ : Nat}
    (hA : Fund Γ A (.univ l₁)) (hB : Fund Γ B (.univ l₂)) :
    Fund Γ (.sumTy A B) (.univ (uMax l₁ l₂)) := fun _ hρ =>
  let ⟨_, hPA⟩ := ex_mono (le_uMax_left l₁ l₂) (ih_ty hA hρ)
  let ⟨_, hPB⟩ := ex_mono (le_uMax_right l₁ l₂) (ih_ty hB hρ)
  canon_univ_of ⟨_, .sumTy (.refl _) hPA hPB (fun _ => Iff.rfl)⟩

theorem fund_comp {Γ : Ctx} {A : Term} {l : Nat} (hA : Fund Γ A (.univ l)) :
    Fund Γ (.comp A) (.univ l) := fun _ hρ =>
  let ⟨_, hPA⟩ := ih_ty hA hρ
  canon_univ_of ⟨_, .comp (.refl _) hPA (fun _ => Iff.rfl)⟩

theorem fund_box {Γ : Ctx} {P : PPolyDesc} {Pa : Term} {l : Nat} (hPa : Fund Γ Pa (.univ l)) :
    Fund Γ (.box P Pa) (.univ l) := fun _ hρ =>
  let ⟨_, hP⟩ := ih_ty hPa hρ
  canon_univ_of ⟨_, kinterp_box_gen l P hP⟩

theorem kinterp_nuBox_gen (l : Nat) (P : PPolyDesc) {Pa : Term} {PPa : Term → Prop}
    (hPa : KInterpLevel l Pa PPa) : ∃ Q, KInterpLevel l (.nuBox P Pa) Q := by
  obtain ⟨Pn, sP, hn⟩ := kinterpLevel_wn_type hPa
  exact ⟨_, KInterpLayer.back (parSteps_map (f := fun x => .nuBox P x) ParRed.nuBox sP)
    (kinterp_nuBox l P hn (KInterpLayer.fwd hPa sP))⟩

theorem fund_nuBox {Γ : Ctx} {P : PPolyDesc} {Pa : Term} {l : Nat} (hPa : Fund Γ Pa (.univ l)) :
    Fund Γ (.nuBox P Pa) (.univ l) := fun _ hρ =>
  let ⟨_, hP⟩ := ih_ty hPa hρ
  canon_univ_of (kinterp_nuBox_gen l P hP)

end DisplayedSelf.Core.OpenNorm
