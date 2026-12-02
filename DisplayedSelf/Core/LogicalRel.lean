/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.FunctorialBox

/-!
# Cumulative Operational Reducibility & `allPoly` Semantic Soundness (`DisplayedSelf.Core.LogicalRel`)

This module constructs the unified, strictly positive, choice-free Tait–Girard operational
reducibility model for the Graded Dependent Calculus (`λ_GDS`) across the entire countable
cumulative universe hierarchy `U_l` (`l : Nat`), together with semantic soundness of the
syntactic predicate lifting `allPoly` and dependent lifting action `liftAllPoly` used by
primitive dependent `indBox` elimination:

* **Base operational predicates**: `PredStepClosed`, `SemEq`, `SemPoly`, `SemBoxAt`, `SemBox`.
* **Unified cumulative universe layer**: a single strictly positive `InterpLayer Φ l Below`
  iterated structurally over `l : Nat` via `InterpBelow` and `InterpLevel`, giving `SemType`,
  extensional determinacy (`interpLayer_det`, `semType_det`), cumulativity (`interpLevel_mono`),
  operational backward closure (`interpLevel_pred_step`), and choice-free family packaging
  (`mkFamilyLevel`).
* **Dependent polynomial lifting soundness**: `interpLevel_allPoly_ex` and `semPoly_liftAllPoly`.
-/

namespace DisplayedSelf.Core.Consistency

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Functorial.Dilemma (PolyDesc)
private theorem parSteps_var_inv {k : Nat} {u : Term} (h : ParSteps (.var k) u) : u = .var k := by
  generalize heq : Term.var k = t at h
  induction h with
  | refl _ => subst heq; rfl
  | step hp _ ih => subst heq; cases hp; exact ih rfl

private theorem conv_var_inj {k₁ k₂ : Nat} (hc : Conv (.var k₁) (.var k₂)) : k₁ = k₂ := by
  obtain ⟨u, hs₁, hs₂⟩ := conv_confluence hc
  have h1 := parSteps_var_inv hs₁; have h2 := parSteps_var_inv hs₂
  rw [h1] at h2; injection h2

theorem conv_var_ne_typeHead {k : Nat} {T : Term} {tag : TypeHeadTag}
    (hc : Conv (.var k) T) (htag : typeHead? T = some tag) : False := by
  obtain ⟨u, hs₁, hs₂⟩ := conv_confluence hc
  have h1 := parSteps_var_inv hs₁; have h2 := parSteps_preserves_typeHead hs₂ htag
  rw [h1] at h2; cases h2

theorem psubst_consSub_eq_subst0 (σ : Nat → Term) (a B : Term) :
    psubst (consSub a σ) B = subst0 a (psubst (liftSub σ) B) := by
  dsimp only [subst0]; rw [psubst_psubst]; apply psubst_ext; intro i
  cases i with
  | zero => rfl
  | succ j => dsimp only [consSub, liftSub]; exact (subst0_rename_one a (σ j)).symm

theorem psubst_consSub2_eq_subst2 (σ : Nat → Term) (a b body : Term) :
    psubst (consSub b (consSub a σ)) body = subst2 a b (psubst (liftSub (liftSub σ)) body) := by
  dsimp only [subst2]; rw [psubst_psubst]; apply psubst_ext; intro i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ j =>
      dsimp only [consSub, liftSub]; rw [rename_rename, psubst_rename]
      exact ((psubst_ext (σ j) (fun _ => rfl)).trans (psubst_varSub (σ j))).symm

theorem psubst_pairMotive (σ : Nat → Term) (q : Grade) (Dom Cod C a b : Term) :
    psubst (consSub b (consSub a σ)) (pairMotive q Dom Cod C) =
      subst0 (.pair q (psubst σ Dom) (psubst (liftSub σ) Cod) a b) (psubst (liftSub σ) C) := by
  dsimp only [pairMotive, subst0]; rw [psubst_psubst, psubst_psubst]; apply psubst_ext; intro i
  cases i with
  | zero =>
    dsimp only [consSub, liftSub, psubst]
    have hDom : psubst (consSub b (consSub a σ)) (rename (· + 2) Dom) = psubst σ Dom := by
      rw [psubst_rename]; exact psubst_ext Dom (fun _ => rfl)
    have hCod : psubst (liftSub (consSub b (consSub a σ))) (rename (liftRen (· + 2)) Cod) =
        psubst (liftSub σ) Cod := by
      rw [psubst_rename]; exact psubst_ext Cod (fun | 0 => rfl | _ + 1 => rfl)
    rw [hDom, hCod]
  | succ j =>
    dsimp only [consSub, liftSub, psubst]; rw [psubst_rename]
    exact ((psubst_ext (σ j) (fun _ => rfl)).trans (psubst_varSub (σ j))).symm

theorem psubst_inlMotive (σ : Nat → Term) (A B C a : Term) :
    psubst (consSub a σ) (inlMotive A B C) =
      subst0 (.inl (psubst σ A) (psubst σ B) a) (psubst (liftSub σ) C) := by
  dsimp only [inlMotive, subst0]; rw [psubst_psubst, psubst_psubst]; apply psubst_ext; intro i
  cases i with
  | zero =>
    dsimp only [consSub, liftSub, psubst]
    have hA : psubst (consSub a σ) (rename (· + 1) A) = psubst σ A := by
      rw [psubst_rename]; exact psubst_ext A (fun _ => rfl)
    have hB : psubst (consSub a σ) (rename (· + 1) B) = psubst σ B := by
      rw [psubst_rename]; exact psubst_ext B (fun _ => rfl)
    rw [hA, hB]
  | succ j =>
    dsimp only [consSub, liftSub, psubst]; rw [psubst_rename]
    exact ((psubst_ext (σ j) (fun _ => rfl)).trans (psubst_varSub (σ j))).symm

theorem psubst_inrMotive (σ : Nat → Term) (A B C b : Term) :
    psubst (consSub b σ) (inrMotive A B C) =
      subst0 (.inr (psubst σ A) (psubst σ B) b) (psubst (liftSub σ) C) := by
  dsimp only [inrMotive, subst0]; rw [psubst_psubst, psubst_psubst]; apply psubst_ext; intro i
  cases i with
  | zero =>
    dsimp only [consSub, liftSub, psubst]
    have hA : psubst (consSub b σ) (rename (· + 1) A) = psubst σ A := by
      rw [psubst_rename]; exact psubst_ext A (fun _ => rfl)
    have hB : psubst (consSub b σ) (rename (· + 1) B) = psubst σ B := by
      rw [psubst_rename]; exact psubst_ext B (fun _ => rfl)
    rw [hA, hB]
  | succ j =>
    dsimp only [consSub, liftSub, psubst]; rw [psubst_rename]
    exact ((psubst_ext (σ j) (fun _ => rfl)).trans (psubst_varSub (σ j))).symm

private theorem liftSubN_consSub_add (n : Nat) (u : Term) (i : Nat) :
    liftSubN n (consSub u varSub) (i + (n + 1)) = .var (i + n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change rename (· + 1) (liftSubN k (consSub u varSub) (i + (k + 1))) = .var (i + (k + 1))
    rw [ih]; rfl

private theorem liftSubN_consSub_zero (n : Nat) (u : Term) :
    liftSubN n (consSub u varSub) n = rename (· + n) u := by
  induction n with
  | zero => exact (rename_id u).symm
  | succ k ih =>
    change rename (· + 1) (liftSubN k (consSub u varSub) k) = rename (· + (k + 1)) u
    rw [ih, rename_rename]; exact rename_ext u (fun _ => Nat.add_assoc _ _ _)

private theorem psubst_liftN_renameAdd (n : Nat) (u t : Term) :
    psubst (liftSubN n (consSub u varSub)) (rename (· + (n + 1)) t) = rename (· + n) t := by
  rw [psubst_rename, rename_eq_psubst]
  exact psubst_ext t (fun i => liftSubN_consSub_add n u i)

theorem psubst_liftN_renameLiftAdd (n : Nat) (u M : Term) :
    psubst (liftSubN (n + 1) (consSub u varSub)) (rename (liftRen (· + (n + 1))) M) =
      rename (liftRen (· + n)) M := by
  rw [psubst_rename, rename_eq_psubst]; apply psubst_ext; intro i
  cases i with
  | zero => rfl
  | succ j => exact liftSubN_consSub_add (n + 1) u j

private theorem psubst_lift1_ren2 (u t : Term) :
    psubst (liftSub (consSub u varSub)) (rename (· + 2) t) = rename (· + 1) t :=
  psubst_liftN_renameAdd 1 u t

private theorem psubst_lift2_ren3 (u t : Term) :
    psubst (liftSub (liftSub (consSub u varSub))) (rename (· + 3) t) = rename (· + 2) t :=
  psubst_liftN_renameAdd 2 u t

private theorem psubst_lift2_renLift2 (u M : Term) :
    psubst (liftSub (liftSub (consSub u varSub))) (rename (liftRen (· + 2)) M) =
      rename (liftRen (· + 1)) M := psubst_liftN_renameLiftAdd 1 u M

private theorem psubst_lift3_renLift3 (u M : Term) :
    psubst (liftSub (liftSub (liftSub (consSub u varSub)))) (rename (liftRen (· + 3)) M) =
      rename (liftRen (· + 2)) M := psubst_liftN_renameLiftAdd 2 u M

private theorem psubst_cons2_lift_renameLift2 (a b M : Term) :
    psubst (liftSub (consSub b (consSub a varSub))) (rename (liftRen (· + 2)) M) = M := by
  rw [psubst_rename]
  have h : psubst (fun i => liftSub (consSub b (consSub a varSub)) (liftRen (· + 2) i)) M =
      psubst varSub M := psubst_ext M (fun | 0 => rfl | _ + 1 => rfl)
  exact h.trans (psubst_varSub M)

private theorem conv_allPoly (Q : PolyDesc) (X M : Term) {v₁ v₂ : Term} (hc : Conv v₁ v₂) :
    Conv (allPoly Q X M v₁) (allPoly Q X M v₂) :=
  Conv.map (fun hp => ParRed.allPoly Q (.refl X) (.refl M) hp) hc

/-! ## 2. Base Operational Predicates (`PredStepClosed`, `SemEq`, `SemPoly`, `SemBox`) -/

/-- Backward closure of a term predicate under pure operational reduction `PureSteps`. -/
def PredStepClosed (P : Term → Prop) : Prop :=
  ∀ {t₁ t₂ : Term}, PureSteps t₁ t₂ → P t₂ → P t₁

/-- Operational semantic predicate for propositional equality `.eqTy A x y`. -/
def SemEq (x y p : Term) : Prop :=
  ∃ z : Term, PureSteps p (.refl z) ∧ Conv x z ∧ Conv y z

theorem semEq_step {x y p₁ p₂ : Term} (hps : PureSteps p₁ p₂) (h : SemEq x y p₂) :
    SemEq x y p₁ :=
  let ⟨z, hpz, hxz, hyz⟩ := h; ⟨z, PureSteps.trans hps hpz, hxz, hyz⟩

/-- Layerwise operational semantic predicate for `interpPoly Q X`. -/
def SemPoly : PolyDesc → Term → (Term → Prop) → Term → Prop
  | .void,       _, _,  _ => False
  | .unit,       _, _,  u => PureSteps u .star
  | .recVar,     _, PX, t => PX t
  | .sum Q₁ Q₂,  X, PX, s =>
      (∃ A₀ B₀ a, PureSteps s (.inl A₀ B₀ a) ∧
        Conv A₀ (interpPoly Q₁ X) ∧ Conv B₀ (interpPoly Q₂ X) ∧ SemPoly Q₁ X PX a) ∨
      (∃ A₀ B₀ b, PureSteps s (.inr A₀ B₀ b) ∧
        Conv A₀ (interpPoly Q₁ X) ∧ Conv B₀ (interpPoly Q₂ X) ∧ SemPoly Q₂ X PX b)
  | .prod Q₁ Q₂, X, PX, p =>
      ∃ A₀ B₀ a b, PureSteps p (.pair .one A₀ B₀ a b) ∧
        Conv A₀ (interpPoly Q₁ X) ∧ Conv B₀ (rename (· + 1) (interpPoly Q₂ X)) ∧
        SemPoly Q₁ X PX a ∧ SemPoly Q₂ X PX b

theorem semPoly_mono (Q : PolyDesc) (X : Term) {P₁ P₂ : Term → Prop}
    (himp : ∀ t, P₁ t → P₂ t) : ∀ v, SemPoly Q X P₁ v → SemPoly Q X P₂ v := by
  induction Q with
  | void | unit => intro _ h; exact h
  | recVar => intro v h; exact himp v h
  | sum Q₁ Q₂ ih₁ ih₂ =>
    intro _ h
    rcases h with ⟨A₀, B₀, a, hs, hcA, hcB, ha⟩ | ⟨A₀, B₀, b, hs, hcA, hcB, hb⟩
    · exact Or.inl ⟨A₀, B₀, a, hs, hcA, hcB, ih₁ a ha⟩
    · exact Or.inr ⟨A₀, B₀, b, hs, hcA, hcB, ih₂ b hb⟩
  | prod Q₁ Q₂ ih₁ ih₂ =>
    intro _ ⟨A₀, B₀, a, b, hp, hcA, hcB, ha, hb⟩
    exact ⟨A₀, B₀, a, b, hp, hcA, hcB, ih₁ a ha, ih₂ b hb⟩

/-- Height-stratified operational semantic predicate for `.box P`. -/
def SemBoxAt (P : PolyDesc) : Nat → Term → Prop
  | 0,     _ => False
  | h + 1, t => ∃ v, PureSteps t (.roll P v) ∧ SemPoly P (.box P) (SemBoxAt P h) v

/-- Operational semantic predicate for `.box P`. -/
def SemBox (P : PolyDesc) (t : Term) : Prop :=
  ∃ h : Nat, SemBoxAt P h t

theorem semBoxAt_step (P : PolyDesc) (h : Nat) : PredStepClosed (SemBoxAt P h) := by
  intro _ _ hps ht
  cases h with
  | zero => exact ht
  | succ _ => obtain ⟨v, hr, hv⟩ := ht; exact ⟨v, PureSteps.trans hps hr, hv⟩

theorem semBox_step (P : PolyDesc) : PredStepClosed (SemBox P) :=
  fun hps ⟨h, ht⟩ => ⟨h, semBoxAt_step P h hps ht⟩

theorem semBoxAt_mono (P : PolyDesc) {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) :
    ∀ t, SemBoxAt P h₁ t → SemBoxAt P h₂ t := by
  induction h₁ generalizing h₂ with
  | zero => intro _ h; exact False.elim h
  | succ k₁ ih =>
    cases h₂ with
    | zero => exact absurd hle (Nat.not_succ_le_zero k₁)
    | succ k₂ =>
      intro _ ⟨v, hr, hv⟩
      exact ⟨v, hr, semPoly_mono P (.box P) (ih (Nat.le_of_succ_le_succ hle)) v hv⟩

theorem semPoly_semBox_bounded (P Q : PolyDesc) {v : Term}
    (hv : SemPoly Q (.box P) (SemBox P) v) :
    ∃ h : Nat, SemPoly Q (.box P) (SemBoxAt P h) v := by
  induction Q generalizing v with
  | void => exact False.elim hv
  | unit => exact ⟨0, hv⟩
  | recVar => exact hv
  | sum Q₁ Q₂ ih₁ ih₂ =>
    rcases hv with ⟨A₀, B₀, a, hs, hcA, hcB, ha⟩ | ⟨A₀, B₀, b, hs, hcA, hcB, hb⟩
    · obtain ⟨h, ha'⟩ := ih₁ ha; exact ⟨h, Or.inl ⟨A₀, B₀, a, hs, hcA, hcB, ha'⟩⟩
    · obtain ⟨h, hb'⟩ := ih₂ hb; exact ⟨h, Or.inr ⟨A₀, B₀, b, hs, hcA, hcB, hb'⟩⟩
  | prod Q₁ Q₂ ih₁ ih₂ =>
    obtain ⟨A₀, B₀, a, b, hp, hcA, hcB, ha, hb⟩ := hv
    obtain ⟨h₁, ha'⟩ := ih₁ ha; obtain ⟨h₂, hb'⟩ := ih₂ hb
    exact ⟨Nat.max h₁ h₂, A₀, B₀, a, b, hp, hcA, hcB,
      semPoly_mono Q₁ (.box P) (semBoxAt_mono P (Nat.le_max_left h₁ h₂)) a ha',
      semPoly_mono Q₂ (.box P) (semBoxAt_mono P (Nat.le_max_right h₁ h₂)) b hb'⟩

/-! ## 3. Unified Cumulative Type Interpretation (`InterpLayer`, `InterpLevel`, `SemType`) -/

/-- Single strictly positive operational reducibility layer `InterpLayer Φ l Below T Out`,
parameterized uniformly by a universe level `l : Nat` and lower-universe relation `Below`. -/
inductive InterpLayer (Φ : Nat → Option (Term → Prop)) (l : Nat)
    (Below : Nat → Term → (Term → Prop) → Prop) : Term → (Term → Prop) → Prop where
  | univ {T : Term} {k : Nat} {Out : Term → Prop} :
      k < l → Conv T (.univ k) → (∀ A, Out A ↔ ∃ P, Below k A P) → InterpLayer Φ l Below T Out
  | tvar {T : Term} {k : Nat} {P Out : Term → Prop} :
      Conv T (.var k) → Φ k = some P → (∀ t, Out t ↔ P t) → InterpLayer Φ l Below T Out
  | empty {T : Term} {Out : Term → Prop} :
      Conv T .empty → (∀ t, Out t ↔ False) → InterpLayer Φ l Below T Out
  | unit {T : Term} {Out : Term → Prop} :
      Conv T .unitTy → (∀ t, Out t ↔ PureSteps t .star) → InterpLayer Φ l Below T Out
  | eqTy {T A x y : Term} {Out : Term → Prop} :
      Conv T (.eqTy A x y) → (∀ t, Out t ↔ SemEq x y t) → InterpLayer Φ l Below T Out
  | box {T : Term} {P : PolyDesc} {Out : Term → Prop} :
      Conv T (.box P) → (∀ t, Out t ↔ SemBox P t) → InterpLayer Φ l Below T Out
  | comp {T A : Term} {Out : Term → Prop} :
      Conv T (.comp A) → (∀ t, Out t ↔ True) → InterpLayer Φ l Below T Out
  | sumTy {T A B : Term} {PA PB Out : Term → Prop} :
      Conv T (.sumTy A B) →
      InterpLayer Φ l Below A PA → InterpLayer Φ l Below B PB →
      (∀ s, Out s ↔
        ((∃ A₀ B₀ a, PureSteps s (.inl A₀ B₀ a) ∧ Conv A₀ A ∧ Conv B₀ B ∧ PA a) ∨
         (∃ A₀ B₀ b, PureSteps s (.inr A₀ B₀ b) ∧ Conv A₀ A ∧ Conv B₀ B ∧ PB b))) →
      InterpLayer Φ l Below T Out
  | pi {T : Term} {q : Grade} {A B : Term} {PA : Term → Prop}
      {FB : Term → Term → Prop} {Out : Term → Prop} :
      Conv T (.pi q A B) →
      InterpLayer Φ l Below A PA →
      (∀ a, PA a → InterpLayer Φ l Below (subst0 a B) (FB a)) →
      (∀ f, Out f ↔ ∀ a, PA a → FB a (.app q f a)) →
      InterpLayer Φ l Below T Out
  | sigma {T : Term} {q : Grade} {A B : Term} {PA : Term → Prop}
      {FB : Term → Term → Prop} {Out : Term → Prop} :
      Conv T (.sigma q A B) →
      InterpLayer Φ l Below A PA →
      (∀ a, PA a → InterpLayer Φ l Below (subst0 a B) (FB a)) →
      (∀ s, Out s ↔
        ∃ A₀ B₀ a b, PureSteps s (.pair q A₀ B₀ a b) ∧ Conv A₀ A ∧ Conv B₀ B ∧ PA a ∧ FB a b) →
      InterpLayer Φ l Below T Out
  | isect {T A B : Term} {PA : Term → Prop}
      {FB : Term → Term → Prop} {Out : Term → Prop} :
      Conv T (.isect A B) →
      InterpLayer Φ l Below A PA →
      (∀ a, PA a → InterpLayer Φ l Below (subst0 a B) (FB a)) →
      (∀ m, Out m ↔ (PA (.isectBase m) ∧ FB (.isectBase m) (.isectFiber m))) →
      InterpLayer Φ l Below T Out

/-- Structural recursion over `l : Nat` assembling all universe layers strictly below `l`. -/
def InterpBelow (Φ : Nat → Option (Term → Prop)) : Nat → Nat → Term → (Term → Prop) → Prop
  | 0,     _, _, _ => False
  | l + 1, k, A, P =>
      if k = l then InterpLayer Φ l (InterpBelow Φ l) A P else InterpBelow Φ l k A P

/-- Type interpretation at universe level `l : Nat`. -/
abbrev InterpLevel (Φ : Nat → Option (Term → Prop)) (l : Nat) : Term → (Term → Prop) → Prop :=
  InterpLayer Φ l (InterpBelow Φ l)

/-- Top-level cumulative semantic type interpretation across all universe levels `l : Nat`. -/
def SemType (Φ : Nat → Option (Term → Prop)) (T : Term) (P : Term → Prop) : Prop :=
  ∃ l : Nat, InterpLevel Φ l T P

theorem interpBelow_iff {Φ : Nat → Option (Term → Prop)} :
    ∀ {l k : Nat} {A : Term} {P : Term → Prop},
      InterpBelow Φ l k A P ↔ k < l ∧ InterpLevel Φ k A P
  | 0, k, _, _ => ⟨False.elim, fun ⟨hlt, _⟩ => absurd hlt (Nat.not_lt_zero k)⟩
  | l + 1, k, A, P => by
    dsimp only [InterpBelow]
    split
    · next hkl => subst hkl; exact ⟨fun h => ⟨Nat.lt_succ_self _, h⟩, fun ⟨_, h⟩ => h⟩
    · next hne =>
      rw [interpBelow_iff]
      exact ⟨fun ⟨hlt, h⟩ => ⟨Nat.lt_succ_of_lt hlt, h⟩,
             fun ⟨hlt, h⟩ => ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hne, h⟩⟩

theorem interpLayer_ext {Φ l Below} {T : Term} {P P' : Term → Prop}
    (h : InterpLayer Φ l Below T P) (heq : ∀ t, P t ↔ P' t) : InterpLayer Φ l Below T P' := by
  cases h with
  | univ hlt hc hiff => exact InterpLayer.univ hlt hc (fun t => (heq t).symm.trans (hiff t))
  | tvar hc hk hiff => exact InterpLayer.tvar hc hk (fun t => (heq t).symm.trans (hiff t))
  | empty hc hiff => exact InterpLayer.empty hc (fun t => (heq t).symm.trans (hiff t))
  | unit hc hiff => exact InterpLayer.unit hc (fun t => (heq t).symm.trans (hiff t))
  | eqTy hc hiff => exact InterpLayer.eqTy hc (fun t => (heq t).symm.trans (hiff t))
  | box hc hiff => exact InterpLayer.box hc (fun t => (heq t).symm.trans (hiff t))
  | comp hc hiff => exact InterpLayer.comp hc (fun t => (heq t).symm.trans (hiff t))
  | sumTy hc hA hB hiff => exact InterpLayer.sumTy hc hA hB (fun t => (heq t).symm.trans (hiff t))
  | pi hc hA hB hiff => exact InterpLayer.pi hc hA hB (fun t => (heq t).symm.trans (hiff t))
  | sigma hc hA hB hiff => exact InterpLayer.sigma hc hA hB (fun t => (heq t).symm.trans (hiff t))
  | isect hc hA hB hiff => exact InterpLayer.isect hc hA hB (fun t => (heq t).symm.trans (hiff t))

theorem interpLayer_conv {Φ l Below} {T₁ T₂ : Term} {P : Term → Prop}
    (hc : Conv T₁ T₂) (h : InterpLayer Φ l Below T₂ P) : InterpLayer Φ l Below T₁ P := by
  cases h with
  | univ hlt hc0 hiff => exact InterpLayer.univ hlt (Conv.trans hc hc0) hiff
  | tvar hc0 hk hiff => exact InterpLayer.tvar (Conv.trans hc hc0) hk hiff
  | empty hc0 hiff => exact InterpLayer.empty (Conv.trans hc hc0) hiff
  | unit hc0 hiff => exact InterpLayer.unit (Conv.trans hc hc0) hiff
  | eqTy hc0 hiff => exact InterpLayer.eqTy (Conv.trans hc hc0) hiff
  | box hc0 hiff => exact InterpLayer.box (Conv.trans hc hc0) hiff
  | comp hc0 hiff => exact InterpLayer.comp (Conv.trans hc hc0) hiff
  | sumTy hc0 hA hB hiff => exact InterpLayer.sumTy (Conv.trans hc hc0) hA hB hiff
  | pi hc0 hA hB hiff => exact InterpLayer.pi (Conv.trans hc hc0) hA hB hiff
  | sigma hc0 hA hB hiff => exact InterpLayer.sigma (Conv.trans hc hc0) hA hB hiff
  | isect hc0 hA hB hiff => exact InterpLayer.isect (Conv.trans hc hc0) hA hB hiff

theorem interpLayer_det {Φ l Below} {T₁ T₂ : Term} {P₁ P₂ : Term → Prop}
    (h₁ : InterpLayer Φ l Below T₁ P₁) (h₂ : InterpLayer Φ l Below T₂ P₂) (hc : Conv T₁ T₂) :
    ∀ t, P₁ t ↔ P₂ t := by
  induction h₁ generalizing T₂ P₂ with
  | univ _ hc₁ hiff₁ =>
    intro t; cases h₂ with
    | univ _ hc₂ hiff₂ =>
      have hk := univ_inj (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))
      subst hk; exact (hiff₁ t).trans (hiff₂ t).symm
    | tvar hc₂ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.symm (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))) rfl)
    | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ | comp hc₂ _
    | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl rfl)
  | tvar hc₁ hk₁ hiff₁ =>
    intro t; cases h₂ with
    | tvar hc₂ hk₂ hiff₂ =>
      have hk := conv_var_inj (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))
      subst hk; rw [hk₁] at hk₂; injection hk₂ with hPeq; subst hPeq
      exact (hiff₁ t).trans (hiff₂ t).symm
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ | comp hc₂ _
    | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl)
  | empty hc₁ hiff₁ =>
    intro t; cases h₂ with
    | empty _ hiff₂ => exact (hiff₁ t).trans (hiff₂ t).symm
    | tvar hc₂ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.symm (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))) rfl)
    | univ _ hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ | comp hc₂ _
    | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl rfl)
  | unit hc₁ hiff₁ =>
    intro t; cases h₂ with
    | unit _ hiff₂ => exact (hiff₁ t).trans (hiff₂ t).symm
    | tvar hc₂ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.symm (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))) rfl)
    | univ _ hc₂ _ | empty hc₂ _ | eqTy hc₂ _ | box hc₂ _ | comp hc₂ _
    | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl rfl)
  | eqTy hc₁ hiff₁ =>
    intro t; cases h₂ with
    | eqTy hc₂ hiff₂ =>
      obtain ⟨_, hcx, hcy⟩ := eqTy_inj (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))
      refine (hiff₁ t).trans (Iff.trans ?_ (hiff₂ t).symm)
      exact ⟨fun ⟨z, hpz, hxz, hyz⟩ => ⟨z, hpz, Conv.trans (Conv.symm hcx) hxz, Conv.trans (Conv.symm hcy) hyz⟩,
             fun ⟨z, hpz, hxz, hyz⟩ => ⟨z, hpz, Conv.trans hcx hxz, Conv.trans hcy hyz⟩⟩
    | tvar hc₂ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.symm (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))) rfl)
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | box hc₂ _ | comp hc₂ _
    | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl rfl)
  | box hc₁ hiff₁ =>
    intro t; cases h₂ with
    | box hc₂ hiff₂ =>
      have hP := box_inj (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))
      subst hP; exact (hiff₁ t).trans (hiff₂ t).symm
    | tvar hc₂ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.symm (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))) rfl)
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | comp hc₂ _
    | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl rfl)
  | comp hc₁ hiff₁ =>
    intro t; cases h₂ with
    | comp _ hiff₂ => exact (hiff₁ t).trans (hiff₂ t).symm
    | tvar hc₂ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.symm (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))) rfl)
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _
    | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl rfl)
  | sumTy hc₁ _ _ hiff₁ ihA ihB =>
    intro s; cases h₂ with
    | sumTy hc₂ hA₂ hB₂ hiff₂ =>
      obtain ⟨hcA, hcB⟩ := sumTy_inj (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))
      have heqA := ihA hA₂ hcA; have heqB := ihB hB₂ hcB
      refine (hiff₁ s).trans (Iff.trans ?_ (hiff₂ s).symm)
      constructor
      · rintro (⟨A₀, B₀, a, hps, hcA₀, hcB₀, ha⟩ | ⟨A₀, B₀, b, hps, hcA₀, hcB₀, hb⟩)
        · exact Or.inl ⟨A₀, B₀, a, hps, Conv.trans hcA₀ hcA, Conv.trans hcB₀ hcB, (heqA a).mp ha⟩
        · exact Or.inr ⟨A₀, B₀, b, hps, Conv.trans hcA₀ hcA, Conv.trans hcB₀ hcB, (heqB b).mp hb⟩
      · rintro (⟨A₀, B₀, a, hps, hcA₀, hcB₀, ha⟩ | ⟨A₀, B₀, b, hps, hcA₀, hcB₀, hb⟩)
        · exact Or.inl ⟨A₀, B₀, a, hps, Conv.trans hcA₀ (Conv.symm hcA),
            Conv.trans hcB₀ (Conv.symm hcB), (heqA a).mpr ha⟩
        · exact Or.inr ⟨A₀, B₀, b, hps, Conv.trans hcA₀ (Conv.symm hcA),
            Conv.trans hcB₀ (Conv.symm hcB), (heqB b).mpr hb⟩
    | tvar hc₂ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.symm (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))) rfl)
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ | comp hc₂ _
    | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl rfl)
  | pi hc₁ _ _ hiff₁ ihA ihB =>
    intro f; cases h₂ with
    | pi hc₂ hA₂ hB₂ hiff₂ =>
      obtain ⟨hq, hcA, hcB⟩ := pi_inj (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))
      subst hq; have heqA := ihA hA₂ hcA
      refine (hiff₁ f).trans (Iff.trans ?_ (hiff₂ f).symm)
      constructor
      · intro hf a ha₂
        have ha₁ := (heqA a).mpr ha₂
        exact (ihB a ha₁ (hB₂ a ha₂) (Conv.subst0 (Conv.refl a) hcB) _).mp (hf a ha₁)
      · intro hf a ha₁
        have ha₂ := (heqA a).mp ha₁
        exact (ihB a ha₁ (hB₂ a ha₂) (Conv.subst0 (Conv.refl a) hcB) _).mpr (hf a ha₂)
    | tvar hc₂ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.symm (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))) rfl)
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ | comp hc₂ _
    | sumTy hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl rfl)
  | sigma hc₁ _ _ hiff₁ ihA ihB =>
    intro s; cases h₂ with
    | sigma hc₂ hA₂ hB₂ hiff₂ =>
      obtain ⟨hq, hcA, hcB⟩ := sigma_inj (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))
      subst hq; have heqA := ihA hA₂ hcA
      refine (hiff₁ s).trans (Iff.trans ?_ (hiff₂ s).symm)
      constructor
      · rintro ⟨A₀, B₀, a, b, hps, hcA₀, hcB₀, ha₁, hb₁⟩
        have ha₂ := (heqA a).mp ha₁
        exact ⟨A₀, B₀, a, b, hps, Conv.trans hcA₀ hcA, Conv.trans hcB₀ hcB, ha₂,
          (ihB a ha₁ (hB₂ a ha₂) (Conv.subst0 (Conv.refl a) hcB) b).mp hb₁⟩
      · rintro ⟨A₀, B₀, a, b, hps, hcA₀, hcB₀, ha₂, hb₂⟩
        have ha₁ := (heqA a).mpr ha₂
        exact ⟨A₀, B₀, a, b, hps, Conv.trans hcA₀ (Conv.symm hcA),
          Conv.trans hcB₀ (Conv.symm hcB), ha₁,
          (ihB a ha₁ (hB₂ a ha₂) (Conv.subst0 (Conv.refl a) hcB) b).mpr hb₂⟩
    | tvar hc₂ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.symm (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))) rfl)
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ | comp hc₂ _
    | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl rfl)
  | isect hc₁ _ _ hiff₁ ihA ihB =>
    intro m; cases h₂ with
    | isect hc₂ hA₂ hB₂ hiff₂ =>
      obtain ⟨hcA, hcB⟩ := isect_inj (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))
      have heqA := ihA hA₂ hcA
      refine (hiff₁ m).trans (Iff.trans ?_ (hiff₂ m).symm)
      constructor
      · rintro ⟨ha₁, hb₁⟩
        have ha₂ := (heqA (.isectBase m)).mp ha₁
        exact ⟨ha₂, (ihB _ ha₁ (hB₂ _ ha₂) (Conv.subst0 (Conv.refl _) hcB) _).mp hb₁⟩
      · rintro ⟨ha₂, hb₂⟩
        have ha₁ := (heqA (.isectBase m)).mpr ha₂
        exact ⟨ha₁, (ihB _ ha₁ (hB₂ _ ha₂) (Conv.subst0 (Conv.refl _) hcB) _).mpr hb₂⟩
    | tvar hc₂ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.symm (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))) rfl)
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ | comp hc₂ _
    | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl rfl)

theorem interpLevel_mono {Φ : Nat → Option (Term → Prop)} {l₁ l₂ : Nat} (hle : l₁ ≤ l₂)
    {T : Term} {P : Term → Prop} (h : InterpLevel Φ l₁ T P) : InterpLevel Φ l₂ T P := by
  induction h with
  | @univ _ k _ hlt hc hiff =>
    refine InterpLayer.univ (Nat.lt_of_lt_of_le hlt hle) hc fun A =>
      (hiff A).trans ⟨fun ⟨Q, hQ⟩ => ⟨Q, interpBelow_iff.mpr ⟨Nat.lt_of_lt_of_le hlt hle, (interpBelow_iff.mp hQ).2⟩⟩,
                      fun ⟨Q, hQ⟩ => ⟨Q, interpBelow_iff.mpr ⟨hlt, (interpBelow_iff.mp hQ).2⟩⟩⟩
  | tvar hc hk hiff => exact InterpLayer.tvar hc hk hiff
  | empty hc hiff => exact InterpLayer.empty hc hiff
  | unit hc hiff => exact InterpLayer.unit hc hiff
  | eqTy hc hiff => exact InterpLayer.eqTy hc hiff
  | box hc hiff => exact InterpLayer.box hc hiff
  | comp hc hiff => exact InterpLayer.comp hc hiff
  | sumTy hc _ _ hiff ihA ihB => exact InterpLayer.sumTy hc ihA ihB hiff
  | pi hc _ _ hiff ihA ihB => exact InterpLayer.pi hc ihA ihB hiff
  | sigma hc _ _ hiff ihA ihB => exact InterpLayer.sigma hc ihA ihB hiff
  | isect hc _ _ hiff ihA ihB => exact InterpLayer.isect hc ihA ihB hiff

theorem interpLevel_pred_step {Φ : Nat → Option (Term → Prop)}
    (hΦ : ∀ k P, Φ k = some P → PredStepClosed P) {l : Nat} {T : Term} {P : Term → Prop}
    (h : InterpLevel Φ l T P) : PredStepClosed P := by
  induction h with
  | @univ _ k _ hlt _ hiff =>
    intro A₁ A₂ hps hA₂
    obtain ⟨PA, hPA⟩ := (hiff A₂).mp hA₂
    exact (hiff A₁).mpr ⟨PA, interpBelow_iff.mpr ⟨hlt, interpLayer_conv (pureSteps_to_conv hps) (interpBelow_iff.mp hPA).2⟩⟩
  | tvar _ hk hiff => intro t₁ t₂ hps ht₂; exact (hiff t₁).mpr (hΦ _ _ hk hps ((hiff t₂).mp ht₂))
  | empty _ hiff => intro t₁ t₂ _ ht₂; exact (hiff t₁).mpr ((hiff t₂).mp ht₂)
  | unit _ hiff => intro t₁ t₂ hps ht₂; exact (hiff t₁).mpr (PureSteps.trans hps ((hiff t₂).mp ht₂))
  | eqTy _ hiff => intro t₁ t₂ hps ht₂; exact (hiff t₁).mpr (semEq_step hps ((hiff t₂).mp ht₂))
  | box _ hiff => intro t₁ t₂ hps ht₂; exact (hiff t₁).mpr (semBox_step _ hps ((hiff t₂).mp ht₂))
  | comp _ hiff => intro t₁ _ _ _; exact (hiff t₁).mpr trivial
  | sumTy _ _ _ hiff _ _ =>
    intro s₁ s₂ hps hs₂; refine (hiff s₁).mpr ?_
    rcases (hiff s₂).mp hs₂ with ⟨A₀, B₀, a, hs, hcA, hcB, ha⟩ | ⟨A₀, B₀, b, hs, hcA, hcB, hb⟩
    · exact Or.inl ⟨A₀, B₀, a, PureSteps.trans hps hs, hcA, hcB, ha⟩
    · exact Or.inr ⟨A₀, B₀, b, PureSteps.trans hps hs, hcA, hcB, hb⟩
  | pi _ _ _ hiff _ ihB =>
    intro f₁ f₂ hps hf₂
    exact (hiff f₁).mpr fun a ha => ihB a ha (PureSteps.appFun hps) (((hiff f₂).mp hf₂) a ha)
  | sigma _ _ _ hiff _ _ =>
    intro s₁ s₂ hps hs₂
    obtain ⟨A₀, B₀, a, b, hs, hcA, hcB, ha, hb⟩ := (hiff s₂).mp hs₂
    exact (hiff s₁).mpr ⟨A₀, B₀, a, b, PureSteps.trans hps hs, hcA, hcB, ha, hb⟩
  | @isect _ _ B _ _ _ _ _ hB hiff ihA ihB =>
    intro m₁ m₂ hps hm₂
    obtain ⟨ha₂, hb₂⟩ := (hiff m₂).mp hm₂
    have hpsBase : PureSteps (.isectBase m₁) (.isectBase m₂) := PureSteps.isectBaseCong hps
    have ha₁ := ihA hpsBase ha₂
    have heqB := interpLayer_det (hB _ ha₁) (hB _ ha₂)
      (Conv.subst0 (pureSteps_to_conv hpsBase) (Conv.refl B))
    exact (hiff m₁).mpr ⟨ha₁, ihB _ ha₁ (PureSteps.isectFiberCong hps) ((heqB _).mpr hb₂)⟩

/-- A semantic inhabitant of a dependent pair type exposes a pair at the same grade
whose two annotations convert to those of the classified type. -/
theorem semType_sigma_head {Φ q A B Out s} (h : SemType Φ (.sigma q A B) Out) (hs : Out s) :
    ∃ A' B' a b, PureSteps s (.pair q A' B' a b) ∧ Conv A' A ∧ Conv B' B := by
  obtain ⟨_, h⟩ := h
  cases h with
  | sigma hc _ _ iff =>
    obtain ⟨rfl, hA, hB⟩ := sigma_inj hc
    obtain ⟨_, _, _, _, hr, ha, hb, _, _⟩ := (iff s).mp hs
    exact ⟨_, _, _, _, hr, ha.trans hA.symm, hb.trans hB.symm⟩
  | tvar hc _ _ => exact False.elim (conv_var_ne_typeHead hc.symm rfl)
  | univ _ hc _ | empty hc _ | unit hc _ | eqTy hc _ | box hc _ | comp hc _
  | sumTy hc _ _ _ | pi hc _ _ _ | isect hc _ _ _ => exact False.elim (nomatch conv_typeHead_eq hc rfl rfl)

theorem semType_det {Φ : Nat → Option (Term → Prop)} {T₁ T₂ : Term} {P₁ P₂ : Term → Prop}
    (h₁ : SemType Φ T₁ P₁) (h₂ : SemType Φ T₂ P₂) (hc : Conv T₁ T₂) :
    ∀ t, P₁ t ↔ P₂ t := by
  obtain ⟨l₁, h₁⟩ := h₁; obtain ⟨l₂, h₂⟩ := h₂
  exact interpLayer_det
    (interpLevel_mono (Nat.le_max_left l₁ l₂) h₁)
    (interpLevel_mono (Nat.le_max_right l₁ l₂) h₂) hc

theorem interpLevel_univ (Φ : Nat → Option (Term → Prop)) (k : Nat) :
    InterpLevel Φ (k + 1) (.univ k) (fun A => ∃ P, InterpLevel Φ k A P) :=
  InterpLayer.univ (Nat.lt_succ_self k) (Conv.refl _) fun _ =>
    ⟨fun ⟨P, hP⟩ => ⟨P, interpBelow_iff.mpr ⟨Nat.lt_succ_self k, hP⟩⟩,
     fun ⟨P, hP⟩ => ⟨P, (interpBelow_iff.mp hP).2⟩⟩

theorem univ_semType_extract {Φ : Nat → Option (Term → Prop)} (l : Nat)
    {A : Term} {PU : Term → Prop} (hU : SemType Φ (.univ l) PU) (hA : PU A) :
    ∃ PA : Term → Prop, InterpLevel Φ l A PA :=
  (semType_det hU ⟨l + 1, interpLevel_univ Φ l⟩ (Conv.refl _) A).mp hA

theorem univ_semType_intro {Φ : Nat → Option (Term → Prop)} (l : Nat)
    {A : Term} {PA : Term → Prop} (hA : InterpLevel Φ l A PA) :
    ∃ PU : Term → Prop, SemType Φ (.univ l) PU ∧ PU A :=
  ⟨fun T => ∃ P, InterpLevel Φ l T P, ⟨l + 1, interpLevel_univ Φ l⟩, ⟨PA, hA⟩⟩

theorem mkFamilyLevel {Φ : Nat → Option (Term → Prop)} (l : Nat)
    {B : Term} {PA : Term → Prop}
    (hEx : ∀ a, PA a → ∃ Pb, InterpLevel Φ l (subst0 a B) Pb) :
    ∀ a, PA a → InterpLevel Φ l (subst0 a B) (fun u => ∃ Pb, InterpLevel Φ l (subst0 a B) Pb ∧ Pb u) := by
  intro a ha
  obtain ⟨Pb₀, hPb₀⟩ := hEx a ha
  refine interpLayer_ext hPb₀ fun u => ⟨fun hu => ⟨Pb₀, hPb₀, hu⟩, ?_⟩
  rintro ⟨Pb, hPb, hu⟩
  exact (interpLayer_det hPb hPb₀ (Conv.refl _) u).mp hu

private theorem interpLevel_sumTy_inl_intro {Φ l A B a} {P PA : Term → Prop}
    (hSum : InterpLevel Φ l (.sumTy A B) P) (hA : InterpLevel Φ l A PA) (ha : PA a) :
    P (.inl A B a) := by
  cases hSum with
  | sumTy hc hA' _ hiff =>
    obtain ⟨hcA, hcB⟩ := sumTy_inj hc
    exact (hiff _).mpr (Or.inl ⟨A, B, a, PureSteps.refl _, hcA, hcB,
      (interpLayer_det hA hA' hcA a).mp ha⟩)
  | tvar hc _ _ => exact False.elim (conv_var_ne_typeHead (Conv.symm hc) rfl)
  | univ _ hc _ | empty hc _ | unit hc _ | eqTy hc _ | box hc _ | comp hc _
  | pi hc _ _ _ | sigma hc _ _ _ | isect hc _ _ _ =>
    exact False.elim (nomatch conv_typeHead_eq hc rfl rfl)

private theorem interpLevel_sumTy_inr_intro {Φ l A B b} {P PB : Term → Prop}
    (hSum : InterpLevel Φ l (.sumTy A B) P) (hB : InterpLevel Φ l B PB) (hb : PB b) :
    P (.inr A B b) := by
  cases hSum with
  | sumTy hc _ hB' hiff =>
    obtain ⟨hcA, hcB⟩ := sumTy_inj hc
    exact (hiff _).mpr (Or.inr ⟨A, B, b, PureSteps.refl _, hcA, hcB,
      (interpLayer_det hB hB' hcB b).mp hb⟩)
  | tvar hc _ _ => exact False.elim (conv_var_ne_typeHead (Conv.symm hc) rfl)
  | univ _ hc _ | empty hc _ | unit hc _ | eqTy hc _ | box hc _ | comp hc _
  | pi hc _ _ _ | sigma hc _ _ _ | isect hc _ _ _ =>
    exact False.elim (nomatch conv_typeHead_eq hc rfl rfl)

private theorem interpLevel_sigma_intro {Φ l q A B a b} {P PA PB : Term → Prop}
    (hSig : InterpLevel Φ l (.sigma q A B) P) (hA : InterpLevel Φ l A PA) (ha : PA a)
    (hB : InterpLevel Φ l (subst0 a B) PB) (hb : PB b) :
    P (.pair q A B a b) := by
  cases hSig with
  | sigma hc hA' hFB hiff =>
    obtain ⟨hq, hcA, hcB⟩ := sigma_inj hc; subst hq
    have ha' := (interpLayer_det hA hA' hcA a).mp ha
    exact (hiff _).mpr ⟨A, B, a, b, PureSteps.refl _, hcA, hcB, ha',
      (interpLayer_det hB (hFB a ha') (Conv.subst0 (Conv.refl a) hcB) b).mp hb⟩
  | tvar hc _ _ => exact False.elim (conv_var_ne_typeHead (Conv.symm hc) rfl)
  | univ _ hc _ | empty hc _ | unit hc _ | eqTy hc _ | box hc _ | comp hc _
  | sumTy hc _ _ _ | pi hc _ _ _ | isect hc _ _ _ =>
    exact False.elim (nomatch conv_typeHead_eq hc rfl rfl)

theorem interpLevel_interpPoly {Φ : Nat → Option (Term → Prop)} {l : Nat} (Q : PolyDesc)
    {X : Term} {PX : Term → Prop} (hX : InterpLevel Φ l X PX) :
    InterpLevel Φ l (interpPoly Q X) (SemPoly Q X PX) := by
  induction Q with
  | void => exact InterpLayer.empty (Conv.refl _) (fun _ => Iff.rfl)
  | unit => exact InterpLayer.unit (Conv.refl _) (fun _ => Iff.rfl)
  | recVar => exact hX
  | sum Q₁ Q₂ ih₁ ih₂ => exact InterpLayer.sumTy (Conv.refl _) ih₁ ih₂ (fun _ => Iff.rfl)
  | prod Q₁ Q₂ ih₁ ih₂ =>
    refine InterpLayer.sigma (Conv.refl _) ih₁ (FB := fun _ => SemPoly Q₂ X PX) ?_ (fun _ => Iff.rfl)
    intro _ _; rw [subst0_rename_one]; exact ih₂

/-! ## 4. Semantic Soundness of `allPoly` & `liftAllPoly` for Dependent `indBox` -/

private theorem subst0_allPoly_sum_inner (Q : PolyDesc) (X M a p : Term) :
    subst0 p (psubst (liftSub (consSub a varSub))
      (allPoly Q (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))) =
      allPoly Q X M a := by
  have hX1 : psubst (liftSub (consSub a varSub)) (rename (· + 2) X) = rename (· + 1) X :=
    psubst_liftN_renameAdd 1 a X
  have hM1 : psubst (liftSub (liftSub (consSub a varSub))) (rename (liftRen (· + 2)) M) =
      rename (liftRen (· + 1)) M := psubst_liftN_renameLiftAdd 1 a M
  have hM0 : psubst (liftSub (consSub p varSub)) (rename (liftRen (· + 1)) M) = M := by
    have := psubst_liftN_renameLiftAdd 0 p M; simpa [liftSubN, rename_id] using this
  dsimp only [subst0]
  rw [psubst_allPoly, hX1, hM1, psubst_allPoly, ← subst0, subst0_rename_one, hM0]
  change allPoly Q X M (subst0 p (rename (· + 1) a)) = allPoly Q X M a
  rw [subst0_rename_one]

private theorem subst_allPoly_prod_inner (Q₁ Q₂ : PolyDesc) (X M a b p : Term) :
    subst0 p (psubst (liftSub (consSub b varSub))
      (psubst (liftSub (liftSub (consSub a varSub)))
        (.sigma .one
          (allPoly Q₁ (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 2))
          (rename (· + 1) (allPoly Q₂ (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1)))))) =
      .sigma .one (allPoly Q₁ X M a) (rename (· + 1) (allPoly Q₂ X M b)) := by
  have hX2 : psubst (liftSub (liftSub (consSub a varSub))) (rename (· + 3) X) = rename (· + 2) X :=
    psubst_liftN_renameAdd 2 a X
  have hM2 : psubst (liftSub (liftSub (liftSub (consSub a varSub)))) (rename (liftRen (· + 3)) M) =
      rename (liftRen (· + 2)) M := psubst_liftN_renameLiftAdd 2 a M
  have hX1 : psubst (liftSub (consSub b varSub)) (rename (· + 2) X) = rename (· + 1) X :=
    psubst_liftN_renameAdd 1 b X
  have hM1 : psubst (liftSub (liftSub (consSub b varSub))) (rename (liftRen (· + 2)) M) =
      rename (liftRen (· + 1)) M := psubst_liftN_renameLiftAdd 1 b M
  have hM0 : psubst (liftSub (consSub p varSub)) (rename (liftRen (· + 1)) M) = M := by
    have := psubst_liftN_renameLiftAdd 0 p M; simpa [liftSubN, rename_id] using this
  have hA1 : psubst (consSub p varSub) (psubst (liftSub (consSub b varSub))
      (psubst (liftSub (liftSub (consSub a varSub)))
        (allPoly Q₁ (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 2)))) =
      allPoly Q₁ X M a := by
    rw [psubst_allPoly, hX2, hM2, psubst_allPoly, hX1, hM1, psubst_allPoly,
      ← subst0, subst0_rename_one, hM0]
    have hv1 : psubst (liftSub (liftSub (consSub a varSub))) (.var 2) = rename (· + 2) a :=
      liftSubN_consSub_zero 2 a
    have hv2 : psubst (liftSub (consSub b varSub)) (rename (· + 2) a) = rename (· + 1) a :=
      psubst_liftN_renameAdd 1 b a
    rw [hv1, hv2, ← subst0, subst0_rename_one]
  have hA2 : psubst (liftSub (consSub p varSub))
      (psubst (liftSub (liftSub (consSub b varSub)))
        (psubst (liftSub (liftSub (liftSub (consSub a varSub))))
          (rename (· + 1) (allPoly Q₂ (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1))))) =
      rename (· + 1) (allPoly Q₂ X M b) := by
    have hs1 := liftSubN_add 1 (liftSub (liftSub (consSub a varSub)))
      (allPoly Q₂ (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1))
    have hs2 := liftSubN_add 1 (liftSub (consSub b varSub))
      (psubst (liftSub (liftSub (consSub a varSub)))
        (allPoly Q₂ (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1)))
    have hs3 := liftSubN_add 1 (consSub p varSub)
      (psubst (liftSub (consSub b varSub))
        (psubst (liftSub (liftSub (consSub a varSub)))
          (allPoly Q₂ (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1))))
    simp only [liftSubN] at hs1 hs2 hs3
    rw [hs1, hs2, hs3]
    refine congrArg (rename (· + 1)) ?_
    rw [psubst_allPoly, hX2, hM2, psubst_allPoly, hX1, hM1, psubst_allPoly,
      ← subst0, subst0_rename_one, hM0]
    change allPoly Q₂ X M (subst0 p (rename (· + 1) b)) = allPoly Q₂ X M b
    rw [subst0_rename_one]
  dsimp only [subst0, psubst]; rw [hA1, hA2]

/-- Every `allPoly Q X M v` is interpreted at level `l` whenever `X` and `M` are. -/
theorem interpLevel_allPoly_ex {Φ : Nat → Option (Term → Prop)} (Q : PolyDesc) {l : Nat}
    {X M : Term} {PX : Term → Prop} {FM : Term → Term → Prop}
    (hX : InterpLevel Φ l X PX)
    (hFM : ∀ x, PX x → InterpLevel Φ l (subst0 x M) (FM x)) :
    ∀ v, SemPoly Q X PX v → ∃ PAll, InterpLevel Φ l (allPoly Q X M v) PAll := by
  induction Q with
  | void => intro _ _; exact ⟨fun _ => False, InterpLayer.empty (Conv.refl _) (fun _ => Iff.rfl)⟩
  | unit =>
    intro _ _
    exact ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
      (FB := fun _ u => PureSteps u .star)
      (fun _ _ => InterpLayer.unit (Conv.refl _) (fun _ => Iff.rfl)) (fun _ => Iff.rfl)⟩
  | recVar => intro v hv; exact ⟨FM v, hFM v hv⟩
  | sum Q₁ Q₂ ih₁ ih₂ =>
    intro v _
    let A₁ := interpPoly Q₁ X; let A₂ := interpPoly Q₂ X; let S := Term.sumTy A₁ A₂
    have hL_ex : ∀ a, SemPoly Q₁ X PX a →
        ∃ PL, InterpLevel Φ l (subst0 a
          (.sigma .zero (.eqTy (rename (· + 1) S) (.inl (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) v))
            (allPoly Q₁ (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1)))) PL := by
      intro a ha; obtain ⟨P₁, hP₁⟩ := ih₁ a ha
      dsimp only [subst0, psubst, consSub]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one]
      refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) (FB := fun _ => P₁) ?_ (fun _ => Iff.rfl)⟩
      intro p _; rw [subst0_allPoly_sum_inner]; exact hP₁
    have hR_ex : ∀ b, SemPoly Q₂ X PX b →
        ∃ PR, InterpLevel Φ l (subst0 b
          (.sigma .zero (.eqTy (rename (· + 1) S) (.inr (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) v))
            (allPoly Q₂ (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1)))) PR := by
      intro b hb; obtain ⟨P₂, hP₂⟩ := ih₂ b hb
      dsimp only [subst0, psubst, consSub]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one]
      refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) (FB := fun _ => P₂) ?_ (fun _ => Iff.rfl)⟩
      intro p _; rw [subst0_allPoly_sum_inner]; exact hP₂
    exact ⟨_, InterpLayer.sumTy (Conv.refl _)
      (InterpLayer.sigma (Conv.refl _) (interpLevel_interpPoly Q₁ hX) (mkFamilyLevel l hL_ex) (fun _ => Iff.rfl))
      (InterpLayer.sigma (Conv.refl _) (interpLevel_interpPoly Q₂ hX) (mkFamilyLevel l hR_ex) (fun _ => Iff.rfl))
      (fun _ => Iff.rfl)⟩
  | prod Q₁ Q₂ ih₁ ih₂ =>
    intro v _
    let A₁ := interpPoly Q₁ X; let A₂ := interpPoly Q₂ X
    let Pr := Term.sigma .one A₁ (rename (· + 1) A₂)
    have hA_ex : ∀ a, SemPoly Q₁ X PX a →
        ∃ PA, InterpLevel Φ l (subst0 a
          (.sigma .zero (rename (· + 1) A₂)
            (.sigma .zero
              (.eqTy (rename (· + 2) Pr)
                (.pair .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) (rename (· + 1) A₂)) (.var 1) (.var 0))
                (rename (· + 2) v))
              (.sigma .one
                (allPoly Q₁ (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 2))
                (rename (· + 1) (allPoly Q₂ (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1))))))) PA := by
      intro a ha; obtain ⟨P₁, hP₁⟩ := ih₁ a ha
      have hB_ex : ∀ b, SemPoly Q₂ X PX b →
          ∃ PB, InterpLevel Φ l (subst0 b (psubst (liftSub (consSub a varSub))
            (.sigma .zero
              (.eqTy (rename (· + 2) Pr)
                (.pair .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) (rename (· + 1) A₂)) (.var 1) (.var 0))
                (rename (· + 2) v))
              (.sigma .one
                (allPoly Q₁ (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 2))
                (rename (· + 1) (allPoly Q₂ (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1))))))) PB := by
        intro b hb; obtain ⟨P₂, hP₂⟩ := ih₂ b hb
        dsimp only [subst0, psubst, consSub, liftSub]
        rw [psubst_lift1_ren2, psubst_lift1_ren2, psubst_lift2_renLift2, psubst_lift1_ren2,
          psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_lift_cons_rename_one]
        refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
          (FB := fun _ s => ∃ U₀ V₀ u₁ u₂, PureSteps s (.pair .one U₀ V₀ u₁ u₂) ∧
            Conv U₀ (allPoly Q₁ X M a) ∧ Conv V₀ (rename (· + 1) (allPoly Q₂ X M b)) ∧ P₁ u₁ ∧ P₂ u₂) ?_ (fun _ => Iff.rfl)⟩
        intro p _
        have hEq := subst_allPoly_prod_inner Q₁ Q₂ X M a b p
        dsimp only [psubst] at hEq; rw [hEq]
        refine InterpLayer.sigma (Conv.refl _) hP₁ (FB := fun _ => P₂) ?_ (fun _ => Iff.rfl)
        intro _ _; rw [subst0_rename_one]; exact hP₂
      dsimp only [subst0, psubst]; rw [psubst_cons_rename_one]
      exact ⟨_, InterpLayer.sigma (Conv.refl _) (interpLevel_interpPoly Q₂ hX) (mkFamilyLevel l hB_ex) (fun _ => Iff.rfl)⟩
    exact ⟨_, InterpLayer.sigma (Conv.refl _) (interpLevel_interpPoly Q₁ hX) (mkFamilyLevel l hA_ex) (fun _ => Iff.rfl)⟩

/-- Operational semantic soundness of `liftAllPoly`. -/
theorem semPoly_liftAllPoly {Φ : Nat → Option (Term → Prop)}
    (hΦ : ∀ k P, Φ k = some P → PredStepClosed P)
    (Q : PolyDesc) {l : Nat} {X M f : Term} {PX PX' : Term → Prop} {FM : Term → Term → Prop}
    (hX : InterpLevel Φ l X PX)
    (hFM : ∀ x, PX x → InterpLevel Φ l (subst0 x M) (FM x))
    (hPX' : ∀ x, PX' x → PX x)
    (hf : ∀ x, PX' x → FM x (.app .one f x)) :
    ∀ v, SemPoly Q X PX' v →
      ∀ {PAll : Term → Prop}, InterpLevel Φ l (allPoly Q X M v) PAll →
        PAll (liftAllPoly Q X M f v) := by
  induction Q with
  | void => intro _ hv _ _; exact False.elim hv
  | unit =>
    intro v hv PAll hAll
    have hc : Conv .star v := Conv.symm (pureSteps_to_conv hv)
    let res := Term.pair .zero (.eqTy .unitTy .star .star) .unitTy (.refl .star) .star
    have hps : PureSteps (liftAllPoly .unit X M f v) res :=
      PureSteps.trans (PureSteps.unitElimScrut hv) (PureSteps.single PureStep.unitElimBeta)
    have hStar : InterpLevel Φ l (allPoly .unit X M .star)
        (fun s => ∃ A₀ B₀ p u, PureSteps s (.pair .zero A₀ B₀ p u) ∧
          Conv A₀ (.eqTy .unitTy .star .star) ∧ Conv B₀ .unitTy ∧ SemEq .star .star p ∧ PureSteps u .star) :=
      InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
        (FB := fun _ u => PureSteps u .star)
        (fun _ _ => InterpLayer.unit (Conv.refl _) (fun _ => Iff.rfl)) (fun _ => Iff.rfl)
    have hres_star : (∃ A₀ B₀ p u, PureSteps res (.pair .zero A₀ B₀ p u) ∧
        Conv A₀ (.eqTy .unitTy .star .star) ∧ Conv B₀ .unitTy ∧ SemEq .star .star p ∧ PureSteps u .star) :=
      ⟨.eqTy .unitTy .star .star, .unitTy, .refl .star, .star, PureSteps.refl _, Conv.refl _, Conv.refl _,
        ⟨.star, PureSteps.refl _, Conv.refl _, Conv.refl _⟩, PureSteps.refl _⟩
    exact interpLevel_pred_step hΦ hAll hps
      ((interpLayer_det hStar hAll (conv_allPoly .unit X M hc) res).mp hres_star)
  | recVar =>
    intro v hv PAll hAll
    exact (interpLayer_det (hFM v (hPX' v hv)) hAll (Conv.refl _) _).mp (hf v hv)
  | sum Q₁ Q₂ ih₁ ih₂ =>
    intro v hv PAll hAll
    let A₁ := interpPoly Q₁ X; let A₂ := interpPoly Q₂ X; let S := Term.sumTy A₁ A₂
    have hsub_ren1 : ∀ (a t : Term), psubst (liftSub (consSub a varSub)) (rename (· + 1) (rename (· + 1) t)) =
        rename (· + 1) t := fun a t => by
      have := liftSubN_add 1 (consSub a varSub) (rename (· + 1) t)
      simp only [liftSubN] at this; rw [this, psubst_cons_rename_one]
    have hsub_ren2 : ∀ (a t : Term), psubst (liftSub (liftSub (consSub a varSub)))
        (rename (· + 2) (rename (· + 1) t)) = rename (· + 2) t := fun a t => by
      have := liftSubN_add 2 (consSub a varSub) (rename (· + 1) t)
      simp only [liftSubN] at this; rw [this, psubst_cons_rename_one]
    have hsub_M2 : ∀ (a : Term), psubst (liftSub (liftSub (consSub a varSub)))
        (rename (liftRen (· + 1)) (rename (liftRen (· + 1)) M)) = rename (liftRen (· + 1)) M := fun a => by
      have := liftSubN_lift_add 1 (consSub a varSub) (rename (liftRen (· + 1)) M)
      simp only [liftSubN] at this; rw [this, psubst_lift_cons_rename_one]
    have hsub_M3 : ∀ (a : Term), psubst (liftSub (liftSub (liftSub (consSub a varSub))))
        (rename (liftRen (· + 2)) (rename (liftRen (· + 1)) M)) = rename (liftRen (· + 2)) M := fun a => by
      have := liftSubN_lift_add 2 (consSub a varSub) (rename (liftRen (· + 1)) M)
      simp only [liftSubN] at this; rw [this, psubst_lift_cons_rename_one]
    rcases hv with ⟨A₀, B₀, a, hps, hcA₀, hcB₀, ha⟩ | ⟨A₀, B₀, b, hps, hcA₀, hcB₀, hb⟩
    · let w := Term.inl A₁ A₂ a
      have hc : Conv w v := Conv.symm (Conv.trans (pureSteps_to_conv hps) (Conv.inl_types hcA₀ hcB₀))
      have ha' : SemPoly Q₁ X PX a := semPoly_mono Q₁ X hPX' a ha
      obtain ⟨P₁, hP₁⟩ := interpLevel_allPoly_ex Q₁ hX hFM a ha'
      have hLift₁ : P₁ (liftAllPoly Q₁ X M f a) := ih₁ a ha hP₁
      let L_w := Term.sigma .zero
        (.eqTy (rename (· + 1) S) (.inl (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) w))
        (allPoly Q₁ (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))
      let R_w := Term.sigma .zero
        (.eqTy (rename (· + 1) S) (.inr (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) w))
        (allPoly Q₂ (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))
      let res := Term.inl (.sigma .zero A₁ L_w) (.sigma .zero A₂ R_w)
        (.pair .zero A₁ L_w a
          (.pair .zero (.eqTy S w w)
            (allPoly Q₁ (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) a))
            (.refl w) (liftAllPoly Q₁ X M f a)))
      have hps_res : PureSteps (liftAllPoly (.sum Q₁ Q₂) X M f v) res := by
        refine PureSteps.trans (PureSteps.caseSumScrut hps) (PureSteps.step PureStep.caseSumInl ?_)
        have hS1 : ∀ t, psubst (liftSub (consSub a varSub)) (rename (· + 1) t) = rename (· + 1) (psubst (consSub a varSub) t) := fun t => by
          have := liftSubN_add 1 (consSub a varSub) t; simpa [liftSubN] using this
        dsimp only [liftAllPoly, subst0, res, L_w, R_w, w, S, A₁, A₂]
        simp only [psubst, liftSub, consSub, rename, psubst_allPoly, psubst_liftAllPoly, psubst_interpPoly,
          hS1, psubst_cons_rename_one, hsub_ren2, psubst_lift_cons_rename_one, hsub_M2, hsub_M3, rename_interpPoly]
        exact PureSteps.refl _
      have hw_sem : SemPoly (.sum Q₁ Q₂) X PX w := Or.inl ⟨A₁, A₂, a, PureSteps.refl _, Conv.refl _, Conv.refl _, ha'⟩
      obtain ⟨P_w, hAll_w⟩ := interpLevel_allPoly_ex (.sum Q₁ Q₂) hX hFM w hw_sem
      have hL_sub : subst0 a L_w = .sigma .zero (.eqTy S w w)
          (allPoly Q₁ (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) a)) := by
        dsimp only [L_w, subst0, psubst, consSub]
        rw [psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one,
          psubst_allPoly, psubst_lift1_ren2, psubst_lift2_renLift2]; rfl
      have hInner : InterpLevel Φ l (subst0 a L_w)
          (fun s => ∃ U₀ V₀ p u, PureSteps s (.pair .zero U₀ V₀ p u) ∧ Conv U₀ (.eqTy S w w) ∧
            Conv V₀ (allPoly Q₁ (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) a)) ∧
            SemEq w w p ∧ P₁ u) := by
        rw [hL_sub]
        refine InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
          (FB := fun _ => P₁) (fun p _ => ?_) (fun _ => Iff.rfl)
        dsimp only [subst0]; rw [psubst_allPoly, psubst_cons_rename_one, psubst_lift_cons_rename_one, psubst_cons_rename_one]
        exact hP₁
      have hIn_inner := interpLevel_sigma_intro (by rw [← hL_sub]; exact hInner)
        (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) ⟨w, PureSteps.refl _, Conv.refl _, Conv.refl _⟩
        (by dsimp only [subst0]; rw [psubst_allPoly, psubst_cons_rename_one, psubst_lift_cons_rename_one, psubst_cons_rename_one]; exact hP₁) hLift₁
      have hSL_ex : ∀ a', SemPoly Q₁ X PX a' → ∃ PL, InterpLevel Φ l (subst0 a' L_w) PL := by
        intro a' ha''
        obtain ⟨P₁', hP₁'⟩ := interpLevel_allPoly_ex Q₁ hX hFM a' ha''
        dsimp only [L_w, subst0, psubst, consSub]
        rw [psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one]
        refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) (FB := fun _ => P₁') ?_ (fun _ => Iff.rfl)⟩
        intro p _; rw [subst0_allPoly_sum_inner]; exact hP₁'
      have hSL : InterpLevel Φ l (.sigma .zero A₁ L_w) _ :=
        InterpLayer.sigma (Conv.refl _) (interpLevel_interpPoly Q₁ hX) (mkFamilyLevel l hSL_ex) (fun _ => Iff.rfl)
      have hIn_L := interpLevel_sigma_intro hSL (interpLevel_interpPoly Q₁ hX) ha' hInner hIn_inner
      have hRes_w : P_w res := interpLevel_sumTy_inl_intro hAll_w hSL hIn_L
      exact interpLevel_pred_step hΦ hAll hps_res
        ((interpLayer_det hAll_w hAll (conv_allPoly (.sum Q₁ Q₂) X M hc) res).mp hRes_w)
    · let w := Term.inr A₁ A₂ b
      have hc : Conv w v := Conv.symm (Conv.trans (pureSteps_to_conv hps) (Conv.inr_types hcA₀ hcB₀))
      have hb' : SemPoly Q₂ X PX b := semPoly_mono Q₂ X hPX' b hb
      obtain ⟨P₂, hP₂⟩ := interpLevel_allPoly_ex Q₂ hX hFM b hb'
      have hLift₂ : P₂ (liftAllPoly Q₂ X M f b) := ih₂ b hb hP₂
      let L_w := Term.sigma .zero
        (.eqTy (rename (· + 1) S) (.inl (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) w))
        (allPoly Q₁ (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))
      let R_w := Term.sigma .zero
        (.eqTy (rename (· + 1) S) (.inr (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) w))
        (allPoly Q₂ (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))
      let res := Term.inr (.sigma .zero A₁ L_w) (.sigma .zero A₂ R_w)
        (.pair .zero A₂ R_w b
          (.pair .zero (.eqTy S w w)
            (allPoly Q₂ (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) b))
            (.refl w) (liftAllPoly Q₂ X M f b)))
      have hps_res : PureSteps (liftAllPoly (.sum Q₁ Q₂) X M f v) res := by
        refine PureSteps.trans (PureSteps.caseSumScrut hps) (PureSteps.step PureStep.caseSumInr ?_)
        have hS1 : ∀ t, psubst (liftSub (consSub b varSub)) (rename (· + 1) t) = rename (· + 1) (psubst (consSub b varSub) t) := fun t => by
          have := liftSubN_add 1 (consSub b varSub) t; simpa [liftSubN] using this
        dsimp only [liftAllPoly, subst0, res, L_w, R_w, w, S, A₁, A₂]
        simp only [psubst, liftSub, consSub, rename, psubst_allPoly, psubst_liftAllPoly, psubst_interpPoly,
          hS1, psubst_cons_rename_one, hsub_ren2, psubst_lift_cons_rename_one, hsub_M2, hsub_M3, rename_interpPoly]
        exact PureSteps.refl _
      have hw_sem : SemPoly (.sum Q₁ Q₂) X PX w := Or.inr ⟨A₁, A₂, b, PureSteps.refl _, Conv.refl _, Conv.refl _, hb'⟩
      obtain ⟨P_w, hAll_w⟩ := interpLevel_allPoly_ex (.sum Q₁ Q₂) hX hFM w hw_sem
      have hR_sub : subst0 b R_w = .sigma .zero (.eqTy S w w)
          (allPoly Q₂ (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) b)) := by
        dsimp only [R_w, subst0, psubst, consSub]
        rw [psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one,
          psubst_allPoly, psubst_lift1_ren2, psubst_lift2_renLift2]; rfl
      have hInner : InterpLevel Φ l (subst0 b R_w)
          (fun s => ∃ U₀ V₀ p u, PureSteps s (.pair .zero U₀ V₀ p u) ∧ Conv U₀ (.eqTy S w w) ∧
            Conv V₀ (allPoly Q₂ (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) b)) ∧
            SemEq w w p ∧ P₂ u) := by
        rw [hR_sub]
        refine InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
          (FB := fun _ => P₂) (fun p _ => ?_) (fun _ => Iff.rfl)
        dsimp only [subst0]; rw [psubst_allPoly, psubst_cons_rename_one, psubst_lift_cons_rename_one, psubst_cons_rename_one]
        exact hP₂
      have hIn_inner := interpLevel_sigma_intro (by rw [← hR_sub]; exact hInner)
        (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) ⟨w, PureSteps.refl _, Conv.refl _, Conv.refl _⟩
        (by dsimp only [subst0]; rw [psubst_allPoly, psubst_cons_rename_one, psubst_lift_cons_rename_one, psubst_cons_rename_one]; exact hP₂) hLift₂
      have hSR_ex : ∀ b', SemPoly Q₂ X PX b' → ∃ PR, InterpLevel Φ l (subst0 b' R_w) PR := by
        intro b' hb''
        obtain ⟨P₂', hP₂'⟩ := interpLevel_allPoly_ex Q₂ hX hFM b' hb''
        dsimp only [R_w, subst0, psubst, consSub]
        rw [psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one]
        refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) (FB := fun _ => P₂') ?_ (fun _ => Iff.rfl)⟩
        intro p _; rw [subst0_allPoly_sum_inner]; exact hP₂'
      have hSR : InterpLevel Φ l (.sigma .zero A₂ R_w) _ :=
        InterpLayer.sigma (Conv.refl _) (interpLevel_interpPoly Q₂ hX) (mkFamilyLevel l hSR_ex) (fun _ => Iff.rfl)
      have hIn_R := interpLevel_sigma_intro hSR (interpLevel_interpPoly Q₂ hX) hb' hInner hIn_inner
      have hRes_w : P_w res := interpLevel_sumTy_inr_intro hAll_w hSR hIn_R
      exact interpLevel_pred_step hΦ hAll hps_res
        ((interpLayer_det hAll_w hAll (conv_allPoly (.sum Q₁ Q₂) X M hc) res).mp hRes_w)
  | prod Q₁ Q₂ ih₁ ih₂ =>
    intro v ⟨A₀, B₀, a, b, hps, hcA₀, hcB₀, ha, hb⟩ PAll hAll
    let A₁ := interpPoly Q₁ X; let A₂ := interpPoly Q₂ X
    let Pr := Term.sigma .one A₁ (rename (· + 1) A₂)
    let w := Term.pair .one A₁ (rename (· + 1) A₂) a b
    have hc : Conv w v := Conv.symm (Conv.trans (pureSteps_to_conv hps) (Conv.pair_types hcA₀ hcB₀))
    have ha' : SemPoly Q₁ X PX a := semPoly_mono Q₁ X hPX' a ha
    have hb' : SemPoly Q₂ X PX b := semPoly_mono Q₂ X hPX' b hb
    obtain ⟨P₁, hP₁⟩ := interpLevel_allPoly_ex Q₁ hX hFM a ha'
    obtain ⟨P₂, hP₂⟩ := interpLevel_allPoly_ex Q₂ hX hFM b hb'
    have hLift₁ : P₁ (liftAllPoly Q₁ X M f a) := ih₁ a ha hP₁
    have hLift₂ : P₂ (liftAllPoly Q₂ X M f b) := ih₂ b hb hP₂
    let C1 := Term.sigma .zero (rename (· + 1) A₂)
      (.sigma .zero
        (.eqTy (rename (· + 2) Pr)
          (.pair .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) (rename (· + 1) A₂)) (.var 1) (.var 0))
          (rename (· + 2) w))
        (.sigma .one
          (allPoly Q₁ (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 2))
          (rename (· + 1) (allPoly Q₂ (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1)))))
    let C2 := Term.sigma .zero
      (.eqTy (rename (· + 1) Pr)
        (.pair .one (rename (· + 1) A₁) (rename (liftRen (· + 1)) (rename (· + 1) A₂))
          (rename (· + 1) a) (.var 0))
        (rename (· + 1) w))
      (.sigma .one
        (allPoly Q₁ (rename (· + 2) X) (rename (liftRen (· + 2)) M) (rename (· + 2) a))
        (rename (· + 1) (allPoly Q₂ (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))))
    let C3 := Term.sigma .one
      (allPoly Q₁ (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) a))
      (rename (· + 1) (allPoly Q₂ (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) b)))
    let res := Term.pair .zero A₁ C1 a
      (.pair .zero A₂ C2 b
        (.pair .zero (.eqTy Pr w w) C3 (.refl w)
          (.pair .one (allPoly Q₁ X M a) (rename (· + 1) (allPoly Q₂ X M b))
            (liftAllPoly Q₁ X M f a) (liftAllPoly Q₂ X M f b))))
    have hps_res : PureSteps (liftAllPoly (.prod Q₁ Q₂) X M f v) res := by
      refine PureSteps.trans (PureSteps.letPairScrut hps) (PureSteps.step PureStep.letPairBeta ?_)
      let τ := consSub b (consSub a varSub)
      have h2_0 : ∀ t, psubst τ (rename (· + 2) t) = t := psubst_cons2_rename_two a b
      have hM_0 : psubst (liftSub τ) (rename (liftRen (· + 2)) M) = M := psubst_cons2_lift_renameLift2 a b M
      have h1 : ∀ t, psubst (liftSub τ) (rename (· + 1) (rename (· + 2) t)) = rename (· + 1) t := fun t => by
        have := liftSubN_add 1 τ (rename (· + 2) t); simp only [liftSubN] at this; rw [this, h2_0]
      have h2 : ∀ t, psubst (liftSub (liftSub τ)) (rename (· + 2) (rename (· + 2) t)) = rename (· + 2) t := fun t => by
        have := liftSubN_add 2 τ (rename (· + 2) t); simp only [liftSubN] at this; rw [this, h2_0]
      have h3 : ∀ t, psubst (liftSub (liftSub (liftSub τ))) (rename (· + 3) (rename (· + 2) t)) = rename (· + 3) t := fun t => by
        have := liftSubN_add 3 τ (rename (· + 2) t); simp only [liftSubN] at this; rw [this, h2_0]
      have hM1 : psubst (liftSub (liftSub τ)) (rename (liftRen (· + 1)) (rename (liftRen (· + 2)) M)) = rename (liftRen (· + 1)) M := by
        have := liftSubN_lift_add 1 τ (rename (liftRen (· + 2)) M); simp only [liftSubN] at this; rw [this, hM_0]
      have hM2 : psubst (liftSub (liftSub (liftSub τ))) (rename (liftRen (· + 2)) (rename (liftRen (· + 2)) M)) = rename (liftRen (· + 2)) M := by
        have := liftSubN_lift_add 2 τ (rename (liftRen (· + 2)) M); simp only [liftSubN] at this; rw [this, hM_0]
      have hM3 : psubst (liftSub (liftSub (liftSub (liftSub τ)))) (rename (liftRen (· + 3)) (rename (liftRen (· + 2)) M)) = rename (liftRen (· + 3)) M := by
        have := liftSubN_lift_add 3 τ (rename (liftRen (· + 2)) M); simp only [liftSubN] at this; rw [this, hM_0]
      have hS0 : ∀ (σ' : Nat → Term) (t : Term), psubst (liftSub σ') (rename (· + 1) t) = rename (· + 1) (psubst σ' t) := fun σ' t => by
        have := liftSubN_add 1 σ' t; simpa [liftSubN] using this
      have hS2 : ∀ t, psubst (liftSub (liftSub τ)) (rename (· + 2) t) = rename (· + 2) (psubst τ t) := fun t => by
        have := liftSubN_add 2 τ t; simpa [liftSubN] using this
      have hL1 : ∀ t, psubst (liftSub (liftSub τ)) (rename (liftRen (· + 1)) t) = rename (liftRen (· + 1)) (psubst (liftSub τ) t) := fun t => by
        have := liftSubN_lift_add 1 τ t; simpa [liftSubN] using this
      have hL2 : ∀ t, psubst (liftSub (liftSub (liftSub τ))) (rename (liftRen (· + 2)) t) = rename (liftRen (· + 2)) (psubst (liftSub τ) t) := fun t => by
        have := liftSubN_lift_add 2 τ t; simpa [liftSubN] using this
      have ha_r2 : liftSub (liftSub τ) 3 = rename (· + 2) a := by
        change rename (· + 1) (rename (· + 1) a) = rename (· + 2) a; rw [rename_rename]
      dsimp only [liftAllPoly, subst2, res, C1, C2, C3, w, Pr, A₁, A₂]
      change PureSteps (psubst τ _) _
      simp only [psubst, hS0, hS2, hL1, hL2, psubst_allPoly, psubst_liftAllPoly, psubst_interpPoly,
        h2_0, h3, hM_0, hM3, ha_r2, rename_interpPoly]
      exact PureSteps.refl _
    have hw_sem : SemPoly (.prod Q₁ Q₂) X PX w :=
      ⟨A₁, rename (· + 1) A₂, a, b, PureSteps.refl _, Conv.refl _, Conv.refl _, ha', hb'⟩
    obtain ⟨P_w, hAll_w⟩ := interpLevel_allPoly_ex (.prod Q₁ Q₂) hX hFM w hw_sem
    have hC1_sub : subst0 a C1 = .sigma .zero A₂ C2 := by
      have hs := liftSubN_add 1 (liftSub (liftSub (consSub a varSub)))
        (allPoly Q₂ (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1))
      simp only [liftSubN] at hs
      dsimp only [C1, C2, subst0, psubst]
      rw [psubst_cons_rename_one, hs, psubst_allPoly, psubst_allPoly,
        psubst_lift1_ren2, psubst_lift1_ren2, psubst_lift2_renLift2, psubst_lift1_ren2,
        psubst_lift2_ren3, psubst_lift3_renLift3]
      dsimp only [psubst]
      have ha2 : liftSub (liftSub (consSub a varSub)) 2 = rename (· + 2) a := liftSubN_consSub_zero 2 a
      rw [ha2]; rfl
    have hC2_sub : subst0 b C2 = .sigma .zero (.eqTy Pr w w) C3 := by
      have hs := liftSubN_add 1 (liftSub (consSub b varSub))
        (allPoly Q₂ (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))
      simp only [liftSubN] at hs
      dsimp only [C2, C3, subst0, psubst, consSub]
      rw [psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_lift_cons_rename_one,
        hs, psubst_allPoly, psubst_allPoly, psubst_lift1_ren2, psubst_lift2_renLift2, psubst_lift1_ren2]; rfl
    have hC3_sub : subst0 (.refl w) C3 = .sigma .one (allPoly Q₁ X M a) (rename (· + 1) (allPoly Q₂ X M b)) := by
      have hs := liftSubN_add 1 (consSub (.refl w) varSub)
        (allPoly Q₂ (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) b))
      simp only [liftSubN] at hs
      dsimp only [C3, subst0, psubst]
      rw [hs, psubst_allPoly, psubst_allPoly, psubst_cons_rename_one, psubst_cons_rename_one,
        psubst_cons_rename_one, psubst_lift_cons_rename_one]
    have hPairAll : InterpLevel Φ l (subst0 (.refl w) C3)
        (fun s => ∃ U₀ V₀ u₁ u₂, PureSteps s (.pair .one U₀ V₀ u₁ u₂) ∧
          Conv U₀ (allPoly Q₁ X M a) ∧ Conv V₀ (rename (· + 1) (allPoly Q₂ X M b)) ∧ P₁ u₁ ∧ P₂ u₂) := by
      rw [hC3_sub]
      refine InterpLayer.sigma (Conv.refl _) hP₁ (FB := fun _ => P₂) ?_ (fun _ => Iff.rfl)
      intro _ _; rw [subst0_rename_one]; exact hP₂
    have hInPair := interpLevel_sigma_intro (by rw [← hC3_sub]; exact hPairAll) hP₁ hLift₁
      (by rw [subst0_rename_one]; exact hP₂) hLift₂
    have hC2_interp : InterpLevel Φ l (subst0 b C2)
        (fun s => ∃ U₀ V₀ p u, PureSteps s (.pair .zero U₀ V₀ p u) ∧ Conv U₀ (.eqTy Pr w w) ∧
          Conv V₀ C3 ∧ SemEq w w p ∧
          (∃ W₀ Z₀ u₁ u₂, PureSteps u (.pair .one W₀ Z₀ u₁ u₂) ∧
            Conv W₀ (allPoly Q₁ X M a) ∧ Conv Z₀ (rename (· + 1) (allPoly Q₂ X M b)) ∧ P₁ u₁ ∧ P₂ u₂)) := by
      rw [hC2_sub]
      refine InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) ?_ (fun _ => Iff.rfl)
      intro p _
      have hp_eq : subst0 p C3 = subst0 (.refl w) C3 := by
        have hs := liftSubN_add 1 (consSub p varSub)
          (allPoly Q₂ (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) b))
        simp only [liftSubN] at hs
        rw [hC3_sub]; dsimp only [C3, subst0, psubst]
        rw [hs, psubst_allPoly, psubst_allPoly, psubst_cons_rename_one, psubst_cons_rename_one,
          psubst_cons_rename_one, psubst_lift_cons_rename_one]
      rw [hp_eq]; exact hPairAll
    have hInC2 := interpLevel_sigma_intro (by rw [← hC2_sub]; exact hC2_interp)
      (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) ⟨w, PureSteps.refl _, Conv.refl _, Conv.refl _⟩
      hPairAll hInPair
    have hC2_all : ∀ b', SemPoly Q₂ X PX b' → ∃ P2', InterpLevel Φ l (subst0 b' C2) P2' := by
      intro b' hb''
      obtain ⟨P₂', hP₂'⟩ := interpLevel_allPoly_ex Q₂ hX hFM b' hb''
      dsimp only [C2, subst0, psubst, consSub]
      rw [psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_lift_cons_rename_one]
      refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
        (FB := fun _ s => ∃ W₀ Z₀ u₁ u₂, PureSteps s (.pair .one W₀ Z₀ u₁ u₂) ∧
          Conv W₀ (allPoly Q₁ X M a) ∧ Conv Z₀ (rename (· + 1) (allPoly Q₂ X M b')) ∧ P₁ u₁ ∧ P₂' u₂) ?_ (fun _ => Iff.rfl)⟩
      intro p _
      have hs1 := liftSubN_add 1 (liftSub (consSub b' varSub))
        (allPoly Q₂ (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))
      have hs2 := liftSubN_add 1 (consSub p varSub)
        (psubst (liftSub (consSub b' varSub)) (allPoly Q₂ (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1)))
      simp only [liftSubN] at hs1 hs2
      dsimp only [subst0, psubst]
      rw [hs1, hs2, psubst_allPoly, psubst_lift1_ren2, psubst_lift2_renLift2, psubst_lift1_ren2,
        psubst_allPoly, psubst_cons_rename_one, psubst_lift_cons_rename_one, psubst_cons_rename_one,
        psubst_allPoly, psubst_lift1_ren2, psubst_lift2_renLift2, psubst_allPoly,
        psubst_cons_rename_one, psubst_lift_cons_rename_one]
      change InterpLevel Φ l (.sigma .one (allPoly Q₁ X M a) (rename (· + 1) (allPoly Q₂ X M (subst0 p (rename (· + 1) b'))))) _
      rw [subst0_rename_one]
      refine InterpLayer.sigma (Conv.refl _) hP₁ (FB := fun _ => P₂') ?_ (fun _ => Iff.rfl)
      intro _ _; rw [subst0_rename_one]; exact hP₂'
    have hC1_sig : InterpLevel Φ l (.sigma .zero A₂ C2) _ :=
      InterpLayer.sigma (Conv.refl _) (interpLevel_interpPoly Q₂ hX) (mkFamilyLevel l hC2_all) (fun _ => Iff.rfl)
    have hInC1 := interpLevel_sigma_intro hC1_sig (interpLevel_interpPoly Q₂ hX) hb' hC2_interp hInC2
    have hRes_w : P_w res := interpLevel_sigma_intro hAll_w (interpLevel_interpPoly Q₁ hX) ha'
      (by rw [hC1_sub]; exact hC1_sig) hInC1
    exact interpLevel_pred_step hΦ hAll hps_res
      ((interpLayer_det hAll_w hAll (conv_allPoly (.prod Q₁ Q₂) X M hc) res).mp hRes_w)


end DisplayedSelf.Core.Consistency
