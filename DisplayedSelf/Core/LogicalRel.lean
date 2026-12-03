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

theorem liftSubN_consSub_add (n : Nat) (u : Term) (i : Nat) :
    liftSubN n (consSub u varSub) (i + (n + 1)) = .var (i + n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change rename (· + 1) (liftSubN k (consSub u varSub) (i + (k + 1))) = .var (i + (k + 1))
    rw [ih]; rfl

theorem liftSubN_consSub_zero (n : Nat) (u : Term) :
    liftSubN n (consSub u varSub) n = rename (· + n) u := by
  induction n with
  | zero => exact (rename_id u).symm
  | succ k ih =>
    change rename (· + 1) (liftSubN k (consSub u varSub) k) = rename (· + (k + 1)) u
    rw [ih, rename_rename]; exact rename_ext u (fun _ => Nat.add_assoc _ _ _)

theorem psubst_liftN_renameAdd (n : Nat) (u t : Term) :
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

theorem psubst_lift1_ren2 (u t : Term) :
    psubst (liftSub (consSub u varSub)) (rename (· + 2) t) = rename (· + 1) t :=
  psubst_liftN_renameAdd 1 u t

theorem psubst_lift2_ren3 (u t : Term) :
    psubst (liftSub (liftSub (consSub u varSub))) (rename (· + 3) t) = rename (· + 2) t :=
  psubst_liftN_renameAdd 2 u t

theorem psubst_lift2_renLift2 (u M : Term) :
    psubst (liftSub (liftSub (consSub u varSub))) (rename (liftRen (· + 2)) M) =
      rename (liftRen (· + 1)) M := psubst_liftN_renameLiftAdd 1 u M

theorem psubst_lift3_renLift3 (u M : Term) :
    psubst (liftSub (liftSub (liftSub (consSub u varSub)))) (rename (liftRen (· + 3)) M) =
      rename (liftRen (· + 2)) M := psubst_liftN_renameLiftAdd 2 u M

theorem psubst_cons2_lift_renameLift2 (a b M : Term) :
    psubst (liftSub (consSub b (consSub a varSub))) (rename (liftRen (· + 2)) M) = M := by
  rw [psubst_rename]
  have h : psubst (fun i => liftSub (consSub b (consSub a varSub)) (liftRen (· + 2) i)) M =
      psubst varSub M := psubst_ext M (fun | 0 => rfl | _ + 1 => rfl)
  exact h.trans (psubst_varSub M)

theorem conv_allPoly (Q : PPolyDesc) (Pa X M : Term) {v₁ v₂ : Term} (hc : Conv v₁ v₂) :
    Conv (allPoly Q Pa X M v₁) (allPoly Q Pa X M v₂) :=
  Conv.map (fun hp => ParRed.allPoly Q (.refl Pa) (.refl X) (.refl M) hp) hc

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

/-- Layerwise operational semantic predicate for `interpPoly Q Pa X`, where `PPa` interprets the
uniform payload parameter `Pa` and `PX` the recursive carrier `X`. -/
def SemPoly : PPolyDesc → (Pa X : Term) → (PPa PX : Term → Prop) → Term → Prop
  | .void,       _, _, _, _,  _ => False
  | .unit,       _, _, _, _,  u => PureSteps u .star
  | .param,      _, _, PPa, _, t => PPa t
  | .recVar,     _, _, _, PX, t => PX t
  | .sum Q₁ Q₂,  Pa, X, PPa, PX, s =>
      (∃ A₀ B₀ a, PureSteps s (.inl A₀ B₀ a) ∧
        Conv A₀ (interpPoly Q₁ Pa X) ∧ Conv B₀ (interpPoly Q₂ Pa X) ∧ SemPoly Q₁ Pa X PPa PX a) ∨
      (∃ A₀ B₀ b, PureSteps s (.inr A₀ B₀ b) ∧
        Conv A₀ (interpPoly Q₁ Pa X) ∧ Conv B₀ (interpPoly Q₂ Pa X) ∧ SemPoly Q₂ Pa X PPa PX b)
  | .prod Q₁ Q₂, Pa, X, PPa, PX, p =>
      ∃ A₀ B₀ a b, PureSteps p (.pair .one A₀ B₀ a b) ∧
        Conv A₀ (interpPoly Q₁ Pa X) ∧ Conv B₀ (rename (· + 1) (interpPoly Q₂ Pa X)) ∧
        SemPoly Q₁ Pa X PPa PX a ∧ SemPoly Q₂ Pa X PPa PX b

theorem semPoly_congr (Q : PPolyDesc) {Pa Pa' X X' : Term} {PPa PPa' PX PX' : Term → Prop}
    (hPa : Conv Pa Pa') (hX : Conv X X')
    (hP : ∀ t, PPa t → PPa' t) (himp : ∀ t, PX t → PX' t) :
    ∀ v, SemPoly Q Pa X PPa PX v → SemPoly Q Pa' X' PPa' PX' v := by
  induction Q with
  | void | unit => intro _ h; exact h
  | param => intro v h; exact hP v h
  | recVar => intro v h; exact himp v h
  | sum Q₁ Q₂ ih₁ ih₂ =>
    intro _ h
    rcases h with ⟨A₀, B₀, a, hs, hcA, hcB, ha⟩ | ⟨A₀, B₀, b, hs, hcA, hcB, hb⟩
    · exact Or.inl ⟨A₀, B₀, a, hs, hcA.trans (Conv.interpPoly Q₁ hPa hX),
        hcB.trans (Conv.interpPoly Q₂ hPa hX), ih₁ a ha⟩
    · exact Or.inr ⟨A₀, B₀, b, hs, hcA.trans (Conv.interpPoly Q₁ hPa hX),
        hcB.trans (Conv.interpPoly Q₂ hPa hX), ih₂ b hb⟩
  | prod Q₁ Q₂ ih₁ ih₂ =>
    intro _ ⟨A₀, B₀, a, b, hp, hcA, hcB, ha, hb⟩
    exact ⟨A₀, B₀, a, b, hp, hcA.trans (Conv.interpPoly Q₁ hPa hX),
      hcB.trans (Conv.rename _ (Conv.interpPoly Q₂ hPa hX)), ih₁ a ha, ih₂ b hb⟩

theorem semPoly_mono (Q : PPolyDesc) (Pa X : Term) {PPa P₁ P₂ : Term → Prop}
    (himp : ∀ t, P₁ t → P₂ t) : ∀ v, SemPoly Q Pa X PPa P₁ v → SemPoly Q Pa X PPa P₂ v :=
  semPoly_congr Q (Conv.refl _) (Conv.refl _) (fun _ h => h) himp

theorem semPoly_step (Q : PPolyDesc) {Pa X : Term} {PPa PX : Term → Prop}
    (hPPa : PredStepClosed PPa) (hPX : PredStepClosed PX) :
    PredStepClosed (SemPoly Q Pa X PPa PX) := by
  intro t₁ t₂ hps h
  cases Q with
  | void => exact h
  | unit => exact PureSteps.trans hps h
  | param => exact hPPa hps h
  | recVar => exact hPX hps h
  | sum Q₁ Q₂ =>
    rcases h with ⟨A₀, B₀, a, hs, hcA, hcB, ha⟩ | ⟨A₀, B₀, b, hs, hcA, hcB, hb⟩
    · exact Or.inl ⟨A₀, B₀, a, PureSteps.trans hps hs, hcA, hcB, ha⟩
    · exact Or.inr ⟨A₀, B₀, b, PureSteps.trans hps hs, hcA, hcB, hb⟩
  | prod Q₁ Q₂ =>
    obtain ⟨A₀, B₀, a, b, hp, hcA, hcB, ha, hb⟩ := h
    exact ⟨A₀, B₀, a, b, PureSteps.trans hps hp, hcA, hcB, ha, hb⟩

/-- Height-stratified operational semantic predicate for `.box P Pa`. -/
def SemBoxAt (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) : Nat → Term → Prop
  | 0,     _ => False
  | h + 1, t => ∃ Pb v, PureSteps t (.roll P Pb v) ∧ Conv Pb Pa ∧
      SemPoly P Pa (.box P Pa) PPa (SemBoxAt P Pa PPa h) v

/-- Operational semantic predicate for `.box P Pa`. -/
def SemBox (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) (t : Term) : Prop :=
  ∃ h : Nat, SemBoxAt P Pa PPa h t

theorem semBoxAt_step (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) (h : Nat) :
    PredStepClosed (SemBoxAt P Pa PPa h) := by
  intro _ _ hps ht
  cases h with
  | zero => exact ht
  | succ _ => obtain ⟨Pb, v, hr, hc, hv⟩ := ht; exact ⟨Pb, v, PureSteps.trans hps hr, hc, hv⟩

theorem semBox_step (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) :
    PredStepClosed (SemBox P Pa PPa) :=
  fun hps ⟨h, ht⟩ => ⟨h, semBoxAt_step P Pa PPa h hps ht⟩

theorem semBoxAt_mono (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) :
    ∀ t, SemBoxAt P Pa PPa h₁ t → SemBoxAt P Pa PPa h₂ t := by
  induction h₁ generalizing h₂ with
  | zero => intro _ h; exact False.elim h
  | succ k₁ ih =>
    cases h₂ with
    | zero => exact absurd hle (Nat.not_succ_le_zero k₁)
    | succ k₂ =>
      intro _ ⟨Pb, v, hr, hc, hv⟩
      exact ⟨Pb, v, hr, hc, semPoly_mono P Pa (.box P Pa) (ih (Nat.le_of_succ_le_succ hle)) v hv⟩

theorem semBoxAt_congr (P : PPolyDesc) {Pa Pa' : Term} {PPa PPa' : Term → Prop}
    (hPa : Conv Pa Pa') (hP : ∀ t, PPa t → PPa' t) :
    ∀ (h : Nat) (t : Term), SemBoxAt P Pa PPa h t → SemBoxAt P Pa' PPa' h t
  | 0, _, h => h
  | h + 1, _, ⟨Pb, v, hr, hc, hv⟩ =>
      ⟨Pb, v, hr, hc.trans hPa,
        semPoly_congr P hPa (Conv.box_cong P hPa) hP (semBoxAt_congr P hPa hP h) v hv⟩

theorem semBox_congr (P : PPolyDesc) {Pa Pa' : Term} {PPa PPa' : Term → Prop}
    (hPa : Conv Pa Pa') (hP : ∀ t, PPa t ↔ PPa' t) (t : Term) :
    SemBox P Pa PPa t ↔ SemBox P Pa' PPa' t :=
  ⟨fun ⟨h, ht⟩ => ⟨h, semBoxAt_congr P hPa (fun t => (hP t).mp) h t ht⟩,
   fun ⟨h, ht⟩ => ⟨h, semBoxAt_congr P hPa.symm (fun t => (hP t).mpr) h t ht⟩⟩

theorem semPoly_semBox_bounded (P Q : PPolyDesc) {Pa : Term} {PPa : Term → Prop} {v : Term}
    (hv : SemPoly Q Pa (.box P Pa) PPa (SemBox P Pa PPa) v) :
    ∃ h : Nat, SemPoly Q Pa (.box P Pa) PPa (SemBoxAt P Pa PPa h) v := by
  induction Q generalizing v with
  | void => exact False.elim hv
  | unit => exact ⟨0, hv⟩
  | param => exact ⟨0, hv⟩
  | recVar => exact hv
  | sum Q₁ Q₂ ih₁ ih₂ =>
    rcases hv with ⟨A₀, B₀, a, hs, hcA, hcB, ha⟩ | ⟨A₀, B₀, b, hs, hcA, hcB, hb⟩
    · obtain ⟨h, ha'⟩ := ih₁ ha; exact ⟨h, Or.inl ⟨A₀, B₀, a, hs, hcA, hcB, ha'⟩⟩
    · obtain ⟨h, hb'⟩ := ih₂ hb; exact ⟨h, Or.inr ⟨A₀, B₀, b, hs, hcA, hcB, hb'⟩⟩
  | prod Q₁ Q₂ ih₁ ih₂ =>
    obtain ⟨A₀, B₀, a, b, hp, hcA, hcB, ha, hb⟩ := hv
    obtain ⟨h₁, ha'⟩ := ih₁ ha; obtain ⟨h₂, hb'⟩ := ih₂ hb
    exact ⟨Nat.max h₁ h₂, A₀, B₀, a, b, hp, hcA, hcB,
      semPoly_mono Q₁ Pa (.box P Pa) (semBoxAt_mono P Pa PPa (Nat.le_max_left h₁ h₂)) a ha',
      semPoly_mono Q₂ Pa (.box P Pa) (semBoxAt_mono P Pa PPa (Nat.le_max_right h₁ h₂)) b hb'⟩

/-- Operational semantic predicate for the greatest fixed point `.nuBox P Pa`: membership in some
observation-closed candidate `R` (the union of all post-fixed points of one-layer observation). -/
def SemNu (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) (t : Term) : Prop :=
  ∃ R : Term → Prop, R t ∧
    ∀ x, R x → ∀ Pa', Conv Pa' Pa → SemPoly P Pa (.nuBox P Pa) PPa R (.outNu P Pa' x)

theorem semNu_out {P : PPolyDesc} {Pa : Term} {PPa : Term → Prop} {t : Term}
    (h : SemNu P Pa PPa t) {Pa' : Term} (hc : Conv Pa' Pa) :
    SemPoly P Pa (.nuBox P Pa) PPa (SemNu P Pa PPa) (.outNu P Pa' t) :=
  let ⟨R, hR, hco⟩ := h
  semPoly_mono P Pa _ (fun _ hz => ⟨R, hz, hco⟩) _ (hco t hR Pa' hc)

theorem semNu_step (P : PPolyDesc) (Pa : Term) {PPa : Term → Prop} (hPPa : PredStepClosed PPa) :
    PredStepClosed (SemNu P Pa PPa) := by
  intro t₁ t₂ hps ⟨R, hR, hco⟩
  have hcl : PredStepClosed (fun x => ∃ y, PureSteps x y ∧ R y) :=
    fun h ⟨y, h', hy⟩ => ⟨y, PureSteps.trans h h', hy⟩
  refine ⟨fun x => ∃ y, PureSteps x y ∧ R y, ⟨t₂, hps, hR⟩, ?_⟩
  rintro x ⟨y, hxy, hy⟩ Pa' hc
  exact semPoly_step P hPPa hcl (PureSteps.outNuScrut hxy)
    (semPoly_mono P Pa _ (fun z hz => ⟨z, PureSteps.refl _, hz⟩) _ (hco y hy Pa' hc))

theorem semNu_congr (P : PPolyDesc) {Pa Pa' : Term} {PPa PPa' : Term → Prop}
    (hPa : Conv Pa Pa') (hP : ∀ t, PPa t → PPa' t) {t : Term} :
    SemNu P Pa PPa t → SemNu P Pa' PPa' t :=
  fun ⟨R, hR, hco⟩ => ⟨R, hR, fun x hx Pb hc =>
    semPoly_congr P hPa (Conv.nuBox_cong P hPa) hP (fun _ h => h) _ (hco x hx Pb (hc.trans hPa.symm))⟩

/-- Layerwise operational semantic predicate for `interpIPoly I D_root D Pa env`; `PX j` interprets
the recursive family `ibox I D_root Pa j`. -/
def SemIPoly (I : PPolyDesc) (D_root : IPolyDesc) :
    IPolyDesc → (Pa : Term) → List Term → (PPa : Term → Prop) → (PX : Term → Term → Prop) →
      Term → Prop
  | .void, _, _, _, _, _ => False
  | .unit, _, _, _, _, u => PureSteps u .star
  | .constBox Q, _, _, _, _, t => SemBox Q .unitTy (fun u => PureSteps u .star) t
  | .param, _, _, PPa, _, t => PPa t
  | .recVar idx, _, env, _, PX, t => PX (evalPolyValExpr env I idx) t
  | .existsIdx P_k D, Pa, env, PPa, PX, s =>
      ∃ A₀ B₀ k b, PureSteps s (.pair .zero A₀ B₀ k b) ∧ Conv A₀ (.box P_k .unitTy) ∧
        Conv B₀ (interpIPoly I D_root D (rename (· + 1) Pa) (.var 0 :: shiftEnv 1 env)) ∧
        SemBox P_k .unitTy (fun u => PureSteps u .star) k ∧
        SemIPoly I D_root D Pa (k :: env) PPa PX b
  | .guardEq lhs rhs D, Pa, env, PPa, PX, s =>
      ∃ A₀ B₀ p b, PureSteps s (.pair .zero A₀ B₀ p b) ∧
        Conv A₀ (.eqTy (.box I .unitTy) (evalPolyValExpr env I lhs) (evalPolyValExpr env I rhs)) ∧
        Conv B₀ (interpIPoly I D_root D (rename (· + 1) Pa) (shiftEnv 1 env)) ∧
        SemEq (evalPolyValExpr env I lhs) (evalPolyValExpr env I rhs) p ∧
        SemIPoly I D_root D Pa env PPa PX b
  | .sum D₁ D₂, Pa, env, PPa, PX, s =>
      (∃ A₀ B₀ a, PureSteps s (.inl A₀ B₀ a) ∧
        Conv A₀ (interpIPoly I D_root D₁ Pa env) ∧ Conv B₀ (interpIPoly I D_root D₂ Pa env) ∧
        SemIPoly I D_root D₁ Pa env PPa PX a) ∨
      (∃ A₀ B₀ b, PureSteps s (.inr A₀ B₀ b) ∧
        Conv A₀ (interpIPoly I D_root D₁ Pa env) ∧ Conv B₀ (interpIPoly I D_root D₂ Pa env) ∧
        SemIPoly I D_root D₂ Pa env PPa PX b)
  | .prod D₁ D₂, Pa, env, PPa, PX, p =>
      ∃ A₀ B₀ a b, PureSteps p (.pair .one A₀ B₀ a b) ∧
        Conv A₀ (interpIPoly I D_root D₁ Pa env) ∧
        Conv B₀ (rename (· + 1) (interpIPoly I D_root D₂ Pa env)) ∧
        SemIPoly I D_root D₁ Pa env PPa PX a ∧ SemIPoly I D_root D₂ Pa env PPa PX b

theorem semIPoly_congr (I : PPolyDesc) (D_root D : IPolyDesc) {Pa Pa' : Term}
    {PPa PPa' : Term → Prop} {PX PX' : Term → Term → Prop}
    (hPa : Conv Pa Pa') (hP : ∀ t, PPa t → PPa' t) (himp : ∀ j t, PX j t → PX' j t) :
    ∀ env v, SemIPoly I D_root D Pa env PPa PX v → SemIPoly I D_root D Pa' env PPa' PX' v := by
  induction D with
  | void | unit | constBox _ => intro _ _ h; exact h
  | param => intro _ v h; exact hP v h
  | recVar idx => intro _ v h; exact himp _ v h
  | existsIdx P_k D ih =>
    intro env _ ⟨A₀, B₀, k, b, hs, hcA, hcB, hk, hb⟩
    exact ⟨A₀, B₀, k, b, hs, hcA,
      hcB.trans (Conv.interpIPoly_param I D_root D _ (Conv.rename _ hPa)), hk, ih _ b hb⟩
  | guardEq lhs rhs D ih =>
    intro env _ ⟨A₀, B₀, p, b, hs, hcA, hcB, hp, hb⟩
    exact ⟨A₀, B₀, p, b, hs, hcA,
      hcB.trans (Conv.interpIPoly_param I D_root D _ (Conv.rename _ hPa)), hp, ih _ b hb⟩
  | sum D₁ D₂ ih₁ ih₂ =>
    intro env _ h
    rcases h with ⟨A₀, B₀, a, hs, hcA, hcB, ha⟩ | ⟨A₀, B₀, b, hs, hcA, hcB, hb⟩
    · exact Or.inl ⟨A₀, B₀, a, hs, hcA.trans (Conv.interpIPoly_param I D_root D₁ env hPa),
        hcB.trans (Conv.interpIPoly_param I D_root D₂ env hPa), ih₁ _ a ha⟩
    · exact Or.inr ⟨A₀, B₀, b, hs, hcA.trans (Conv.interpIPoly_param I D_root D₁ env hPa),
        hcB.trans (Conv.interpIPoly_param I D_root D₂ env hPa), ih₂ _ b hb⟩
  | prod D₁ D₂ ih₁ ih₂ =>
    intro env _ ⟨A₀, B₀, a, b, hp, hcA, hcB, ha, hb⟩
    exact ⟨A₀, B₀, a, b, hp, hcA.trans (Conv.interpIPoly_param I D_root D₁ env hPa),
      hcB.trans (Conv.rename _ (Conv.interpIPoly_param I D_root D₂ env hPa)), ih₁ _ a ha, ih₂ _ b hb⟩

theorem semIPoly_mono (I : PPolyDesc) (D_root D : IPolyDesc) (Pa : Term) {PPa : Term → Prop}
    {PX PX' : Term → Term → Prop} (himp : ∀ j t, PX j t → PX' j t) :
    ∀ env v, SemIPoly I D_root D Pa env PPa PX v → SemIPoly I D_root D Pa env PPa PX' v :=
  semIPoly_congr I D_root D (Conv.refl _) (fun _ h => h) himp

theorem semIPoly_step (I : PPolyDesc) (D_root D : IPolyDesc) {Pa : Term} {env : List Term}
    {PPa : Term → Prop} {PX : Term → Term → Prop}
    (hPPa : PredStepClosed PPa) (hPX : ∀ j, PredStepClosed (PX j)) :
    PredStepClosed (SemIPoly I D_root D Pa env PPa PX) := by
  intro t₁ t₂ hps h
  cases D with
  | void => exact h
  | unit => exact PureSteps.trans hps h
  | constBox Q => exact semBox_step Q _ _ hps h
  | param => exact hPPa hps h
  | recVar idx => exact hPX _ hps h
  | existsIdx P_k D =>
    obtain ⟨A₀, B₀, k, b, hs, hcA, hcB, hk, hb⟩ := h
    exact ⟨A₀, B₀, k, b, PureSteps.trans hps hs, hcA, hcB, hk, hb⟩
  | guardEq lhs rhs D =>
    obtain ⟨A₀, B₀, p, b, hs, hcA, hcB, hp, hb⟩ := h
    exact ⟨A₀, B₀, p, b, PureSteps.trans hps hs, hcA, hcB, hp, hb⟩
  | sum D₁ D₂ =>
    rcases h with ⟨A₀, B₀, a, hs, hcA, hcB, ha⟩ | ⟨A₀, B₀, b, hs, hcA, hcB, hb⟩
    · exact Or.inl ⟨A₀, B₀, a, PureSteps.trans hps hs, hcA, hcB, ha⟩
    · exact Or.inr ⟨A₀, B₀, b, PureSteps.trans hps hs, hcA, hcB, hb⟩
  | prod D₁ D₂ =>
    obtain ⟨A₀, B₀, a, b, hp, hcA, hcB, ha, hb⟩ := h
    exact ⟨A₀, B₀, a, b, PureSteps.trans hps hp, hcA, hcB, ha, hb⟩

/-- Height-stratified operational semantic predicate for `.ibox I D Pa i`. -/
def SemIBoxAt (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) (PPa : Term → Prop) :
    Nat → Term → Term → Prop
  | 0,     _, _ => False
  | h + 1, i, t => ∃ Pb i' v, PureSteps t (.iroll I D Pb i' v) ∧ Conv Pb Pa ∧ Conv i' i ∧
      SemBox I .unitTy (fun u => PureSteps u .star) i' ∧
      SemIPoly I D D Pa [i'] PPa (SemIBoxAt I D Pa PPa h) v

/-- Operational semantic predicate for `.ibox I D Pa i`. -/
def SemIBox (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) (PPa : Term → Prop) (i t : Term) : Prop :=
  ∃ h : Nat, SemIBoxAt I D Pa PPa h i t

theorem semIBoxAt_step (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) (PPa : Term → Prop)
    (h : Nat) (i : Term) : PredStepClosed (SemIBoxAt I D Pa PPa h i) := by
  intro _ _ hps ht
  cases h with
  | zero => exact ht
  | succ _ =>
    obtain ⟨Pb, i', v, hr, hc, hi, hI, hv⟩ := ht
    exact ⟨Pb, i', v, PureSteps.trans hps hr, hc, hi, hI, hv⟩

theorem semIBox_step (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) (PPa : Term → Prop) (i : Term) :
    PredStepClosed (SemIBox I D Pa PPa i) :=
  fun hps ⟨h, ht⟩ => ⟨h, semIBoxAt_step I D Pa PPa h i hps ht⟩

theorem semIBoxAt_idx_conv (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) (PPa : Term → Prop)
    {i j : Term} (hij : Conv i j) :
    ∀ (h : Nat) (t : Term), SemIBoxAt I D Pa PPa h i t → SemIBoxAt I D Pa PPa h j t
  | 0, _, h => h
  | _ + 1, _, ⟨Pb, i', v, hr, hc, hi, hI, hv⟩ => ⟨Pb, i', v, hr, hc, hi.trans hij, hI, hv⟩

theorem semIBoxAt_mono (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) (PPa : Term → Prop)
    {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) :
    ∀ i t, SemIBoxAt I D Pa PPa h₁ i t → SemIBoxAt I D Pa PPa h₂ i t := by
  induction h₁ generalizing h₂ with
  | zero => intro _ _ h; exact False.elim h
  | succ k₁ ih =>
    cases h₂ with
    | zero => exact absurd hle (Nat.not_succ_le_zero k₁)
    | succ k₂ =>
      intro _ _ ⟨Pb, i', v, hr, hc, hi, hI, hv⟩
      exact ⟨Pb, i', v, hr, hc, hi, hI,
        semIPoly_mono I D D Pa (ih (Nat.le_of_succ_le_succ hle)) _ v hv⟩

theorem semIBoxAt_congr (I : PPolyDesc) (D : IPolyDesc) {Pa Pa' : Term} {PPa PPa' : Term → Prop}
    (hPa : Conv Pa Pa') (hP : ∀ t, PPa t → PPa' t) :
    ∀ (h : Nat) (i t : Term), SemIBoxAt I D Pa PPa h i t → SemIBoxAt I D Pa' PPa' h i t
  | 0, _, _, h => h
  | h + 1, _, _, ⟨Pb, i', v, hr, hc, hi, hI, hv⟩ =>
      ⟨Pb, i', v, hr, hc.trans hPa, hi, hI,
        semIPoly_congr I D D hPa hP (semIBoxAt_congr I D hPa hP h) _ v hv⟩

theorem semIBox_congr (I : PPolyDesc) (D : IPolyDesc) {Pa Pa' i i' : Term} {PPa PPa' : Term → Prop}
    (hPa : Conv Pa Pa') (hi : Conv i i') (hP : ∀ t, PPa t ↔ PPa' t) (t : Term) :
    SemIBox I D Pa PPa i t ↔ SemIBox I D Pa' PPa' i' t :=
  ⟨fun ⟨h, ht⟩ => ⟨h, semIBoxAt_idx_conv I D Pa' PPa' hi h t
      (semIBoxAt_congr I D hPa (fun t => (hP t).mp) h _ t ht)⟩,
   fun ⟨h, ht⟩ => ⟨h, semIBoxAt_idx_conv I D Pa PPa hi.symm h t
      (semIBoxAt_congr I D hPa.symm (fun t => (hP t).mpr) h _ t ht)⟩⟩

theorem semIPoly_semIBox_bounded (I : PPolyDesc) (D_root D : IPolyDesc) {Pa : Term}
    {PPa : Term → Prop} :
    ∀ {env : List Term} {v : Term},
      SemIPoly I D_root D Pa env PPa (SemIBox I D_root Pa PPa) v →
      ∃ h : Nat, SemIPoly I D_root D Pa env PPa (SemIBoxAt I D_root Pa PPa h) v := by
  induction D with
  | void => intro _ _ hv; exact False.elim hv
  | unit | constBox _ | param => intro _ _ hv; exact ⟨0, hv⟩
  | recVar idx => intro _ _ hv; exact hv
  | existsIdx P_k D ih =>
    intro _ _ ⟨A₀, B₀, k, b, hs, hcA, hcB, hk, hb⟩
    obtain ⟨h, hb'⟩ := ih hb; exact ⟨h, A₀, B₀, k, b, hs, hcA, hcB, hk, hb'⟩
  | guardEq lhs rhs D ih =>
    intro _ _ ⟨A₀, B₀, p, b, hs, hcA, hcB, hp, hb⟩
    obtain ⟨h, hb'⟩ := ih hb; exact ⟨h, A₀, B₀, p, b, hs, hcA, hcB, hp, hb'⟩
  | sum D₁ D₂ ih₁ ih₂ =>
    intro _ _ hv
    rcases hv with ⟨A₀, B₀, a, hs, hcA, hcB, ha⟩ | ⟨A₀, B₀, b, hs, hcA, hcB, hb⟩
    · obtain ⟨h, ha'⟩ := ih₁ ha; exact ⟨h, Or.inl ⟨A₀, B₀, a, hs, hcA, hcB, ha'⟩⟩
    · obtain ⟨h, hb'⟩ := ih₂ hb; exact ⟨h, Or.inr ⟨A₀, B₀, b, hs, hcA, hcB, hb'⟩⟩
  | prod D₁ D₂ ih₁ ih₂ =>
    intro env _ ⟨A₀, B₀, a, b, hp, hcA, hcB, ha, hb⟩
    obtain ⟨h₁, ha'⟩ := ih₁ ha; obtain ⟨h₂, hb'⟩ := ih₂ hb
    exact ⟨Nat.max h₁ h₂, A₀, B₀, a, b, hp, hcA, hcB,
      semIPoly_mono I D_root D₁ Pa (semIBoxAt_mono I D_root Pa PPa (Nat.le_max_left h₁ h₂)) env a ha',
      semIPoly_mono I D_root D₂ Pa (semIBoxAt_mono I D_root Pa PPa (Nat.le_max_right h₁ h₂)) env b hb'⟩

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
  | box {T Pa : Term} {P : PPolyDesc} {PPa Out : Term → Prop} :
      Conv T (.box P Pa) → InterpLayer Φ l Below Pa PPa →
      (∀ t, Out t ↔ SemBox P Pa PPa t) → InterpLayer Φ l Below T Out
  | nuBox {T Pa : Term} {P : PPolyDesc} {PPa Out : Term → Prop} :
      Conv T (.nuBox P Pa) → InterpLayer Φ l Below Pa PPa →
      (∀ t, Out t ↔ SemNu P Pa PPa t) → InterpLayer Φ l Below T Out
  | ibox {T Pa i : Term} {I : PPolyDesc} {D : IPolyDesc} {PPa Out : Term → Prop} :
      Conv T (.ibox I D Pa i) → InterpLayer Φ l Below Pa PPa →
      (∀ t, Out t ↔ SemIBox I D Pa PPa i t) → InterpLayer Φ l Below T Out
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
  | box hc hPa hiff => exact InterpLayer.box hc hPa (fun t => (heq t).symm.trans (hiff t))
  | nuBox hc hPa hiff => exact InterpLayer.nuBox hc hPa (fun t => (heq t).symm.trans (hiff t))
  | ibox hc hPa hiff => exact InterpLayer.ibox hc hPa (fun t => (heq t).symm.trans (hiff t))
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
  | box hc0 hPa hiff => exact InterpLayer.box (Conv.trans hc hc0) hPa hiff
  | nuBox hc0 hPa hiff => exact InterpLayer.nuBox (Conv.trans hc hc0) hPa hiff
  | ibox hc0 hPa hiff => exact InterpLayer.ibox (Conv.trans hc hc0) hPa hiff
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
    | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ _ | nuBox hc₂ _ _ | ibox hc₂ _ _ | comp hc₂ _
    | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl rfl)
  | tvar hc₁ hk₁ hiff₁ =>
    intro t; cases h₂ with
    | tvar hc₂ hk₂ hiff₂ =>
      have hk := conv_var_inj (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))
      subst hk; rw [hk₁] at hk₂; injection hk₂ with hPeq; subst hPeq
      exact (hiff₁ t).trans (hiff₂ t).symm
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ _ | nuBox hc₂ _ _ | ibox hc₂ _ _ | comp hc₂ _
    | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl)
  | empty hc₁ hiff₁ =>
    intro t; cases h₂ with
    | empty _ hiff₂ => exact (hiff₁ t).trans (hiff₂ t).symm
    | tvar hc₂ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.symm (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))) rfl)
    | univ _ hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ _ | nuBox hc₂ _ _ | ibox hc₂ _ _ | comp hc₂ _
    | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl rfl)
  | unit hc₁ hiff₁ =>
    intro t; cases h₂ with
    | unit _ hiff₂ => exact (hiff₁ t).trans (hiff₂ t).symm
    | tvar hc₂ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.symm (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))) rfl)
    | univ _ hc₂ _ | empty hc₂ _ | eqTy hc₂ _ | box hc₂ _ _ | nuBox hc₂ _ _ | ibox hc₂ _ _ | comp hc₂ _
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
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | box hc₂ _ _ | nuBox hc₂ _ _ | ibox hc₂ _ _ | comp hc₂ _
    | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl rfl)
  | box hc₁ _ hiff₁ ihPa =>
    intro t; cases h₂ with
    | box hc₂ hPa₂ hiff₂ =>
      obtain ⟨hP, hcPa⟩ := box_inj (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))
      subst hP
      exact (hiff₁ t).trans ((semBox_congr _ hcPa (ihPa hPa₂ hcPa) t).trans (hiff₂ t).symm)
    | tvar hc₂ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.symm (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))) rfl)
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | nuBox hc₂ _ _ | ibox hc₂ _ _ | comp hc₂ _
    | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl rfl)
  | nuBox hc₁ _ hiff₁ ihPa =>
    intro t; cases h₂ with
    | nuBox hc₂ hPa₂ hiff₂ =>
      obtain ⟨hP, hcPa⟩ := nuBox_inj (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))
      subst hP
      have heq := ihPa hPa₂ hcPa
      exact (hiff₁ t).trans (Iff.trans
        ⟨semNu_congr _ hcPa (fun t => (heq t).mp), semNu_congr _ hcPa.symm (fun t => (heq t).mpr)⟩
        (hiff₂ t).symm)
    | tvar hc₂ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.symm (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))) rfl)
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ _ | ibox hc₂ _ _ | comp hc₂ _
    | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl rfl)
  | ibox hc₁ _ hiff₁ ihPa =>
    intro t; cases h₂ with
    | ibox hc₂ hPa₂ hiff₂ =>
      obtain ⟨hI, hD, hcPa, hci⟩ := ibox_inj (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))
      subst hI; subst hD
      exact (hiff₁ t).trans ((semIBox_congr _ _ hcPa hci (ihPa hPa₂ hcPa) t).trans (hiff₂ t).symm)
    | tvar hc₂ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.symm (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))) rfl)
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ _ | nuBox hc₂ _ _ | comp hc₂ _
    | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
      exact False.elim (nomatch conv_typeHead_eq (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂)) rfl rfl)
  | comp hc₁ hiff₁ =>
    intro t; cases h₂ with
    | comp _ hiff₂ => exact (hiff₁ t).trans (hiff₂ t).symm
    | tvar hc₂ _ _ =>
      exact False.elim (conv_var_ne_typeHead (Conv.symm (Conv.trans (Conv.symm hc₁) (Conv.trans hc hc₂))) rfl)
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ _ | nuBox hc₂ _ _ | ibox hc₂ _ _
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
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ _ | nuBox hc₂ _ _ | ibox hc₂ _ _ | comp hc₂ _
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
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ _ | nuBox hc₂ _ _ | ibox hc₂ _ _ | comp hc₂ _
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
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ _ | nuBox hc₂ _ _ | ibox hc₂ _ _ | comp hc₂ _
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
    | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ _ | nuBox hc₂ _ _ | ibox hc₂ _ _ | comp hc₂ _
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
  | box hc _ hiff ihPa => exact InterpLayer.box hc ihPa hiff
  | nuBox hc _ hiff ihPa => exact InterpLayer.nuBox hc ihPa hiff
  | ibox hc _ hiff ihPa => exact InterpLayer.ibox hc ihPa hiff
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
  | box _ _ hiff _ => intro t₁ t₂ hps ht₂; exact (hiff t₁).mpr (semBox_step _ _ _ hps ((hiff t₂).mp ht₂))
  | nuBox _ _ hiff ihPa =>
    intro t₁ t₂ hps ht₂; exact (hiff t₁).mpr (semNu_step _ _ ihPa hps ((hiff t₂).mp ht₂))
  | ibox _ _ hiff _ =>
    intro t₁ t₂ hps ht₂; exact (hiff t₁).mpr (semIBox_step _ _ _ _ _ hps ((hiff t₂).mp ht₂))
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
  | univ _ hc _ | empty hc _ | unit hc _ | eqTy hc _ | box hc _ _ | nuBox hc _ _ | ibox hc _ _ | comp hc _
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

theorem interpLevel_sumTy_inl_intro {Φ l A B a} {P PA : Term → Prop}
    (hSum : InterpLevel Φ l (.sumTy A B) P) (hA : InterpLevel Φ l A PA) (ha : PA a) :
    P (.inl A B a) := by
  cases hSum with
  | sumTy hc hA' _ hiff =>
    obtain ⟨hcA, hcB⟩ := sumTy_inj hc
    exact (hiff _).mpr (Or.inl ⟨A, B, a, PureSteps.refl _, hcA, hcB,
      (interpLayer_det hA hA' hcA a).mp ha⟩)
  | tvar hc _ _ => exact False.elim (conv_var_ne_typeHead (Conv.symm hc) rfl)
  | univ _ hc _ | empty hc _ | unit hc _ | eqTy hc _ | box hc _ _ | nuBox hc _ _ | ibox hc _ _ | comp hc _
  | pi hc _ _ _ | sigma hc _ _ _ | isect hc _ _ _ =>
    exact False.elim (nomatch conv_typeHead_eq hc rfl rfl)

theorem interpLevel_sumTy_inr_intro {Φ l A B b} {P PB : Term → Prop}
    (hSum : InterpLevel Φ l (.sumTy A B) P) (hB : InterpLevel Φ l B PB) (hb : PB b) :
    P (.inr A B b) := by
  cases hSum with
  | sumTy hc _ hB' hiff =>
    obtain ⟨hcA, hcB⟩ := sumTy_inj hc
    exact (hiff _).mpr (Or.inr ⟨A, B, b, PureSteps.refl _, hcA, hcB,
      (interpLayer_det hB hB' hcB b).mp hb⟩)
  | tvar hc _ _ => exact False.elim (conv_var_ne_typeHead (Conv.symm hc) rfl)
  | univ _ hc _ | empty hc _ | unit hc _ | eqTy hc _ | box hc _ _ | nuBox hc _ _ | ibox hc _ _ | comp hc _
  | pi hc _ _ _ | sigma hc _ _ _ | isect hc _ _ _ =>
    exact False.elim (nomatch conv_typeHead_eq hc rfl rfl)

theorem interpLevel_sigma_intro {Φ l q A B a b} {P PA PB : Term → Prop}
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
  | univ _ hc _ | empty hc _ | unit hc _ | eqTy hc _ | box hc _ _ | nuBox hc _ _ | ibox hc _ _ | comp hc _
  | sumTy hc _ _ _ | pi hc _ _ _ | isect hc _ _ _ =>
    exact False.elim (nomatch conv_typeHead_eq hc rfl rfl)

theorem interpLevel_interpPoly {Φ : Nat → Option (Term → Prop)} {l : Nat} (Q : PPolyDesc)
    {Pa X : Term} {PPa PX : Term → Prop} (hPa : InterpLevel Φ l Pa PPa)
    (hX : InterpLevel Φ l X PX) :
    InterpLevel Φ l (interpPoly Q Pa X) (SemPoly Q Pa X PPa PX) := by
  induction Q with
  | void => exact InterpLayer.empty (Conv.refl _) (fun _ => Iff.rfl)
  | unit => exact InterpLayer.unit (Conv.refl _) (fun _ => Iff.rfl)
  | param => exact hPa
  | recVar => exact hX
  | sum Q₁ Q₂ ih₁ ih₂ => exact InterpLayer.sumTy (Conv.refl _) ih₁ ih₂ (fun _ => Iff.rfl)
  | prod Q₁ Q₂ ih₁ ih₂ =>
    refine InterpLayer.sigma (Conv.refl _) ih₁ (FB := fun _ => SemPoly Q₂ Pa X PPa PX) ?_ (fun _ => Iff.rfl)
    intro _ _; rw [subst0_rename_one]; exact ih₂

theorem subst0_paramAll (Pa v a : Term) :
    subst0 a (.sigma .zero (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v)) (rename (· + 2) Pa)) =
      .sigma .zero (.eqTy Pa a v) (rename (· + 1) Pa) := by
  dsimp only [subst0, psubst, consSub]
  rw [psubst_cons_rename_one, psubst_cons_rename_one, psubst_lift1_ren2]

/-- Semantic predicate of the singleton lifting `ι (x : Pa), Σ^0 (_ : Eq Pa x v), Pa` used at
`param` (and `constBox`) positions of `allPoly` / `allIPoly`. -/
def SemParamAll (Pa v : Term) (PPa : Term → Prop) (m : Term) : Prop :=
  PPa (.isectBase m) ∧
    ∃ A₀ B₀ p u, PureSteps (.isectFiber m) (.pair .zero A₀ B₀ p u) ∧
      Conv A₀ (.eqTy Pa (.isectBase m) v) ∧ Conv B₀ (rename (· + 1) Pa) ∧
      SemEq (.isectBase m) v p ∧ PPa u

theorem interpLevel_paramAll {Φ : Nat → Option (Term → Prop)} {l : Nat} {Pa : Term}
    {PPa : Term → Prop} (hPa : InterpLevel Φ l Pa PPa) (v : Term) :
    InterpLevel Φ l
      (.isect Pa (.sigma .zero (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v)) (rename (· + 2) Pa)))
      (SemParamAll Pa v PPa) := by
  refine InterpLayer.isect (Conv.refl _) hPa
    (FB := fun a s => ∃ A₀ B₀ p u, PureSteps s (.pair .zero A₀ B₀ p u) ∧
      Conv A₀ (.eqTy Pa a v) ∧ Conv B₀ (rename (· + 1) Pa) ∧ SemEq a v p ∧ PPa u) ?_ (fun _ => Iff.rfl)
  intro a _
  rw [subst0_paramAll]
  refine InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
    (FB := fun _ => PPa) ?_ (fun _ => Iff.rfl)
  intro _ _; rw [subst0_rename_one]; exact hPa

theorem semParamAll_intro {Pa v : Term} {PPa : Term → Prop} (hcl : PredStepClosed PPa)
    (hv : PPa v) :
    SemParamAll Pa v PPa
      (.isectIntro Pa
        (.sigma .zero (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v)) (rename (· + 2) Pa))
        v (.pair .zero (.eqTy Pa v v) (rename (· + 1) Pa) (.refl v) v)) := by
  have hb : PureSteps (.isectBase (.isectIntro Pa
      (.sigma .zero (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v)) (rename (· + 2) Pa))
      v (.pair .zero (.eqTy Pa v v) (rename (· + 1) Pa) (.refl v) v))) v :=
    PureSteps.single PureStep.isectBaseBeta
  have hcb := pureSteps_to_conv hb
  refine ⟨hcl hb hv, _, _, _, _, PureSteps.single PureStep.isectFiberBeta, ?_, Conv.refl _,
    ⟨v, PureSteps.refl _, hcb, Conv.refl _⟩, hv⟩
  exact Conv.symm (Conv.map (f := fun x => Term.eqTy Pa x v)
    (fun hp => ParRed.eqTy (ParRed.refl _) hp (ParRed.refl _)) hcb)

/-! ## 4. Semantic Soundness of `allPoly` & `liftAllPoly` for Dependent `indBox` -/

theorem subst0_allPoly_sum_inner (Q : PPolyDesc) (Pa X M a p : Term) :
    subst0 p (psubst (liftSub (consSub a varSub))
      (allPoly Q (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))) =
      allPoly Q Pa X M a := by
  have hX1 : psubst (liftSub (consSub a varSub)) (rename (· + 2) X) = rename (· + 1) X :=
    psubst_liftN_renameAdd 1 a X
  have hPa1 : psubst (liftSub (consSub a varSub)) (rename (· + 2) Pa) = rename (· + 1) Pa :=
    psubst_liftN_renameAdd 1 a Pa
  have hM1 : psubst (liftSub (liftSub (consSub a varSub))) (rename (liftRen (· + 2)) M) =
      rename (liftRen (· + 1)) M := psubst_liftN_renameLiftAdd 1 a M
  have hM0 : psubst (liftSub (consSub p varSub)) (rename (liftRen (· + 1)) M) = M := by
    have := psubst_liftN_renameLiftAdd 0 p M; simpa [liftSubN, rename_id] using this
  dsimp only [subst0]
  rw [psubst_allPoly, hPa1, hX1, hM1, psubst_allPoly, psubst_cons_rename_one, psubst_cons_rename_one, hM0]
  change allPoly Q Pa X M (subst0 p (rename (· + 1) a)) = allPoly Q Pa X M a
  rw [subst0_rename_one]

theorem subst_allPoly_prod_inner (Q₁ Q₂ : PPolyDesc) (Pa X M a b p : Term) :
    subst0 p (psubst (liftSub (consSub b varSub))
      (psubst (liftSub (liftSub (consSub a varSub)))
        (.sigma .one
          (allPoly Q₁ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 2))
          (rename (· + 1) (allPoly Q₂ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1)))))) =
      .sigma .one (allPoly Q₁ Pa X M a) (rename (· + 1) (allPoly Q₂ Pa X M b)) := by
  have hX2 : psubst (liftSub (liftSub (consSub a varSub))) (rename (· + 3) X) = rename (· + 2) X :=
    psubst_liftN_renameAdd 2 a X
  have hPa2 : psubst (liftSub (liftSub (consSub a varSub))) (rename (· + 3) Pa) = rename (· + 2) Pa :=
    psubst_liftN_renameAdd 2 a Pa
  have hM2 : psubst (liftSub (liftSub (liftSub (consSub a varSub)))) (rename (liftRen (· + 3)) M) =
      rename (liftRen (· + 2)) M := psubst_liftN_renameLiftAdd 2 a M
  have hX1 : psubst (liftSub (consSub b varSub)) (rename (· + 2) X) = rename (· + 1) X :=
    psubst_liftN_renameAdd 1 b X
  have hPa1 : psubst (liftSub (consSub b varSub)) (rename (· + 2) Pa) = rename (· + 1) Pa :=
    psubst_liftN_renameAdd 1 b Pa
  have hM1 : psubst (liftSub (liftSub (consSub b varSub))) (rename (liftRen (· + 2)) M) =
      rename (liftRen (· + 1)) M := psubst_liftN_renameLiftAdd 1 b M
  have hM0 : psubst (liftSub (consSub p varSub)) (rename (liftRen (· + 1)) M) = M := by
    have := psubst_liftN_renameLiftAdd 0 p M; simpa [liftSubN, rename_id] using this
  have hA1 : psubst (consSub p varSub) (psubst (liftSub (consSub b varSub))
      (psubst (liftSub (liftSub (consSub a varSub)))
        (allPoly Q₁ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 2)))) =
      allPoly Q₁ Pa X M a := by
    rw [psubst_allPoly, hPa2, hX2, hM2, psubst_allPoly, hPa1, hX1, hM1, psubst_allPoly,
      psubst_cons_rename_one, psubst_cons_rename_one, hM0]
    have hv1 : psubst (liftSub (liftSub (consSub a varSub))) (.var 2) = rename (· + 2) a :=
      liftSubN_consSub_zero 2 a
    have hv2 : psubst (liftSub (consSub b varSub)) (rename (· + 2) a) = rename (· + 1) a :=
      psubst_liftN_renameAdd 1 b a
    rw [hv1, hv2, ← subst0, subst0_rename_one]
  have hA2 : psubst (liftSub (consSub p varSub))
      (psubst (liftSub (liftSub (consSub b varSub)))
        (psubst (liftSub (liftSub (liftSub (consSub a varSub))))
          (rename (· + 1) (allPoly Q₂ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1))))) =
      rename (· + 1) (allPoly Q₂ Pa X M b) := by
    have hs1 := liftSubN_add 1 (liftSub (liftSub (consSub a varSub)))
      (allPoly Q₂ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1))
    have hs2 := liftSubN_add 1 (liftSub (consSub b varSub))
      (psubst (liftSub (liftSub (consSub a varSub)))
        (allPoly Q₂ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1)))
    have hs3 := liftSubN_add 1 (consSub p varSub)
      (psubst (liftSub (consSub b varSub))
        (psubst (liftSub (liftSub (consSub a varSub)))
          (allPoly Q₂ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1))))
    simp only [liftSubN] at hs1 hs2 hs3
    rw [hs1, hs2, hs3]
    refine congrArg (rename (· + 1)) ?_
    rw [psubst_allPoly, hPa2, hX2, hM2, psubst_allPoly, hPa1, hX1, hM1, psubst_allPoly,
      psubst_cons_rename_one, psubst_cons_rename_one, hM0]
    change allPoly Q₂ Pa X M (subst0 p (rename (· + 1) b)) = allPoly Q₂ Pa X M b
    rw [subst0_rename_one]
  dsimp only [subst0, psubst]; rw [hA1, hA2]

/-- Every `allPoly Q Pa X M v` is interpreted at level `l` whenever `X` and `M` are. -/
theorem interpLevel_allPoly_ex {Φ : Nat → Option (Term → Prop)} (Q : PPolyDesc) {l : Nat}
    {Pa X M : Term} {PPa PX : Term → Prop} {FM : Term → Term → Prop}
    (hPa : InterpLevel Φ l Pa PPa) (hX : InterpLevel Φ l X PX)
    (hFM : ∀ x, PX x → InterpLevel Φ l (subst0 x M) (FM x)) :
    ∀ v, SemPoly Q Pa X PPa PX v → ∃ PAll, InterpLevel Φ l (allPoly Q Pa X M v) PAll := by
  induction Q with
  | void => intro _ _; exact ⟨fun _ => False, InterpLayer.empty (Conv.refl _) (fun _ => Iff.rfl)⟩
  | unit =>
    intro _ _
    exact ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
      (FB := fun _ u => PureSteps u .star)
      (fun _ _ => InterpLayer.unit (Conv.refl _) (fun _ => Iff.rfl)) (fun _ => Iff.rfl)⟩
  | param => intro v _; exact ⟨_, interpLevel_paramAll hPa v⟩
  | recVar => intro v hv; exact ⟨FM v, hFM v hv⟩
  | sum Q₁ Q₂ ih₁ ih₂ =>
    intro v _
    let A₁ := interpPoly Q₁ Pa X; let A₂ := interpPoly Q₂ Pa X; let S := Term.sumTy A₁ A₂
    have hL_ex : ∀ a, SemPoly Q₁ Pa X PPa PX a →
        ∃ PL, InterpLevel Φ l (subst0 a
          (.sigma .zero (.eqTy (rename (· + 1) S) (.inl (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) v))
            (allPoly Q₁ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1)))) PL := by
      intro a ha; obtain ⟨P₁, hP₁⟩ := ih₁ a ha
      dsimp only [subst0, psubst, consSub]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one]
      refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) (FB := fun _ => P₁) ?_ (fun _ => Iff.rfl)⟩
      intro p _; rw [subst0_allPoly_sum_inner _ Pa]; exact hP₁
    have hR_ex : ∀ b, SemPoly Q₂ Pa X PPa PX b →
        ∃ PR, InterpLevel Φ l (subst0 b
          (.sigma .zero (.eqTy (rename (· + 1) S) (.inr (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) v))
            (allPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1)))) PR := by
      intro b hb; obtain ⟨P₂, hP₂⟩ := ih₂ b hb
      dsimp only [subst0, psubst, consSub]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one]
      refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) (FB := fun _ => P₂) ?_ (fun _ => Iff.rfl)⟩
      intro p _; rw [subst0_allPoly_sum_inner _ Pa]; exact hP₂
    exact ⟨_, InterpLayer.sumTy (Conv.refl _)
      (InterpLayer.sigma (Conv.refl _) (interpLevel_interpPoly Q₁ hPa hX) (mkFamilyLevel l hL_ex) (fun _ => Iff.rfl))
      (InterpLayer.sigma (Conv.refl _) (interpLevel_interpPoly Q₂ hPa hX) (mkFamilyLevel l hR_ex) (fun _ => Iff.rfl))
      (fun _ => Iff.rfl)⟩
  | prod Q₁ Q₂ ih₁ ih₂ =>
    intro v _
    let A₁ := interpPoly Q₁ Pa X; let A₂ := interpPoly Q₂ Pa X
    let Pr := Term.sigma .one A₁ (rename (· + 1) A₂)
    have hA_ex : ∀ a, SemPoly Q₁ Pa X PPa PX a →
        ∃ PA, InterpLevel Φ l (subst0 a
          (.sigma .zero (rename (· + 1) A₂)
            (.sigma .zero
              (.eqTy (rename (· + 2) Pr)
                (.pair .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) (rename (· + 1) A₂)) (.var 1) (.var 0))
                (rename (· + 2) v))
              (.sigma .one
                (allPoly Q₁ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 2))
                (rename (· + 1) (allPoly Q₂ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1))))))) PA := by
      intro a ha; obtain ⟨P₁, hP₁⟩ := ih₁ a ha
      have hB_ex : ∀ b, SemPoly Q₂ Pa X PPa PX b →
          ∃ PB, InterpLevel Φ l (subst0 b (psubst (liftSub (consSub a varSub))
            (.sigma .zero
              (.eqTy (rename (· + 2) Pr)
                (.pair .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) (rename (· + 1) A₂)) (.var 1) (.var 0))
                (rename (· + 2) v))
              (.sigma .one
                (allPoly Q₁ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 2))
                (rename (· + 1) (allPoly Q₂ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1))))))) PB := by
        intro b hb; obtain ⟨P₂, hP₂⟩ := ih₂ b hb
        dsimp only [subst0, psubst, consSub, liftSub]
        rw [psubst_lift1_ren2, psubst_lift1_ren2, psubst_lift2_renLift2, psubst_lift1_ren2,
          psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_lift_cons_rename_one]
        refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
          (FB := fun _ s => ∃ U₀ V₀ u₁ u₂, PureSteps s (.pair .one U₀ V₀ u₁ u₂) ∧
            Conv U₀ (allPoly Q₁ Pa X M a) ∧ Conv V₀ (rename (· + 1) (allPoly Q₂ Pa X M b)) ∧ P₁ u₁ ∧ P₂ u₂) ?_ (fun _ => Iff.rfl)⟩
        intro p _
        have hEq := subst_allPoly_prod_inner Q₁ Q₂ Pa X M a b p
        dsimp only [psubst] at hEq; rw [hEq]
        refine InterpLayer.sigma (Conv.refl _) hP₁ (FB := fun _ => P₂) ?_ (fun _ => Iff.rfl)
        intro _ _; rw [subst0_rename_one]; exact hP₂
      dsimp only [subst0, psubst]; rw [psubst_cons_rename_one]
      exact ⟨_, InterpLayer.sigma (Conv.refl _) (interpLevel_interpPoly Q₂ hPa hX) (mkFamilyLevel l hB_ex) (fun _ => Iff.rfl)⟩
    exact ⟨_, InterpLayer.sigma (Conv.refl _) (interpLevel_interpPoly Q₁ hPa hX) (mkFamilyLevel l hA_ex) (fun _ => Iff.rfl)⟩

/-- Operational semantic soundness of `liftAllPoly`. -/
theorem semPoly_liftAllPoly {Φ : Nat → Option (Term → Prop)}
    (hΦ : ∀ k P, Φ k = some P → PredStepClosed P)
    (Q : PPolyDesc) {l : Nat} {Pa X M f : Term} {PPa PX PX' : Term → Prop}
    {FM : Term → Term → Prop}
    (hPa : InterpLevel Φ l Pa PPa) (hX : InterpLevel Φ l X PX)
    (hFM : ∀ x, PX x → InterpLevel Φ l (subst0 x M) (FM x))
    (hPX' : ∀ x, PX' x → PX x)
    (hf : ∀ x, PX' x → FM x (.app .one f x)) :
    ∀ v, SemPoly Q Pa X PPa PX' v →
      ∀ {PAll : Term → Prop}, InterpLevel Φ l (allPoly Q Pa X M v) PAll →
        PAll (liftAllPoly Q Pa X M f v) := by
  induction Q with
  | void => intro _ hv _ _; exact False.elim hv
  | unit =>
    intro v hv PAll hAll
    have hc : Conv .star v := Conv.symm (pureSteps_to_conv hv)
    let res := Term.pair .zero (.eqTy .unitTy .star .star) .unitTy (.refl .star) .star
    have hps : PureSteps (liftAllPoly .unit Pa X M f v) res :=
      PureSteps.trans (PureSteps.unitElimScrut hv) (PureSteps.single PureStep.unitElimBeta)
    have hStar : InterpLevel Φ l (allPoly .unit Pa X M .star)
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
      ((interpLayer_det hStar hAll (conv_allPoly .unit Pa X M hc) res).mp hres_star)
  | param =>
    intro v hv PAll hAll
    exact (interpLayer_det (interpLevel_paramAll hPa v) hAll (Conv.refl _) _).mp
      (semParamAll_intro (interpLevel_pred_step hΦ hPa) hv)
  | recVar =>
    intro v hv PAll hAll
    exact (interpLayer_det (hFM v (hPX' v hv)) hAll (Conv.refl _) _).mp (hf v hv)
  | sum Q₁ Q₂ ih₁ ih₂ =>
    intro v hv PAll hAll
    let A₁ := interpPoly Q₁ Pa X; let A₂ := interpPoly Q₂ Pa X; let S := Term.sumTy A₁ A₂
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
      have ha' : SemPoly Q₁ Pa X PPa PX a := semPoly_mono Q₁ Pa X hPX' a ha
      obtain ⟨P₁, hP₁⟩ := interpLevel_allPoly_ex Q₁ hPa hX hFM a ha'
      have hLift₁ : P₁ (liftAllPoly Q₁ Pa X M f a) := ih₁ a ha hP₁
      let L_w := Term.sigma .zero
        (.eqTy (rename (· + 1) S) (.inl (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) w))
        (allPoly Q₁ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))
      let R_w := Term.sigma .zero
        (.eqTy (rename (· + 1) S) (.inr (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) w))
        (allPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))
      let res := Term.inl (.sigma .zero A₁ L_w) (.sigma .zero A₂ R_w)
        (.pair .zero A₁ L_w a
          (.pair .zero (.eqTy S w w)
            (allPoly Q₁ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) a))
            (.refl w) (liftAllPoly Q₁ Pa X M f a)))
      have hps_res : PureSteps (liftAllPoly (.sum Q₁ Q₂) Pa X M f v) res := by
        refine PureSteps.trans (PureSteps.caseSumScrut hps) (PureSteps.step PureStep.caseSumInl ?_)
        have hS1 : ∀ t, psubst (liftSub (consSub a varSub)) (rename (· + 1) t) = rename (· + 1) (psubst (consSub a varSub) t) := fun t => by
          have := liftSubN_add 1 (consSub a varSub) t; simpa [liftSubN] using this
        dsimp only [liftAllPoly, subst0, res, L_w, R_w, w, S, A₁, A₂]
        simp only [psubst, liftSub, consSub, rename, psubst_allPoly, psubst_liftAllPoly, psubst_interpPoly,
          hS1, psubst_cons_rename_one, hsub_ren2, psubst_lift_cons_rename_one, hsub_M2, hsub_M3, rename_interpPoly]
        exact PureSteps.refl _
      have hw_sem : SemPoly (.sum Q₁ Q₂) Pa X PPa PX w := Or.inl ⟨A₁, A₂, a, PureSteps.refl _, Conv.refl _, Conv.refl _, ha'⟩
      obtain ⟨P_w, hAll_w⟩ := interpLevel_allPoly_ex (.sum Q₁ Q₂) hPa hX hFM w hw_sem
      have hL_sub : subst0 a L_w = .sigma .zero (.eqTy S w w)
          (allPoly Q₁ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) a)) := by
        dsimp only [L_w, subst0, psubst, consSub]
        rw [psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one,
          psubst_allPoly, psubst_lift1_ren2, psubst_lift1_ren2, psubst_lift2_renLift2]; rfl
      have hInner : InterpLevel Φ l (subst0 a L_w)
          (fun s => ∃ U₀ V₀ p u, PureSteps s (.pair .zero U₀ V₀ p u) ∧ Conv U₀ (.eqTy S w w) ∧
            Conv V₀ (allPoly Q₁ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) a)) ∧
            SemEq w w p ∧ P₁ u) := by
        rw [hL_sub]
        refine InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
          (FB := fun _ => P₁) (fun p _ => ?_) (fun _ => Iff.rfl)
        dsimp only [subst0]; rw [psubst_allPoly, psubst_cons_rename_one, psubst_cons_rename_one, psubst_lift_cons_rename_one, psubst_cons_rename_one]
        exact hP₁
      have hIn_inner := interpLevel_sigma_intro (by rw [← hL_sub]; exact hInner)
        (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) ⟨w, PureSteps.refl _, Conv.refl _, Conv.refl _⟩
        (by dsimp only [subst0]; rw [psubst_allPoly, psubst_cons_rename_one, psubst_cons_rename_one, psubst_lift_cons_rename_one, psubst_cons_rename_one]; exact hP₁) hLift₁
      have hSL_ex : ∀ a', SemPoly Q₁ Pa X PPa PX a' → ∃ PL, InterpLevel Φ l (subst0 a' L_w) PL := by
        intro a' ha''
        obtain ⟨P₁', hP₁'⟩ := interpLevel_allPoly_ex Q₁ hPa hX hFM a' ha''
        dsimp only [L_w, subst0, psubst, consSub]
        rw [psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one]
        refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) (FB := fun _ => P₁') ?_ (fun _ => Iff.rfl)⟩
        intro p _; rw [subst0_allPoly_sum_inner _ Pa]; exact hP₁'
      have hSL : InterpLevel Φ l (.sigma .zero A₁ L_w) _ :=
        InterpLayer.sigma (Conv.refl _) (interpLevel_interpPoly Q₁ hPa hX) (mkFamilyLevel l hSL_ex) (fun _ => Iff.rfl)
      have hIn_L := interpLevel_sigma_intro hSL (interpLevel_interpPoly Q₁ hPa hX) ha' hInner hIn_inner
      have hRes_w : P_w res := interpLevel_sumTy_inl_intro hAll_w hSL hIn_L
      exact interpLevel_pred_step hΦ hAll hps_res
        ((interpLayer_det hAll_w hAll (conv_allPoly (.sum Q₁ Q₂) Pa X M hc) res).mp hRes_w)
    · let w := Term.inr A₁ A₂ b
      have hc : Conv w v := Conv.symm (Conv.trans (pureSteps_to_conv hps) (Conv.inr_types hcA₀ hcB₀))
      have hb' : SemPoly Q₂ Pa X PPa PX b := semPoly_mono Q₂ Pa X hPX' b hb
      obtain ⟨P₂, hP₂⟩ := interpLevel_allPoly_ex Q₂ hPa hX hFM b hb'
      have hLift₂ : P₂ (liftAllPoly Q₂ Pa X M f b) := ih₂ b hb hP₂
      let L_w := Term.sigma .zero
        (.eqTy (rename (· + 1) S) (.inl (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) w))
        (allPoly Q₁ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))
      let R_w := Term.sigma .zero
        (.eqTy (rename (· + 1) S) (.inr (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) w))
        (allPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))
      let res := Term.inr (.sigma .zero A₁ L_w) (.sigma .zero A₂ R_w)
        (.pair .zero A₂ R_w b
          (.pair .zero (.eqTy S w w)
            (allPoly Q₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) b))
            (.refl w) (liftAllPoly Q₂ Pa X M f b)))
      have hps_res : PureSteps (liftAllPoly (.sum Q₁ Q₂) Pa X M f v) res := by
        refine PureSteps.trans (PureSteps.caseSumScrut hps) (PureSteps.step PureStep.caseSumInr ?_)
        have hS1 : ∀ t, psubst (liftSub (consSub b varSub)) (rename (· + 1) t) = rename (· + 1) (psubst (consSub b varSub) t) := fun t => by
          have := liftSubN_add 1 (consSub b varSub) t; simpa [liftSubN] using this
        dsimp only [liftAllPoly, subst0, res, L_w, R_w, w, S, A₁, A₂]
        simp only [psubst, liftSub, consSub, rename, psubst_allPoly, psubst_liftAllPoly, psubst_interpPoly,
          hS1, psubst_cons_rename_one, hsub_ren2, psubst_lift_cons_rename_one, hsub_M2, hsub_M3, rename_interpPoly]
        exact PureSteps.refl _
      have hw_sem : SemPoly (.sum Q₁ Q₂) Pa X PPa PX w := Or.inr ⟨A₁, A₂, b, PureSteps.refl _, Conv.refl _, Conv.refl _, hb'⟩
      obtain ⟨P_w, hAll_w⟩ := interpLevel_allPoly_ex (.sum Q₁ Q₂) hPa hX hFM w hw_sem
      have hR_sub : subst0 b R_w = .sigma .zero (.eqTy S w w)
          (allPoly Q₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) b)) := by
        dsimp only [R_w, subst0, psubst, consSub]
        rw [psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one,
          psubst_allPoly, psubst_lift1_ren2, psubst_lift1_ren2, psubst_lift2_renLift2]; rfl
      have hInner : InterpLevel Φ l (subst0 b R_w)
          (fun s => ∃ U₀ V₀ p u, PureSteps s (.pair .zero U₀ V₀ p u) ∧ Conv U₀ (.eqTy S w w) ∧
            Conv V₀ (allPoly Q₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) b)) ∧
            SemEq w w p ∧ P₂ u) := by
        rw [hR_sub]
        refine InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
          (FB := fun _ => P₂) (fun p _ => ?_) (fun _ => Iff.rfl)
        dsimp only [subst0]; rw [psubst_allPoly, psubst_cons_rename_one, psubst_cons_rename_one, psubst_lift_cons_rename_one, psubst_cons_rename_one]
        exact hP₂
      have hIn_inner := interpLevel_sigma_intro (by rw [← hR_sub]; exact hInner)
        (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) ⟨w, PureSteps.refl _, Conv.refl _, Conv.refl _⟩
        (by dsimp only [subst0]; rw [psubst_allPoly, psubst_cons_rename_one, psubst_cons_rename_one, psubst_lift_cons_rename_one, psubst_cons_rename_one]; exact hP₂) hLift₂
      have hSR_ex : ∀ b', SemPoly Q₂ Pa X PPa PX b' → ∃ PR, InterpLevel Φ l (subst0 b' R_w) PR := by
        intro b' hb''
        obtain ⟨P₂', hP₂'⟩ := interpLevel_allPoly_ex Q₂ hPa hX hFM b' hb''
        dsimp only [R_w, subst0, psubst, consSub]
        rw [psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one]
        refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) (FB := fun _ => P₂') ?_ (fun _ => Iff.rfl)⟩
        intro p _; rw [subst0_allPoly_sum_inner _ Pa]; exact hP₂'
      have hSR : InterpLevel Φ l (.sigma .zero A₂ R_w) _ :=
        InterpLayer.sigma (Conv.refl _) (interpLevel_interpPoly Q₂ hPa hX) (mkFamilyLevel l hSR_ex) (fun _ => Iff.rfl)
      have hIn_R := interpLevel_sigma_intro hSR (interpLevel_interpPoly Q₂ hPa hX) hb' hInner hIn_inner
      have hRes_w : P_w res := interpLevel_sumTy_inr_intro hAll_w hSR hIn_R
      exact interpLevel_pred_step hΦ hAll hps_res
        ((interpLayer_det hAll_w hAll (conv_allPoly (.sum Q₁ Q₂) Pa X M hc) res).mp hRes_w)
  | prod Q₁ Q₂ ih₁ ih₂ =>
    intro v ⟨A₀, B₀, a, b, hps, hcA₀, hcB₀, ha, hb⟩ PAll hAll
    let A₁ := interpPoly Q₁ Pa X; let A₂ := interpPoly Q₂ Pa X
    let Pr := Term.sigma .one A₁ (rename (· + 1) A₂)
    let w := Term.pair .one A₁ (rename (· + 1) A₂) a b
    have hc : Conv w v := Conv.symm (Conv.trans (pureSteps_to_conv hps) (Conv.pair_types hcA₀ hcB₀))
    have ha' : SemPoly Q₁ Pa X PPa PX a := semPoly_mono Q₁ Pa X hPX' a ha
    have hb' : SemPoly Q₂ Pa X PPa PX b := semPoly_mono Q₂ Pa X hPX' b hb
    obtain ⟨P₁, hP₁⟩ := interpLevel_allPoly_ex Q₁ hPa hX hFM a ha'
    obtain ⟨P₂, hP₂⟩ := interpLevel_allPoly_ex Q₂ hPa hX hFM b hb'
    have hLift₁ : P₁ (liftAllPoly Q₁ Pa X M f a) := ih₁ a ha hP₁
    have hLift₂ : P₂ (liftAllPoly Q₂ Pa X M f b) := ih₂ b hb hP₂
    let C1 := Term.sigma .zero (rename (· + 1) A₂)
      (.sigma .zero
        (.eqTy (rename (· + 2) Pr)
          (.pair .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) (rename (· + 1) A₂)) (.var 1) (.var 0))
          (rename (· + 2) w))
        (.sigma .one
          (allPoly Q₁ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 2))
          (rename (· + 1) (allPoly Q₂ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1)))))
    let C2 := Term.sigma .zero
      (.eqTy (rename (· + 1) Pr)
        (.pair .one (rename (· + 1) A₁) (rename (liftRen (· + 1)) (rename (· + 1) A₂))
          (rename (· + 1) a) (.var 0))
        (rename (· + 1) w))
      (.sigma .one
        (allPoly Q₁ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (rename (· + 2) a))
        (rename (· + 1) (allPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))))
    let C3 := Term.sigma .one
      (allPoly Q₁ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) a))
      (rename (· + 1) (allPoly Q₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) b)))
    let res := Term.pair .zero A₁ C1 a
      (.pair .zero A₂ C2 b
        (.pair .zero (.eqTy Pr w w) C3 (.refl w)
          (.pair .one (allPoly Q₁ Pa X M a) (rename (· + 1) (allPoly Q₂ Pa X M b))
            (liftAllPoly Q₁ Pa X M f a) (liftAllPoly Q₂ Pa X M f b))))
    have hps_res : PureSteps (liftAllPoly (.prod Q₁ Q₂) Pa X M f v) res := by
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
    have hw_sem : SemPoly (.prod Q₁ Q₂) Pa X PPa PX w :=
      ⟨A₁, rename (· + 1) A₂, a, b, PureSteps.refl _, Conv.refl _, Conv.refl _, ha', hb'⟩
    obtain ⟨P_w, hAll_w⟩ := interpLevel_allPoly_ex (.prod Q₁ Q₂) hPa hX hFM w hw_sem
    have hC1_sub : subst0 a C1 = .sigma .zero A₂ C2 := by
      have hs := liftSubN_add 1 (liftSub (liftSub (consSub a varSub)))
        (allPoly Q₂ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1))
      simp only [liftSubN] at hs
      dsimp only [C1, C2, subst0, psubst]
      rw [psubst_cons_rename_one, hs, psubst_allPoly, psubst_allPoly,
        psubst_lift1_ren2, psubst_lift1_ren2, psubst_lift2_renLift2, psubst_lift1_ren2,
        psubst_lift2_ren3, psubst_lift2_ren3, psubst_lift3_renLift3]
      dsimp only [psubst]
      have ha2 : liftSub (liftSub (consSub a varSub)) 2 = rename (· + 2) a := liftSubN_consSub_zero 2 a
      rw [ha2]; rfl
    have hC2_sub : subst0 b C2 = .sigma .zero (.eqTy Pr w w) C3 := by
      have hs := liftSubN_add 1 (liftSub (consSub b varSub))
        (allPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))
      simp only [liftSubN] at hs
      dsimp only [C2, C3, subst0, psubst, consSub]
      rw [psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_lift_cons_rename_one,
        hs, psubst_allPoly, psubst_allPoly, psubst_lift1_ren2, psubst_lift2_renLift2, psubst_lift1_ren2,
        psubst_lift1_ren2]; rfl
    have hC3_sub : subst0 (.refl w) C3 = .sigma .one (allPoly Q₁ Pa X M a) (rename (· + 1) (allPoly Q₂ Pa X M b)) := by
      have hs := liftSubN_add 1 (consSub (.refl w) varSub)
        (allPoly Q₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) b))
      simp only [liftSubN] at hs
      dsimp only [C3, subst0, psubst]
      rw [hs, psubst_allPoly, psubst_allPoly, psubst_cons_rename_one, psubst_cons_rename_one,
        psubst_cons_rename_one, psubst_cons_rename_one, psubst_lift_cons_rename_one]
    have hPairAll : InterpLevel Φ l (subst0 (.refl w) C3)
        (fun s => ∃ U₀ V₀ u₁ u₂, PureSteps s (.pair .one U₀ V₀ u₁ u₂) ∧
          Conv U₀ (allPoly Q₁ Pa X M a) ∧ Conv V₀ (rename (· + 1) (allPoly Q₂ Pa X M b)) ∧ P₁ u₁ ∧ P₂ u₂) := by
      rw [hC3_sub]
      refine InterpLayer.sigma (Conv.refl _) hP₁ (FB := fun _ => P₂) ?_ (fun _ => Iff.rfl)
      intro _ _; rw [subst0_rename_one]; exact hP₂
    have hInPair := interpLevel_sigma_intro (by rw [← hC3_sub]; exact hPairAll) hP₁ hLift₁
      (by rw [subst0_rename_one]; exact hP₂) hLift₂
    have hC2_interp : InterpLevel Φ l (subst0 b C2)
        (fun s => ∃ U₀ V₀ p u, PureSteps s (.pair .zero U₀ V₀ p u) ∧ Conv U₀ (.eqTy Pr w w) ∧
          Conv V₀ C3 ∧ SemEq w w p ∧
          (∃ W₀ Z₀ u₁ u₂, PureSteps u (.pair .one W₀ Z₀ u₁ u₂) ∧
            Conv W₀ (allPoly Q₁ Pa X M a) ∧ Conv Z₀ (rename (· + 1) (allPoly Q₂ Pa X M b)) ∧ P₁ u₁ ∧ P₂ u₂)) := by
      rw [hC2_sub]
      refine InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) ?_ (fun _ => Iff.rfl)
      intro p _
      have hp_eq : subst0 p C3 = subst0 (.refl w) C3 := by
        have hs := liftSubN_add 1 (consSub p varSub)
          (allPoly Q₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) b))
        simp only [liftSubN] at hs
        rw [hC3_sub]; dsimp only [C3, subst0, psubst]
        rw [hs, psubst_allPoly, psubst_allPoly, psubst_cons_rename_one, psubst_cons_rename_one,
          psubst_cons_rename_one, psubst_cons_rename_one, psubst_lift_cons_rename_one]
      rw [hp_eq]; exact hPairAll
    have hInC2 := interpLevel_sigma_intro (by rw [← hC2_sub]; exact hC2_interp)
      (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) ⟨w, PureSteps.refl _, Conv.refl _, Conv.refl _⟩
      hPairAll hInPair
    have hC2_all : ∀ b', SemPoly Q₂ Pa X PPa PX b' → ∃ P2', InterpLevel Φ l (subst0 b' C2) P2' := by
      intro b' hb''
      obtain ⟨P₂', hP₂'⟩ := interpLevel_allPoly_ex Q₂ hPa hX hFM b' hb''
      dsimp only [C2, subst0, psubst, consSub]
      rw [psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_lift_cons_rename_one]
      refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
        (FB := fun _ s => ∃ W₀ Z₀ u₁ u₂, PureSteps s (.pair .one W₀ Z₀ u₁ u₂) ∧
          Conv W₀ (allPoly Q₁ Pa X M a) ∧ Conv Z₀ (rename (· + 1) (allPoly Q₂ Pa X M b')) ∧ P₁ u₁ ∧ P₂' u₂) ?_ (fun _ => Iff.rfl)⟩
      intro p _
      have hs1 := liftSubN_add 1 (liftSub (consSub b' varSub))
        (allPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))
      have hs2 := liftSubN_add 1 (consSub p varSub)
        (psubst (liftSub (consSub b' varSub)) (allPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1)))
      simp only [liftSubN] at hs1 hs2
      dsimp only [subst0, psubst]
      rw [hs1, hs2]
      simp only [psubst_allPoly, psubst_lift1_ren2, psubst_lift2_renLift2, psubst_cons_rename_one,
        psubst_lift_cons_rename_one]
      change InterpLevel Φ l (.sigma .one (allPoly Q₁ Pa X M a) (rename (· + 1) (allPoly Q₂ Pa X M (subst0 p (rename (· + 1) b'))))) _
      rw [subst0_rename_one]
      refine InterpLayer.sigma (Conv.refl _) hP₁ (FB := fun _ => P₂') ?_ (fun _ => Iff.rfl)
      intro _ _; rw [subst0_rename_one]; exact hP₂'
    have hC1_sig : InterpLevel Φ l (.sigma .zero A₂ C2) _ :=
      InterpLayer.sigma (Conv.refl _) (interpLevel_interpPoly Q₂ hPa hX) (mkFamilyLevel l hC2_all) (fun _ => Iff.rfl)
    have hInC1 := interpLevel_sigma_intro hC1_sig (interpLevel_interpPoly Q₂ hPa hX) hb' hC2_interp hInC2
    have hRes_w : P_w res := interpLevel_sigma_intro hAll_w (interpLevel_interpPoly Q₁ hPa hX) ha'
      (by rw [hC1_sub]; exact hC1_sig) hInC1
    exact interpLevel_pred_step hΦ hAll hps_res
      ((interpLayer_det hAll_w hAll (conv_allPoly (.prod Q₁ Q₂) Pa X M hc) res).mp hRes_w)

/-! ## 5. Head Inversions & Semantic Soundness of Cumulative Subtyping -/

theorem interpLayer_univ_inv {Φ l Below} {T : Term} {P : Term → Prop} {k : Nat}
    (h : InterpLayer Φ l Below T P) (hc : Conv T (.univ k)) :
    k < l ∧ ∀ A, P A ↔ ∃ Q, Below k A Q := by
  cases h with
  | univ hlt hc₂ hiff =>
    have hk := univ_inj (hc.symm.trans hc₂); subst hk; exact ⟨hlt, hiff⟩
  | tvar hc₂ _ _ => exact False.elim (conv_var_ne_typeHead (hc.symm.trans hc₂).symm rfl)
  | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ _ | nuBox hc₂ _ _ | ibox hc₂ _ _ | comp hc₂ _ | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
    exact False.elim (nomatch conv_typeHead_eq (hc.symm.trans hc₂) rfl rfl)

theorem interpLayer_pi_inv {Φ l Below} {T : Term} {P : Term → Prop} {q : Grade} {A B : Term}
    (h : InterpLayer Φ l Below T P) (hc : Conv T (.pi q A B)) :
    ∃ (PA : Term → Prop) (FB : Term → Term → Prop), InterpLayer Φ l Below A PA ∧
      (∀ a, PA a → InterpLayer Φ l Below (subst0 a B) (FB a)) ∧
      ∀ f, P f ↔ ∀ a, PA a → FB a (.app q f a) := by
  cases h with
  | pi hc₂ hPA hFB hiff =>
    obtain ⟨hq, hcA, hcB⟩ := pi_inj (hc.symm.trans hc₂); subst hq
    exact ⟨_, _, interpLayer_conv hcA hPA,
      fun a ha => interpLayer_conv (Conv.subst0 (Conv.refl a) hcB) (hFB a ha), hiff⟩
  | tvar hc₂ _ _ => exact False.elim (conv_var_ne_typeHead (hc.symm.trans hc₂).symm rfl)
  | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ _ | nuBox hc₂ _ _ | ibox hc₂ _ _ | comp hc₂ _ | sumTy hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
    exact False.elim (nomatch conv_typeHead_eq (hc.symm.trans hc₂) rfl rfl)

theorem interpLayer_comp_inv {Φ l Below} {T : Term} {P : Term → Prop} {A : Term}
    (h : InterpLayer Φ l Below T P) (hc : Conv T (.comp A)) : ∀ t, P t := by
  cases h with
  | comp _ hiff => exact fun t => (hiff t).mpr trivial
  | tvar hc₂ _ _ => exact False.elim (conv_var_ne_typeHead (hc.symm.trans hc₂).symm rfl)
  | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | eqTy hc₂ _ | box hc₂ _ _ | nuBox hc₂ _ _ | ibox hc₂ _ _ | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
    exact False.elim (nomatch conv_typeHead_eq (hc.symm.trans hc₂) rfl rfl)

theorem interpLayer_eqTy_inv {Φ l Below} {T : Term} {P : Term → Prop} {A x y : Term}
    (h : InterpLayer Φ l Below T P) (hc : Conv T (.eqTy A x y)) : ∀ t, P t ↔ SemEq x y t := by
  cases h with
  | eqTy hc₂ hiff =>
    obtain ⟨_, hcx, hcy⟩ := eqTy_inj (hc.symm.trans hc₂)
    exact fun t => (hiff t).trans
      ⟨fun ⟨z, hpz, hxz, hyz⟩ => ⟨z, hpz, hcx.trans hxz, hcy.trans hyz⟩,
       fun ⟨z, hpz, hxz, hyz⟩ => ⟨z, hpz, hcx.symm.trans hxz, hcy.symm.trans hyz⟩⟩
  | tvar hc₂ _ _ => exact False.elim (conv_var_ne_typeHead (hc.symm.trans hc₂).symm rfl)
  | univ _ hc₂ _ | empty hc₂ _ | unit hc₂ _ | box hc₂ _ _ | nuBox hc₂ _ _ | ibox hc₂ _ _ | comp hc₂ _ | sumTy hc₂ _ _ _ | pi hc₂ _ _ _ | sigma hc₂ _ _ _ | isect hc₂ _ _ _ =>
    exact False.elim (nomatch conv_typeHead_eq (hc.symm.trans hc₂) rfl rfl)

theorem subType_var_left {A B : Term} {k : Nat} (hsub : SubType A B) (hc : Conv A (.var k)) :
    Conv B (.var k) := by
  induction hsub with
  | conv h => exact h.symm.trans hc
  | univ _ | pi _ _ | comp _ | eqTy _ _ _ => exact False.elim (conv_var_ne_typeHead hc.symm rfl)
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hc)

/-- Semantic soundness of cumulative covariant subtyping at a common universe level. -/
theorem interpLevel_subType {Φ : Nat → Option (Term → Prop)} {l : Nat} {A B : Term}
    {PA PB : Term → Prop} (hA : InterpLevel Φ l A PA) (hB : InterpLevel Φ l B PB)
    (hsub : SubType A B) : ∀ t, PA t → PB t := by
  induction hA generalizing B PB with
  | @univ _ k _ hlt hc hiff =>
    obtain ⟨l₂, hcB, hle⟩ := subType_from_univ hsub hc
    obtain ⟨hlt₂, hiff₂⟩ := interpLayer_univ_inv hB hcB
    intro t ht; obtain ⟨Q, hQ⟩ := (hiff t).mp ht
    exact (hiff₂ t).mpr ⟨Q, interpBelow_iff.mpr ⟨hlt₂, interpLevel_mono hle (interpBelow_iff.mp hQ).2⟩⟩
  | tvar hc hk hiff =>
    exact fun t => (interpLayer_det (InterpLayer.tvar hc hk hiff) hB
      (hc.trans (subType_var_left hsub hc).symm) t).mp
  | empty hc hiff =>
    exact fun t => (interpLayer_det (InterpLayer.empty hc hiff) hB
      (hc.trans (subType_rigid_left (hc := hc) hsub rfl rfl).symm) t).mp
  | unit hc hiff =>
    exact fun t => (interpLayer_det (InterpLayer.unit hc hiff) hB
      (hc.trans (subType_rigid_left (hc := hc) hsub rfl rfl).symm) t).mp
  | eqTy hc hiff =>
    obtain ⟨A₂, x₂, y₂, hcB, _, hx, hy⟩ := subType_from_eqTy hsub hc
    have h₂ := interpLayer_eqTy_inv hB hcB
    intro t ht; obtain ⟨z, hz, hxz, hyz⟩ := (hiff t).mp ht
    exact (h₂ t).mpr ⟨z, hz, hx.symm.trans hxz, hy.symm.trans hyz⟩
  | box hc hPa hiff _ =>
    exact fun t => (interpLayer_det (InterpLayer.box hc hPa hiff) hB
      (hc.trans (subType_rigid_left (hc := hc) hsub rfl rfl).symm) t).mp
  | nuBox hc hPa hiff _ =>
    exact fun t => (interpLayer_det (InterpLayer.nuBox hc hPa hiff) hB
      (hc.trans (subType_rigid_left (hc := hc) hsub rfl rfl).symm) t).mp
  | ibox hc hPa hiff _ =>
    exact fun t => (interpLayer_det (InterpLayer.ibox hc hPa hiff) hB
      (hc.trans (subType_rigid_left (hc := hc) hsub rfl rfl).symm) t).mp
  | comp hc hiff =>
    obtain ⟨A₂, hcB, _⟩ := subType_from_comp hsub hc
    exact fun t _ => interpLayer_comp_inv hB hcB t
  | sumTy hc hA₁ hA₂ hiff _ _ =>
    exact fun t => (interpLayer_det (InterpLayer.sumTy hc hA₁ hA₂ hiff) hB
      (hc.trans (subType_rigid_left (hc := hc) hsub rfl rfl).symm) t).mp
  | pi hc hPA hFB hiff _ ihB =>
    obtain ⟨A₂, B₂, hcB, hcA, hsB⟩ := subType_from_pi hsub hc
    obtain ⟨PA₂, FB₂, hPA₂, hFB₂, hiff₂⟩ := interpLayer_pi_inv hB hcB
    intro f hf; refine (hiff₂ f).mpr fun a ha₂ => ?_
    have ha₁ := (interpLayer_det hPA hPA₂ hcA a).mpr ha₂
    exact ihB a ha₁ (hFB₂ a ha₂) (SubType.subst0 (Conv.refl a) hsB) _ ((hiff f).mp hf a ha₁)
  | sigma hc hPA hFB hiff _ _ =>
    exact fun t => (interpLayer_det (InterpLayer.sigma hc hPA hFB hiff) hB
      (hc.trans (subType_rigid_left (hc := hc) hsub rfl rfl).symm) t).mp
  | isect hc hPA hFB hiff _ _ =>
    exact fun t => (interpLayer_det (InterpLayer.isect hc hPA hFB hiff) hB
      (hc.trans (subType_rigid_left (hc := hc) hsub rfl rfl).symm) t).mp

/-! ## 6. Functorial Map Soundness & Indexed Layer Interpretation -/

/-- Operational semantic soundness of the functorial action `mapPoly`. -/
theorem semPoly_mapPoly (Q : PPolyDesc) {Pa Pa₀ X Y Y₀ f : Term} {PPa PX PY : Term → Prop}
    (hPa : Conv Pa Pa₀) (hY : Conv Y Y₀) (hf : ∀ x, PX x → PY (.app .one f x)) :
    ∀ v, SemPoly Q Pa₀ X PPa PX v → SemPoly Q Pa₀ Y₀ PPa PY (mapPoly Q Pa X Y f v) := by
  induction Q with
  | void | unit | param => intro _ h; exact h
  | recVar => intro v h; exact hf v h
  | sum Q₁ Q₂ ih₁ ih₂ =>
    intro v h
    rcases h with ⟨A₀, B₀, a, hs, _, _, ha⟩ | ⟨A₀, B₀, b, hs, _, _, hb⟩
    · refine Or.inl ⟨interpPoly Q₁ Pa Y, interpPoly Q₂ Pa Y, mapPoly Q₁ Pa X Y f a, ?_,
        Conv.interpPoly Q₁ hPa hY, Conv.interpPoly Q₂ hPa hY, ih₁ a ha⟩
      refine PureSteps.trans (PureSteps.caseSumScrut hs) (PureSteps.step PureStep.caseSumInl ?_)
      simp only [subst0, psubst, psubst_interpPoly, psubst_mapPoly, psubst_cons_rename_one, consSub_zero]
      exact PureSteps.refl _
    · refine Or.inr ⟨interpPoly Q₁ Pa Y, interpPoly Q₂ Pa Y, mapPoly Q₂ Pa X Y f b, ?_,
        Conv.interpPoly Q₁ hPa hY, Conv.interpPoly Q₂ hPa hY, ih₂ b hb⟩
      refine PureSteps.trans (PureSteps.caseSumScrut hs) (PureSteps.step PureStep.caseSumInr ?_)
      simp only [subst0, psubst, psubst_interpPoly, psubst_mapPoly, psubst_cons_rename_one, consSub_zero]
      exact PureSteps.refl _
  | prod Q₁ Q₂ ih₁ ih₂ =>
    intro v ⟨A₀, B₀, a, b, hs, _, _, ha, hb⟩
    refine ⟨interpPoly Q₁ Pa Y, rename (· + 1) (interpPoly Q₂ Pa Y), mapPoly Q₁ Pa X Y f a,
      mapPoly Q₂ Pa X Y f b, ?_, Conv.interpPoly Q₁ hPa hY,
      Conv.rename _ (Conv.interpPoly Q₂ hPa hY), ih₁ a ha, ih₂ b hb⟩
    refine PureSteps.trans (PureSteps.letPairScrut hs) (PureSteps.step PureStep.letPairBeta ?_)
    simp only [subst2, psubst, psubst_interpPoly, psubst_mapPoly, psubst_cons2_rename_two,
      psubst_lift1_shift, consSub_zero, consSub_succ]
    exact PureSteps.refl _

theorem shiftEnv_one_subst0 (k : Term) (env : List Term) :
    (shiftEnv 1 env).map (psubst (consSub k varSub)) = env := by
  induction env with
  | nil => rfl
  | cons t ts ih =>
    simp only [shiftEnv, List.map_cons] at ih ⊢
    rw [psubst_cons_rename_one, ih]

theorem subst0_interpIPoly_exists (I : PPolyDesc) (D_root D : IPolyDesc) (Pa k : Term)
    (env : List Term) :
    subst0 k (interpIPoly I D_root D (rename (· + 1) Pa) (.var 0 :: shiftEnv 1 env)) =
      interpIPoly I D_root D Pa (k :: env) := by
  dsimp only [subst0]
  rw [psubst_interpIPoly, psubst_cons_rename_one, List.map_cons, shiftEnv_one_subst0]; rfl

theorem subst0_interpIPoly_guard (I : PPolyDesc) (D_root D : IPolyDesc) (Pa p : Term)
    (env : List Term) :
    subst0 p (interpIPoly I D_root D (rename (· + 1) Pa) (shiftEnv 1 env)) =
      interpIPoly I D_root D Pa env := by
  dsimp only [subst0]
  rw [psubst_interpIPoly, psubst_cons_rename_one, shiftEnv_one_subst0]

theorem interpLevel_boxUnit (Φ : Nat → Option (Term → Prop)) (l : Nat) (Q : PPolyDesc) :
    InterpLevel Φ l (.box Q .unitTy) (SemBox Q .unitTy (fun u => PureSteps u .star)) :=
  InterpLayer.box (Conv.refl _) (InterpLayer.unit (Conv.refl _) (fun _ => Iff.rfl)) (fun _ => Iff.rfl)

theorem interpLevel_interpIPoly {Φ : Nat → Option (Term → Prop)} {l : Nat} (I : PPolyDesc)
    (D_root D : IPolyDesc) {Pa : Term} {PPa : Term → Prop} (hPa : InterpLevel Φ l Pa PPa) :
    ∀ env, InterpLevel Φ l (interpIPoly I D_root D Pa env)
      (SemIPoly I D_root D Pa env PPa (SemIBox I D_root Pa PPa)) := by
  induction D with
  | void => intro _; exact InterpLayer.empty (Conv.refl _) (fun _ => Iff.rfl)
  | unit => intro _; exact InterpLayer.unit (Conv.refl _) (fun _ => Iff.rfl)
  | constBox Q => intro _; exact interpLevel_boxUnit Φ l Q
  | param => intro _; exact hPa
  | recVar idx => intro _; exact InterpLayer.ibox (Conv.refl _) hPa (fun _ => Iff.rfl)
  | existsIdx P_k D ih =>
    intro env
    refine InterpLayer.sigma (Conv.refl _) (interpLevel_boxUnit Φ l P_k)
      (FB := fun k => SemIPoly I D_root D Pa (k :: env) PPa (SemIBox I D_root Pa PPa)) ?_
      (fun _ => Iff.rfl)
    intro k _; rw [subst0_interpIPoly_exists]; exact ih (k :: env)
  | guardEq lhs rhs D ih =>
    intro env
    refine InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
      (FB := fun _ => SemIPoly I D_root D Pa env PPa (SemIBox I D_root Pa PPa)) ?_
      (fun _ => Iff.rfl)
    intro p _; rw [subst0_interpIPoly_guard]; exact ih env
  | sum D₁ D₂ ih₁ ih₂ =>
    intro env; exact InterpLayer.sumTy (Conv.refl _) (ih₁ env) (ih₂ env) (fun _ => Iff.rfl)
  | prod D₁ D₂ ih₁ ih₂ =>
    intro env
    refine InterpLayer.sigma (Conv.refl _) (ih₁ env)
      (FB := fun _ => SemIPoly I D_root D₂ Pa env PPa (SemIBox I D_root Pa PPa)) ?_
      (fun _ => Iff.rfl)
    intro _ _; rw [subst0_rename_one]; exact ih₂ env

/-! ## 7. Semantic Soundness of `allIPoly` & `liftAllIPoly` for Dependent `indIBox` -/

theorem psubst_liftN_renameLift2Add (n : Nat) (u M : Term) :
    psubst (liftSubN (n + 2) (consSub u varSub)) (rename (liftRen (liftRen (· + (n + 1)))) M) =
      rename (liftRen (liftRen (· + n))) M := by
  rw [psubst_rename, rename_eq_psubst]; apply psubst_ext; intro i
  match i with
  | 0 => rfl
  | 1 => rfl
  | j + 2 => exact liftSubN_consSub_add (n + 2) u j

theorem psubst_lift2_cons_renameLift2 (u M : Term) :
    psubst (liftSub (liftSub (consSub u varSub))) (rename (liftRen (liftRen (· + 1))) M) = M := by
  have := psubst_liftN_renameLift2Add 0 u M
  simpa [liftSubN, rename_id] using this

theorem psubst_lift3_renLift2_2 (u M : Term) :
    psubst (liftSub (liftSub (liftSub (consSub u varSub)))) (rename (liftRen (liftRen (· + 2))) M) =
      rename (liftRen (liftRen (· + 1))) M := psubst_liftN_renameLift2Add 1 u M

theorem psubst_lift4_renLift2_3 (u M : Term) :
    psubst (liftSub (liftSub (liftSub (liftSub (consSub u varSub)))))
      (rename (liftRen (liftRen (· + 3))) M) = rename (liftRen (liftRen (· + 2))) M :=
  psubst_liftN_renameLift2Add 2 u M

theorem shiftEnv_succ_subst (n : Nat) (u : Term) (env : List Term) :
    (shiftEnv (n + 1) env).map (psubst (liftSubN n (consSub u varSub))) = shiftEnv n env := by
  simp only [shiftEnv, List.map_map]
  apply List.map_congr_left
  intro t _; exact psubst_liftN_renameAdd n u t

theorem shiftEnv2_lift1 (u : Term) (env : List Term) :
    (shiftEnv 2 env).map (psubst (liftSub (consSub u varSub))) = shiftEnv 1 env :=
  shiftEnv_succ_subst 1 u env

theorem shiftEnv3_lift2 (u : Term) (env : List Term) :
    (shiftEnv 3 env).map (psubst (liftSub (liftSub (consSub u varSub)))) = shiftEnv 2 env :=
  shiftEnv_succ_subst 2 u env

theorem conv_allIPoly (I : PPolyDesc) (D_root D : IPolyDesc) (Pa : Term) (env : List Term)
    (M : Term) {v₁ v₂ : Term} (hc : Conv v₁ v₂) :
    Conv (allIPoly I D_root D Pa env M v₁) (allIPoly I D_root D Pa env M v₂) :=
  Conv.map (fun hp => ParRed.allIPoly I D_root D (.refl Pa) (ParRedEnv.refl env) (.refl M) hp) hc

theorem subst0_allIPoly_sum_inner (I : PPolyDesc) (D_root D : IPolyDesc) (Pa M a p : Term)
    (env : List Term) :
    subst0 p (psubst (liftSub (consSub a varSub))
      (allIPoly I D_root D (rename (· + 2) Pa) (shiftEnv 2 env)
        (rename (liftRen (liftRen (· + 2))) M) (.var 1))) =
      allIPoly I D_root D Pa env M a := by
  dsimp only [subst0]
  rw [psubst_allIPoly, psubst_allIPoly, psubst_lift1_ren2, psubst_cons_rename_one,
    shiftEnv2_lift1, shiftEnv_one_subst0, psubst_lift3_renLift2_2, psubst_lift2_cons_renameLift2]
  change allIPoly I D_root D Pa env M (subst0 p (rename (· + 1) a)) = _
  rw [subst0_rename_one]

theorem subst_allIPoly_inner3 (I : PPolyDesc) (D_root D : IPolyDesc) (Pa M a b p : Term)
    (env : List Term) :
    psubst (consSub p varSub) (psubst (liftSub (consSub b varSub))
      (psubst (liftSub (liftSub (consSub a varSub)))
        (allIPoly I D_root D (rename (· + 3) Pa) (shiftEnv 3 env)
          (rename (liftRen (liftRen (· + 3))) M) (.var 1)))) =
      allIPoly I D_root D Pa env M b := by
  rw [psubst_allIPoly, psubst_allIPoly, psubst_allIPoly, psubst_lift2_ren3, psubst_lift1_ren2,
    psubst_cons_rename_one, shiftEnv3_lift2, shiftEnv2_lift1, shiftEnv_one_subst0,
    psubst_lift4_renLift2_3, psubst_lift3_renLift2_2, psubst_lift2_cons_renameLift2]
  change allIPoly I D_root D Pa env M (subst0 p (rename (· + 1) b)) = _
  rw [subst0_rename_one]

theorem subst_allIPoly_prod_inner (I : PPolyDesc) (D_root D₁ D₂ : IPolyDesc) (Pa M a b p : Term)
    (env : List Term) :
    subst0 p (psubst (liftSub (consSub b varSub))
      (psubst (liftSub (liftSub (consSub a varSub)))
        (.sigma .one
          (allIPoly I D_root D₁ (rename (· + 3) Pa) (shiftEnv 3 env)
            (rename (liftRen (liftRen (· + 3))) M) (.var 2))
          (rename (· + 1) (allIPoly I D_root D₂ (rename (· + 3) Pa) (shiftEnv 3 env)
            (rename (liftRen (liftRen (· + 3))) M) (.var 1)))))) =
      .sigma .one (allIPoly I D_root D₁ Pa env M a) (rename (· + 1) (allIPoly I D_root D₂ Pa env M b)) := by
  have hA1 : psubst (consSub p varSub) (psubst (liftSub (consSub b varSub))
      (psubst (liftSub (liftSub (consSub a varSub)))
        (allIPoly I D_root D₁ (rename (· + 3) Pa) (shiftEnv 3 env)
          (rename (liftRen (liftRen (· + 3))) M) (.var 2)))) =
      allIPoly I D_root D₁ Pa env M a := by
    rw [psubst_allIPoly, psubst_allIPoly, psubst_allIPoly, psubst_lift2_ren3, psubst_lift1_ren2,
      psubst_cons_rename_one, shiftEnv3_lift2, shiftEnv2_lift1, shiftEnv_one_subst0,
      psubst_lift4_renLift2_3, psubst_lift3_renLift2_2, psubst_lift2_cons_renameLift2]
    have hv1 : psubst (liftSub (liftSub (consSub a varSub))) (.var 2) = rename (· + 2) a :=
      liftSubN_consSub_zero 2 a
    rw [hv1, psubst_lift1_ren2, psubst_cons_rename_one]
  have hs1 := liftSubN_add 1 (liftSub (liftSub (consSub a varSub)))
    (allIPoly I D_root D₂ (rename (· + 3) Pa) (shiftEnv 3 env)
      (rename (liftRen (liftRen (· + 3))) M) (.var 1))
  have hs2 := liftSubN_add 1 (liftSub (consSub b varSub))
    (psubst (liftSub (liftSub (consSub a varSub)))
      (allIPoly I D_root D₂ (rename (· + 3) Pa) (shiftEnv 3 env)
        (rename (liftRen (liftRen (· + 3))) M) (.var 1)))
  have hs3 := liftSubN_add 1 (consSub p varSub)
    (psubst (liftSub (consSub b varSub))
      (psubst (liftSub (liftSub (consSub a varSub)))
        (allIPoly I D_root D₂ (rename (· + 3) Pa) (shiftEnv 3 env)
          (rename (liftRen (liftRen (· + 3))) M) (.var 1))))
  simp only [liftSubN] at hs1 hs2 hs3
  dsimp only [subst0, psubst]
  rw [hA1, hs1, hs2, hs3, subst_allIPoly_inner3]

theorem subst_allIPoly_exists_inner (I : PPolyDesc) (D_root D : IPolyDesc) (Pa M k b p : Term)
    (env : List Term) :
    subst0 p (psubst (liftSub (consSub b varSub))
      (psubst (liftSub (liftSub (consSub k varSub)))
        (allIPoly I D_root D (rename (· + 3) Pa) (.var 2 :: shiftEnv 3 env)
          (rename (liftRen (liftRen (· + 3))) M) (.var 1)))) =
      allIPoly I D_root D Pa (k :: env) M b := by
  dsimp only [subst0]
  rw [psubst_allIPoly, psubst_allIPoly, psubst_allIPoly, psubst_lift2_ren3, psubst_lift1_ren2,
    psubst_cons_rename_one, List.map_cons, List.map_cons, List.map_cons,
    shiftEnv3_lift2, shiftEnv2_lift1, shiftEnv_one_subst0,
    psubst_lift4_renLift2_3, psubst_lift3_renLift2_2, psubst_lift2_cons_renameLift2]
  have hv1 : psubst (liftSub (liftSub (consSub k varSub))) (.var 2) = rename (· + 2) k :=
    liftSubN_consSub_zero 2 k
  rw [hv1, psubst_lift1_ren2, psubst_cons_rename_one]
  change allIPoly I D_root D Pa (k :: env) M (subst0 p (rename (· + 1) b)) = _
  rw [subst0_rename_one]

/-- Every `allIPoly I D_root D Pa env M v` is interpreted at level `l` whenever `Pa` and the
motive family `M` are. -/
theorem interpLevel_allIPoly_ex {Φ : Nat → Option (Term → Prop)} (I : PPolyDesc)
    (D_root D : IPolyDesc) {l : Nat} {Pa M : Term} {PPa : Term → Prop}
    {FM : Term → Term → Term → Prop}
    (hPa : InterpLevel Φ l Pa PPa)
    (hFM : ∀ i x, SemIBox I D_root Pa PPa i x → InterpLevel Φ l (subst2 i x M) (FM i x)) :
    ∀ env v, SemIPoly I D_root D Pa env PPa (SemIBox I D_root Pa PPa) v →
      ∃ PAll, InterpLevel Φ l (allIPoly I D_root D Pa env M v) PAll := by
  induction D with
  | void => intro _ _ _; exact ⟨fun _ => False, InterpLayer.empty (Conv.refl _) (fun _ => Iff.rfl)⟩
  | unit =>
    intro _ _ _
    exact ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
      (FB := fun _ u => PureSteps u .star)
      (fun _ _ => InterpLayer.unit (Conv.refl _) (fun _ => Iff.rfl)) (fun _ => Iff.rfl)⟩
  | constBox Q => intro _ v _; exact ⟨_, interpLevel_paramAll (interpLevel_boxUnit Φ l Q) v⟩
  | param => intro _ v _; exact ⟨_, interpLevel_paramAll hPa v⟩
  | recVar idx => intro env v hv; exact ⟨FM _ v, hFM _ v hv⟩
  | existsIdx P_k D ih =>
    intro env v _
    dsimp only [allIPoly]
    refine ⟨_, InterpLayer.sigma (Conv.refl _) (interpLevel_boxUnit Φ l P_k)
      (mkFamilyLevel l ?_) (fun _ => Iff.rfl)⟩
    intro k _
    have h1 : psubst (consSub k varSub)
        (interpIPoly I D_root D (rename (· + 1) Pa) (.var 0 :: shiftEnv 1 env)) =
          interpIPoly I D_root D Pa (k :: env) := subst0_interpIPoly_exists I D_root D Pa k env
    dsimp only [subst0, psubst]; rw [h1]
    refine ⟨_, InterpLayer.sigma (Conv.refl _) (interpLevel_interpIPoly I D_root D hPa (k :: env))
      (mkFamilyLevel l ?_) (fun _ => Iff.rfl)⟩
    intro b hb; obtain ⟨P₁, hP₁⟩ := ih (k :: env) b hb
    dsimp only [subst0, psubst]
    refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
      (FB := fun _ => P₁) ?_ (fun _ => Iff.rfl)⟩
    intro p _; rw [subst_allIPoly_exists_inner]; exact hP₁
  | guardEq lhs rhs D ih =>
    intro env v _
    dsimp only [allIPoly]
    refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
      (mkFamilyLevel l ?_) (fun _ => Iff.rfl)⟩
    intro e _
    have h1 : psubst (consSub e varSub)
        (interpIPoly I D_root D (rename (· + 1) Pa) (shiftEnv 1 env)) =
          interpIPoly I D_root D Pa env := subst0_interpIPoly_guard I D_root D Pa e env
    dsimp only [subst0, psubst]; rw [h1]
    refine ⟨_, InterpLayer.sigma (Conv.refl _) (interpLevel_interpIPoly I D_root D hPa env)
      (mkFamilyLevel l ?_) (fun _ => Iff.rfl)⟩
    intro b hb; obtain ⟨P₁, hP₁⟩ := ih env b hb
    dsimp only [subst0, psubst]
    refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
      (FB := fun _ => P₁) ?_ (fun _ => Iff.rfl)⟩
    intro p _
    rw [show subst0 p _ = _ from subst_allIPoly_inner3 I D_root D Pa M e b p env]; exact hP₁
  | sum D₁ D₂ ih₁ ih₂ =>
    intro env v _
    let A₁ := interpIPoly I D_root D₁ Pa env; let A₂ := interpIPoly I D_root D₂ Pa env; let S := Term.sumTy A₁ A₂
    have hL_ex : ∀ a, SemIPoly I D_root D₁ Pa env PPa (SemIBox I D_root Pa PPa) a →
        ∃ PL, InterpLevel Φ l (subst0 a
          (.sigma .zero (.eqTy (rename (· + 1) S) (.inl (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) v))
            (allIPoly I D_root D₁ (rename (· + 2) Pa) (shiftEnv 2 env) (rename (liftRen (liftRen (· + 2))) M) (.var 1)))) PL := by
      intro a ha; obtain ⟨P₁, hP₁⟩ := ih₁ env a ha
      dsimp only [subst0, psubst, consSub]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one]
      refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) (FB := fun _ => P₁) ?_ (fun _ => Iff.rfl)⟩
      intro p _; rw [subst0_allIPoly_sum_inner]; exact hP₁
    have hR_ex : ∀ b, SemIPoly I D_root D₂ Pa env PPa (SemIBox I D_root Pa PPa) b →
        ∃ PR, InterpLevel Φ l (subst0 b
          (.sigma .zero (.eqTy (rename (· + 1) S) (.inr (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) v))
            (allIPoly I D_root D₂ (rename (· + 2) Pa) (shiftEnv 2 env) (rename (liftRen (liftRen (· + 2))) M) (.var 1)))) PR := by
      intro b hb; obtain ⟨P₂, hP₂⟩ := ih₂ env b hb
      dsimp only [subst0, psubst, consSub]
      rw [← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one, ← subst0, subst0_rename_one]
      refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) (FB := fun _ => P₂) ?_ (fun _ => Iff.rfl)⟩
      intro p _; rw [subst0_allIPoly_sum_inner]; exact hP₂
    exact ⟨_, InterpLayer.sumTy (Conv.refl _)
      (InterpLayer.sigma (Conv.refl _) (interpLevel_interpIPoly I D_root D₁ hPa env) (mkFamilyLevel l hL_ex) (fun _ => Iff.rfl))
      (InterpLayer.sigma (Conv.refl _) (interpLevel_interpIPoly I D_root D₂ hPa env) (mkFamilyLevel l hR_ex) (fun _ => Iff.rfl))
      (fun _ => Iff.rfl)⟩
  | prod D₁ D₂ ih₁ ih₂ =>
    intro env v _
    let A₁ := interpIPoly I D_root D₁ Pa env; let A₂ := interpIPoly I D_root D₂ Pa env
    let Pr := Term.sigma .one A₁ (rename (· + 1) A₂)
    have hA_ex : ∀ a, SemIPoly I D_root D₁ Pa env PPa (SemIBox I D_root Pa PPa) a →
        ∃ PA, InterpLevel Φ l (subst0 a
          (.sigma .zero (rename (· + 1) A₂)
            (.sigma .zero
              (.eqTy (rename (· + 2) Pr)
                (.pair .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) (rename (· + 1) A₂)) (.var 1) (.var 0))
                (rename (· + 2) v))
              (.sigma .one
                (allIPoly I D_root D₁ (rename (· + 3) Pa) (shiftEnv 3 env) (rename (liftRen (liftRen (· + 3))) M) (.var 2))
                (rename (· + 1) (allIPoly I D_root D₂ (rename (· + 3) Pa) (shiftEnv 3 env) (rename (liftRen (liftRen (· + 3))) M) (.var 1))))))) PA := by
      intro a ha; obtain ⟨P₁, hP₁⟩ := ih₁ env a ha
      have hB_ex : ∀ b, SemIPoly I D_root D₂ Pa env PPa (SemIBox I D_root Pa PPa) b →
          ∃ PB, InterpLevel Φ l (subst0 b (psubst (liftSub (consSub a varSub))
            (.sigma .zero
              (.eqTy (rename (· + 2) Pr)
                (.pair .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) (rename (· + 1) A₂)) (.var 1) (.var 0))
                (rename (· + 2) v))
              (.sigma .one
                (allIPoly I D_root D₁ (rename (· + 3) Pa) (shiftEnv 3 env) (rename (liftRen (liftRen (· + 3))) M) (.var 2))
                (rename (· + 1) (allIPoly I D_root D₂ (rename (· + 3) Pa) (shiftEnv 3 env) (rename (liftRen (liftRen (· + 3))) M) (.var 1))))))) PB := by
        intro b hb; obtain ⟨P₂, hP₂⟩ := ih₂ env b hb
        dsimp only [subst0, psubst, consSub, liftSub]
        rw [psubst_lift1_ren2, psubst_lift1_ren2, psubst_lift2_renLift2, psubst_lift1_ren2,
          psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_cons_rename_one, psubst_lift_cons_rename_one]
        refine ⟨_, InterpLayer.sigma (Conv.refl _) (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
          (FB := fun _ s => ∃ U₀ V₀ u₁ u₂, PureSteps s (.pair .one U₀ V₀ u₁ u₂) ∧
            Conv U₀ (allIPoly I D_root D₁ Pa env M a) ∧ Conv V₀ (rename (· + 1) (allIPoly I D_root D₂ Pa env M b)) ∧ P₁ u₁ ∧ P₂ u₂) ?_ (fun _ => Iff.rfl)⟩
        intro p _
        have hEq := subst_allIPoly_prod_inner I D_root D₁ D₂ Pa M a b p env
        dsimp only [psubst] at hEq; rw [hEq]
        refine InterpLayer.sigma (Conv.refl _) hP₁ (FB := fun _ => P₂) ?_ (fun _ => Iff.rfl)
        intro _ _; rw [subst0_rename_one]; exact hP₂
      dsimp only [subst0, psubst]; rw [psubst_cons_rename_one]
      exact ⟨_, InterpLayer.sigma (Conv.refl _) (interpLevel_interpIPoly I D_root D₂ hPa env) (mkFamilyLevel l hB_ex) (fun _ => Iff.rfl)⟩
    exact ⟨_, InterpLayer.sigma (Conv.refl _) (interpLevel_interpIPoly I D_root D₁ hPa env) (mkFamilyLevel l hA_ex) (fun _ => Iff.rfl)⟩

theorem psubst_liftL_shift1 (σ : Nat → Term) (t : Term) :
    psubst (liftSub (liftSub σ)) (rename (liftRen (· + 1)) t) =
      rename (liftRen (· + 1)) (psubst (liftSub σ) t) := liftSubN_lift_add 1 σ t

theorem psubst_liftL_shift2 (σ : Nat → Term) (t : Term) :
    psubst (liftSub (liftSub (liftSub σ))) (rename (liftRen (· + 2)) t) =
      rename (liftRen (· + 2)) (psubst (liftSub σ) t) := liftSubN_lift_add 2 σ t

theorem psubst_liftLL_shift1 (σ : Nat → Term) (t : Term) :
    psubst (liftSub (liftSub (liftSub σ))) (rename (liftRen (liftRen (· + 1))) t) =
      rename (liftRen (liftRen (· + 1))) (psubst (liftSub (liftSub σ)) t) := liftSubN_lift2_add 1 σ t

theorem psubst_liftLL_shift2 (σ : Nat → Term) (t : Term) :
    psubst (liftSub (liftSub (liftSub (liftSub σ)))) (rename (liftRen (liftRen (· + 2))) t) =
      rename (liftRen (liftRen (· + 2))) (psubst (liftSub (liftSub σ)) t) := liftSubN_lift2_add 2 σ t

theorem psubst_liftLL_shift3 (σ : Nat → Term) (t : Term) :
    psubst (liftSub (liftSub (liftSub (liftSub (liftSub σ))))) (rename (liftRen (liftRen (· + 3))) t) =
      rename (liftRen (liftRen (· + 3))) (psubst (liftSub (liftSub σ)) t) := liftSubN_lift2_add 3 σ t

theorem shiftEnv_map_psubst1 (σ : Nat → Term) (env : List Term) :
    (shiftEnv 1 env).map (psubst (liftSub σ)) = shiftEnv 1 (env.map (psubst σ)) :=
  shiftEnv_map_psubst 1 σ env

theorem shiftEnv_map_psubst2 (σ : Nat → Term) (env : List Term) :
    (shiftEnv 2 env).map (psubst (liftSub (liftSub σ))) = shiftEnv 2 (env.map (psubst σ)) :=
  shiftEnv_map_psubst 2 σ env

theorem shiftEnv_map_psubst3 (σ : Nat → Term) (env : List Term) :
    (shiftEnv 3 env).map (psubst (liftSub (liftSub (liftSub σ)))) = shiftEnv 3 (env.map (psubst σ)) :=
  shiftEnv_map_psubst 3 σ env

theorem shiftEnv_two_subst2 (a b : Term) (env : List Term) :
    (shiftEnv 2 env).map (psubst (consSub b (consSub a varSub))) = env := by
  induction env with
  | nil => rfl
  | cons t ts ih =>
    simp only [shiftEnv, List.map_cons] at ih ⊢
    rw [psubst_cons2_rename_two, ih]

theorem psubst_lift2_cons2_renameLift2 (a b M : Term) :
    psubst (liftSub (liftSub (consSub b (consSub a varSub)))) (rename (liftRen (liftRen (· + 2))) M) = M := by
  rw [psubst_rename]
  have h : psubst (fun i => liftSub (liftSub (consSub b (consSub a varSub))) (liftRen (liftRen (· + 2)) i)) M =
      psubst varSub M := psubst_ext M (fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)
  exact h.trans (psubst_varSub M)

theorem interpLevel_sigma_intro' {Φ l q A B a b} {P PA : Term → Prop}
    (hSig : InterpLevel Φ l (.sigma q A B) P) (hA : InterpLevel Φ l A PA) (ha : PA a)
    (hb : ∀ PB, InterpLevel Φ l (subst0 a B) PB → PB b) : P (.pair q A B a b) := by
  cases hSig with
  | sigma hc hA' hFB hiff =>
    obtain ⟨hq, hcA, hcB⟩ := sigma_inj hc; subst hq
    have ha' := (interpLayer_det hA hA' hcA a).mp ha
    exact (hiff _).mpr ⟨A, B, a, b, PureSteps.refl _, hcA, hcB, ha',
      hb _ (interpLayer_conv (Conv.subst0 (Conv.refl a) hcB) (hFB a ha'))⟩
  | tvar hc _ _ => exact False.elim (conv_var_ne_typeHead (Conv.symm hc) rfl)
  | univ _ hc _ | empty hc _ | unit hc _ | eqTy hc _ | box hc _ _ | nuBox hc _ _ | ibox hc _ _ | comp hc _
  | sumTy hc _ _ _ | pi hc _ _ _ | isect hc _ _ _ =>
    exact False.elim (nomatch conv_typeHead_eq hc rfl rfl)

theorem interpLevel_sumTy_inl_intro' {Φ l A B a} {P : Term → Prop}
    (hSum : InterpLevel Φ l (.sumTy A B) P) (ha : ∀ PA, InterpLevel Φ l A PA → PA a) :
    P (.inl A B a) := by
  cases hSum with
  | sumTy hc hA' _ hiff =>
    obtain ⟨hcA, hcB⟩ := sumTy_inj hc
    exact (hiff _).mpr (Or.inl ⟨A, B, a, PureSteps.refl _, hcA, hcB, ha _ (interpLayer_conv hcA hA')⟩)
  | tvar hc _ _ => exact False.elim (conv_var_ne_typeHead (Conv.symm hc) rfl)
  | univ _ hc _ | empty hc _ | unit hc _ | eqTy hc _ | box hc _ _ | nuBox hc _ _ | ibox hc _ _ | comp hc _
  | pi hc _ _ _ | sigma hc _ _ _ | isect hc _ _ _ =>
    exact False.elim (nomatch conv_typeHead_eq hc rfl rfl)

theorem interpLevel_sumTy_inr_intro' {Φ l A B b} {P : Term → Prop}
    (hSum : InterpLevel Φ l (.sumTy A B) P) (hb : ∀ PB, InterpLevel Φ l B PB → PB b) :
    P (.inr A B b) := by
  cases hSum with
  | sumTy hc _ hB' hiff =>
    obtain ⟨hcA, hcB⟩ := sumTy_inj hc
    exact (hiff _).mpr (Or.inr ⟨A, B, b, PureSteps.refl _, hcA, hcB, hb _ (interpLayer_conv hcB hB')⟩)
  | tvar hc _ _ => exact False.elim (conv_var_ne_typeHead (Conv.symm hc) rfl)
  | univ _ hc _ | empty hc _ | unit hc _ | eqTy hc _ | box hc _ _ | nuBox hc _ _ | ibox hc _ _ | comp hc _
  | pi hc _ _ _ | sigma hc _ _ _ | isect hc _ _ _ =>
    exact False.elim (nomatch conv_typeHead_eq hc rfl rfl)

theorem interpLevel_sigma_intro_c {Φ l q A B A' B' a b} {P PA : Term → Prop}
    (hSig : InterpLevel Φ l (.sigma q A B) P) (hA : InterpLevel Φ l A PA) (ha : PA a)
    (hcA : Conv A' A) (hcB : Conv B' B)
    (hb : ∀ PB, InterpLevel Φ l (subst0 a B) PB → PB b) : P (.pair q A' B' a b) := by
  cases hSig with
  | sigma hc hA' hFB hiff =>
    obtain ⟨hq, hcA0, hcB0⟩ := sigma_inj hc; subst hq
    have ha' := (interpLayer_det hA hA' hcA0 a).mp ha
    exact (hiff _).mpr ⟨A', B', a, b, PureSteps.refl _, hcA.trans hcA0, hcB.trans hcB0, ha',
      hb _ (interpLayer_conv (Conv.subst0 (Conv.refl a) hcB0) (hFB a ha'))⟩
  | tvar hc _ _ => exact False.elim (conv_var_ne_typeHead (Conv.symm hc) rfl)
  | univ _ hc _ | empty hc _ | unit hc _ | eqTy hc _ | box hc _ _ | nuBox hc _ _ | ibox hc _ _ | comp hc _
  | sumTy hc _ _ _ | pi hc _ _ _ | isect hc _ _ _ =>
    exact False.elim (nomatch conv_typeHead_eq hc rfl rfl)

theorem rename_one_one (t : Term) : rename (· + 1) (rename (· + 1) t) = rename (· + 2) t := by
  rw [rename_rename]

theorem semIPoly_liftAllIPoly_exists {Φ : Nat → Option (Term → Prop)}
    (hΦ : ∀ k P, Φ k = some P → PredStepClosed P)
    (I : PPolyDesc) (D_root : IPolyDesc) (P_k : PPolyDesc) (D : IPolyDesc) {l : Nat} {Pa M f : Term} {PPa : Term → Prop}
    {PX' : Term → Term → Prop} {FM : Term → Term → Term → Prop}
    (hPa : InterpLevel Φ l Pa PPa)
    (hFM : ∀ i x, SemIBox I D_root Pa PPa i x → InterpLevel Φ l (subst2 i x M) (FM i x))
    (hPX' : ∀ i x, PX' i x → SemIBox I D_root Pa PPa i x)
    (ih : ∀ env v, SemIPoly I D_root D Pa env PPa PX' v →
      ∀ {PAll : Term → Prop}, InterpLevel Φ l (allIPoly I D_root D Pa env M v) PAll →
        PAll (liftAllIPoly I D_root D Pa env M f v)) :
    ∀ env v, SemIPoly I D_root (.existsIdx P_k D) Pa env PPa PX' v →
      ∀ {PAll : Term → Prop}, InterpLevel Φ l (allIPoly I D_root (.existsIdx P_k D) Pa env M v) PAll →
        PAll (liftAllIPoly I D_root (.existsIdx P_k D) Pa env M f v) := by
  intro env v hv PAll hAll
  obtain ⟨A₀, B₀, k, b, hps, hcA₀, hcB₀, hk, hb⟩ := hv
  let B_ty := interpIPoly I D_root D (rename (· + 1) Pa) (.var 0 :: shiftEnv 1 env)
  let w := Term.pair .zero (.box P_k .unitTy) B_ty k b
  have hc : Conv w v := Conv.symm (Conv.trans (pureSteps_to_conv hps) (Conv.pair_types hcA₀ hcB₀))
  have hb' := semIPoly_mono I D_root D Pa hPX' (k :: env) b hb
  have hw_sem : SemIPoly I D_root (.existsIdx P_k D) Pa env PPa (SemIBox I D_root Pa PPa) w :=
    ⟨_, _, k, b, PureSteps.refl _, Conv.refl _, Conv.refl _, hk, hb'⟩
  obtain ⟨P_w, hAll_w⟩ := interpLevel_allIPoly_ex I D_root (.existsIdx P_k D) hPa hFM env w hw_sem
  obtain ⟨P₁, hP₁⟩ := interpLevel_allIPoly_ex I D_root D hPa hFM (k :: env) b hb'
  have hLift := ih (k :: env) b hb hP₁
  let Sg := Term.sigma .zero (.box P_k .unitTy) B_ty
  let E1 := rename (liftRen (· + 2)) B_ty
  let E1' := rename (liftRen (· + 1)) B_ty
  let C1 := Term.sigma .zero B_ty
    (.sigma .zero
      (.eqTy (Term.sigma .zero (.box P_k .unitTy) E1)
        (.pair .zero (.box P_k .unitTy) E1 (.var 1) (.var 0))
        (.pair .zero (.box P_k .unitTy) E1 (rename (· + 2) k) (rename (· + 2) b)))
      (allIPoly I D_root D (rename (· + 3) Pa) (.var 2 :: shiftEnv 3 env)
        (rename (liftRen (liftRen (· + 3))) M) (.var 1)))
  let C2 := Term.sigma .zero
    (.eqTy (Term.sigma .zero (.box P_k .unitTy) E1')
      (.pair .zero (.box P_k .unitTy) E1' (rename (· + 1) k) (.var 0))
      (.pair .zero (.box P_k .unitTy) E1' (rename (· + 1) k) (rename (· + 1) b)))
    (allIPoly I D_root D (rename (· + 2) Pa) (rename (· + 2) k :: shiftEnv 2 env)
      (rename (liftRen (liftRen (· + 2))) M) (.var 1))
  let C3 := allIPoly I D_root D (rename (· + 1) Pa) (rename (· + 1) k :: shiftEnv 1 env)
    (rename (liftRen (liftRen (· + 1))) M) (rename (· + 1) b)
  let res := Term.pair .zero (.box P_k .unitTy) C1 k
    (.pair .zero (interpIPoly I D_root D Pa (k :: env)) C2 b
      (.pair .zero (.eqTy Sg w w) C3 (.refl w) (liftAllIPoly I D_root D Pa (k :: env) M f b)))
  have hps_res : PureSteps (liftAllIPoly I D_root (.existsIdx P_k D) Pa env M f v) res := by
    refine PureSteps.trans (PureSteps.letPairScrut hps) (PureSteps.step PureStep.letPairBeta ?_)
    dsimp only [liftAllIPoly, subst2]
    change PureSteps (psubst (consSub b (consSub k varSub)) _) _
    have h2_0 : ∀ t, psubst (consSub b (consSub k varSub)) (rename (· + 2) t) = t := psubst_cons2_rename_two k b
    simp only [psubst, liftSub, consSub, rename, psubst_allIPoly, psubst_liftAllIPoly, psubst_interpIPoly,
          List.map_cons, psubst_lift1_shift, psubst_lift2_shift, psubst_lift3_shift,
          psubst_liftL_shift1, psubst_liftL_shift2, psubst_liftLL_shift1, psubst_liftLL_shift2,
          psubst_liftLL_shift3, shiftEnv_map_psubst1, shiftEnv_map_psubst2, shiftEnv_map_psubst3, h2_0,
          shiftEnv_two_subst2, psubst_lift2_cons2_renameLift2, rename_one_one,
          res, C1, C2, C3, E1, E1', Sg, w, B_ty]
    exact PureSteps.refl _
  have hRes_w : P_w res := by
    dsimp only [allIPoly] at hAll_w
    refine interpLevel_sigma_intro_c hAll_w (interpLevel_boxUnit Φ l P_k) hk (Conv.refl _) (Conv.refl _) fun PB hPB => ?_
    have e1 : subst0 k (Term.sigma .zero B_ty (Term.sigma .zero
        (.eqTy (rename (· + 2) (Term.sigma .zero (.box P_k .unitTy) B_ty))
          (.pair .zero (.box P_k .unitTy) (rename (liftRen (· + 2)) B_ty) (.var 1) (.var 0))
          (rename (· + 2) w))
        (allIPoly I D_root D (rename (· + 3) Pa) (.var 2 :: shiftEnv 3 env)
          (rename (liftRen (liftRen (· + 3))) M) (.var 1)))) =
        Term.sigma .zero (interpIPoly I D_root D Pa (k :: env)) C2 := by
      have h1 : psubst (consSub k varSub) B_ty = interpIPoly I D_root D Pa (k :: env) :=
        subst0_interpIPoly_exists I D_root D Pa k env
      dsimp only [subst0, psubst]
      rw [h1]
      simp only [psubst, liftSub, consSub, rename, psubst_allIPoly, List.map_cons,
        psubst_lift1_ren2, psubst_lift2_ren3, psubst_lift2_renLift2, 
        shiftEnv3_lift2, psubst_lift4_renLift2_3, rename_one_one, w, C2, E1', B_ty]
    rw [e1] at hPB
    refine interpLevel_sigma_intro_c hPB (interpLevel_interpIPoly I D_root D hPa (k :: env)) hb'
      (Conv.refl _) (Conv.refl _) fun PB2 hPB2 => ?_
    have e2 : subst0 b C2 = Term.sigma .zero (.eqTy Sg w w) C3 := by
      dsimp only [subst0, psubst]
      simp only [psubst, liftSub, consSub, psubst_allIPoly, List.map_cons,
        psubst_lift_cons_rename_one, psubst_lift1_ren2, psubst_cons_rename_one, shiftEnv2_lift1,
        psubst_lift3_renLift2_2, 
        C2, C3, E1', Sg, w, B_ty]
    rw [e2] at hPB2
    refine interpLevel_sigma_intro_c hPB2 (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
      ⟨w, PureSteps.refl _, Conv.refl _, Conv.refl _⟩ (Conv.refl _) (Conv.refl _) fun PC hPC => ?_
    have e3 : subst0 (.refl w) C3 = allIPoly I D_root D Pa (k :: env) M b := by
      dsimp only [subst0, C3]
      rw [psubst_allIPoly]
      simp only [List.map_cons, psubst_cons_rename_one, shiftEnv_one_subst0,
        psubst_lift2_cons_renameLift2]
    rw [e3] at hPC
    exact (interpLayer_det hP₁ hPC (Conv.refl _) _).mp hLift
  exact interpLevel_pred_step hΦ hAll hps_res
    ((interpLayer_det hAll_w hAll (conv_allIPoly I D_root (.existsIdx P_k D) Pa env M hc) res).mp hRes_w)

theorem semIPoly_liftAllIPoly_guard {Φ : Nat → Option (Term → Prop)}
    (hΦ : ∀ k P, Φ k = some P → PredStepClosed P)
    (I : PPolyDesc) (D_root : IPolyDesc) (lhs rhs : PolyValExpr) (D : IPolyDesc) {l : Nat} {Pa M f : Term} {PPa : Term → Prop}
    {PX' : Term → Term → Prop} {FM : Term → Term → Term → Prop}
    (hPa : InterpLevel Φ l Pa PPa)
    (hFM : ∀ i x, SemIBox I D_root Pa PPa i x → InterpLevel Φ l (subst2 i x M) (FM i x))
    (hPX' : ∀ i x, PX' i x → SemIBox I D_root Pa PPa i x)
    (ih : ∀ env v, SemIPoly I D_root D Pa env PPa PX' v →
      ∀ {PAll : Term → Prop}, InterpLevel Φ l (allIPoly I D_root D Pa env M v) PAll →
        PAll (liftAllIPoly I D_root D Pa env M f v)) :
    ∀ env v, SemIPoly I D_root (.guardEq lhs rhs D) Pa env PPa PX' v →
      ∀ {PAll : Term → Prop}, InterpLevel Φ l (allIPoly I D_root (.guardEq lhs rhs D) Pa env M v) PAll →
        PAll (liftAllIPoly I D_root (.guardEq lhs rhs D) Pa env M f v) := by
  intro env v hv PAll hAll
  obtain ⟨A₀, B₀, p, b, hps, hcA₀, hcB₀, hp, hb⟩ := hv
  let Eqt := Term.eqTy (.box I .unitTy) (evalPolyValExpr env I lhs) (evalPolyValExpr env I rhs)
  let B_ty := interpIPoly I D_root D (rename (· + 1) Pa) (shiftEnv 1 env)
  let w := Term.pair .zero Eqt B_ty p b
  have hc : Conv w v := Conv.symm (Conv.trans (pureSteps_to_conv hps) (Conv.pair_types hcA₀ hcB₀))
  have hb' := semIPoly_mono I D_root D Pa hPX' env b hb
  have hw_sem : SemIPoly I D_root (.guardEq lhs rhs D) Pa env PPa (SemIBox I D_root Pa PPa) w :=
    ⟨_, _, p, b, PureSteps.refl _, Conv.refl _, Conv.refl _, hp, hb'⟩
  obtain ⟨P_w, hAll_w⟩ := interpLevel_allIPoly_ex I D_root (.guardEq lhs rhs D) hPa hFM env w hw_sem
  obtain ⟨P₁, hP₁⟩ := interpLevel_allIPoly_ex I D_root D hPa hFM env b hb'
  have hLift := ih env b hb hP₁
  let Sg := Term.sigma .zero Eqt B_ty
  let Eqt2 := Term.eqTy (.box I .unitTy) (rename (· + 2) (evalPolyValExpr env I lhs)) (rename (· + 2) (evalPolyValExpr env I rhs))
  let Eqt1 := Term.eqTy (.box I .unitTy) (rename (· + 1) (evalPolyValExpr env I lhs)) (rename (· + 1) (evalPolyValExpr env I rhs))
  let E1 := rename (liftRen (· + 2)) B_ty
  let E1' := rename (liftRen (· + 1)) B_ty
  let C1 := Term.sigma .zero B_ty
    (.sigma .zero
      (.eqTy (Term.sigma .zero Eqt2 E1)
        (.pair .zero Eqt2 E1 (.var 1) (.var 0))
        (.pair .zero Eqt2 E1 (rename (· + 2) p) (rename (· + 2) b)))
      (allIPoly I D_root D (rename (· + 3) Pa) (shiftEnv 3 env)
        (rename (liftRen (liftRen (· + 3))) M) (.var 1)))
  let C2 := Term.sigma .zero
    (.eqTy (Term.sigma .zero Eqt1 E1')
      (.pair .zero Eqt1 E1' (rename (· + 1) p) (.var 0))
      (.pair .zero Eqt1 E1' (rename (· + 1) p) (rename (· + 1) b)))
    (allIPoly I D_root D (rename (· + 2) Pa) (shiftEnv 2 env)
      (rename (liftRen (liftRen (· + 2))) M) (.var 1))
  let C3 := allIPoly I D_root D (rename (· + 1) Pa) (shiftEnv 1 env)
    (rename (liftRen (liftRen (· + 1))) M) (rename (· + 1) b)
  let res := Term.pair .zero Eqt C1 p
    (.pair .zero (interpIPoly I D_root D Pa env) C2 b
      (.pair .zero (.eqTy Sg w w) C3 (.refl w) (liftAllIPoly I D_root D Pa env M f b)))
  have hps_res : PureSteps (liftAllIPoly I D_root (.guardEq lhs rhs D) Pa env M f v) res := by
    refine PureSteps.trans (PureSteps.letPairScrut hps) (PureSteps.step PureStep.letPairBeta ?_)
    dsimp only [liftAllIPoly, subst2]
    change PureSteps (psubst (consSub b (consSub p varSub)) _) _
    have h2_0 : ∀ t, psubst (consSub b (consSub p varSub)) (rename (· + 2) t) = t := psubst_cons2_rename_two p b
    simp only [psubst, liftSub, consSub, rename, psubst_allIPoly, psubst_liftAllIPoly, psubst_interpIPoly,
          psubst_evalPolyValExpr, psubst_lift1_shift, psubst_lift2_shift, psubst_lift3_shift,
          psubst_liftL_shift1, psubst_liftL_shift2, psubst_liftLL_shift1, psubst_liftLL_shift2,
          psubst_liftLL_shift3, shiftEnv_map_psubst1, shiftEnv_map_psubst2, shiftEnv_map_psubst3, h2_0,
          shiftEnv_two_subst2, psubst_lift2_cons2_renameLift2, rename_one_one,
          res, C1, C2, C3, E1, E1', Eqt, Eqt1, Eqt2, Sg, w, B_ty]
    exact PureSteps.refl _
  have hRes_w : P_w res := by
    dsimp only [allIPoly] at hAll_w
    refine interpLevel_sigma_intro_c hAll_w (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl)) hp
      (Conv.refl _) (Conv.refl _) fun PB hPB => ?_
    have e1 : subst0 p (Term.sigma .zero B_ty (Term.sigma .zero
        (.eqTy (rename (· + 2) Sg)
          (.pair .zero (rename (· + 2) Eqt) (rename (liftRen (· + 2)) B_ty) (.var 1) (.var 0))
          (rename (· + 2) w))
        (allIPoly I D_root D (rename (· + 3) Pa) (shiftEnv 3 env)
          (rename (liftRen (liftRen (· + 3))) M) (.var 1)))) =
        Term.sigma .zero (interpIPoly I D_root D Pa env) C2 := by
      have h1 : psubst (consSub p varSub) B_ty = interpIPoly I D_root D Pa env :=
        subst0_interpIPoly_guard I D_root D Pa p env
      dsimp only [subst0, psubst]
      rw [h1]
      simp only [psubst, liftSub, consSub, rename, psubst_allIPoly, 
        psubst_lift1_ren2, psubst_lift2_ren3, psubst_lift2_renLift2, 
        shiftEnv3_lift2, 
        psubst_lift4_renLift2_3, 
        w, Sg, Eqt, Eqt1, C2, E1', B_ty]
    rw [e1] at hPB
    refine interpLevel_sigma_intro_c hPB (interpLevel_interpIPoly I D_root D hPa env) hb'
      (Conv.refl _) (Conv.refl _) fun PB2 hPB2 => ?_
    have e2 : subst0 b C2 = Term.sigma .zero (.eqTy Sg w w) C3 := by
      dsimp only [subst0, psubst]
      simp only [psubst, liftSub, consSub, psubst_allIPoly, 
        psubst_lift_cons_rename_one, psubst_lift1_ren2, psubst_cons_rename_one, shiftEnv2_lift1,
        psubst_lift3_renLift2_2, 
        C2, C3, E1', Eqt1, Sg, w, B_ty, Eqt]
    rw [e2] at hPB2
    refine interpLevel_sigma_intro_c hPB2 (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
      ⟨w, PureSteps.refl _, Conv.refl _, Conv.refl _⟩ (Conv.refl _) (Conv.refl _) fun PC hPC => ?_
    have e3 : subst0 (.refl w) C3 = allIPoly I D_root D Pa env M b := by
      dsimp only [subst0, C3]
      rw [psubst_allIPoly]
      simp only [psubst_cons_rename_one, shiftEnv_one_subst0,
        psubst_lift2_cons_renameLift2]
    rw [e3] at hPC
    exact (interpLayer_det hP₁ hPC (Conv.refl _) _).mp hLift
  exact interpLevel_pred_step hΦ hAll hps_res
    ((interpLayer_det hAll_w hAll (conv_allIPoly I D_root (.guardEq lhs rhs D) Pa env M hc) res).mp hRes_w)

theorem semIPoly_liftAllIPoly_prod {Φ : Nat → Option (Term → Prop)}
    (hΦ : ∀ k P, Φ k = some P → PredStepClosed P)
    (I : PPolyDesc) (D_root : IPolyDesc) (D₁ D₂ : IPolyDesc) {l : Nat} {Pa M f : Term} {PPa : Term → Prop}
    {PX' : Term → Term → Prop} {FM : Term → Term → Term → Prop}
    (hPa : InterpLevel Φ l Pa PPa)
    (hFM : ∀ i x, SemIBox I D_root Pa PPa i x → InterpLevel Φ l (subst2 i x M) (FM i x))
    (hPX' : ∀ i x, PX' i x → SemIBox I D_root Pa PPa i x)
    (ih₁ : ∀ env v, SemIPoly I D_root D₁ Pa env PPa PX' v →
      ∀ {PAll : Term → Prop}, InterpLevel Φ l (allIPoly I D_root D₁ Pa env M v) PAll →
        PAll (liftAllIPoly I D_root D₁ Pa env M f v))
    (ih₂ : ∀ env v, SemIPoly I D_root D₂ Pa env PPa PX' v →
      ∀ {PAll : Term → Prop}, InterpLevel Φ l (allIPoly I D_root D₂ Pa env M v) PAll →
        PAll (liftAllIPoly I D_root D₂ Pa env M f v)) :
    ∀ env v, SemIPoly I D_root (.prod D₁ D₂) Pa env PPa PX' v →
      ∀ {PAll : Term → Prop}, InterpLevel Φ l (allIPoly I D_root (.prod D₁ D₂) Pa env M v) PAll →
        PAll (liftAllIPoly I D_root (.prod D₁ D₂) Pa env M f v) := by
  intro env v hv PAll hAll
  obtain ⟨A₀, B₀, a, b, hps, hcA₀, hcB₀, ha, hb⟩ := hv
  let A₁ := interpIPoly I D_root D₁ Pa env
  let A₂ := interpIPoly I D_root D₂ Pa env
  let Pr := Term.sigma .one A₁ (rename (· + 1) A₂)
  let w := Term.pair .one A₁ (rename (· + 1) A₂) a b
  have hc : Conv w v := Conv.symm (Conv.trans (pureSteps_to_conv hps) (Conv.pair_types hcA₀ hcB₀))
  have ha' := semIPoly_mono I D_root D₁ Pa hPX' env a ha
  have hb' := semIPoly_mono I D_root D₂ Pa hPX' env b hb
  have hw_sem : SemIPoly I D_root (.prod D₁ D₂) Pa env PPa (SemIBox I D_root Pa PPa) w :=
    ⟨A₁, rename (· + 1) A₂, a, b, PureSteps.refl _, Conv.refl _, Conv.refl _, ha', hb'⟩
  obtain ⟨P_w, hAll_w⟩ := interpLevel_allIPoly_ex I D_root (.prod D₁ D₂) hPa hFM env w hw_sem
  obtain ⟨P₁, hP₁⟩ := interpLevel_allIPoly_ex I D_root D₁ hPa hFM env a ha'
  obtain ⟨P₂, hP₂⟩ := interpLevel_allIPoly_ex I D_root D₂ hPa hFM env b hb'
  have hLift₁ := ih₁ env a ha hP₁
  have hLift₂ := ih₂ env b hb hP₂
  let A2r := rename (· + 1) A₂
  let M3 := rename (liftRen (liftRen (· + 3))) M
  let M2 := rename (liftRen (liftRen (· + 2))) M
  let M1 := rename (liftRen (liftRen (· + 1))) M
  let C1 := Term.sigma .zero A2r
    (.sigma .zero
      (.eqTy (Term.sigma .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) A2r))
        (.pair .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) A2r) (.var 1) (.var 0))
        (.pair .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) A2r) (rename (· + 2) a) (rename (· + 2) b)))
      (.sigma .one
        (allIPoly I D_root D₁ (rename (· + 3) Pa) (shiftEnv 3 env) M3 (.var 2))
        (rename (· + 1) (allIPoly I D_root D₂ (rename (· + 3) Pa) (shiftEnv 3 env) M3 (.var 1)))))
  let C2 := Term.sigma .zero
    (.eqTy (Term.sigma .one (rename (· + 1) A₁) (rename (liftRen (· + 1)) A2r))
      (.pair .one (rename (· + 1) A₁) (rename (liftRen (· + 1)) A2r) (rename (· + 1) a) (.var 0))
      (.pair .one (rename (· + 1) A₁) (rename (liftRen (· + 1)) A2r) (rename (· + 1) a) (rename (· + 1) b)))
    (.sigma .one
      (allIPoly I D_root D₁ (rename (· + 2) Pa) (shiftEnv 2 env) M2 (rename (· + 2) a))
      (rename (· + 1) (allIPoly I D_root D₂ (rename (· + 2) Pa) (shiftEnv 2 env) M2 (.var 1))))
  let C3 := Term.sigma .one
    (allIPoly I D_root D₁ (rename (· + 1) Pa) (shiftEnv 1 env) M1 (rename (· + 1) a))
    (rename (· + 1) (allIPoly I D_root D₂ (rename (· + 1) Pa) (shiftEnv 1 env) M1 (rename (· + 1) b)))
  let res := Term.pair .zero A₁ C1 a
    (.pair .zero A₂ C2 b
      (.pair .zero (.eqTy Pr w w) C3 (.refl w)
        (.pair .one (allIPoly I D_root D₁ Pa env M a) (rename (· + 1) (allIPoly I D_root D₂ Pa env M b))
          (liftAllIPoly I D_root D₁ Pa env M f a) (liftAllIPoly I D_root D₂ Pa env M f b))))
  have hps_res : PureSteps (liftAllIPoly I D_root (.prod D₁ D₂) Pa env M f v) res := by
    refine PureSteps.trans (PureSteps.letPairScrut hps) (PureSteps.step PureStep.letPairBeta ?_)
    dsimp only [liftAllIPoly, subst2]
    change PureSteps (psubst (consSub b (consSub a varSub)) _) _
    have h2_0 : ∀ t, psubst (consSub b (consSub a varSub)) (rename (· + 2) t) = t := psubst_cons2_rename_two a b
    simp only [psubst, liftSub, consSub, rename, psubst_allIPoly, psubst_liftAllIPoly, psubst_interpIPoly,
          psubst_lift1_shift, psubst_lift2_shift, psubst_lift3_shift,
          psubst_liftL_shift1, psubst_liftL_shift2, psubst_liftLL_shift1, psubst_liftLL_shift2,
          psubst_liftLL_shift3, shiftEnv_map_psubst1, shiftEnv_map_psubst2, shiftEnv_map_psubst3, h2_0,
          shiftEnv_two_subst2, psubst_lift2_cons2_renameLift2, rename_one_one,
          res, C1, C2, C3, A2r, M1, M2, M3, Pr, w]
    exact PureSteps.refl _
  have hRes_w : P_w res := by
    dsimp only [allIPoly] at hAll_w
    refine interpLevel_sigma_intro_c hAll_w (interpLevel_interpIPoly I D_root D₁ hPa env) ha'
      (Conv.refl _) (Conv.refl _) fun PB hPB => ?_
    have hPB' : InterpLevel Φ l (subst0 a C1) PB := hPB
    have e1 : subst0 a C1 = Term.sigma .zero A₂ C2 := by
      dsimp only [subst0, psubst]
      simp only [psubst, liftSub, consSub, rename, psubst_allIPoly, 
        psubst_lift1_ren2, psubst_lift2_ren3, psubst_lift2_renLift2, 
        psubst_cons_rename_one, shiftEnv3_lift2, 
        psubst_lift4_renLift2_3, rename_one_one, psubst_lift1_shift, 
        
        C1, C2, A2r, M2, M3]
    rw [e1] at hPB'
    refine interpLevel_sigma_intro_c hPB' (interpLevel_interpIPoly I D_root D₂ hPa env) hb'
      (Conv.refl _) (Conv.refl _) fun PB2 hPB2 => ?_
    have hPB2' : InterpLevel Φ l (subst0 b C2) PB2 := hPB2
    have e2 : subst0 b C2 = Term.sigma .zero (.eqTy Pr w w) C3 := by
      dsimp only [subst0, psubst]
      simp only [psubst, liftSub, consSub, psubst_allIPoly, 
        psubst_lift_cons_rename_one, psubst_lift1_ren2, psubst_cons_rename_one, shiftEnv2_lift1,
        psubst_lift3_renLift2_2, 
        psubst_lift1_shift, 
        C2, C3, A2r, M1, M2, Pr, w]
    rw [e2] at hPB2'
    refine interpLevel_sigma_intro_c hPB2' (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
      ⟨w, PureSteps.refl _, Conv.refl _, Conv.refl _⟩ (Conv.refl _) (Conv.refl _) fun PC hPC => ?_
    have hPC' : InterpLevel Φ l (subst0 (.refl w) C3) PC := hPC
    have e3 : subst0 (.refl w) C3 = Term.sigma .one (allIPoly I D_root D₁ Pa env M a)
        (rename (· + 1) (allIPoly I D_root D₂ Pa env M b)) := by
      dsimp only [subst0, psubst, C3]
      simp only [psubst_allIPoly, 
        psubst_cons_rename_one, shiftEnv_one_subst0,
        psubst_lift2_cons_renameLift2, psubst_lift1_shift, M1]
    rw [e3] at hPC'
    refine interpLevel_sigma_intro_c hPC' hP₁ hLift₁ (Conv.refl _) (Conv.refl _) fun PB3 hPB3 => ?_
    rw [subst0_rename_one] at hPB3
    exact (interpLayer_det hP₂ hPB3 (Conv.refl _) _).mp hLift₂
  exact interpLevel_pred_step hΦ hAll hps_res
    ((interpLayer_det hAll_w hAll (conv_allIPoly I D_root (.prod D₁ D₂) Pa env M hc) res).mp hRes_w)

/-- Operational semantic soundness of `liftAllIPoly`. -/
theorem semIPoly_liftAllIPoly {Φ : Nat → Option (Term → Prop)}
    (hΦ : ∀ k P, Φ k = some P → PredStepClosed P)
    (I : PPolyDesc) (D_root D : IPolyDesc) {l : Nat} {Pa M f : Term} {PPa : Term → Prop}
    {PX' : Term → Term → Prop} {FM : Term → Term → Term → Prop}
    (hPa : InterpLevel Φ l Pa PPa)
    (hFM : ∀ i x, SemIBox I D_root Pa PPa i x → InterpLevel Φ l (subst2 i x M) (FM i x))
    (hPX' : ∀ i x, PX' i x → SemIBox I D_root Pa PPa i x)
    (hf : ∀ i x, PX' i x → FM i x (.app .one (.app .zero f i) x)) :
    ∀ env v, SemIPoly I D_root D Pa env PPa PX' v →
      ∀ {PAll : Term → Prop}, InterpLevel Φ l (allIPoly I D_root D Pa env M v) PAll →
        PAll (liftAllIPoly I D_root D Pa env M f v) := by
  induction D with
  | void => intro _ _ hv _ _; exact False.elim hv
  | unit =>
    intro env v hv PAll hAll
    have hc : Conv .star v := Conv.symm (pureSteps_to_conv hv)
    let res := Term.pair .zero (.eqTy .unitTy .star .star) .unitTy (.refl .star) .star
    have hps : PureSteps (liftAllIPoly I D_root .unit Pa env M f v) res :=
      PureSteps.trans (PureSteps.unitElimScrut hv) (PureSteps.single PureStep.unitElimBeta)
    have hStar : InterpLevel Φ l (allIPoly I D_root .unit Pa env M .star)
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
      ((interpLayer_det hStar hAll (conv_allIPoly I D_root .unit Pa env M hc) res).mp hres_star)
  | constBox Q =>
    intro env v hv PAll hAll
    exact (interpLayer_det (interpLevel_paramAll (interpLevel_boxUnit Φ l Q) v) hAll (Conv.refl _) _).mp
      (semParamAll_intro (semBox_step Q _ _) hv)
  | param =>
    intro env v hv PAll hAll
    exact (interpLayer_det (interpLevel_paramAll hPa v) hAll (Conv.refl _) _).mp
      (semParamAll_intro (interpLevel_pred_step hΦ hPa) hv)
  | recVar idx =>
    intro env v hv PAll hAll
    exact (interpLayer_det (hFM _ v (hPX' _ v hv)) hAll (Conv.refl _) _).mp (hf _ v hv)
  | existsIdx P_k D ih => exact semIPoly_liftAllIPoly_exists hΦ I D_root P_k D hPa hFM hPX' ih
  | guardEq lhs rhs D ih => exact semIPoly_liftAllIPoly_guard hΦ I D_root lhs rhs D hPa hFM hPX' ih
  | sum D₁ D₂ ih₁ ih₂ =>
    intro env v hv PAll hAll
    let A₁ := interpIPoly I D_root D₁ Pa env; let A₂ := interpIPoly I D_root D₂ Pa env
    let S := Term.sumTy A₁ A₂
    rcases hv with ⟨A₀, B₀, a, hps, hcA₀, hcB₀, ha⟩ | ⟨A₀, B₀, b, hps, hcA₀, hcB₀, hb⟩
    · let w := Term.inl A₁ A₂ a
      have hc : Conv w v := Conv.symm (Conv.trans (pureSteps_to_conv hps) (Conv.inl_types hcA₀ hcB₀))
      have ha' := semIPoly_mono I D_root D₁ Pa hPX' env a ha
      have hw_sem : SemIPoly I D_root (.sum D₁ D₂) Pa env PPa (SemIBox I D_root Pa PPa) w :=
        Or.inl ⟨A₁, A₂, a, PureSteps.refl _, Conv.refl _, Conv.refl _, ha'⟩
      obtain ⟨P_w, hAll_w⟩ := interpLevel_allIPoly_ex I D_root (.sum D₁ D₂) hPa hFM env w hw_sem
      let L_w := Term.sigma .zero
        (.eqTy (rename (· + 1) S) (.inl (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) w))
        (allIPoly I D_root D₁ (rename (· + 2) Pa) (shiftEnv 2 env) (rename (liftRen (liftRen (· + 2))) M) (.var 1))
      let R_w := Term.sigma .zero
        (.eqTy (rename (· + 1) S) (.inr (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) w))
        (allIPoly I D_root D₂ (rename (· + 2) Pa) (shiftEnv 2 env) (rename (liftRen (liftRen (· + 2))) M) (.var 1))
      let AP := allIPoly I D_root D₁ (rename (· + 1) Pa) (shiftEnv 1 env)
        (rename (liftRen (liftRen (· + 1))) M) (rename (· + 1) a)
      let res := Term.inl (.sigma .zero A₁ L_w) (.sigma .zero A₂ R_w)
        (.pair .zero A₁ L_w a
          (.pair .zero (.eqTy S w w) AP (.refl w) (liftAllIPoly I D_root D₁ Pa env M f a)))
      have hps_res : PureSteps (liftAllIPoly I D_root (.sum D₁ D₂) Pa env M f v) res := by
        refine PureSteps.trans (PureSteps.caseSumScrut hps) (PureSteps.step PureStep.caseSumInl ?_)
        dsimp only [liftAllIPoly, subst0, res, L_w, R_w, AP, w, S, A₁, A₂]
        simp only [psubst, liftSub, consSub, rename, psubst_allIPoly, psubst_liftAllIPoly, psubst_interpIPoly,
          psubst_lift1_shift, psubst_lift2_shift, 
          psubst_liftLL_shift1, psubst_liftLL_shift2,
          shiftEnv_map_psubst1, shiftEnv_map_psubst2, 
          psubst_cons_rename_one, shiftEnv_one_subst0, psubst_lift2_cons_renameLift2]
        exact PureSteps.refl _
      have hL_sub : subst0 a L_w = .sigma .zero (.eqTy S w w) AP := by
        dsimp only [L_w, AP, subst0, psubst, consSub]
        simp only [psubst_cons_rename_one, psubst_allIPoly, psubst_lift1_ren2, shiftEnv2_lift1,
          psubst_lift3_renLift2_2]
        rfl
      have hAP_sub : ∀ p, subst0 p AP = allIPoly I D_root D₁ Pa env M a := by
        intro p; dsimp only [AP, subst0]
        rw [psubst_allIPoly, psubst_cons_rename_one, psubst_cons_rename_one, shiftEnv_one_subst0,
          psubst_lift2_cons_renameLift2]
      have hRes_w : P_w res := by
        dsimp only [allIPoly] at hAll_w
        refine interpLevel_sumTy_inl_intro' hAll_w fun PL hPL => ?_
        refine interpLevel_sigma_intro' hPL (interpLevel_interpIPoly I D_root D₁ hPa env) ha' fun PB hPB => ?_
        rw [hL_sub] at hPB
        refine interpLevel_sigma_intro' hPB (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
          ⟨w, PureSteps.refl _, Conv.refl _, Conv.refl _⟩ fun PC hPC => ?_
        rw [hAP_sub] at hPC
        exact ih₁ env a ha hPC
      exact interpLevel_pred_step hΦ hAll hps_res
        ((interpLayer_det hAll_w hAll (conv_allIPoly I D_root (.sum D₁ D₂) Pa env M hc) res).mp hRes_w)
    · let w := Term.inr A₁ A₂ b
      have hc : Conv w v := Conv.symm (Conv.trans (pureSteps_to_conv hps) (Conv.inr_types hcA₀ hcB₀))
      have hb' := semIPoly_mono I D_root D₂ Pa hPX' env b hb
      have hw_sem : SemIPoly I D_root (.sum D₁ D₂) Pa env PPa (SemIBox I D_root Pa PPa) w :=
        Or.inr ⟨A₁, A₂, b, PureSteps.refl _, Conv.refl _, Conv.refl _, hb'⟩
      obtain ⟨P_w, hAll_w⟩ := interpLevel_allIPoly_ex I D_root (.sum D₁ D₂) hPa hFM env w hw_sem
      let L_w := Term.sigma .zero
        (.eqTy (rename (· + 1) S) (.inl (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) w))
        (allIPoly I D_root D₁ (rename (· + 2) Pa) (shiftEnv 2 env) (rename (liftRen (liftRen (· + 2))) M) (.var 1))
      let R_w := Term.sigma .zero
        (.eqTy (rename (· + 1) S) (.inr (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) w))
        (allIPoly I D_root D₂ (rename (· + 2) Pa) (shiftEnv 2 env) (rename (liftRen (liftRen (· + 2))) M) (.var 1))
      let AP := allIPoly I D_root D₂ (rename (· + 1) Pa) (shiftEnv 1 env)
        (rename (liftRen (liftRen (· + 1))) M) (rename (· + 1) b)
      let res := Term.inr (.sigma .zero A₁ L_w) (.sigma .zero A₂ R_w)
        (.pair .zero A₂ R_w b
          (.pair .zero (.eqTy S w w) AP (.refl w) (liftAllIPoly I D_root D₂ Pa env M f b)))
      have hps_res : PureSteps (liftAllIPoly I D_root (.sum D₁ D₂) Pa env M f v) res := by
        refine PureSteps.trans (PureSteps.caseSumScrut hps) (PureSteps.step PureStep.caseSumInr ?_)
        dsimp only [liftAllIPoly, subst0, res, L_w, R_w, AP, w, S, A₁, A₂]
        simp only [psubst, liftSub, consSub, rename, psubst_allIPoly, psubst_liftAllIPoly, psubst_interpIPoly,
          psubst_lift1_shift, psubst_lift2_shift, 
          psubst_liftLL_shift1, psubst_liftLL_shift2,
          shiftEnv_map_psubst1, shiftEnv_map_psubst2, 
          psubst_cons_rename_one, shiftEnv_one_subst0, psubst_lift2_cons_renameLift2]
        exact PureSteps.refl _
      have hR_sub : subst0 b R_w = .sigma .zero (.eqTy S w w) AP := by
        dsimp only [R_w, AP, subst0, psubst, consSub]
        simp only [psubst_cons_rename_one, psubst_allIPoly, psubst_lift1_ren2, shiftEnv2_lift1,
          psubst_lift3_renLift2_2]
        rfl
      have hAP_sub : ∀ p, subst0 p AP = allIPoly I D_root D₂ Pa env M b := by
        intro p; dsimp only [AP, subst0]
        rw [psubst_allIPoly, psubst_cons_rename_one, psubst_cons_rename_one, shiftEnv_one_subst0,
          psubst_lift2_cons_renameLift2]
      have hRes_w : P_w res := by
        dsimp only [allIPoly] at hAll_w
        refine interpLevel_sumTy_inr_intro' hAll_w fun PR hPR => ?_
        refine interpLevel_sigma_intro' hPR (interpLevel_interpIPoly I D_root D₂ hPa env) hb' fun PB hPB => ?_
        rw [hR_sub] at hPB
        refine interpLevel_sigma_intro' hPB (InterpLayer.eqTy (Conv.refl _) (fun _ => Iff.rfl))
          ⟨w, PureSteps.refl _, Conv.refl _, Conv.refl _⟩ fun PC hPC => ?_
        rw [hAP_sub] at hPC
        exact ih₂ env b hb hPC
      exact interpLevel_pred_step hΦ hAll hps_res
        ((interpLayer_det hAll_w hAll (conv_allIPoly I D_root (.sum D₁ D₂) Pa env M hc) res).mp hRes_w)
  | prod D₁ D₂ ih₁ ih₂ => exact semIPoly_liftAllIPoly_prod hΦ I D_root D₁ D₂ hPa hFM hPX' ih₁ ih₂

end DisplayedSelf.Core.Consistency
