/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Erasure
import DisplayedSelf.Core.EvalCheck
import DisplayedSelf.Core.DependentIsect

/-!
# Functorial Initial Algebras, Linear Duplication, & Displayed Induction (`DisplayedSelf.Core.FunctorialBox`)

This module establishes the core constructive results over strictly positive polynomial initial
algebras `box P` (`P : PolyDesc`, shared directly with `DisplayedSelf.Functorial.Dilemma`) in
the unified Graded Dependent Calculus (`λ_GDS`):

1. **Internal QTT Linear Duplication (`linear_dup_box`)**:
   For every polynomial code `P : PolyDesc`, the derived catamorphism `dupBox P` inhabits
   `[] ; [] ⊢^1 dupBox P : Π (x :^1 box P), Σ (_ :^1 box P), box P`
   without contraction (`¬ ω ⊑ 1`) on `box P`.
2. **Semantic Adequacy Bridge to `Functorial.Desc.Mu` (`reifyMu_typed`, `dupBox_reifyMu_steps`)**:
   Every meta-level initial-algebra inhabitant `x : Mu P.toDesc` reifies to a closed `λ_GDS` term
   `reifyMu P x : box P` on which `dupBox P` reduces via multi-step WHNF `Steps` to the exact
   syntactic pair `(reifyMu P x, reifyMu P x)`.
3. **Open-Variable Displayed-Algebra Induction (`internal_displayed_induction`,
   `elimBox_roll_beta`)**:
   For every `P : PolyDesc`, any universe level `l : Nat`, any dependent motive
   `M : [.box P] ⊢^0 U_l`, and any displayed algebra `step : indBoxStepTy P M`, the dependent
   eliminator `elimBoxTerm P M step` inhabits `Π (x :^1 box P), M` on open `x : box P` with exact
   linear custody `1`, satisfies the open roll β-law via `PureSteps`, and erases cleanly to
   `.rLam (.rIndBox P (rRename (· + 1) (erase step)) (.rVar 0))`.
4. **WHNF Canonicity & Direct `indBox` Large-Elimination Discrimination
   (`box_is_whnf_and_unit_id_checks`, `direct_indBox_zero_ne_one`)**:
   `box P` is already in WHNF, and direct `indBox` large elimination into `U₀` proves
   `boxNatLit 0 ≠ boxNatLit 1` on `box polyNat` (definitionally `natTy`, with `boxNatLit = natLit`).
5. **Zero-Cost Dependent Intersections (`DependentIsect` re-exports)**:
   Re-exports `isect_zero_cost_erasure`, `stump_isect_induction`, and `indCNat_toNat_all`.
-/

namespace DisplayedSelf.Core.FunctorialBox

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Functorial.Dilemma (PolyDesc polyUnit polyBool polyNat polyListBool polyBinTree)
open DisplayedSelf.Functorial.Desc (Mu Interp AllP fmap foldMu foldMu_beta elimMu elimMuSort)

/-! ## 1. Closedness & Well-Formedness Helpers for `interpPoly` -/

/-- Shorthand for `box P ⊗^1 box P`. -/
abbrev pairBoxTy (P : PolyDesc) : Term :=
  .sigma .one (.box P) (.box P)

theorem rename_interpPoly_closed (ξ : Nat → Nat) (Q : PolyDesc) {X : Term}
    (hX : ∀ ζ, rename ζ X = X) :
    rename ξ (interpPoly Q X) = interpPoly Q X := by
  rw [rename_interpPoly, hX]

theorem psubst_interpPoly_closed (σ : Nat → Term) (Q : PolyDesc) {X : Term}
    (hX : ∀ τ, psubst τ X = X) :
    psubst σ (interpPoly Q X) = interpPoly Q X := by
  rw [psubst_interpPoly, hX]

@[simp] theorem rename_interpPoly_box (ξ : Nat → Nat) (Q P : PolyDesc) :
    rename ξ (interpPoly Q (.box P)) = interpPoly Q (.box P) :=
  rename_interpPoly_closed ξ Q (fun _ => rfl)

@[simp] theorem rename_interpPoly_pairBox (ξ : Nat → Nat) (Q P : PolyDesc) :
    rename ξ (interpPoly Q (.sigma .one (.box P) (.box P))) =
      interpPoly Q (.sigma .one (.box P) (.box P)) :=
  rename_interpPoly_closed ξ Q (fun _ => rfl)

@[simp] theorem psubst_interpPoly_box (σ : Nat → Term) (Q P : PolyDesc) :
    psubst σ (interpPoly Q (.box P)) = interpPoly Q (.box P) :=
  psubst_interpPoly_closed σ Q (fun _ => rfl)

@[simp] theorem psubst_interpPoly_pairBox (σ : Nat → Term) (Q P : PolyDesc) :
    psubst σ (interpPoly Q (.sigma .one (.box P) (.box P))) =
      interpPoly Q (.sigma .one (.box P) (.box P)) :=
  psubst_interpPoly_closed σ Q (fun _ => rfl)

theorem subst0_interpPoly_box (u : Term) (Q P : PolyDesc) :
    subst0 u (interpPoly Q (.box P)) = interpPoly Q (.box P) :=
  psubst_interpPoly_closed _ Q (fun _ => rfl)

theorem subst0_pair_interpPoly_box (u : Term) (Q P : PolyDesc) :
    subst0 u (.sigma .one (interpPoly Q (.box P)) (interpPoly Q (.box P))) =
      .sigma .one (interpPoly Q (.box P)) (interpPoly Q (.box P)) := by
  dsimp only [subst0, psubst]
  rw [psubst_interpPoly_box, psubst_interpPoly_box]

theorem interpPoly_box_wf (Γ : Ctx) (Q P : PolyDesc) :
    HasZeroType Γ (interpPoly Q (.box P)) (.univ 0) :=
  interpPoly_wf_level Q HasQTypeM.box

theorem interpPoly_pairBox_wf (Γ : Ctx) (Q P : PolyDesc) :
    HasZeroType Γ (interpPoly Q (pairBoxTy P)) (.univ 0) :=
  interpPoly_wf_level Q (HasQTypeM.sigma HasQTypeM.box HasQTypeM.box)

private theorem inlMotive_closed (A B T : Term) (hT : ∀ σ, psubst σ T = T) :
    inlMotive A B T = T := hT _

private theorem inrMotive_closed (A B T : Term) (hT : ∀ σ, psubst σ T = T) :
    inrMotive A B T = T := hT _

private theorem pairMotive_closed (q : Grade) (A B T : Term) (hT : ∀ σ, psubst σ T = T) :
    pairMotive q A B T = T := hT _

private theorem var_closed_one {Γ : Ctx} {γ : Usage} {i : Nat} {A : Term}
    (hlook : lookupCtx Γ i = some A) (hγ : γ = unitVec Γ.length i .one)
    (hA : ∀ ξ, rename ξ A = A) (hwf : HasZeroType Γ A (.univ 0)) :
    HasQType Γ γ (.var i) A :=
  HasQType.varAt hlook (hA _) hwf hγ

/-! ## 2. Linear Polynomial Unzipping & Catamorphic Duplication (`linear_dup_box`) -/

/-- Linearly unzips a layer `v : interpPoly Q (box P ⊗^1 box P)` into a pair of layers
`interpPoly Q (box P) ⊗^1 interpPoly Q (box P)`, consuming `v` at exact linear grade `1`. -/
def unzipPoly (P : PolyDesc) : PolyDesc → Term → Term
  | .void, v =>
      .absurd (.sigma .one .empty .empty) v
  | .unit, v =>
      .unitElim (.sigma .one .unitTy .unitTy) v
        (.pair .one .unitTy .unitTy .star .star)
  | .recVar, v => v
  | .sum Q₁ Q₂, v =>
      let T₁ := interpPoly Q₁ (.box P)
      let T₂ := interpPoly Q₂ (.box P)
      let S  := Term.sumTy T₁ T₂
      let Out := Term.sigma .one S S
      .caseSum .one Out (interpPoly Q₁ (pairBoxTy P)) (interpPoly Q₂ (pairBoxTy P)) v
        (.letPair .one .one Out (unzipPoly P Q₁ (.var 0))
          (.pair .one S S (.inl T₁ T₂ (.var 1)) (.inl T₁ T₂ (.var 0))))
        (.letPair .one .one Out (unzipPoly P Q₂ (.var 0))
          (.pair .one S S (.inr T₁ T₂ (.var 1)) (.inr T₁ T₂ (.var 0))))
  | .prod Q₁ Q₂, v =>
      let T₁ := interpPoly Q₁ (.box P)
      let T₂ := interpPoly Q₂ (.box P)
      let ProdT := interpPoly (.prod Q₁ Q₂) (.box P)
      let Out := Term.sigma .one ProdT ProdT
      .letPair .one .one Out v
        (.letPair .one .one Out (unzipPoly P Q₁ (.var 1))
          (.letPair .one .one Out (unzipPoly P Q₂ (.var 2))
            (.pair .one ProdT ProdT
              (.pair .one T₁ (rename (· + 1) T₂) (.var 3) (.var 1))
              (.pair .one T₁ (rename (· + 1) T₂) (.var 2) (.var 0)))))

theorem psubst_unzipPoly (P Q : PolyDesc) (σ : Nat → Term) (v : Term) :
    psubst σ (unzipPoly P Q v) = unzipPoly P Q (psubst σ v) := by
  induction Q generalizing σ v with
  | void | unit | recVar => rfl
  | sum Q₁ Q₂ ih₁ ih₂ => simp [unzipPoly, psubst, liftSub, rename, ih₁, ih₂]
  | prod Q₁ Q₂ ih₁ ih₂ => simp [unzipPoly, psubst, liftSub, rename, ih₁, ih₂]

/-- Typing of `unzipPoly`: consumes `v : interpPoly Q (box P ⊗^1 box P)` at exact usage `γ`
and produces `interpPoly Q (box P) ⊗^1 interpPoly Q (box P)` at the **same** usage `γ`. -/
theorem unzipPoly_typing (P Q : PolyDesc) {Γ : Ctx} {γ : Usage} {v : Term}
    (hv : HasQType Γ γ v (interpPoly Q (pairBoxTy P))) :
    HasQType Γ γ (unzipPoly P Q v)
      (.sigma .one (interpPoly Q (.box P)) (interpPoly Q (.box P))) := by
  have hOutWf : ∀ (R : PolyDesc) (Δ : Ctx),
      HasZeroType Δ (.sigma .one (interpPoly R (.box P)) (interpPoly R (.box P))) (.univ 0) :=
    fun R Δ => HasQTypeM.sigma (interpPoly_box_wf Δ R P)
      (interpPoly_box_wf (interpPoly R (.box P) :: Δ) R P)
  have hOutClosed : ∀ (R : PolyDesc) (τ : Nat → Term),
      psubst τ (.sigma .one (interpPoly R (.box P)) (interpPoly R (.box P))) =
        .sigma .one (interpPoly R (.box P)) (interpPoly R (.box P)) :=
    fun R τ => by simp [psubst]
  induction Q generalizing Γ γ v with
  | void =>
    exact HasQTypeM.absurd (hOutWf .void Γ) hv
  | unit =>
    have hpair : HasQType Γ (zeroVec Γ.length)
        (.pair .one .unitTy .unitTy .star .star) (.sigma .one .unitTy .unitTy) := by
      have hp := HasQTypeM.pair (σ := .one) (Γ := Γ) (q := .one)
        HasQTypeM.unitTy HasQTypeM.unitTy HasQTypeM.star HasQTypeM.star
      simpa [Mode.toGrade, scaleVec_one] using hp
    have hu := HasQTypeM.unitElim (hOutWf .unit (.unitTy :: Γ)) hv hpair
    have hvec : addVec γ (zeroVec Γ.length) = γ := by
      rw [← hasQTypeM_length hv]; exact addVec_zero
    rw [hvec, subst0_pair_interpPoly_box] at hu
    exact hu
  | recVar => exact hv
  | sum Q₁ Q₂ ih₁ ih₂ =>
    let T₁ := interpPoly Q₁ (.box P)
    let T₂ := interpPoly Q₂ (.box P)
    let S  := Term.sumTy T₁ T₂
    let Out := Term.sigma .one S S
    let LP₁ := interpPoly Q₁ (pairBoxTy P)
    let LP₂ := interpPoly Q₂ (pairBoxTy P)
    have hClOut : ∀ τ, psubst τ Out = Out := hOutClosed (.sum Q₁ Q₂)
    have hS_wf : ∀ Δ, HasZeroType Δ S (.univ 0) :=
      fun Δ => HasQTypeM.sumTy (interpPoly_box_wf Δ Q₁ P) (interpPoly_box_wf Δ Q₂ P)
    have hS_sub : ∀ u, subst0 u S = S := fun u => by
      dsimp only [S, subst0, psubst]; rw [psubst_interpPoly_box, psubst_interpPoly_box]
    -- Left branch in `LP₁ :: Γ`
    have hunz_L := ih₁ (var_closed_one (Γ := LP₁ :: Γ) (γ := .one :: zeroVec Γ.length) (i := 0)
      rfl rfl (fun _ => rename_interpPoly_pairBox _ Q₁ P) (interpPoly_pairBox_wf _ Q₁ P))
    let ΓL := T₁ :: T₁ :: LP₁ :: Γ
    have hinl1 := HasQTypeM.inl (interpPoly_box_wf ΓL Q₁ P) (interpPoly_box_wf ΓL Q₂ P)
      (var_closed_one (Γ := ΓL) (γ := .zero :: .one :: .zero :: zeroVec Γ.length) (i := 1)
        rfl rfl (fun _ => rename_interpPoly_box _ Q₁ P) (interpPoly_box_wf _ Q₁ P))
    have hinl0 := HasQTypeM.inl (interpPoly_box_wf ΓL Q₁ P) (interpPoly_box_wf ΓL Q₂ P)
      (var_closed_one (Γ := ΓL) (γ := .one :: .zero :: .zero :: zeroVec Γ.length) (i := 0)
        rfl rfl (fun _ => rename_interpPoly_box _ Q₁ P) (interpPoly_box_wf _ Q₁ P))
    have hpairL := HasQTypeM.pair (σ := .one) (q := .one) (hS_wf ΓL) (hS_wf (S :: ΓL))
      hinl1 (by rw [hS_sub]; exact hinl0)
    simp only [Mode.toGrade, Grade.one_mul, scaleVec_one,
      addVec, Grade.zero_add, Grade.add_zero, addVec_zeroVec] at hpairL
    change HasQType ΓL _ _ Out at hpairL
    rw [← pairMotive_closed .one T₁ T₁ Out hClOut] at hpairL
    have hletL := HasQTypeM.letPair (σ := .one) (q := .one) (r := .one) (by decide)
      (interpPoly_box_wf (LP₁ :: Γ) Q₁ P) (interpPoly_box_wf (T₁ :: LP₁ :: Γ) Q₁ P)
      (hOutWf (.sum Q₁ Q₂) (.sigma .one T₁ T₁ :: LP₁ :: Γ)) hunz_L hpairL
    simp only [Mode.toGrade, Grade.one_mul, scaleVec_one,
      addVec, Grade.add_zero, addVec_zeroVec] at hletL
    rw [subst0_pair_interpPoly_box _ (.sum Q₁ Q₂) P] at hletL
    change HasQType (LP₁ :: Γ) _ _ Out at hletL
    rw [← inlMotive_closed LP₁ LP₂ Out hClOut] at hletL
    -- Right branch in `LP₂ :: Γ`
    have hunz_R := ih₂ (var_closed_one (Γ := LP₂ :: Γ) (γ := .one :: zeroVec Γ.length) (i := 0)
      rfl rfl (fun _ => rename_interpPoly_pairBox _ Q₂ P) (interpPoly_pairBox_wf _ Q₂ P))
    let ΓR := T₂ :: T₂ :: LP₂ :: Γ
    have hinr1 := HasQTypeM.inr (interpPoly_box_wf ΓR Q₁ P) (interpPoly_box_wf ΓR Q₂ P)
      (var_closed_one (Γ := ΓR) (γ := .zero :: .one :: .zero :: zeroVec Γ.length) (i := 1)
        rfl rfl (fun _ => rename_interpPoly_box _ Q₂ P) (interpPoly_box_wf _ Q₂ P))
    have hinr0 := HasQTypeM.inr (interpPoly_box_wf ΓR Q₁ P) (interpPoly_box_wf ΓR Q₂ P)
      (var_closed_one (Γ := ΓR) (γ := .one :: .zero :: .zero :: zeroVec Γ.length) (i := 0)
        rfl rfl (fun _ => rename_interpPoly_box _ Q₂ P) (interpPoly_box_wf _ Q₂ P))
    have hpairR := HasQTypeM.pair (σ := .one) (q := .one) (hS_wf ΓR) (hS_wf (S :: ΓR))
      hinr1 (by rw [hS_sub]; exact hinr0)
    simp only [Mode.toGrade, Grade.one_mul, scaleVec_one,
      addVec, Grade.zero_add, Grade.add_zero, addVec_zeroVec] at hpairR
    change HasQType ΓR _ _ Out at hpairR
    rw [← pairMotive_closed .one T₂ T₂ Out hClOut] at hpairR
    have hletR := HasQTypeM.letPair (σ := .one) (q := .one) (r := .one) (by decide)
      (interpPoly_box_wf (LP₂ :: Γ) Q₂ P) (interpPoly_box_wf (T₂ :: LP₂ :: Γ) Q₂ P)
      (hOutWf (.sum Q₁ Q₂) (.sigma .one T₂ T₂ :: LP₂ :: Γ)) hunz_R hpairR
    simp only [Mode.toGrade, Grade.one_mul, scaleVec_one,
      addVec, Grade.add_zero, addVec_zeroVec] at hletR
    rw [subst0_pair_interpPoly_box _ (.sum Q₁ Q₂) P] at hletR
    change HasQType (LP₂ :: Γ) _ _ Out at hletR
    rw [← inrMotive_closed LP₁ LP₂ Out hClOut] at hletR
    -- Combine via `caseSum`
    have hcase := HasQTypeM.caseSum (σ := .one) (r := .one) (by decide)
      (interpPoly_pairBox_wf Γ Q₁ P) (interpPoly_pairBox_wf Γ Q₂ P)
      (hOutWf (.sum Q₁ Q₂) (.sumTy LP₁ LP₂ :: Γ)) hv hletL hletR
    simp only [Mode.toGrade, Grade.one_mul, scaleVec_one] at hcase
    have hvec : addVec γ (zeroVec Γ.length) = γ := by
      rw [← hasQTypeM_length hv]; exact addVec_zero
    rw [hvec, subst0_pair_interpPoly_box] at hcase
    exact hcase
  | prod Q₁ Q₂ ih₁ ih₂ =>
    let T₁ := interpPoly Q₁ (.box P)
    let T₂ := interpPoly Q₂ (.box P)
    let ProdT := interpPoly (.prod Q₁ Q₂) (.box P)
    let Out := Term.sigma .one ProdT ProdT
    let LP₁ := interpPoly Q₁ (pairBoxTy P)
    let LP₂ := interpPoly Q₂ (pairBoxTy P)
    have hClOut : ∀ τ, psubst τ Out = Out := hOutClosed (.prod Q₁ Q₂)
    let Γ₁ := rename (· + 1) LP₂ :: LP₁ :: Γ
    let Γ₂ := T₁ :: T₁ :: Γ₁
    let Γ₃ := T₂ :: T₂ :: Γ₂
    have hv3 := var_closed_one (Γ := Γ₃)
      (γ := .zero :: .zero :: .zero :: .one :: .zero :: .zero :: zeroVec Γ.length) (i := 3)
      rfl rfl (fun _ => rename_interpPoly_box _ Q₁ P) (interpPoly_box_wf _ Q₁ P)
    have hv2 := var_closed_one (Γ := Γ₃)
      (γ := .zero :: .zero :: .one :: .zero :: .zero :: .zero :: zeroVec Γ.length) (i := 2)
      rfl rfl (fun _ => rename_interpPoly_box _ Q₁ P) (interpPoly_box_wf _ Q₁ P)
    have hv1 := var_closed_one (Γ := Γ₃)
      (γ := .zero :: .one :: .zero :: .zero :: .zero :: .zero :: zeroVec Γ.length) (i := 1)
      rfl rfl (fun _ => rename_interpPoly_box _ Q₂ P) (interpPoly_box_wf _ Q₂ P)
    have hv0 := var_closed_one (Γ := Γ₃)
      (γ := .one :: .zero :: .zero :: .zero :: .zero :: .zero :: zeroVec Γ.length) (i := 0)
      rfl rfl (fun _ => rename_interpPoly_box _ Q₂ P) (interpPoly_box_wf _ Q₂ P)
    have hpL := HasQTypeM.pair (σ := .one) (q := .one)
      (interpPoly_box_wf Γ₃ Q₁ P) (hasQTypeM_weaken0 (interpPoly_box_wf Γ₃ Q₂ P))
      hv3 (by rw [subst0_rename_one]; exact hv1)
    have hpR := HasQTypeM.pair (σ := .one) (q := .one)
      (interpPoly_box_wf Γ₃ Q₁ P) (hasQTypeM_weaken0 (interpPoly_box_wf Γ₃ Q₂ P))
      hv2 (by rw [subst0_rename_one]; exact hv0)
    simp only [Mode.toGrade, Grade.one_mul, scaleVec_one,
      addVec, Grade.zero_add, Grade.add_zero, addVec_zeroVec] at hpL hpR
    have hpBoth := HasQTypeM.pair (σ := .one) (q := .one)
      (interpPoly_box_wf Γ₃ (.prod Q₁ Q₂) P)
      (interpPoly_box_wf (ProdT :: Γ₃) (.prod Q₁ Q₂) P)
      hpL (by rw [subst0_interpPoly_box]; exact hpR)
    simp only [Mode.toGrade, Grade.one_mul, scaleVec_one,
      addVec, Grade.zero_add, Grade.add_zero, addVec_zeroVec] at hpBoth
    change HasQType Γ₃ _ _ Out at hpBoth
    rw [← pairMotive_closed .one T₂ T₂ Out hClOut] at hpBoth
    have hv_x2 : HasQType Γ₂ (.zero :: .zero :: .one :: .zero :: zeroVec Γ.length) (.var 2) LP₂ :=
      var_closed_one (Γ := Γ₂) (γ := .zero :: .zero :: .one :: .zero :: zeroVec Γ.length) (i := 2)
        (by dsimp only [Γ₂, Γ₁, lookupCtx]; rw [rename_interpPoly_pairBox]) rfl
        (fun _ => rename_interpPoly_pairBox _ Q₂ P) (interpPoly_pairBox_wf _ Q₂ P)
    have hlet3 := HasQTypeM.letPair (σ := .one) (q := .one) (r := .one) (by decide)
      (interpPoly_box_wf Γ₂ Q₂ P) (interpPoly_box_wf (T₂ :: Γ₂) Q₂ P)
      (hOutWf (.prod Q₁ Q₂) (.sigma .one T₂ T₂ :: Γ₂)) (ih₂ hv_x2) hpBoth
    simp only [Mode.toGrade, Grade.one_mul, scaleVec_one, addVec, Grade.zero_add, Grade.add_zero,
      addVec_zeroVec] at hlet3
    rw [subst0_pair_interpPoly_box _ (.prod Q₁ Q₂) P] at hlet3
    change HasQType Γ₂ _ _ Out at hlet3
    rw [← pairMotive_closed .one T₁ T₁ Out hClOut] at hlet3
    have hv_x1 : HasQType Γ₁ (.zero :: .one :: zeroVec Γ.length) (.var 1) LP₁ :=
      var_closed_one (Γ := Γ₁) (γ := .zero :: .one :: zeroVec Γ.length) (i := 1)
        rfl rfl (fun _ => rename_interpPoly_pairBox _ Q₁ P) (interpPoly_pairBox_wf _ Q₁ P)
    have hlet2 := HasQTypeM.letPair (σ := .one) (q := .one) (r := .one) (by decide)
      (interpPoly_box_wf Γ₁ Q₁ P) (interpPoly_box_wf (T₁ :: Γ₁) Q₁ P)
      (hOutWf (.prod Q₁ Q₂) (.sigma .one T₁ T₁ :: Γ₁)) (ih₁ hv_x1) hlet3
    simp only [Mode.toGrade, Grade.one_mul, scaleVec_one, addVec, Grade.zero_add, Grade.add_zero,
      addVec_zeroVec] at hlet2
    rw [subst0_pair_interpPoly_box _ (.prod Q₁ Q₂) P] at hlet2
    change HasQType Γ₁ _ _ Out at hlet2
    rw [← pairMotive_closed .one LP₁ (rename (· + 1) LP₂) Out hClOut] at hlet2
    have hlet1 := HasQTypeM.letPair (σ := .one) (q := .one) (r := .one) (by decide)
      (interpPoly_pairBox_wf Γ Q₁ P) (hasQTypeM_weaken0 (interpPoly_pairBox_wf Γ Q₂ P))
      (hOutWf (.prod Q₁ Q₂) (interpPoly (.prod Q₁ Q₂) (pairBoxTy P) :: Γ)) hv hlet2
    simp only [Mode.toGrade, Grade.one_mul, scaleVec_one] at hlet1
    have hvec : addVec γ (zeroVec Γ.length) = γ := by
      rw [← hasQTypeM_length hv]; exact addVec_zero
    rw [hvec, subst0_pair_interpPoly_box] at hlet1
    exact hlet1

/-- Algebra step of `dupBox P`: unzips `interpPoly P (box P ⊗^1 box P)` and rolls both copies. -/
def dupStep (P : PolyDesc) : Term :=
  .lam .one (interpPoly P (pairBoxTy P))
    (.letPair .one .one (pairBoxTy P) (unzipPoly P P (.var 0))
      (.pair .one (.box P) (.box P) (.roll P (.var 1)) (.roll P (.var 0))))

/-- Catamorphic linear duplicator `dupBox P : box P ⊸ box P ⊗^1 box P` defined via derived `foldBox`. -/
def dupBox (P : PolyDesc) : Term :=
  .lam .one (.box P) (foldBox P (pairBoxTy P) (dupStep P) (.var 0))

theorem dupStep_typing (P : PolyDesc) (Γ : Ctx) :
    HasQType Γ (zeroVec Γ.length) (dupStep P)
      (.pi .one (interpPoly P (pairBoxTy P)) (rename (· + 1) (pairBoxTy P))) := by
  let LP := interpPoly P (pairBoxTy P)
  let TP := interpPoly P (.box P)
  have hPairWf : ∀ Δ, HasZeroType Δ (pairBoxTy P) (.univ 0) :=
    fun _ => HasQTypeM.sigma HasQTypeM.box HasQTypeM.box
  have hunz := unzipPoly_typing P P (var_closed_one (Γ := LP :: Γ) (γ := .one :: zeroVec Γ.length)
    (i := 0) rfl rfl (fun _ => rename_interpPoly_pairBox _ P P) (interpPoly_pairBox_wf _ P P))
  let Γ₂ := TP :: TP :: LP :: Γ
  have hr1 := HasQTypeM.roll (var_closed_one (Γ := Γ₂)
    (γ := .zero :: .one :: .zero :: zeroVec Γ.length) (i := 1) rfl rfl
    (fun _ => rename_interpPoly_box _ P P) (interpPoly_box_wf _ P P))
  have hr0 := HasQTypeM.roll (var_closed_one (Γ := Γ₂)
    (γ := .one :: .zero :: .zero :: zeroVec Γ.length) (i := 0) rfl rfl
    (fun _ => rename_interpPoly_box _ P P) (interpPoly_box_wf _ P P))
  have hpair := HasQTypeM.pair (σ := .one) (q := .one) HasQTypeM.box HasQTypeM.box hr1 hr0
  simp only [Mode.toGrade, Grade.one_mul, scaleVec_one,
    addVec, Grade.zero_add, Grade.add_zero, addVec_zeroVec] at hpair
  change HasQType Γ₂ _ _ (pairMotive .one TP TP (pairBoxTy P)) at hpair
  have hlet := HasQTypeM.letPair (σ := .one) (q := .one) (r := .one) (by decide)
    (interpPoly_box_wf (LP :: Γ) P P) (interpPoly_box_wf (TP :: LP :: Γ) P P)
    (hPairWf (.sigma .one TP TP :: LP :: Γ)) hunz hpair
  simp only [Mode.toGrade, Grade.one_mul, scaleVec_one,
    addVec, Grade.add_zero, addVec_zeroVec] at hlet
  exact HasQTypeM.lam (interpPoly_pairBox_wf Γ P P) (hPairWf (LP :: Γ)) hlet

/-- Every polynomial initial algebra `box P` (`P : PolyDesc`) admits an internal QTT linear
duplication morphism `[] ; [] ⊢^1 dupBox P : box P ⊸ box P ⊗^1 box P` without contraction. -/
theorem linear_dup_box (P : PolyDesc) :
    HasQType [] [] (dupBox P) (.pi .one (.box P) (.sigma .one (.box P) (.box P))) := by
  have hPairWf : ∀ Δ, HasZeroType Δ (pairBoxTy P) (.univ 0) :=
    fun _ => HasQTypeM.sigma HasQTypeM.box HasQTypeM.box
  have hstep : HasQType [.box P] (scaleVec (Grade.mul Mode.one.toGrade .omega) [.zero])
      (dupStep P) (.pi .one (interpPoly P (pairBoxTy P)) (rename (· + 1) (pairBoxTy P))) :=
    dupStep_typing P [.box P]
  have hv0 : HasQType [.box P] [.one] (.var 0) (.box P) :=
    HasQTypeM.var (σ := .one) (Γ := [.box P]) (i := 0) (A₀ := .box P) rfl HasQTypeM.box
  have hfb := foldBox_typed (σ := .one) (γ_s := [.zero]) rfl (hPairWf [.box P]) hstep hv0
  simp only [Mode.toGrade, Grade.one_mul, scaleVec, Grade.mul_zero, addVec, Grade.zero_add] at hfb
  exact HasQTypeM.lam HasQTypeM.box (hPairWf [.box P]) hfb

/-! ## 3. Semantic Adequacy Bridge to `Functorial.Desc.Mu` (`reifyMu`, `dupBox_reifyMu_steps`) -/

/-- Reifies one polynomial functor layer `Interp Q.toDesc Term` into a `λ_GDS` `Term` over `X`. -/
def reifyLayer : (Q : PolyDesc) → Interp Q.toDesc Term → Term → Term
  | .void,       e,      _ => PEmpty.elim e
  | .unit,       ⟨⟩,     _ => .star
  | .recVar,     t,      _ => t
  | .sum Q₁ Q₂,  .inl x, X => .inl (interpPoly Q₁ X) (interpPoly Q₂ X) (reifyLayer Q₁ x X)
  | .sum Q₁ Q₂,  .inr y, X => .inr (interpPoly Q₁ X) (interpPoly Q₂ X) (reifyLayer Q₂ y X)
  | .prod Q₁ Q₂, (x, y), X =>
      .pair .one (interpPoly Q₁ X) (rename (· + 1) (interpPoly Q₂ X))
        (reifyLayer Q₁ x X) (reifyLayer Q₂ y X)

/-- Reifies any meta-level initial-algebra value `x : Mu P.toDesc` into a closed `λ_GDS` term
of type `.box P`. -/
def reifyMu (P : PolyDesc) : Mu P.toDesc → Term :=
  foldMu P.toDesc (fun xs => .roll P (reifyLayer P xs (.box P)))

@[simp] theorem reifyMu_mk (P : PolyDesc) (xs : Interp P.toDesc (Mu P.toDesc)) :
    reifyMu P (Mu.mk xs) = .roll P (reifyLayer P (fmap P.toDesc (reifyMu P) xs) (.box P)) :=
  foldMu_beta P.toDesc _ xs

private theorem reifyLayer_reflects (P : PolyDesc) :
    (Q : PolyDesc) → (xs ys : Interp Q.toDesc (Mu P.toDesc)) →
    AllP Q.toDesc (fun x => PLift (∀ y, Conv (reifyMu P x) (reifyMu P y) → x = y)) xs →
    Conv (reifyLayer Q (fmap Q.toDesc (reifyMu P) xs) (.box P))
      (reifyLayer Q (fmap Q.toDesc (reifyMu P) ys) (.box P)) → xs = ys
  | .void, x, _, _, _ => nomatch x
  | .unit, ⟨⟩, ⟨⟩, _, _ => rfl
  | .recVar, _, y, ih, hc => ih.down.down y hc
  | .sum L _, .inl x, .inl y, ih, hc => congrArg Sum.inl (reifyLayer_reflects P L x y ih (inl_payload_inj hc))
  | .sum _ R, .inr x, .inr y, ih, hc => congrArg Sum.inr (reifyLayer_reflects P R x y ih (inr_payload_inj hc))
  | .sum _ _, .inl _, .inr _, _, hc => False.elim (inl_ne_inr_conv hc)
  | .sum _ _, .inr _, .inl _, _, hc => False.elim (inl_ne_inr_conv hc.symm)
  | .prod L R, (x, x'), (y, y'), ⟨ih, ih'⟩, hc => by
    obtain ⟨hl, hr⟩ := pair_components_inj hc
    exact Prod.ext (reifyLayer_reflects P L x y ih hl) (reifyLayer_reflects P R x' y' ih' hr)

/-- Reification reflects definitional conversion into equality of initial-algebra values. -/
theorem reifyMu_conv_iff (P : PolyDesc) (x y : Mu P.toDesc) :
    Conv (reifyMu P x) (reifyMu P y) ↔ x = y := by
  refine ⟨?_, fun e => e ▸ Conv.refl _⟩
  refine (elimMuSort P.toDesc
    (P := fun x => ∀ y, Conv (reifyMu P x) (reifyMu P y) → x = y) ?_ x) y
  intro xs ih z
  rw [← Mu.mk_out z]
  rw [reifyMu_mk, reifyMu_mk]
  exact fun hc => congrArg Mu.mk (reifyLayer_reflects P P xs _ ih (roll_inj hc))

private theorem reifyLayer_typed (P : PolyDesc) :
    (Q : PolyDesc) → (ys : Interp Q.toDesc (Mu P.toDesc)) →
    AllP Q.toDesc (fun y => PLift (HasQType [] [] (reifyMu P y) (.box P))) ys →
    HasQType [] [] (reifyLayer Q (fmap Q.toDesc (reifyMu P) ys) (.box P))
      (interpPoly Q (.box P))
  | .void, e, _ => PEmpty.elim e
  | .unit, ⟨⟩, _ => HasQTypeM.star
  | .recVar, _, h => h.down.down
  | .sum Q₁ Q₂, .inl x, hx =>
      HasQTypeM.inl (interpPoly_box_wf [] Q₁ P) (interpPoly_box_wf [] Q₂ P)
        (reifyLayer_typed P Q₁ x hx)
  | .sum Q₁ Q₂, .inr y, hy =>
      HasQTypeM.inr (interpPoly_box_wf [] Q₁ P) (interpPoly_box_wf [] Q₂ P)
        (reifyLayer_typed P Q₂ y hy)
  | .prod Q₁ Q₂, (x, y), ⟨hx, hy⟩ => by
      have h1 := reifyLayer_typed P Q₁ x hx
      have h2 : HasQType [] [] (reifyLayer Q₂ (fmap Q₂.toDesc (reifyMu P) y) (.box P))
          (subst0 (reifyLayer Q₁ (fmap Q₁.toDesc (reifyMu P) x) (.box P))
            (rename (· + 1) (interpPoly Q₂ (.box P)))) := by
        rw [subst0_rename_one]; exact reifyLayer_typed P Q₂ y hy
      exact HasQTypeM.pair (σ := .one) (q := .one)
        (interpPoly_box_wf [] Q₁ P) (hasQTypeM_weaken0 (interpPoly_box_wf [] Q₂ P)) h1 h2

/-- Every `x : Mu P.toDesc` reifies to a closed well-typed `box P` inhabitant in `λ_GDS`. -/
theorem reifyMu_typed (P : PolyDesc) (x : Mu P.toDesc) :
    HasQType [] [] (reifyMu P x) (.box P) :=
  (elimMu P.toDesc (P := fun y => PLift (HasQType [] [] (reifyMu P y) (.box P)))
    (fun xs ih => ⟨by
      dsimp only [reifyMu]; rw [foldMu_beta]
      exact HasQTypeM.roll (reifyLayer_typed P P xs ih)⟩)
    x).down

@[simp] private theorem psubst_dupStep_eq (σ : Nat → Term) (P : PolyDesc) :
    psubst σ (dupStep P) = dupStep P := by
  dsimp only [dupStep, pairBoxTy]
  simp [psubst, liftSub, rename, psubst_unzipPoly]

@[simp] private theorem rename_dupStep_eq (ξ : Nat → Nat) (P : PolyDesc) :
    rename ξ (dupStep P) = dupStep P := by
  rw [rename_eq_psubst, psubst_dupStep_eq]

private theorem psubst_cons2_rename11 (a b w : Term) :
    psubst (consSub a (consSub b varSub)) (rename (fun i => i + 1 + 1) w) = w := by
  rw [psubst_rename]
  have h : psubst (fun i => consSub a (consSub b varSub) (i + 1 + 1)) w = psubst varSub w :=
    psubst_ext w (fun _ => rfl)
  exact h.trans (psubst_varSub w)

private theorem unzipPoly_forgetLift_reifyLayer_steps (P : PolyDesc) :
    (Q : PolyDesc) → (ys : Interp Q.toDesc (Mu P.toDesc)) →
    AllP Q.toDesc (fun y => PLift
      (PureSteps (.app .one (dupBox P) (reifyMu P y))
        (.pair .one (.box P) (.box P) (reifyMu P y) (reifyMu P y)))) ys →
    let t := reifyLayer Q (fmap Q.toDesc (reifyMu P) ys) (.box P)
    PureSteps
      (unzipPoly P Q
        (forgetAllPoly Q (.box P) (pairBoxTy P) t
          (liftAllPoly Q (.box P) (rename (· + 1) (pairBoxTy P)) (dupBox P) t)))
      (.pair .one (interpPoly Q (.box P)) (interpPoly Q (.box P)) t t)
  | .void, e, _ => PEmpty.elim e
  | .unit, ⟨⟩, _ =>
      PureSteps.trans
        (PureSteps.unitElimScrut
          (forgetAllPoly_liftAllPoly_star (.box P) (pairBoxTy P) (dupBox P)))
        (PureSteps.single PureStep.unitElimBeta)
  | .recVar, _, ih => ih.down.down
  | .sum Q₁ Q₂, .inl x, hx => by
      dsimp only [fmap, reifyLayer, unzipPoly]
      refine PureSteps.trans
        (PureSteps.caseSumScrut
          (forgetAllPoly_liftAllPoly_inl Q₁ Q₂ (.box P) (pairBoxTy P) (dupBox P) _ _ _)) ?_
      refine PureSteps.step PureStep.caseSumInl ?_
      simp only [subst0, psubst, liftSub, consSub, rename, psubst_unzipPoly, psubst_interpPoly_box]
      refine PureSteps.trans (PureSteps.letPairScrut (unzipPoly_forgetLift_reifyLayer_steps P Q₁ x hx)) ?_
      refine PureSteps.step PureStep.letPairBeta ?_
      simp only [subst2, psubst, consSub, psubst_interpPoly_box]
      exact PureSteps.refl _
  | .sum Q₁ Q₂, .inr y, hy => by
      dsimp only [fmap, reifyLayer, unzipPoly]
      refine PureSteps.trans
        (PureSteps.caseSumScrut
          (forgetAllPoly_liftAllPoly_inr Q₁ Q₂ (.box P) (pairBoxTy P) (dupBox P) _ _ _)) ?_
      refine PureSteps.step PureStep.caseSumInr ?_
      simp only [subst0, psubst, liftSub, consSub, rename, psubst_unzipPoly, psubst_interpPoly_box]
      refine PureSteps.trans (PureSteps.letPairScrut (unzipPoly_forgetLift_reifyLayer_steps P Q₂ y hy)) ?_
      refine PureSteps.step PureStep.letPairBeta ?_
      simp only [subst2, psubst, consSub, psubst_interpPoly_box]
      exact PureSteps.refl _
  | .prod Q₁ Q₂, (x, y), ⟨hx, hy⟩ => by
      dsimp only [fmap, reifyLayer, unzipPoly]
      refine PureSteps.trans
        (PureSteps.letPairScrut
          (forgetAllPoly_liftAllPoly_pair Q₁ Q₂ (.box P) (pairBoxTy P) (dupBox P) _ _ _ _)) ?_
      refine PureSteps.step PureStep.letPairBeta ?_
      simp only [subst2, psubst, liftSub, consSub, rename, rename_rename, psubst_unzipPoly,
        psubst_interpPoly_box, rename_interpPoly_box]
      refine PureSteps.trans (PureSteps.letPairScrut (unzipPoly_forgetLift_reifyLayer_steps P Q₁ x hx)) ?_
      refine PureSteps.step PureStep.letPairBeta ?_
      simp only [subst2, psubst, liftSub, consSub, rename, rename_rename, psubst_unzipPoly,
        psubst_interpPoly_box, psubst_cons2_rename11]
      refine PureSteps.trans (PureSteps.letPairScrut (unzipPoly_forgetLift_reifyLayer_steps P Q₂ y hy)) ?_
      refine PureSteps.step PureStep.letPairBeta ?_
      simp only [subst2, psubst, consSub, psubst_interpPoly_box, psubst_cons2_rename11]
      exact PureSteps.refl _

/-- **Semantic Adequacy of Linear Catamorphic Duplication (`dupBox_reifyMu_pureSteps`)**:
For every polynomial description `P : PolyDesc` and every inhabitant `x : Mu P.toDesc`,
applying `dupBox P` to `reifyMu P x` reduces via small-step `PureSteps` to the exact syntactic
pair `(reifyMu P x, reifyMu P x)`. -/
theorem dupBox_reifyMu_pureSteps (P : PolyDesc) (x : Mu P.toDesc) :
    PureSteps (.app .one (dupBox P) (reifyMu P x))
      (.pair .one (.box P) (.box P) (reifyMu P x) (reifyMu P x)) :=
  elimMuSort P.toDesc
    (P := fun y => PureSteps (.app .one (dupBox P) (reifyMu P y))
      (.pair .one (.box P) (.box P) (reifyMu P y) (reifyMu P y)))
    (fun xs ih => by
      rw [reifyMu_mk]
      refine PureSteps.step (by dsimp only [dupBox]; exact PureStep.appBeta) ?_
      have hsub : subst0 (.roll P (reifyLayer P (fmap P.toDesc (reifyMu P) xs) (.box P)))
          (foldBox P (pairBoxTy P) (dupStep P) (.var 0)) =
          foldBox P (pairBoxTy P) (dupStep P)
            (.roll P (reifyLayer P (fmap P.toDesc (reifyMu P) xs) (.box P))) := by
        simp [subst0, psubst, consSub, pairBoxTy]
      rw [hsub]
      refine PureSteps.trans (foldBox_roll_pureSteps P (pairBoxTy P) (dupStep P) _) ?_
      have hdup_rec : Term.lam .one (.box P)
          (foldBox P (rename (· + 1) (pairBoxTy P)) (rename (· + 1) (dupStep P)) (.var 0)) =
          dupBox P := by
        rw [rename_dupStep_eq]; rfl
      rw [hdup_rec]
      refine PureSteps.step (by dsimp only [dupStep]; exact PureStep.appBeta) ?_
      simp only [subst0, psubst, liftSub, consSub, pairBoxTy, psubst_unzipPoly]
      refine PureSteps.trans (PureSteps.letPairScrut (unzipPoly_forgetLift_reifyLayer_steps P P xs ih)) ?_
      refine PureSteps.step PureStep.letPairBeta ?_
      simp only [subst2, psubst, consSub]
      exact PureSteps.refl _) x

theorem dupBox_reifyMu_steps (P : PolyDesc) (x : Mu P.toDesc) :
    Steps (.app .one (dupBox P) (reifyMu P x))
      (.pair .one (.box P) (.box P) (reifyMu P x) (reifyMu P x)) :=
  pureSteps_to_steps (dupBox_reifyMu_pureSteps P x)

/-! ### Canonical Numerals in `box polyNat` (`boxNatLit = natLit`) -/

/-- Canonical unary numerals inside `box polyNat` (definitionally `natLit`). -/
abbrev boxNatLit : Nat → Term := natLit

theorem boxNatLit_typed (n : Nat) : HasQType [] [] (boxNatLit n) (.box polyNat) :=
  HasQTypeM.natLit_typed n

private def polyNatZeroLayer : Interp polyNat.toDesc (Mu polyNat.toDesc) := .inl PUnit.unit
private def polyNatSuccLayer (m : Mu polyNat.toDesc) : Interp polyNat.toDesc (Mu polyNat.toDesc) :=
  .inr m

/-- Canonical `Mu polyNat.toDesc` numerals. -/
def muPolyNat : Nat → Mu polyNat.toDesc
  | 0     => Mu.mk polyNatZeroLayer
  | n + 1 => Mu.mk (polyNatSuccLayer (muPolyNat n))

theorem reifyMu_muPolyNat (n : Nat) : reifyMu polyNat (muPolyNat n) = boxNatLit n := by
  induction n with
  | zero =>
    change foldMu polyNat.toDesc _ (Mu.mk polyNatZeroLayer) = boxNatLit 0
    rw [foldMu_beta]; rfl
  | succ n ih =>
    change foldMu polyNat.toDesc _ (Mu.mk (polyNatSuccLayer (muPolyNat n))) = boxNatLit (n + 1)
    rw [foldMu_beta]
    change Term.roll polyNat (.inr .unitTy (.box polyNat) (reifyMu polyNat (muPolyNat n))) =
      boxNatLit (n + 1)
    rw [ih]; rfl

/-- Operational evaluation of `dupBox polyNat` on every `boxNatLit n`. -/
theorem dupBox_polyNat_steps (n : Nat) :
    Steps (.app .one (dupBox polyNat) (boxNatLit n))
      (.pair .one (.box polyNat) (.box polyNat) (boxNatLit n) (boxNatLit n)) := by
  rw [← reifyMu_muPolyNat n]
  exact dupBox_reifyMu_steps polyNat (muPolyNat n)

/-! ## 4. Open-Variable Displayed-Algebra Induction (`internal_displayed_induction`) -/

/-- Closed dependent eliminator `λ (x :^1 box P). indBox P M↑ step↑ x` over any polynomial
initial algebra `box P`, motive `M : [.box P] ⊢^0 U_l`, and displayed algebra
`step : indBoxStepTy P M`. -/
def elimBoxTerm (P : PolyDesc) (M step : Term) : Term :=
  .lam .one (.box P) (.indBox P (rename (liftRen (· + 1)) M) (rename (· + 1) step) (.var 0))

/-- Zero-overhead runtime erasure of `elimBoxTerm`: the motive `M` erases completely,
leaving only the recursive eliminator on `erase step`. -/
theorem erase_elimBoxTerm (P : PolyDesc) (M step : Term) :
    erase (elimBoxTerm P M step) =
      .rLam (.rIndBox P (rRename (· + 1) (erase step)) (.rVar 0)) := by
  simp [elimBoxTerm, erase, erase_rename]

private theorem subst0_var0_rename_liftRen1 (M : Term) :
    subst0 (.var 0) (rename (liftRen (· + 1)) M) = M := by
  dsimp only [subst0]
  rw [psubst_rename]
  have h : psubst (fun i => consSub (.var 0) varSub (liftRen (· + 1) i)) M = psubst varSub M :=
    psubst_ext M (fun | 0 => rfl | _ + 1 => rfl)
  exact h.trans (psubst_varSub M)

/-- Displayed induction in an arbitrary ambient context and either typing mode.
The algebra may capture promoted resources, and the scrutinee binder is linear. -/
theorem internal_displayed_induction_open (P : PolyDesc) {σ : Mode} {Γ : Ctx} {γ : Usage} {M step : Term} {l : Nat}
    (hM : HasZeroType (.box P :: Γ) M (.univ l))
    (hstep : HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ) step (indBoxStepTy P M)) :
    HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ)
      (elimBoxTerm P M step) (.pi .one (.box P) M) := by
  have len : γ.length = Γ.length := by simpa only [scaleVec_length] using hasQTypeM_length hstep
  have hM' : HasZeroType (.box P :: .box P :: Γ) (rename (liftRen (· + 1)) M) (.univ l) :=
    hasQTypeM_weaken_under1 (W := .box P) hM
  have hw := hasQTypeM_weaken0 (W := .box P) hstep
  rw [rename_indBoxStepTy] at hw
  have hv : HasQTypeM σ (.box P :: Γ) (σ.toGrade :: zeroVec Γ.length) (.var 0) (.box P) :=
    HasQTypeM.var (i := 0) (A₀ := .box P) rfl HasQTypeM.box
  have hi := HasQTypeM.indBox (σ := σ) (Γ := .box P :: Γ) (γ_s := .zero :: γ) (congrArg Nat.succ len) hM'
    (by simpa only [scaleVec, Grade.mul_zero] using hw) hv
  rw [subst0_var0_rename_liftRen1] at hi
  apply HasQTypeM.lam HasQTypeM.box hM
  simpa only [scaleVec, Grade.mul_zero, addVec, Grade.zero_add, Grade.mul_one,
    ← len, ← scaleVec_length (Grade.mul σ.toGrade .omega) γ, addVec_zero] using hi

/-- Closed specialization with no captured resources. -/
theorem internal_displayed_induction (P : PolyDesc) {M step : Term} {l : Nat}
    (hM : HasZeroType [.box P] M (.univ l)) (hstep : HasQType [] [] step (indBoxStepTy P M)) :
    HasQType [] [] (elimBoxTerm P M step) (.pi .one (.box P) M) :=
  internal_displayed_induction_open P (σ := .one) (γ := []) hM hstep

/-- Open roll β-computation law for `elimBoxTerm`: works for arbitrary `M`, `step`, `v` in two
pure WHNF steps (`PureSteps`), yielding both operational `Steps` and definitional `Conv`. -/
theorem elimBox_roll_beta (P : PolyDesc) (M step v : Term) :
    PureSteps (.app .one (elimBoxTerm P M step) (.roll P v))
      (.app .one (.app .zero step v) (liftAllPoly P (.box P) M (elimBoxTerm P M step) v)) := by
  refine PureSteps.step PureStep.appBeta ?_
  have hsub : subst0 (.roll P v)
      (.indBox P (rename (liftRen (· + 1)) M) (rename (· + 1) step) (.var 0)) =
      .indBox P M step (.roll P v) := by
    dsimp only [subst0, psubst, consSub]
    rw [psubst_lift_cons_rename_one]
    exact congrArg (Term.indBox P M · (.roll P v)) (subst0_rename_one (.roll P v) step)
  rw [hsub]
  exact PureSteps.single PureStep.indBoxBeta

theorem elimBox_roll_steps (P : PolyDesc) (M step v : Term) :
    Steps (.app .one (elimBoxTerm P M step) (.roll P v))
      (.app .one (.app .zero step v) (liftAllPoly P (.box P) M (elimBoxTerm P M step) v)) :=
  pureSteps_to_steps (elimBox_roll_beta P M step v)

theorem elimBox_roll_conv (P : PolyDesc) (M step v : Term) :
    Conv (.app .one (elimBoxTerm P M step) (.roll P v))
      (.app .one (.app .zero step v) (liftAllPoly P (.box P) M (elimBoxTerm P M step) v)) :=
  pureSteps_to_conv (elimBox_roll_beta P M step v)

/-! ## 5. WHNF Canonicity & Direct `indBox` Large-Elimination Discrimination -/

/-- Weak-head normality and the linear identity on a box.
Every `.box P` is already a normal form (`¬ Step (.box P) t'`), requiring `0` unfolding steps in
definitional conversion, and `λ (x :^1 box polyUnit). x` typechecks immediately. -/
theorem box_is_whnf_and_unit_id_checks :
    (∀ (P : PolyDesc) (t' : Term), ¬ Step (.box P) t') ∧
    HasQType [] [] (.lam .one (.box polyUnit) (.var 0))
      (.pi .one (.box polyUnit) (.box polyUnit)) := by
  constructor
  · intro P t' h; cases h
  · exact HasQTypeM.lam HasQTypeM.box HasQTypeM.box
      (HasQTypeM.var (σ := .one) (Γ := [.box polyUnit]) (i := 0) (A₀ := .box polyUnit)
        rfl HasQTypeM.box)

/-- Displayed step for direct `indBox polyNat (.univ 0)` large elimination into `U₀`,
mapping the `zeroNat` summand to `.unitTy` and the `succNat` summand to `.empty`. -/
def directIndStep : Term :=
  let S := Term.sumTy .unitTy (.box polyNat)
  let L_all := Term.sigma .zero .unitTy
    (.sigma .zero
      (.eqTy S (.inl .unitTy (.box polyNat) (.var 0)) (.var 1))
      (.sigma .zero (.eqTy .unitTy .star (.var 1)) .unitTy))
  let R_all := Term.sigma .zero (.box polyNat)
    (.sigma .zero
      (.eqTy S (.inr .unitTy (.box polyNat) (.var 0)) (.var 1))
      (.univ 0))
  .lam .zero S
    (.lam .one (.sumTy L_all R_all)
      (.caseSum .one (.univ 0) (rename (· + 1) L_all) (rename (· + 1) R_all)
        (.var 0) .unitTy .empty))

/-- Direct `indBox` large-elimination motive over `x : box polyNat` into `U₀`. -/
def directBoxMotive : Term :=
  .indBox polyNat (.univ 0) directIndStep (.var 0)

/-- Closed proof term `directBoxZeroNeOne : Π (p :^ω Eq (box polyNat) (boxNatLit 0) (boxNatLit 1)), Empty`. -/
def directBoxZeroNeOne : Term :=
  .lam .omega (.eqTy (.box polyNat) (boxNatLit 0) (boxNatLit 1))
    (.eqElim (.box polyNat) directBoxMotive .star (boxNatLit 0) (boxNatLit 1) (.var 0))

/-- **Direct `indBox` Large-Elimination Discrimination (`direct_indBox_zero_ne_one`)**:
Proves `boxNatLit 0 ≠ boxNatLit 1` directly from `indBox polyNat (.univ 0)` + `eqElim`,
discharging the definitional motive reductions via kernel reflection (`conv_of_cdIter`). -/
theorem direct_indBox_zero_ne_one :
    HasQType [] [] directBoxZeroNeOne
      (.pi .omega (.eqTy (.box polyNat) (boxNatLit 0) (boxNatLit 1)) .empty) := by
  let EqB := Term.eqTy (.box polyNat) (boxNatLit 0) (boxNatLit 1)
  have hb0 : ∀ Δ, HasZeroType Δ (boxNatLit 0) (.box polyNat) := fun _ => HasQTypeM.natLit_typed 0
  have hb1 : ∀ Δ, HasZeroType Δ (boxNatLit 1) (.box polyNat) := fun _ => HasQTypeM.natLit_typed 1
  have hEqWf : HasZeroType [] EqB (.univ 0) := HasQTypeM.eqTy HasQTypeM.box (hb0 []) (hb1 [])
  let Δ := [Term.box polyNat, EqB]
  let S := Term.sumTy .unitTy (.box polyNat)
  have hSWf : ∀ Ξ, HasZeroType Ξ S (.univ 0) := fun _ => HasQTypeM.sumTy HasQTypeM.unitTy HasQTypeM.box
  have hv0_S : HasZeroType (S :: Δ) (.var 0) S :=
    HasQTypeM.var (σ := .zero) (Γ := S :: Δ) (i := 0) (A₀ := S) rfl (hSWf _)
  let AllTy := allPoly polyNat (.box polyNat) (.univ 0) (.var 0)
  have hAllWf : HasZeroType (S :: Δ) AllTy (.univ 1) :=
    allPoly_wf polyNat HasQTypeM.box (HasQTypeM.univ 0) hv0_S
  obtain ⟨_, _, hL_wf, hR_wf⟩ := sumTy_type_inv hAllWf
  have hv0_All : HasZeroType (AllTy :: S :: Δ) (.var 0) (rename (· + 1) AllTy) :=
    HasQTypeM.var (σ := .zero) (Γ := AllTy :: S :: Δ) (i := 0) (A₀ := AllTy) rfl
      (hasQTypeM_weaken0 hAllWf)
  have hcase := by
    have hc := HasQTypeM.caseSum (σ := .zero) (r := .one) (by decide)
      (hasQTypeM_weaken0 hL_wf) (hasQTypeM_weaken0 hR_wf)
      (HasQTypeM.univ 0) hv0_All HasQTypeM.unitTy HasQTypeM.emptyTy
    exact (by
      simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, addVec_zeroVec,
        subst0, psubst] using hc : HasZeroType (AllTy :: S :: Δ) _ (.univ 0))
  have hlam1 := HasQTypeM.lam (σ := .zero) (q := .one) hAllWf (HasQTypeM.univ 0) hcase
  have hstep : HasZeroType Δ directIndStep (indBoxStepTy polyNat (.univ 0)) :=
    HasQTypeM.lam (σ := .zero) (q := .zero) (hSWf Δ) (HasQTypeM.pi hAllWf (HasQTypeM.univ 0)) hlam1
  have hv0_Δ : HasZeroType Δ (.var 0) (.box polyNat) :=
    HasQTypeM.var (σ := .zero) (Γ := Δ) (i := 0) (A₀ := .box polyNat) rfl HasQTypeM.box
  have hC_dir : HasZeroType Δ directBoxMotive (.univ 0) := by
    have hi := HasQTypeM.indBox (σ := .zero) (γ_s := zeroVec Δ.length) rfl
      (HasQTypeM.univ 0) (by simpa [Mode.toGrade, Grade.mul, scaleVec_zero] using hstep) hv0_Δ
    simpa [HasZeroType, directBoxMotive, Mode.toGrade, Grade.mul, scaleVec_zero,
      addVec_zeroVec, subst0, psubst] using hi
  have hMot0 : Conv .unitTy (subst0 (boxNatLit 0) directBoxMotive) :=
    conv_of_cdIter (j := 0) (k := 6) rfl
  have hMot1 : Conv (subst0 (boxNatLit 1) directBoxMotive) .empty :=
    conv_of_cdIter (j := 6) (k := 0) rfl
  have hrefl : HasQType [EqB] [.zero] .star (subst0 (boxNatLit 0) directBoxMotive) :=
    HasQTypeM.conv HasQTypeM.star (qtt_type_subst_zero hC_dir (hb0 [EqB])) hMot0
  have hp : HasZeroType [EqB] (.var 0) EqB :=
    HasQTypeM.var (σ := .zero) (Γ := [EqB]) (i := 0) (A₀ := EqB) rfl (hasQTypeM_weaken0 hEqWf)
  have heqElim := HasQTypeM.eqElim HasQTypeM.box hC_dir hrefl (hb0 [EqB]) (hb1 [EqB]) hp
  have hbody : HasQType [EqB] [.omega]
      (.eqElim (.box polyNat) directBoxMotive .star (boxNatLit 0) (boxNatLit 1) (.var 0)) .empty :=
    HasQTypeM.subUsage (HasQTypeM.conv heqElim HasQTypeM.emptyTy hMot1)
      (SubUsage.cons Grade.SubGrade.zero_omega SubUsage.nil)
  exact HasQTypeM.lam hEqWf HasQTypeM.emptyTy hbody

/-! ## 6. Re-Exports from `DisplayedSelf.Core.DependentIsect` -/

export DisplayedSelf.Core.DependentIsect
  (SelfUnit selfStar SelfTrueBool selfTrue isect_zero_cost_erasure
   CNat cZero cSuccTm cNatMotiveTy cNatStepTy IndCNatFiber IndCNat
   indZero indSucc indCNat indSucc_base_steps indCNat_indZero_pureSteps indCNat_indSucc_pureSteps
   indCNat_indZero_steps
   indCNat_indSucc_steps indCNat_indSucc_conv indCNat_indSucc_indZero_conv
   indNatLit indToNat indCNat_toNat_all stump_isect_induction)

end DisplayedSelf.Core.FunctorialBox
