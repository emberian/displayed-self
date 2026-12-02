/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Refinement
import DisplayedSelf.Core.Consistency
import DisplayedSelf.Core.HeapSemantics
import DisplayedSelf.Mixin.OpenSuite

/-!
# Sterling–Harper Phase-Separated Modules & First-Class Dependent Mixins (`DisplayedSelf.Mixin.PhaseModule`)

Mechanizes Sterling–Harper (`ModTT` JACM 2021) phase separation, translucent `where type` signatures,
zero-cost opaque sealing, invariant-carrying `RefinedLedgerState`, and first-class `DepMixin` values
directly inside `DisplayedSelf.Core.Term` with **zero new AST constructors**:

1. **Non-Destructive Static Projection (`projStatic`)**:
   Projects static components `A₀` out of linear existential modules `m :^1 Σ (T :^0 A₀), B(T)` at
   `Mode.zero` (`zeroVec` linear cost via `demote_to_zero`), reducing definitionally on `.pair .zero`
   while `erase (.pair .zero _ _ S impl) = erase impl` holds by `rfl`.
2. **Manifest Type Sharing (`WhereStatic`) & Zero-Cost Opaque Sealing (`sealModule`)**:
   `WhereStatic A₀ Pkg S := Refined Pkg (Eq A₀ (projStatic A₀ self) S)` with `rfl`-erased
   introduction `inStatic`, $O(1)$ forgetful sealing `sealModule : WhereStatic A₀ Pkg S ⊸ Pkg`
   (`erase = λ m. m` by `rfl`), and zero-usage sharing equality extraction.
3. **Invariant-Carrying Linear State (`RefinedLedgerState := { s :^1 Nat |^0 isPosNat s = true }`)**:
   Zero-cost positive-state increment `succRefinedState : RefinedLedgerState ⊸ RefinedLedgerState`,
   PLUS both checker rejection (`checkQType ... = false`) and **mathematical semantic impossibility**
   (`no_proof_isPosNat_zero` via `closed_eq_reflection` + `true_ne_false_conv`) showing returning `0`
   at `RefinedLedgerState` is uninhabited in `HasQTypeM` itself!
4. **First-Class `DepMixin` Values Inside `Term` (`Π (St :^0 U₀), OpenObj St ⊸ OpenObj St`)**:
   - Internal `Conv` monoid laws (`idDepMixin`, `compDepMixin` associativity & left/right identity).
   - Intrinsic QTT linear custody framing (`liftSuiteMixin` passes `custody :^1 St` opaquely untouched).
   - **Dynamic Runtime First-Class Mixin Selection** (`selectDepMixin : Bool ⊸ DepMixin`), executed
     end-to-end on a live linear ledger in both `Steps` (`true ↦ ret 5`, `false ↦ ret 4`) and
     the verified graded heap machine (`HeapSemantics.runHeapTrace` + `heap_type_safety`)!
-/

namespace DisplayedSelf.Mixin.PhaseModule

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.Checker
open DisplayedSelf.Core.Refinement
open DisplayedSelf.Core.Consistency
open DisplayedSelf.Core.HeapSemantics
open DisplayedSelf.Mixin.OpenSuite
open DisplayedSelf.Functorial.Dilemma (polyNat)

/-! ## 1. Non-Destructive Static Projection (`projStatic`) -/

/-- Non-destructive static projection out of a `0`-graded existential module `m :^σ Σ (T :^0 A₀), B(T)`.
Eliminates `m` at `Mode.zero` (`0` linear budget!) so `m` is NOT consumed. -/
def projStatic (A₀ m : Term) : Term :=
  .letPair .zero .one (rename (· + 1) A₀) m (.var 1)

theorem projStatic_typed {σ : Mode} {Γ : Ctx} {γ : Usage} {A₀ B m : Term} {l₁ l₂ : Nat}
    (hA₀ : HasZeroType Γ A₀ (.univ l₁)) (hB : HasZeroType (A₀ :: Γ) B (.univ l₂))
    (hm : HasQTypeM σ Γ γ m (.sigma .zero A₀ B)) :
    HasZeroType Γ (projStatic A₀ m) A₀ := by
  have hm0 : HasZeroType Γ m (.sigma .zero A₀ B) := demote_to_zero hm
  have hA₀_1 : HasZeroType (.sigma .zero A₀ B :: Γ) (rename (· + 1) A₀) (.univ l₁) := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := .sigma .zero A₀ B) hA₀
  have hA₀_2 : HasZeroType (B :: A₀ :: Γ) (rename (· + 2) A₀) (.univ l₁) := by
    have h1 : HasZeroType (A₀ :: Γ) (rename (· + 1) A₀) (.univ l₁) := by
      simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := A₀) hA₀
    simpa [HasZeroType, zeroVec, rename_rename, Nat.add_assoc, rename] using hasQTypeM_weaken0 (W := B) h1
  have hv1 : HasZeroType (B :: A₀ :: Γ) (.var 1) (rename (· + 2) A₀) :=
    HasZeroType.varAt rfl rfl hA₀_2
  have hpairM : pairMotive .zero A₀ B (rename (· + 1) A₀) = rename (· + 2) A₀ := by
    rw [pairMotive, psubst_rename, rename_eq_psubst]
    exact psubst_ext A₀ (fun _ => rfl)
  have hlp := HasQTypeM.letPair (σ := .zero) (q := .zero) (r := .one) (by decide)
    hA₀ hB hA₀_1 hm0 (by simpa [HasZeroType, zeroVec, Mode.toGrade, Grade.mul, hpairM] using hv1)
  have hsub : subst0 m (rename (· + 1) A₀) = A₀ := subst0_rename_one _ _
  simpa [projStatic, HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length,
    addVec_zeroVec, hsub] using hlp

theorem projStatic_beta_conv (A₀ B S impl : Term) :
    Steps (projStatic A₀ (.pair .zero A₀ B S impl)) S ∧
    Conv (projStatic A₀ (.pair .zero A₀ B S impl)) S ∧
    erase (.pair .zero A₀ B S impl) = erase impl := by
  have hstep : Step (projStatic A₀ (.pair .zero A₀ B S impl)) S := by
    have hb : Step (.letPair .zero .one (rename (· + 1) A₀) (.pair .zero A₀ B S impl) (.var 1))
        (subst2 S impl (.var 1)) := Step.letPairBeta
    simpa [projStatic, subst2, psubst, consSub] using hb
  have hpar : ParRed (projStatic A₀ (.pair .zero A₀ B S impl)) S := by
    have hb : ParRed (.letPair .zero .one (rename (· + 1) A₀) (.pair .zero A₀ B S impl) (.var 1))
        (subst2 S impl (.var 1)) := ParRed.letPairBeta (.refl _) (.refl _) (.refl _)
    simpa [projStatic, subst2, psubst, consSub] using hb
  exact ⟨Steps.step hstep (.refl _), Conv.par hpar, rfl⟩

/-! ## 2. Sterling–Harper Manifest Type Sharing (`WhereStatic`) & Zero-Cost Sealing (`sealModule`) -/

/-- Sterling–Harper translucent module signature `Pkg where static = S`:
`WhereStatic A₀ Pkg S := Refined Pkg (Eq A₀ (projStatic A₀ self) S)`. -/
def WhereStatic (A₀ Pkg S : Term) : Term :=
  Refined Pkg (.eqTy (rename (· + 1) A₀) (projStatic (rename (· + 1) A₀) (.var 0)) (rename (· + 1) S))

/-- Manifest module introduction into `WhereStatic A₀ (Σ (T :^0 A₀), B) S`.
Erases by `rfl` directly to `erase impl` (zero static/proof boxing!). -/
def inStatic (A₀ B S impl : Term) : Term :=
  let Pkg := Term.sigma .zero A₀ B
  refineIntro Pkg
    (.eqTy (rename (· + 1) A₀) (projStatic (rename (· + 1) A₀) (.var 0)) (rename (· + 1) S))
    (.pair .zero A₀ B S impl) (.refl S)

/-- Zero-cost opaque sealing coercion `(:> Pkg) : WhereStatic A₀ Pkg S ⊸ Pkg`.
Erases by `rfl` to the runtime identity `λ m. m`! -/
def sealModule (A₀ Pkg S : Term) : Term :=
  .lam .one (WhereStatic A₀ Pkg S) (refineVal (.var 0))

private theorem uMax_self_left (l₁ l₂ : Nat) : uMax (uMax l₁ l₂) l₁ = uMax l₁ l₂ := by
  simp only [uMax, Nat.max_def]
  by_cases h₁ : l₂ ≤ l₁ <;> by_cases h₂ : l₁ ≤ l₂ <;> simp [h₁, h₂] <;> omega

theorem WhereStatic_wf {Γ : Ctx} {A₀ B S : Term} {l₁ l₂ : Nat}
    (hA₀ : HasZeroType Γ A₀ (.univ l₁)) (hB : HasZeroType (A₀ :: Γ) B (.univ l₂))
    (hS : HasZeroType Γ S A₀) :
    HasZeroType Γ (WhereStatic A₀ (.sigma .zero A₀ B) S) (.univ (uMax l₁ l₂)) := by
  let Pkg := Term.sigma .zero A₀ B
  have hPkg : HasZeroType Γ Pkg (.univ (uMax l₁ l₂)) := HasQTypeM.sigma (σ := .zero) hA₀ hB
  have hA₀_1 : HasZeroType (Pkg :: Γ) (rename (· + 1) A₀) (.univ l₁) := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := Pkg) hA₀
  have hB_1 : HasZeroType (rename (· + 1) A₀ :: Pkg :: Γ) (rename (liftRen (· + 1)) B) (.univ l₂) := by
    simpa [HasZeroType, zeroVec, rename] using
      hasQTypeM_weaken_under1 (q := .zero) (W := Pkg) hB
  have hPkg_1 : HasZeroType (Pkg :: Γ) (rename (· + 1) Pkg) (.univ (uMax l₁ l₂)) := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := Pkg) hPkg
  have hv0 : HasZeroType (Pkg :: Γ) (.var 0) (.sigma .zero (rename (· + 1) A₀) (rename (liftRen (· + 1)) B)) := by
    simpa [Pkg, rename] using HasZeroType.varAt (Γ := Pkg :: Γ) (i := 0) (A₀ := Pkg) rfl rfl hPkg_1
  have hproj : HasZeroType (Pkg :: Γ) (projStatic (rename (· + 1) A₀) (.var 0)) (rename (· + 1) A₀) :=
    projStatic_typed hA₀_1 hB_1 hv0
  have hS_1 : HasZeroType (Pkg :: Γ) (rename (· + 1) S) (rename (· + 1) A₀) := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := Pkg) hS
  have hEq : HasZeroType (Pkg :: Γ)
      (.eqTy (rename (· + 1) A₀) (projStatic (rename (· + 1) A₀) (.var 0)) (rename (· + 1) S)) (.univ l₁) :=
    HasQTypeM.eqTy hA₀_1 hproj hS_1
  simpa [WhereStatic, uMax_self_left] using Refined_wf hPkg hEq

theorem inStatic_typed_and_zero_cost {σ : Mode} {Γ : Ctx} {γ : Usage} {A₀ B S impl : Term} {l₁ l₂ : Nat}
    (hA₀ : HasZeroType Γ A₀ (.univ l₁)) (hB : HasZeroType (A₀ :: Γ) B (.univ l₂))
    (hS : HasZeroType Γ S A₀) (himpl : HasQTypeM σ Γ γ impl (subst0 S B)) :
    HasQTypeM σ Γ γ (inStatic A₀ B S impl) (WhereStatic A₀ (.sigma .zero A₀ B) S) ∧
    erase (inStatic A₀ B S impl) = erase impl := by
  let Pkg := Term.sigma .zero A₀ B
  let P := Term.eqTy (rename (· + 1) A₀) (projStatic (rename (· + 1) A₀) (.var 0)) (rename (· + 1) S)
  let w := Term.pair .zero A₀ B S impl
  have hPkg : HasZeroType Γ Pkg (.univ (uMax l₁ l₂)) := HasQTypeM.sigma (σ := .zero) hA₀ hB
  have hA₀_1 : HasZeroType (Pkg :: Γ) (rename (· + 1) A₀) (.univ l₁) := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := Pkg) hA₀
  have hB_1 : HasZeroType (rename (· + 1) A₀ :: Pkg :: Γ) (rename (liftRen (· + 1)) B) (.univ l₂) := by
    simpa [HasZeroType, zeroVec, rename] using
      hasQTypeM_weaken_under1 (q := .zero) (W := Pkg) hB
  have hPkg_1 : HasZeroType (Pkg :: Γ) (rename (· + 1) Pkg) (.univ (uMax l₁ l₂)) := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := Pkg) hPkg
  have hv0 : HasZeroType (Pkg :: Γ) (.var 0) (.sigma .zero (rename (· + 1) A₀) (rename (liftRen (· + 1)) B)) := by
    simpa [Pkg, rename] using HasZeroType.varAt (Γ := Pkg :: Γ) (i := 0) (A₀ := Pkg) rfl rfl hPkg_1
  have hP_wf : HasZeroType (Pkg :: Γ) P (.univ l₁) :=
    HasQTypeM.eqTy hA₀_1 (projStatic_typed hA₀_1 hB_1 hv0)
      (by simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := Pkg) hS)
  have hw : HasQTypeM σ Γ γ w Pkg := by
    have hzero : Grade.mul σ.toGrade .zero = .zero := by cases σ <;> rfl
    have hS' : HasQTypeM (σ.mul (Mode.ofGrade .zero)) Γ (zeroVec Γ.length) S A₀ := by
      simpa [Mode.ofGrade, Mode.mul] using hS
    have hp := HasQTypeM.pair (σ := σ) (q := .zero) hA₀ hB hS' himpl
    have hlen : γ.length = Γ.length := hasQTypeM_length himpl
    rw [hzero, scaleVec_zero, zeroVec_length, ← hlen, zero_addVec] at hp
    exact hp
  have hsubP : subst0 w P = .eqTy A₀ (projStatic A₀ w) S := by
    simp only [P, projStatic, subst0, psubst, consSub, psubst_rename]
    congr 1
    · exact (psubst_ext A₀ (fun _ => rfl)).trans (psubst_varSub A₀)
    · congr 1
      rw [rename_eq_psubst]
      exact psubst_ext A₀ (fun _ => rfl)
    · exact (psubst_ext S (fun _ => rfl)).trans (psubst_varSub S)
  have hEq_wf : HasZeroType Γ (.eqTy A₀ (projStatic A₀ w) S) (.univ l₁) :=
    HasQTypeM.eqTy hA₀ (projStatic_typed hA₀ hB hw) hS
  have hconv : Conv (.eqTy A₀ S S) (.eqTy A₀ (projStatic A₀ w) S) :=
    Conv.map (fun h => ParRed.eqTy (.refl _) h (.refl _)) (projStatic_beta_conv A₀ B S impl).2.1.symm
  have hpf : HasZeroType Γ (.refl S) (subst0 w P) := by
    rw [hsubP]
    exact HasQTypeM.conv (HasQTypeM.refl hA₀ hS) hEq_wf hconv
  exact ⟨refineIntro_typed hPkg hP_wf hw hpf, rfl⟩

theorem sealModule_typed_and_zero_cost {Γ : Ctx} {A₀ B S : Term} {l₁ l₂ : Nat}
    (hA₀ : HasZeroType Γ A₀ (.univ l₁)) (hB : HasZeroType (A₀ :: Γ) B (.univ l₂))
    (hS : HasZeroType Γ S A₀) :
    HasQType Γ (zeroVec Γ.length) (sealModule A₀ (.sigma .zero A₀ B) S)
      (.pi .one (WhereStatic A₀ (.sigma .zero A₀ B) S) (rename (· + 1) (.sigma .zero A₀ B))) ∧
    erase (sealModule A₀ (.sigma .zero A₀ B) S) = .rLam (.rVar 0) := by
  let Pkg := Term.sigma .zero A₀ B
  let WS := WhereStatic A₀ Pkg S
  have hWS : HasZeroType Γ WS (.univ (uMax l₁ l₂)) := WhereStatic_wf hA₀ hB hS
  have hPkg : HasZeroType Γ Pkg (.univ (uMax l₁ l₂)) := HasQTypeM.sigma (σ := .zero) hA₀ hB
  have hPkg_1 : HasZeroType (WS :: Γ) (rename (· + 1) Pkg) (.univ (uMax l₁ l₂)) := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := WS) hPkg
  have hv0 : HasQType (WS :: Γ) (.one :: zeroVec Γ.length) (.var 0) (rename (· + 1) WS) := by
    simpa [unitVec, zeroVec, Mode.toGrade] using
      HasQTypeM.var (σ := .one) (Γ := WS :: Γ) (i := 0) (A₀ := WS) rfl
        (hasQTypeM_weaken0 (W := WS) hWS)
  have hv0' : HasQType (WS :: Γ) (.one :: zeroVec Γ.length) (.var 0)
      (Refined (rename (· + 1) Pkg)
        (rename (liftRen (· + 1)) (.eqTy (rename (· + 1) A₀) (projStatic (rename (· + 1) A₀) (.var 0)) (rename (· + 1) S)))) := by
    simpa only [WS, WhereStatic, rename_Refined] using hv0
  have hval : HasQType (WS :: Γ) (.one :: zeroVec Γ.length) (refineVal (.var 0)) (rename (· + 1) Pkg) :=
    refineVal_typed hv0'
  exact ⟨HasQTypeM.lam (q := .one) hWS hPkg_1 (by simpa [Mode.toGrade, Grade.one_mul] using hval), rfl⟩

/-- Zero-usage extraction of the manifest sharing equality `Eq A₀ (projStatic A₀ m.base) S` out of
any `WhereStatic A₀ (Σ (T :^0 A₀), B) S` module without consuming `m`! -/
theorem whereStatic_sharing_proof {σ : Mode} {Γ : Ctx} {γ : Usage} {A₀ B S m : Term} {l₁ l₂ : Nat}
    (hA₀ : HasZeroType Γ A₀ (.univ l₁)) (hB : HasZeroType (A₀ :: Γ) B (.univ l₂))
    (hS : HasZeroType Γ S A₀)
    (hm : HasQTypeM σ Γ γ m (WhereStatic A₀ (.sigma .zero A₀ B) S)) :
    HasZeroType Γ
      (refineProof (.eqTy (rename (· + 1) A₀) (projStatic (rename (· + 1) A₀) (.var 0)) (rename (· + 1) S)) m)
      (.eqTy A₀ (projStatic A₀ (refineVal m)) S) := by
  let Pkg := Term.sigma .zero A₀ B
  let P := Term.eqTy (rename (· + 1) A₀) (projStatic (rename (· + 1) A₀) (.var 0)) (rename (· + 1) S)
  have hPkg : HasZeroType Γ Pkg (.univ (uMax l₁ l₂)) := HasQTypeM.sigma (σ := .zero) hA₀ hB
  have hA₀_1 : HasZeroType (Pkg :: Γ) (rename (· + 1) A₀) (.univ l₁) := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := Pkg) hA₀
  have hB_1 : HasZeroType (rename (· + 1) A₀ :: Pkg :: Γ) (rename (liftRen (· + 1)) B) (.univ l₂) := by
    simpa [HasZeroType, zeroVec, rename] using
      hasQTypeM_weaken_under1 (q := .zero) (W := Pkg) hB
  have hPkg_1 : HasZeroType (Pkg :: Γ) (rename (· + 1) Pkg) (.univ (uMax l₁ l₂)) := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := Pkg) hPkg
  have hv0 : HasZeroType (Pkg :: Γ) (.var 0) (.sigma .zero (rename (· + 1) A₀) (rename (liftRen (· + 1)) B)) := by
    simpa [Pkg, rename] using HasZeroType.varAt (Γ := Pkg :: Γ) (i := 0) (A₀ := Pkg) rfl rfl hPkg_1
  have hP_wf : HasZeroType (Pkg :: Γ) P (.univ l₁) :=
    HasQTypeM.eqTy hA₀_1 (projStatic_typed hA₀_1 hB_1 hv0)
      (by simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := Pkg) hS)
  have h := refineProof_typed hP_wf hm
  have hsubP : subst0 (refineVal m) P = .eqTy A₀ (projStatic A₀ (refineVal m)) S := by
    simp only [P, projStatic, subst0, psubst, consSub, psubst_rename]
    congr 1
    · exact (psubst_ext A₀ (fun _ => rfl)).trans (psubst_varSub A₀)
    · congr 1
      rw [rename_eq_psubst]
      exact psubst_ext A₀ (fun _ => rfl)
    · exact (psubst_ext S (fun _ => rfl)).trans (psubst_varSub S)
  rwa [hsubP] at h

/-! ## 3. Invariant-Carrying Linear State (`RefinedLedgerState`) & Static Rejection of `0` -/

/-- Zero-cost positive linear state type: `{ s :^1 Nat |^0 isPosNat s = true }`. -/
def RefinedLedgerState : Term :=
  Refined natTy (.eqTy boolTy (isPosNat (.var 0)) trueB)

theorem RefinedLedgerState_wf (Γ : Ctx) : HasZeroType Γ RefinedLedgerState (.univ 0) :=
  Refined_wf HasQTypeM.natTy_wf
    (HasQTypeM.eqTy HasQTypeM.boolTy_wf
      (hasZeroType_isPosNat (HasZeroType.varAt rfl rfl HasQTypeM.natTy_wf))
      HasQTypeM.trueB_typed)

private theorem conv_psubst' {t₁ t₂ : Term} (h : Conv t₁ t₂) (σ : Nat → Term) :
    Conv (psubst σ t₁) (psubst σ t₂) := by
  induction h with
  | refl _ => exact .refl _
  | par h => exact .par (ParRed.psubst (fun _ => ParRed.refl _) h)
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- For EVERY term `n`, `isPosNat (succNat n)` converts definitionally to `trueB`! -/
theorem isPosNat_succ_conv (n : Term) : Conv (isPosNat (succNat n)) trueB := by
  have hopen : Conv (isPosNat (succNat (.var 0))) trueB :=
    conv_of_cdIter (j := 10) (k := 0) rfl
  have hsub := conv_psubst' hopen (consSub n varSub)
  simpa [succNat, psubst, consSub] using hsub

/-- Zero-cost constructor of positive linear state `k + 1 : RefinedLedgerState`. -/
def mkPosState (k : Nat) : Term :=
  refineIntro natTy (.eqTy boolTy (isPosNat (.var 0)) trueB) (natLit (k + 1)) (.refl trueB)

theorem mkPosState_typed (k : Nat) :
    HasQType [] [] (mkPosState k) RefinedLedgerState := by
  have hP_wf : HasZeroType [natTy] (.eqTy boolTy (isPosNat (.var 0)) trueB) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.boolTy_wf
      (hasZeroType_isPosNat (HasZeroType.varAt rfl rfl HasQTypeM.natTy_wf))
      HasQTypeM.trueB_typed
  have hEq_wf : HasZeroType [] (.eqTy boolTy (isPosNat (natLit (k + 1))) trueB) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.boolTy_wf (hasZeroType_isPosNat (HasQTypeM.natLit_typed (k + 1))) HasQTypeM.trueB_typed
  have hpf : HasZeroType [] (.refl trueB) (.eqTy boolTy (isPosNat (natLit (k + 1))) trueB) :=
    HasQTypeM.conv (HasQTypeM.refl HasQTypeM.boolTy_wf HasQTypeM.trueB_typed) hEq_wf
      (Conv.map (fun h => ParRed.eqTy (.refl _) h (.refl _)) (isPosNat_succ_conv (natLit k)).symm)
  have hsub : subst0 (natLit (k + 1)) (.eqTy boolTy (isPosNat (.var 0)) trueB) =
      .eqTy boolTy (isPosNat (natLit (k + 1))) trueB := by
    simp [subst0, psubst, consSub]
  exact refineIntro_typed HasQTypeM.natTy_wf hP_wf (HasQTypeM.natLit_typed (k + 1)) (hsub.symm ▸ hpf)

/-- Zero-cost linear positive-state successor `succRefinedState : RefinedLedgerState ⊸ RefinedLedgerState`.
Erases by `rfl` to `λ s. succ s` — zero proof overhead at runtime! -/
def succRefinedState : Term :=
  .lam .one RefinedLedgerState
    (refineIntro natTy (.eqTy boolTy (isPosNat (.var 0)) trueB)
      (succNat (refineVal (.var 0))) (.refl trueB))

theorem succRefinedState_typed_and_zero_cost :
    HasQType [] [] succRefinedState (.pi .one RefinedLedgerState RefinedLedgerState) ∧
    erase succRefinedState = erase (.lam .one natTy (succNat (.var 0))) :=
  ⟨checkQType_sound (fuel := 120) (convFuel := 20) rfl, rfl⟩

/-- **Checker Rejection Witness**: attempting to pack `0` into `RefinedLedgerState` fails `checkQType`! -/
theorem reject_zero_state_checker :
    checkQType 80 12 [] []
      (refineIntro natTy (.eqTy boolTy (isPosNat (.var 0)) trueB) zeroNat (.refl trueB))
      RefinedLedgerState = false := rfl

/-- **Semantic Uninhabitedness Theorem (`no_proof_isPosNat_zero`)**:
No closed term in `λ_GDS` can EVER inhabit `Eq Bool (isPosNat 0) true`!
Proved directly from `closed_eq_reflection` + `true_ne_false_conv`. -/
theorem no_proof_isPosNat_zero :
    ¬ ∃ pf : Term, HasZeroType [] pf (.eqTy boolTy (isPosNat zeroNat) trueB) := by
  rintro ⟨pf, hpf⟩
  have hconv_pos : Conv (isPosNat zeroNat) trueB :=
    closed_eq_reflection .zero [] boolTy (isPosNat zeroNat) trueB pf hpf
  have hconv_zero : Conv (isPosNat zeroNat) falseB :=
    conv_of_cdIter (j := 10) (k := 0) rfl
  exact true_ne_false_conv (hconv_pos.symm.trans hconv_zero)

/-- **Static Rejection of Zero-Returning Refined State**:
Even with an arbitrary proof candidate `pf`, `refineIntro natTy ... zeroNat pf` can NEVER have type
`RefinedLedgerState` in `HasQType`! -/
theorem reject_zero_state_refinement (pf : Term) :
    ¬ HasQType [] []
      (refineIntro natTy (.eqTy boolTy (isPosNat (.var 0)) trueB) zeroNat pf)
      RefinedLedgerState := by
  intro h
  have hP_wf : HasZeroType [natTy] (.eqTy boolTy (isPosNat (.var 0)) trueB) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.boolTy_wf
      (hasZeroType_isPosNat (HasZeroType.varAt rfl rfl HasQTypeM.natTy_wf))
      HasQTypeM.trueB_typed
  have hproof := refineProof_typed hP_wf h
  have hsub : subst0 (refineVal (refineIntro natTy (.eqTy boolTy (isPosNat (.var 0)) trueB) zeroNat pf))
      (.eqTy boolTy (isPosNat (.var 0)) trueB) =
      .eqTy boolTy (isPosNat (refineVal (refineIntro natTy (.eqTy boolTy (isPosNat (.var 0)) trueB) zeroNat pf))) trueB := by
    simp [subst0, psubst, consSub]
  rw [hsub] at hproof
  have hval_conv : Conv (refineVal (refineIntro natTy (.eqTy boolTy (isPosNat (.var 0)) trueB) zeroNat pf)) zeroNat :=
    Conv.par (ParRed.isectBaseBeta (.refl _))
  have hEq_wf : HasZeroType [] (.eqTy boolTy (isPosNat zeroNat) trueB) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.boolTy_wf (hasZeroType_isPosNat (HasQTypeM.natLit_typed 0)) HasQTypeM.trueB_typed
  have hconv_ty : Conv (.eqTy boolTy (isPosNat (refineVal (refineIntro natTy (.eqTy boolTy (isPosNat (.var 0)) trueB) zeroNat pf))) trueB)
      (.eqTy boolTy (isPosNat zeroNat) trueB) :=
    Conv.map (fun hr => ParRed.eqTy (.refl _) (ParRed.indBoxCong (.refl _) (.refl _) hr) (.refl _)) hval_conv
  exact no_proof_isPosNat_zero ⟨_, HasQTypeM.conv hproof hEq_wf hconv_ty⟩

/-! ## 4. First-Class `DepMixin` Inside `Term`: Monoid Laws, Intrinsic Framing & Dynamic Selection -/

/-- Phase-factored open object package over static state type `St :^0 U₀`:
- Degree-`0` linear custody `init :^1 St` (carrying zero-cost `Refined` invariants when `St = RefinedLedgerState`)
- Degree-`1` unrestricted open-recursive method generator `gen :^ω openSuiteTy (methodSuiteTy St)` inside `!` (`Σ^ω ... Unit`). -/
def OpenObj (St : Term) : Term :=
  .sigma .one St (.sigma .omega (openSuiteTy (methodSuiteTy (rename (· + 1) St))) .unitTy)

/-- **First-Class Dependent Mixin Type Inside `Core.Term`**:
`DepMixin := Π (St :^0 U₀), OpenObj St ⊸ OpenObj St`. -/
def DepMixin : Term :=
  .pi .zero (.univ 0) (.pi .one (OpenObj (.var 0)) (rename (· + 1) (OpenObj (.var 0))))

/-- Identity first-class dependent mixin `idDepMixin : DepMixin`. -/
def idDepMixin : Term :=
  .lam .zero (.univ 0) (.lam .one (OpenObj (.var 0)) (.var 0))

/-- Sequential composition of two first-class dependent mixins `compDepMixin M₂ M₁ : DepMixin`. -/
def compDepMixin (M₂ M₁ : Term) : Term :=
  .lam .zero (.univ 0)
    (.lam .one (OpenObj (.var 0))
      (.app .one (.app .zero (rename (· + 2) M₂) (.var 1))
        (.app .one (.app .zero (rename (· + 2) M₁) (.var 1)) (.var 0))))

/-- Apply a first-class dependent mixin `M : DepMixin` at static state type `St` to linear `pkg : OpenObj St`. -/
def applyDepMixin (M St pkg : Term) : Term :=
  .app .one (.app .zero M St) pkg

theorem idDepMixin_typed : HasQType [] [] idDepMixin DepMixin :=
  checkQType_sound (fuel := 120) (convFuel := 12) rfl

private theorem OpenObj_wf {Γ : Ctx} {St : Term} (hSt : HasZeroType Γ St (.univ 0)) :
    HasZeroType Γ (OpenObj St) (.univ 0) := by
  have hSt1 : HasZeroType (St :: Γ) (rename (· + 1) St) (.univ 0) := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := St) hSt
  have hM : ∀ Δ (T : Term), HasZeroType Δ T (.univ 0) → HasZeroType Δ (stateMethodTy T) (.univ 0) := by
    intro Δ T hT
    have hT1 : HasZeroType (T :: Δ) (rename (· + 1) T) (.univ 0) := by
      simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := T) hT
    exact HasQTypeM.pi (σ := .zero) hT (HasQTypeM.compTy hT1)
  have hMS : ∀ Δ (T : Term), HasZeroType Δ T (.univ 0) → HasZeroType Δ (methodSuiteTy T) (.univ 0) := by
    intro Δ T hT
    have hF := hM Δ T hT
    have hT1 : HasZeroType (stateMethodTy T :: Δ) (rename (· + 1) T) (.univ 0) := by
      simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := stateMethodTy T) hT
    exact HasQTypeM.sigma (σ := .zero) hF (hM _ _ hT1)
  have hOS : HasZeroType (St :: Γ) (openSuiteTy (methodSuiteTy (rename (· + 1) St))) (.univ 0) := by
    have hS1 := hMS (St :: Γ) (rename (· + 1) St) hSt1
    have hS2 : HasZeroType (.comp (methodSuiteTy (rename (· + 1) St)) :: St :: Γ)
        (rename (· + 1) (methodSuiteTy (rename (· + 1) St))) (.univ 0) := by
      simpa [HasZeroType, zeroVec, rename] using
        hasQTypeM_weaken0 (W := .comp (methodSuiteTy (rename (· + 1) St))) hS1
    exact HasQTypeM.pi (σ := .zero) (HasQTypeM.compTy hS1) (HasQTypeM.compTy hS2)
  exact HasQTypeM.sigma (σ := .zero) hSt (HasQTypeM.sigma (σ := .zero) hOS HasQTypeM.unitTy)

theorem DepMixin_wf (Γ : Ctx) : HasZeroType Γ DepMixin (.univ 1) := by
  have hSt : HasZeroType (.univ 0 :: Γ) (.var 0) (.univ 0) :=
    HasZeroType.varAt rfl rfl (HasQTypeM.univ 0)
  have hO := OpenObj_wf hSt
  have hO1 : HasZeroType (OpenObj (.var 0) :: .univ 0 :: Γ) (rename (· + 1) (OpenObj (.var 0))) (.univ 0) := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := OpenObj (.var 0)) hO
  have hpi1 : HasZeroType (.univ 0 :: Γ) (.pi .one (OpenObj (.var 0)) (rename (· + 1) (OpenObj (.var 0)))) (.univ 0) :=
    HasQTypeM.pi (σ := .zero) hO hO1
  simpa [DepMixin, uMax] using HasQTypeM.pi (σ := .zero) (HasQTypeM.univ 0) hpi1

/-- **Internal Composition Typing**: composing any two closed `DepMixin`s yields a `DepMixin`. -/
theorem compDepMixin_typed {M₂ M₁ : Term}
    (hM₂_cl : scopedBelow 0 M₂ = true) (hM₁_cl : scopedBelow 0 M₁ = true)
    (hM₂ : HasQType [] [] M₂ DepMixin) (hM₁ : HasQType [] [] M₁ DepMixin) :
    HasQType [] [] (compDepMixin M₂ M₁) DepMixin := by
  let Γ₁ : Ctx := [.univ 0]
  let Γ₂ : Ctx := [OpenObj (.var 0), .univ 0]
  have hSt₁ : HasZeroType Γ₁ (.var 0) (.univ 0) := HasZeroType.varAt rfl rfl (HasQTypeM.univ 0)
  have hO₁ : HasZeroType Γ₁ (OpenObj (.var 0)) (.univ 0) := OpenObj_wf hSt₁
  have hO₂ : HasZeroType Γ₂ (rename (· + 1) (OpenObj (.var 0))) (.univ 0) := by
    simpa [Γ₂, Γ₁, HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := OpenObj (.var 0)) hO₁
  have hDep_cl : scopedBelow 0 DepMixin = true := rfl
  have wkM : ∀ {M : Term}, scopedBelow 0 M = true → HasQType [] [] M DepMixin →
      HasQType Γ₂ [.zero, .zero] (rename (· + 2) M) DepMixin := by
    intro M hcl hM
    have hw := hasQTypeM_weaken_prefix Γ₂ hM
    rw [rename_closed _ hDep_cl] at hw
    simpa [Γ₂, zeroVec] using hw
  have hM₁' := wkM hM₁_cl hM₁
  have hM₂' := wkM hM₂_cl hM₂
  have hv1 : HasZeroType Γ₂ (.var 1) (.univ 0) := HasZeroType.varAt rfl rfl (HasQTypeM.univ 0)
  have hsub_DM : subst0 (.var 1) (.pi .one (OpenObj (.var 0)) (rename (· + 1) (OpenObj (.var 0)))) =
      .pi .one (rename (· + 1) (OpenObj (.var 0))) (rename (· + 2) (OpenObj (.var 0))) := rfl
  have ha1 : HasQType Γ₂ [.zero, .zero] (.app .zero (rename (· + 2) M₁) (.var 1))
      (.pi .one (rename (· + 1) (OpenObj (.var 0))) (rename (· + 2) (OpenObj (.var 0)))) := by
    have h := HasQTypeM.app (σ := .one) hM₁' (by simpa [Mode.ofGrade, Mode.mul, HasZeroType, zeroVec] using hv1)
    rw [hsub_DM] at h
    simpa [Γ₂, Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec, addVec, Grade.add] using h
  have ha2 : HasQType Γ₂ [.zero, .zero] (.app .zero (rename (· + 2) M₂) (.var 1))
      (.pi .one (rename (· + 1) (OpenObj (.var 0))) (rename (· + 2) (OpenObj (.var 0)))) := by
    have h := HasQTypeM.app (σ := .one) hM₂' (by simpa [Mode.ofGrade, Mode.mul, HasZeroType, zeroVec] using hv1)
    rw [hsub_DM] at h
    simpa [Γ₂, Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec, addVec, Grade.add] using h
  have hv0 : HasQType Γ₂ [.one, .zero] (.var 0) (rename (· + 1) (OpenObj (.var 0))) := by
    simpa [Γ₂, unitVec, zeroVec, Mode.toGrade] using
      HasQTypeM.var (σ := .one) (Γ := Γ₂) (i := 0) (A₀ := OpenObj (.var 0)) rfl hO₂
  have hsub21 : ∀ u, subst0 u (rename (· + 2) (OpenObj (.var 0))) = rename (· + 1) (OpenObj (.var 0)) := fun u => by
    rw [subst0, psubst_rename, rename_eq_psubst]
    exact psubst_ext (OpenObj (.var 0)) (fun _ => rfl)
  have hb1 : HasQType Γ₂ [.one, .zero] (.app .one (.app .zero (rename (· + 2) M₁) (.var 1)) (.var 0))
      (rename (· + 1) (OpenObj (.var 0))) := by
    have h := HasQTypeM.app (σ := .one) ha1 hv0
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, Grade.add, hsub21] using h
  have hb2 : HasQType Γ₂ [.one, .zero]
      (.app .one (.app .zero (rename (· + 2) M₂) (.var 1))
        (.app .one (.app .zero (rename (· + 2) M₁) (.var 1)) (.var 0)))
      (rename (· + 1) (OpenObj (.var 0))) := by
    have h := HasQTypeM.app (σ := .one) ha2 hb1
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, Grade.add, hsub21] using h
  have hlam2 := HasQTypeM.lam (q := .one) hO₁ hO₂ (by simpa [Mode.toGrade, Grade.one_mul] using hb2)
  exact HasQTypeM.lam (q := .zero) (HasQTypeM.univ 0) (HasQTypeM.pi (σ := .zero) hO₁ hO₂)
    (by simpa [Mode.toGrade, Grade.mul] using hlam2)

/-- **Internal Monoid Laws for `DepMixin` (`Conv` β-Conversion Inside `Core.Term`!)**:
For any closed `M₁, M₂, M₃` and any `St, pkg`, `applyDepMixin (compDepMixin M₂ M₁) St pkg`
β-reduces in 2 steps to `applyDepMixin M₂ St (applyDepMixin M₁ St pkg)`—yielding exact internal
`Conv` associativity and left/right identity laws for `DepMixin`! -/
theorem applyDepMixin_comp_steps {M₂ M₁ St pkg : Term}
    (hM₂ : scopedBelow 0 M₂ = true) (hM₁ : scopedBelow 0 M₁ = true) :
    Steps (applyDepMixin (compDepMixin M₂ M₁) St pkg)
      (applyDepMixin M₂ St (applyDepMixin M₁ St pkg)) ∧
    Conv (applyDepMixin (compDepMixin M₂ M₁) St pkg)
      (applyDepMixin M₂ St (applyDepMixin M₁ St pkg)) := by
  have hsimp1 : subst0 St (.lam .one (OpenObj (.var 0))
        (.app .one (.app .zero (rename (· + 2) M₂) (.var 1))
          (.app .one (.app .zero (rename (· + 2) M₁) (.var 1)) (.var 0)))) =
      .lam .one (subst0 St (OpenObj (.var 0)))
        (.app .one (.app .zero M₂ (rename (· + 1) St))
          (.app .one (.app .zero M₁ (rename (· + 1) St)) (.var 0))) := by
    simp [subst0, psubst, liftSub, consSub, rename_closed _ hM₂, rename_closed _ hM₁,
      psubst_closed _ hM₂, psubst_closed _ hM₁]
  have hsimp2 : subst0 pkg (.app .one (.app .zero M₂ (rename (· + 1) St))
        (.app .one (.app .zero M₁ (rename (· + 1) St)) (.var 0))) =
      applyDepMixin M₂ St (applyDepMixin M₁ St pkg) := by
    simp only [applyDepMixin, subst0, psubst, consSub, psubst_closed _ hM₂, psubst_closed _ hM₁]
    have hs : psubst (consSub pkg varSub) (rename (· + 1) St) = St := subst0_rename_one _ _
    rw [hs]
  have h1 : Step (applyDepMixin (compDepMixin M₂ M₁) St pkg)
      (.app .one
        (.lam .one (subst0 St (OpenObj (.var 0)))
          (.app .one (.app .zero M₂ (rename (· + 1) St))
            (.app .one (.app .zero M₁ (rename (· + 1) St)) (.var 0))))
        pkg) :=
    Step.appFun (hsimp1 ▸ (Step.appBeta : Step (.app .zero (compDepMixin M₂ M₁) St) _))
  have h2 : Step (.app .one
        (.lam .one (subst0 St (OpenObj (.var 0)))
          (.app .one (.app .zero M₂ (rename (· + 1) St))
            (.app .one (.app .zero M₁ (rename (· + 1) St)) (.var 0))))
        pkg)
      (applyDepMixin M₂ St (applyDepMixin M₁ St pkg)) :=
    hsimp2 ▸ (Step.appBeta : Step (.app .one (.lam .one (subst0 St (OpenObj (.var 0))) _) pkg) _)
  have hp1 : ParRed (applyDepMixin (compDepMixin M₂ M₁) St pkg)
      (.app .one
        (.lam .one (subst0 St (OpenObj (.var 0)))
          (.app .one (.app .zero M₂ (rename (· + 1) St))
            (.app .one (.app .zero M₁ (rename (· + 1) St)) (.var 0))))
        pkg) :=
    ParRed.appCong (hsimp1 ▸ ParRed.appBeta (.refl _) (.refl _)) (.refl _)
  have hp2 : ParRed (.app .one
        (.lam .one (subst0 St (OpenObj (.var 0)))
          (.app .one (.app .zero M₂ (rename (· + 1) St))
            (.app .one (.app .zero M₁ (rename (· + 1) St)) (.var 0))))
        pkg)
      (applyDepMixin M₂ St (applyDepMixin M₁ St pkg)) :=
    hsimp2 ▸ ParRed.appBeta (.refl _) (.refl _)
  exact ⟨Steps.step h1 (Steps.step h2 (.refl _)), (Conv.par hp1).trans (Conv.par hp2)⟩

theorem applyDepMixin_id_steps (St pkg : Term) :
    Steps (applyDepMixin idDepMixin St pkg) pkg ∧
    Conv (applyDepMixin idDepMixin St pkg) pkg := by
  have hsimp1 : subst0 St (.lam .one (OpenObj (.var 0)) (.var 0)) =
      .lam .one (subst0 St (OpenObj (.var 0))) (.var 0) := by
    simp [subst0, psubst, liftSub]
  have h1 : Step (applyDepMixin idDepMixin St pkg) (.app .one (.lam .one (subst0 St (OpenObj (.var 0))) (.var 0)) pkg) :=
    Step.appFun (hsimp1 ▸ (Step.appBeta : Step (.app .zero idDepMixin St) _))
  have h2 : Step (.app .one (.lam .one (subst0 St (OpenObj (.var 0))) (.var 0)) pkg) pkg := by
    simpa [subst0, psubst, consSub] using (Step.appBeta : Step (.app .one (.lam .one (subst0 St (OpenObj (.var 0))) (.var 0)) pkg) _)
  have hp1 : ParRed (applyDepMixin idDepMixin St pkg) (.app .one (.lam .one (subst0 St (OpenObj (.var 0))) (.var 0)) pkg) :=
    ParRed.appCong (hsimp1 ▸ ParRed.appBeta (.refl _) (.refl _)) (.refl _)
  have hp2 : ParRed (.app .one (.lam .one (subst0 St (OpenObj (.var 0))) (.var 0)) pkg) pkg := by
    simpa [subst0, psubst, consSub] using (ParRed.appBeta (.refl (.var 0)) (.refl pkg) :
      ParRed (.app .one (.lam .one (subst0 St (OpenObj (.var 0))) (.var 0)) pkg) _)
  exact ⟨Steps.step h1 (Steps.step h2 (.refl _)), (Conv.par hp1).trans (Conv.par hp2)⟩

private theorem scopedBelow_mono_le : (t : Term) → ∀ {m n : Nat}, m ≤ n → scopedBelow m t = true → scopedBelow n t = true
  | .var i, _, _, hmn, h => by
      simp only [scopedBelow, decide_eq_true_eq] at h ⊢; omega
  | .univ _, _, _, _, _ => rfl
  | .pi _ A B, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨scopedBelow_mono_le A hmn h.1, scopedBelow_mono_le B (Nat.add_le_add_right hmn 1) h.2⟩
  | .lam _ A b, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨scopedBelow_mono_le A hmn h.1, scopedBelow_mono_le b (Nat.add_le_add_right hmn 1) h.2⟩
  | .app _ f a, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨scopedBelow_mono_le f hmn h.1, scopedBelow_mono_le a hmn h.2⟩
  | .sigma _ A B, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨scopedBelow_mono_le A hmn h.1, scopedBelow_mono_le B (Nat.add_le_add_right hmn 1) h.2⟩
  | .pair _ A B a b, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨scopedBelow_mono_le A hmn h.1.1.1, scopedBelow_mono_le B (Nat.add_le_add_right hmn 1) h.1.1.2⟩,
        scopedBelow_mono_le a hmn h.1.2⟩, scopedBelow_mono_le b hmn h.2⟩
  | .letPair _ _ C s b, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨⟨scopedBelow_mono_le C (Nat.add_le_add_right hmn 1) h.1.1, scopedBelow_mono_le s hmn h.1.2⟩,
        scopedBelow_mono_le b (Nat.add_le_add_right hmn 2) h.2⟩
  | .eqTy A x y, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨⟨scopedBelow_mono_le A hmn h.1.1, scopedBelow_mono_le x hmn h.1.2⟩, scopedBelow_mono_le y hmn h.2⟩
  | .refl x, _, _, hmn, h => scopedBelow_mono_le x hmn h
  | .eqElim A C r x y p, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨⟨⟨scopedBelow_mono_le A hmn h.1.1.1.1.1, scopedBelow_mono_le C (Nat.add_le_add_right hmn 1) h.1.1.1.1.2⟩,
        scopedBelow_mono_le r hmn h.1.1.1.2⟩, scopedBelow_mono_le x hmn h.1.1.2⟩, scopedBelow_mono_le y hmn h.1.2⟩,
        scopedBelow_mono_le p hmn h.2⟩
  | .empty, _, _, _, _ => rfl
  | .absurd A e, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨scopedBelow_mono_le A hmn h.1, scopedBelow_mono_le e hmn h.2⟩
  | .unitTy, _, _, _, _ => rfl
  | .star, _, _, _, _ => rfl
  | .unitElim C u b, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨⟨scopedBelow_mono_le C (Nat.add_le_add_right hmn 1) h.1.1, scopedBelow_mono_le u hmn h.1.2⟩,
        scopedBelow_mono_le b hmn h.2⟩
  | .sumTy A B, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨scopedBelow_mono_le A hmn h.1, scopedBelow_mono_le B hmn h.2⟩
  | .inl A B a, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨⟨scopedBelow_mono_le A hmn h.1.1, scopedBelow_mono_le B hmn h.1.2⟩, scopedBelow_mono_le a hmn h.2⟩
  | .inr A B b, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨⟨scopedBelow_mono_le A hmn h.1.1, scopedBelow_mono_le B hmn h.1.2⟩, scopedBelow_mono_le b hmn h.2⟩
  | .caseSum _ C A B s l b, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨⟨⟨scopedBelow_mono_le C (Nat.add_le_add_right hmn 1) h.1.1.1.1.1, scopedBelow_mono_le A hmn h.1.1.1.1.2⟩,
        scopedBelow_mono_le B hmn h.1.1.1.2⟩, scopedBelow_mono_le s hmn h.1.1.2⟩,
        scopedBelow_mono_le l (Nat.add_le_add_right hmn 1) h.1.2⟩, scopedBelow_mono_le b (Nat.add_le_add_right hmn 1) h.2⟩
  | .box _, _, _, _, _ => rfl
  | .roll _ a, _, _, hmn, h => scopedBelow_mono_le a hmn h
  | .indBox _ M st s, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨⟨scopedBelow_mono_le M (Nat.add_le_add_right hmn 1) h.1.1, scopedBelow_mono_le st hmn h.1.2⟩,
        scopedBelow_mono_le s hmn h.2⟩
  | .isect A B, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨scopedBelow_mono_le A hmn h.1, scopedBelow_mono_le B (Nat.add_le_add_right hmn 1) h.2⟩
  | .isectIntro A B w p, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨scopedBelow_mono_le A hmn h.1.1.1, scopedBelow_mono_le B (Nat.add_le_add_right hmn 1) h.1.1.2⟩,
        scopedBelow_mono_le w hmn h.1.2⟩, scopedBelow_mono_le p hmn h.2⟩
  | .isectBase m, _, _, hmn, h => scopedBelow_mono_le m hmn h
  | .isectFiber m, _, _, hmn, h => scopedBelow_mono_le m hmn h
  | .comp A, _, _, hmn, h => scopedBelow_mono_le A hmn h
  | .ret e, _, _, hmn, h => scopedBelow_mono_le e hmn h
  | .bindComp _ m k, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨scopedBelow_mono_le m hmn h.1, scopedBelow_mono_le k (Nat.add_le_add_right hmn 1) h.2⟩
  | .fixComp A b, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨scopedBelow_mono_le A hmn h.1, scopedBelow_mono_le b (Nat.add_le_add_right hmn 1) h.2⟩

theorem compDepMixin_monoid_laws {M₃ M₂ M₁ St pkg : Term}
    (hM₃ : scopedBelow 0 M₃ = true) (hM₂ : scopedBelow 0 M₂ = true) (hM₁ : scopedBelow 0 M₁ = true) :
    Conv (applyDepMixin (compDepMixin (compDepMixin M₃ M₂) M₁) St pkg)
         (applyDepMixin (compDepMixin M₃ (compDepMixin M₂ M₁)) St pkg) ∧
    Conv (applyDepMixin (compDepMixin idDepMixin M₁) St pkg) (applyDepMixin M₁ St pkg) ∧
    Conv (applyDepMixin (compDepMixin M₁ idDepMixin) St pkg) (applyDepMixin M₁ St pkg) := by
  have hO_sc : scopedBelow 1 (OpenObj (.var 0)) = true := rfl
  have hsc : ∀ {A B : Term}, scopedBelow 0 A = true → scopedBelow 0 B = true →
      scopedBelow 0 (compDepMixin A B) = true := by
    intro A B hA hB
    simp [compDepMixin, scopedBelow, hO_sc, rename_closed _ hA, rename_closed _ hB]
    exact ⟨scopedBelow_mono_le A (Nat.zero_le 2) hA, scopedBelow_mono_le B (Nat.zero_le 2) hB⟩
  have hid_cl : scopedBelow 0 idDepMixin = true := rfl
  have hassocL : Conv (applyDepMixin (compDepMixin (compDepMixin M₃ M₂) M₁) St pkg)
      (applyDepMixin M₃ St (applyDepMixin M₂ St (applyDepMixin M₁ St pkg))) :=
    (applyDepMixin_comp_steps (hsc hM₃ hM₂) hM₁).2.trans (applyDepMixin_comp_steps hM₃ hM₂).2
  have hassocR : Conv (applyDepMixin (compDepMixin M₃ (compDepMixin M₂ M₁)) St pkg)
      (applyDepMixin M₃ St (applyDepMixin M₂ St (applyDepMixin M₁ St pkg))) :=
    (applyDepMixin_comp_steps hM₃ (hsc hM₂ hM₁)).2.trans
      (Conv.map (fun h => ParRed.appCong (.refl _) h) (applyDepMixin_comp_steps hM₂ hM₁).2)
  have hidL : Conv (applyDepMixin (compDepMixin idDepMixin M₁) St pkg) (applyDepMixin M₁ St pkg) :=
    (applyDepMixin_comp_steps hid_cl hM₁).2.trans
      (applyDepMixin_id_steps St (applyDepMixin M₁ St pkg)).2
  have hidR : Conv (applyDepMixin (compDepMixin M₁ idDepMixin) St pkg) (applyDepMixin M₁ St pkg) :=
    (applyDepMixin_comp_steps hM₁ hid_cl).2.trans
      (Conv.map (fun h => ParRed.appCong (.refl _) h) (applyDepMixin_id_steps St pkg).2)
  exact ⟨hassocL.trans hassocR.symm, hidL, hidR⟩

/-! ### 4.1 Intrinsic Linear Custody Framing (`doubleHookDepMixin`) -/

/-- Lifts `doubleStepHookMixin` (from `OpenSuite.lean`) into a first-class polymorphic `DepMixin`.
Notice how `custody :^1 St` (`.var 3`) passes straight through untouched as an opaque linear variable:
no string cones or re-verification of `init_ok` are needed at runtime! -/
def doubleHookDepMixin : Term :=
  .lam .zero (.univ 0)
    (.lam .one (OpenObj (.var 0))
      (.letPair .one .one (OpenObj (.var 2)) (.var 0)
        (.letPair .omega .one (OpenObj (.var 4)) (.var 0)
          (.unitElim (OpenObj (.var 6)) (.var 0)
            (.pair .one (.var 5) (.sigma .omega (openSuiteTy (methodSuiteTy (.var 6))) .unitTy)
              (.var 3)
              (.pair .omega (openSuiteTy (methodSuiteTy (.var 5))) .unitTy
                (.app .omega (doubleStepHookMixin (.var 5)) (.var 1))
                .star))))))

theorem doubleHookDepMixin_typed : HasQType [] [] doubleHookDepMixin DepMixin :=
  checkQType_sound (fuel := 160) (convFuel := 16) rfl

/-- Base open-recursive linear state generator over `RefinedLedgerState`:
- `entry(s)` dispatches `s` linearly to late-bound `self.hook(s)` and steps via `succRefinedState`.
- `hook(s)` steps `s` via `succRefinedState` (preserving positivity at zero runtime proof cost!). -/
def baseRefinedSuiteGen : Term :=
  let st := RefinedLedgerState
  .lam .omega (.comp (methodSuiteTy st))
    (.ret (.pair .omega (stateMethodTy st) (stateMethodTy st)
      (.lam .one st
        (.bindComp .one
          (.bindComp .omega (.var 1)
            (.letPair .omega .omega (.comp st) (.var 0) (.app .one (.var 0) (.var 3))))
          (.ret (.app .one succRefinedState (.var 0)))))
      (.lam .one st (.ret (.app .one succRefinedState (.var 0))))))

/-- Base linear open object `baseRefinedObj : OpenObj RefinedLedgerState` with initial state `2`. -/
def baseRefinedObj : Term :=
  .pair .one RefinedLedgerState
    (.sigma .omega (openSuiteTy (methodSuiteTy RefinedLedgerState)) .unitTy)
    (mkPosState 1)
    (.pair .omega (openSuiteTy (methodSuiteTy RefinedLedgerState)) .unitTy
      baseRefinedSuiteGen .star)

theorem baseRefinedObj_typed : HasQType [] [] baseRefinedObj (OpenObj RefinedLedgerState) :=
  checkQType_sound (fuel := 180) (convFuel := 24) rfl

/-! ### 4.2 Dynamic Runtime First-Class Mixin Selection (`selectDepMixin`) + `Steps` & `HeapSemantics` -/

/-- **Dynamic Runtime First-Class Mixin Selector** (`selectDepMixin : Bool ⊸ DepMixin`):
Branches on a runtime boolean `b :^1 Bool` to select between `doubleHookDepMixin` (`+2 + 1 = +3`)
and `idDepMixin` (`+1 + 1 = +2`)! Impossible in meta-level `MixinLayer`s; first-class in `Term`! -/
def selectDepMixin : Term :=
  .lam .one boolTy (ifBool DepMixin (.var 0) doubleHookDepMixin idDepMixin)

theorem selectDepMixin_typed : HasQType [] [] selectDepMixin (.pi .one boolTy DepMixin) := by
  have hDM_wf : HasZeroType [boolTy] DepMixin (.univ 1) := DepMixin_wf [boolTy]
  have hDM_cl : scopedBelow 0 DepMixin = true := rfl
  have hd_wk : HasQType [boolTy] [.zero] doubleHookDepMixin DepMixin := by
    have hw := hasQTypeM_weaken0 (W := boolTy) doubleHookDepMixin_typed
    rw [rename_closed _ (show scopedBelow 0 doubleHookDepMixin = true from rfl), rename_closed _ hDM_cl] at hw
    simpa [zeroVec] using hw
  have hi_wk : HasQType [boolTy] [.zero] idDepMixin DepMixin := by
    have hw := hasQTypeM_weaken0 (W := boolTy) idDepMixin_typed
    rw [rename_closed _ (show scopedBelow 0 idDepMixin = true from rfl), rename_closed _ hDM_cl] at hw
    simpa [zeroVec] using hw
  have hv0 : HasQType [boolTy] [.one] (.var 0) boolTy := by
    simpa [unitVec, zeroVec, Mode.toGrade, rename] using
      HasQTypeM.var (σ := .one) (Γ := [boolTy]) (i := 0) (A₀ := boolTy) rfl HasQTypeM.boolTy_wf
  have hif := ifBool_typed (σ := .one) (γ_b := [.zero]) rfl hDM_wf hv0
    (by simpa [Mode.toGrade, Grade.mul, scaleVec] using hd_wk)
    (by simpa [Mode.toGrade, Grade.mul, scaleVec] using hi_wk)
  have hbody : HasQType [boolTy] [.one] (ifBool DepMixin (.var 0) doubleHookDepMixin idDepMixin) DepMixin := by
    simpa [addVec, Grade.add, Mode.toGrade, Grade.mul, scaleVec] using hif
  exact HasQTypeM.lam (q := .one) HasQTypeM.boolTy_wf hDM_wf (by simpa [Mode.toGrade, Grade.one_mul] using hbody)

/-- Applies dynamic runtime `selectDepMixin cond` to `baseRefinedObj : OpenObj RefinedLedgerState`,
unpacks `(init, (gen, ()))`, closes `gen` via `closeSuite`, invokes `entry` linearly on `init`,
and returns the resulting `Nat` inside `Comp natTy`! -/
def runSelectedLedger (cond : Term) : Term :=
  let St := RefinedLedgerState
  let transformed := applyDepMixin (.app .one selectDepMixin cond) St baseRefinedObj
  .letPair .one .one (.comp natTy)
    transformed
    (.letPair .omega .one (.comp natTy) (.var 0)
      (.unitElim (.comp natTy) (.var 0)
        (.bindComp .one
          (callSuiteMethod .entry St (closeSuite (methodSuiteTy St) (.var 1)) (.var 3))
          (.ret (refineVal (.var 0))))))

/-- Also provide the manifest-sealed pipeline `sealedObjOf` proving `inStatic` + `sealModule`
roundtrips cleanly inside a live computation. -/
def sealedObjOf (cond : Term) : Term :=
  let Pkg := Term.sigma .zero (.univ 0) (OpenObj (.var 0))
  let transformed := applyDepMixin (.app .one selectDepMixin cond) RefinedLedgerState baseRefinedObj
  .app .one (sealModule (.univ 0) Pkg RefinedLedgerState)
    (inStatic (.univ 0) (OpenObj (.var 0)) RefinedLedgerState transformed)

private theorem subst0_OpenObj_closed {S : Term} (hS : scopedBelow 0 S = true) :
    subst0 S (OpenObj (.var 0)) = OpenObj S := by
  have hr : ∀ ξ, rename ξ S = S := fun ξ => rename_closed ξ hS
  simp [OpenObj, openSuiteTy, methodSuiteTy, stateMethodTy, subst0, psubst, liftSub, consSub, rename, liftRen, hr]

private theorem scopedBelow_OpenObj_closed {S : Term} (hS : scopedBelow 0 S = true) :
    scopedBelow 0 (OpenObj S) = true := by
  have hr : ∀ ξ, rename ξ S = S := fun ξ => rename_closed ξ hS
  have hm : ∀ k, scopedBelow k S = true := fun k => scopedBelow_mono_le S (Nat.zero_le k) hS
  simp [OpenObj, openSuiteTy, methodSuiteTy, stateMethodTy, scopedBelow, rename, hr, hm]

private theorem subst0_DepMixinBody_closed {S : Term} (hS : scopedBelow 0 S = true) :
    subst0 S (.pi .one (OpenObj (.var 0)) (rename (· + 1) (OpenObj (.var 0)))) =
      .pi .one (OpenObj S) (OpenObj S) := by
  have h1 : psubst (consSub S varSub) (OpenObj (.var 0)) = OpenObj S := subst0_OpenObj_closed hS
  have h2 : psubst (liftSub (consSub S varSub)) (rename (· + 1) (OpenObj (.var 0))) = OpenObj S := by
    rw [psubst_rename]
    have hcomp : (fun i => liftSub (consSub S varSub) (i + 1)) = fun i => rename (· + 1) (consSub S varSub i) := rfl
    rw [hcomp]
    have hren_ps : psubst (fun i => rename (· + 1) (consSub S varSub i)) (OpenObj (.var 0)) =
        rename (· + 1) (psubst (consSub S varSub) (OpenObj (.var 0))) := (rename_psubst _ _ _).symm
    rw [hren_ps, h1]
    exact rename_closed (· + 1) (scopedBelow_OpenObj_closed hS)
  simp only [subst0, psubst, h1, h2]

theorem sealedObjOf_typed (cond : Term) (hcond : HasQType [] [] cond boolTy) :
    HasQType [] [] (sealedObjOf cond) (.sigma .zero (.univ 0) (OpenObj (.var 0))) := by
  have hsel : HasQType [] [] (.app .one selectDepMixin cond) DepMixin := by
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0, psubst,
      psubst_closed _ (show scopedBelow 0 DepMixin = true from rfl)] using
      HasQTypeM.app selectDepMixin_typed hcond
  have hSt : HasZeroType [] RefinedLedgerState (.univ 0) := RefinedLedgerState_wf []
  have hSt_cl : scopedBelow 0 RefinedLedgerState = true := rfl
  have hDM_app0 : HasQType [] [] (.app .zero (.app .one selectDepMixin cond) RefinedLedgerState)
      (.pi .one (OpenObj RefinedLedgerState) (OpenObj RefinedLedgerState)) := by
    have h := HasQTypeM.app hsel (by simpa [Mode.ofGrade, Mode.mul] using hSt)
    rw [subst0_DepMixinBody_closed hSt_cl] at h
    simpa [Mode.toGrade, Grade.mul, scaleVec, addVec, zeroVec] using h
  have htrans : HasQType [] [] (applyDepMixin (.app .one selectDepMixin cond) RefinedLedgerState baseRefinedObj)
      (OpenObj RefinedLedgerState) := by
    have h := HasQTypeM.app hDM_app0 baseRefinedObj_typed
    simpa [applyDepMixin, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0,
      psubst_closed _ (show scopedBelow 0 (OpenObj RefinedLedgerState) = true from rfl)] using h
  have hO_wf : HasZeroType [.univ 0] (OpenObj (.var 0)) (.univ 0) :=
    OpenObj_wf (HasZeroType.varAt rfl rfl (HasQTypeM.univ 0))
  have hsub_O : subst0 RefinedLedgerState (OpenObj (.var 0)) = OpenObj RefinedLedgerState :=
    subst0_OpenObj_closed hSt_cl
  have hin := (inStatic_typed_and_zero_cost (HasQTypeM.univ 0) hO_wf hSt (hsub_O.symm ▸ htrans)).1
  have hseal := (sealModule_typed_and_zero_cost (HasQTypeM.univ 0) hO_wf hSt).1
  have happ := HasQTypeM.app hseal hin
  have hPkg_cl : scopedBelow 0 (.sigma .zero (.univ 0) (OpenObj (.var 0))) = true := rfl
  rw [rename_closed _ hPkg_cl] at happ
  simpa [sealedObjOf, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, zeroVec, subst0,
    psubst_closed _ hPkg_cl] using happ

theorem runSelectedLedger_typed (cond : Term) (hcond : HasQType [] [] cond boolTy) :
    HasQType [] [] (runSelectedLedger cond) (.comp natTy) := by
  have hsel : HasQType [] [] (.app .one selectDepMixin cond) DepMixin := by
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0, psubst,
      psubst_closed _ (show scopedBelow 0 DepMixin = true from rfl)] using
      HasQTypeM.app selectDepMixin_typed hcond
  have hSt : HasZeroType [] RefinedLedgerState (.univ 0) := RefinedLedgerState_wf []
  have hSt_cl : scopedBelow 0 RefinedLedgerState = true := rfl
  have hDM_app0 : HasQType [] [] (.app .zero (.app .one selectDepMixin cond) RefinedLedgerState)
      (.pi .one (OpenObj RefinedLedgerState) (OpenObj RefinedLedgerState)) := by
    have h := HasQTypeM.app hsel (by simpa [Mode.ofGrade, Mode.mul] using hSt)
    rw [subst0_DepMixinBody_closed hSt_cl] at h
    simpa [Mode.toGrade, Grade.mul, scaleVec, addVec, zeroVec] using h
  have htrans : HasQType [] [] (applyDepMixin (.app .one selectDepMixin cond) RefinedLedgerState baseRefinedObj)
      (OpenObj RefinedLedgerState) := by
    have h := HasQTypeM.app hDM_app0 baseRefinedObj_typed
    simpa [applyDepMixin, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0,
      psubst_closed _ (show scopedBelow 0 (OpenObj RefinedLedgerState) = true from rfl)] using h
  let St := RefinedLedgerState
  let body := Term.letPair .one .one (.comp natTy) (.var 0)
      (.letPair .omega .one (.comp natTy) (.var 0)
        (.unitElim (.comp natTy) (.var 0)
          (.bindComp .one
            (callSuiteMethod .entry St (closeSuite (methodSuiteTy St) (.var 1)) (.var 3))
            (.ret (refineVal (.var 0))))))
  let runner := Term.lam .one (OpenObj St) body
  have hrunner : HasQType [] [] runner (.pi .one (OpenObj St) (.comp natTy)) :=
    checkQType_sound (fuel := 140) (convFuel := 16) rfl
  have happ : HasQType [] [] (.app .one runner (applyDepMixin (.app .one selectDepMixin cond) St baseRefinedObj))
      (.comp natTy) := by
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0, psubst] using
      HasQTypeM.app hrunner htrans
  have hsub_body : ∀ t, subst0 t body =
      .letPair .one .one (.comp natTy) t
        (.letPair .omega .one (.comp natTy) (.var 0)
          (.unitElim (.comp natTy) (.var 0)
            (.bindComp .one
              (callSuiteMethod .entry St (closeSuite (methodSuiteTy St) (.var 1)) (.var 3))
              (.ret (refineVal (.var 0)))))) := fun t => by
    have hms_cl : scopedBelow 0 (methodSuiteTy St) = true := rfl
    simp only [body, subst0, psubst, consSub, liftSub, callSuiteMethod, closeSuite, refineVal, rename,
      psubst_closed _ hms_cl]
    rw [rename_closed _ hSt_cl, psubst_closed _ hSt_cl]
    rfl
  have hstep : Step (.app .one runner (applyDepMixin (.app .one selectDepMixin cond) St baseRefinedObj))
      (runSelectedLedger cond) := by
    have hb : Step (.app .one runner (applyDepMixin (.app .one selectDepMixin cond) St baseRefinedObj))
        (subst0 (applyDepMixin (.app .one selectDepMixin cond) St baseRefinedObj) body) := Step.appBeta
    rw [hsub_body] at hb
    exact hb
  exact subject_reductionM happ hstep

/-- **Live Operational Dynamic First-Class Mixin Selection (`Steps` + `Conv`)**:
- `runSelectedLedger trueB` dynamically selects `doubleHookDepMixin` (`+2 + 1 = +3` from `2`),
  converging to `.ret (natLit 5)`!
- `runSelectedLedger falseB` dynamically selects `idDepMixin` (`+1 + 1 = +2` from `2`),
  converging to `.ret (natLit 4)`! -/
private def unRet : Term → Term
  | .ret v => v
  | t => t

theorem dynamic_mixin_selection_steps_and_conv :
    (∃ vT, Steps (runSelectedLedger trueB) (.ret vT) ∧ Conv vT (natLit 5)) ∧
    (∃ vF, Steps (runSelectedLedger falseB) (.ret vF) ∧ Conv vF (natLit 4)) := by
  let vT := unRet (runSteps 260 (runSelectedLedger trueB))
  let vF := unRet (runSteps 260 (runSelectedLedger falseB))
  have hT_s : Steps (runSelectedLedger trueB) (.ret vT) := steps_of_runSteps (k := 260) rfl
  have hF_s : Steps (runSelectedLedger falseB) (.ret vF) := steps_of_runSteps (k := 260) rfl
  have hT_c : Conv vT (natLit 5) := conv_of_cdIter (j := 10) (k := 0) rfl
  have hF_c : Conv vF (natLit 4) := conv_of_cdIter (j := 10) (k := 0) rfl
  exact ⟨⟨vT, hT_s, hT_c⟩, ⟨vF, hF_s, hF_c⟩⟩

/-- **Verified Graded-Heap Machine Witness (`dynamic_mixin_heap_witness`)**:
Executes BOTH dynamic runtime selection branches (`inl () ↦ 4`, `inr () ↦ 3`) packed inside a
Sterling–Harper `WhereStatic` translucent module and sealed via zero-cost `sealModule`, running
live on the verified graded heap machine (`runHeapTrace` + `heapTrace_of_runHeapTrace` +
`heap_type_safety`)! Allocates `0`-graded static type cells and `1`-graded linear value cells,
consumes the linear cells cleanly (`1 ↦ 0`), and leaves `0`-graded static cells untouched! -/
def dynamicWhereStaticHeap (branch : Term) : Term :=
  let Pkg := Term.sigma .zero (.univ 0) natTy
  let val := Term.caseSum .one natTy .unitTy .unitTy branch
    (.unitElim natTy (.var 0) (natLit 4))
    (.unitElim natTy (.var 0) (natLit 3))
  let ws := inStatic (.univ 0) natTy natTy val
  let sealed := Term.app .one (sealModule (.univ 0) Pkg natTy) ws
  .letPair .zero .one natTy sealed (.var 0)

theorem dynamicWhereStaticHeap_typed (branch : Term)
    (hbranch : HasQType [] [] branch (.sumTy .unitTy .unitTy)) :
    HasQType [] [] (dynamicWhereStaticHeap branch) natTy := by
  have hu0 : HasQType [.unitTy] [.one] (.var 0) .unitTy := by
    simpa [unitVec, zeroVec, Mode.toGrade, rename] using
      HasQTypeM.var (σ := .one) (Γ := [.unitTy]) (i := 0) (A₀ := .unitTy) rfl HasQTypeM.unitTy
  have hbrL : HasQType [.unitTy] [.one] (.unitElim natTy (.var 0) (natLit 4)) natTy := by
    have h := HasQTypeM.unitElim (σ := .one) HasQTypeM.natTy_wf hu0 (HasQTypeM.natLit_typed 4)
    simpa [addVec, zeroVec, Grade.add, subst0, psubst] using h
  have hbrR : HasQType [.unitTy] [.one] (.unitElim natTy (.var 0) (natLit 3)) natTy := by
    have h := HasQTypeM.unitElim (σ := .one) HasQTypeM.natTy_wf hu0 (HasQTypeM.natLit_typed 3)
    simpa [addVec, zeroVec, Grade.add, subst0, psubst] using h
  have hval : HasQType [] []
      (.caseSum .one natTy .unitTy .unitTy branch
        (.unitElim natTy (.var 0) (natLit 4))
        (.unitElim natTy (.var 0) (natLit 3))) natTy := by
    have h := HasQTypeM.caseSum (σ := .one) (r := .one) (γ_br := []) (by decide)
      HasQTypeM.unitTy HasQTypeM.unitTy HasQTypeM.natTy_wf hbranch
      (by simpa [inlMotive, psubst, Mode.toGrade, Grade.mul] using hbrL)
      (by simpa [inrMotive, psubst, Mode.toGrade, Grade.mul] using hbrR)
    simpa [Mode.toGrade, Grade.mul, scaleVec, addVec, subst0, psubst] using h
  have hin := (inStatic_typed_and_zero_cost (HasQTypeM.univ 0)
    (HasQTypeM.natTy_wf (Γ := [.univ 0])) HasQTypeM.natTy_wf
    (by simpa [subst0, psubst] using hval)).1
  have hseal := (sealModule_typed_and_zero_cost (HasQTypeM.univ 0)
    (HasQTypeM.natTy_wf (Γ := [.univ 0])) HasQTypeM.natTy_wf).1
  have hsealed : HasQType [] []
      (.app .one (sealModule (.univ 0) (.sigma .zero (.univ 0) natTy) natTy)
        (inStatic (.univ 0) natTy natTy
          (.caseSum .one natTy .unitTy .unitTy branch
            (.unitElim natTy (.var 0) (natLit 4))
            (.unitElim natTy (.var 0) (natLit 3)))))
      (.sigma .zero (.univ 0) natTy) := by
    have h := HasQTypeM.app hseal hin
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, zeroVec, subst0, psubst, rename] using h
  have hv0 : HasQType [natTy, .univ 0] [.one, .zero] (.var 0) natTy := by
    simpa [unitVec, zeroVec, Mode.toGrade, rename] using
      HasQTypeM.var (σ := .one) (Γ := [natTy, .univ 0]) (i := 0) (A₀ := natTy) rfl HasQTypeM.natTy_wf
  have hlp := HasQTypeM.letPair (σ := .one) (q := .zero) (r := .one) (C := natTy) (by decide)
    (HasQTypeM.univ 0) (HasQTypeM.natTy_wf (Γ := [.univ 0])) HasQTypeM.natTy_wf hsealed
    (by simpa [pairMotive, psubst, Mode.toGrade, Grade.mul] using hv0)
  simpa [dynamicWhereStaticHeap, Mode.toGrade, Grade.mul, scaleVec, addVec, subst0, psubst] using hlp

private theorem heapTrace_to_steps' {cfg cfg' : HeapConfig} {evs : List HeapEvent}
    (h : HeapTrace cfg evs cfg') : HeapSteps cfg cfg' := by
  induction h with
  | nil _ => exact .refl _
  | cons hs _ ih => exact .step ⟨_, hs⟩ ih

theorem dynamic_mixin_heap_witness :
    let brT := Term.inl .unitTy .unitTy .star
    let brF := Term.inr .unitTy .unitTy .star
    let cfgT0 : HeapConfig := ⟨[], dynamicWhereStaticHeap brT⟩
    let cfgF0 : HeapConfig := ⟨[], dynamicWhereStaticHeap brF⟩
    let resT := runHeapTrace 30 cfgT0
    let resF := runHeapTrace 30 cfgF0
    HeapConfigTyped cfgT0 natTy ∧
    HeapConfigTyped cfgF0 natTy ∧
    HeapTrace cfgT0 resT.1 resT.2 ∧
    HeapTrace cfgF0 resF.1 resF.2 ∧
    resT.2.term = natLit 4 ∧
    resF.2.term = natLit 3 ∧
    HeapConfigTyped resT.2 natTy ∧
    HeapConfigTyped resF.2 natTy := by
  intro brT brF cfgT0 cfgF0 resT resF
  have hbrT : HasQType [] [] brT (.sumTy .unitTy .unitTy) :=
    HasQTypeM.inl HasQTypeM.unitTy HasQTypeM.unitTy HasQTypeM.star
  have hbrF : HasQType [] [] brF (.sumTy .unitTy .unitTy) :=
    HasQTypeM.inr HasQTypeM.unitTy HasQTypeM.unitTy HasQTypeM.star
  have hT_ty : HeapConfigTyped cfgT0 natTy := initHeapConfig_typed (dynamicWhereStaticHeap_typed brT hbrT)
  have hF_ty : HeapConfigTyped cfgF0 natTy := initHeapConfig_typed (dynamicWhereStaticHeap_typed brF hbrF)
  have hT_tr : HeapTrace cfgT0 resT.1 resT.2 := heapTrace_of_runHeapTrace (Prod.eta _).symm
  have hF_tr : HeapTrace cfgF0 resF.1 resF.2 := heapTrace_of_runHeapTrace (Prod.eta _).symm
  have hT_val : resT.2.term = natLit 4 := rfl
  have hF_val : resF.2.term = natLit 3 := rfl
  have hT_safe : HeapConfigTyped resT.2 natTy := (heap_type_safety hT_ty (heapTrace_to_steps' hT_tr)).1
  have hF_safe : HeapConfigTyped resF.2 natTy := (heap_type_safety hF_ty (heapTrace_to_steps' hF_tr)).1
  exact ⟨hT_ty, hF_ty, hT_tr, hF_tr, hT_val, hF_val, hT_safe, hF_safe⟩

end DisplayedSelf.Mixin.PhaseModule
