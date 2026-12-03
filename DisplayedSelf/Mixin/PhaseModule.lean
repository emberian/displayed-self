/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Refinement
import DisplayedSelf.Core.Consistency
import DisplayedSelf.Core.HeapSemantics
import DisplayedSelf.Mixin.OpenSuite

/-!
# Sterling–Harper Phase-Separated Modules & First-Class Dependent Mixins (`DisplayedSelf.Mixin.PhaseModule`)

Mechanizes phase-separated translucent modules, manifest-to-abstract subsumption, parametric
client representation-independence, invariant-carrying `RefinedLedgerState`, and first-class
`DepMixin` values directly inside `DisplayedSelf.Core.Term` with **zero new AST constructors**:

1. **Non-Destructive Static Projection (`projStatic`)**:
   Projects static components `A₀` out of linear existential modules `m :^1 Σ (T :^0 A₀), B(T)` at
   `Mode.zero` (`zeroVec` linear cost via `demote_to_zero`), reducing definitionally on `.pair .zero`
   while `erase (.pair .zero _ _ S impl) = erase impl` holds by `rfl`.
2. **Manifest Type Sharing (`WhereStatic`), Forgetful Subsumption (`forgetManifest`), & Parametric Abstraction**:
   - `WhereStatic A₀ Pkg S := Refined Pkg (Eq A₀ (projStatic A₀ self) S)` with `rfl`-erased
     introduction `inStatic`, $O(1)$ forgetful subsumption `forgetManifest : WhereStatic A₀ Pkg S ⊸ Pkg`
     (`erase = λ m. m` by `rfl`), and zero-usage sharing equality extraction.
   - Note honestly: because `λ_GDS` has no Sterling–Harper synthetic phase-sealing modality, `forgetManifest`
     drops the manifest equality type-theoretically while preserving the underlying concrete β-reduct.
     True representation abstraction is enforced at **parametric client boundaries** `Π (m :^1 CounterSig), Nat`:
     we prove `counterClient_representation_independence` (one abstract client produces `2` identically
     on both `natCounter` over `Nat` and `listCounter` over `ListBool`) and `client_cannot_leak_rep`
     (returning `init : T` as `Nat` under an abstract `T : U₀` is uninhabited in `HasQTypeM`).
3. **Invariant-Carrying Linear State (`RefinedLedgerState := { s :^1 Nat |^0 isPosNat s = true }`)**:
   Zero-cost positive-state increment `succRefinedState : RefinedLedgerState ⊸ RefinedLedgerState`,
   PLUS both checker rejection (`checkQType ... = false`) and **mathematical semantic impossibility**
   (`no_proof_isPosNat_zero` via `closed_eq_reflection` + `true_ne_false_conv`) showing returning `0`
   at `RefinedLedgerState` is uninhabited in `HasQTypeM` itself!
4. **First-Class `DepMixin` Values Inside `Term` (`Π (St :^0 U₀), OpenObj St ⊸ OpenObj St`)**:
   - Open-context typing (`compDepMixin_typed_open`, `applyDepMixin_typed_open`) over arbitrary `(Γ, γ)`.
   - Internal `Conv` monoid laws (`idDepMixin`, `compDepMixin` associativity & left/right identity).
   - Intrinsic QTT linear custody framing (`doubleHookDepMixin` passes `custody :^1 St` opaquely untouched).
   - **Dynamic Runtime First-Class Mixin Selection** (`selectDepMixin : Bool ⊸ DepMixin`), executed
     end-to-end on a live linear open object in BOTH `Steps` over `RefinedLedgerState` (`true ↦ ret 5`,
     `false ↦ ret 4`) AND on the verified graded heap machine (`runSelectedNatLedger` executing real
     `selectDepMixin` + `OpenObj Nat` + `closeSuite` + `callSuiteMethod .entry` via `HeapSemantics.runHeapTrace`
     + `heap_type_safety`)!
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

/-! ## 2. Manifest Type Sharing (`WhereStatic`), Forgetful Subsumption (`forgetManifest`), & Parametric Abstraction -/

/-- Translucent module signature `Pkg where static = S`:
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

/-- Zero-cost manifest-to-abstract subsumption coercion `WhereStatic A₀ Pkg S ⊸ Pkg`.
Drops the manifest sharing refinement from the module's type (erasing by `rfl` to `λ m. m`);
true representation hiding is enforced at parametric client boundaries `Π (m :^1 Pkg), R`. -/
def forgetManifest (A₀ Pkg S : Term) : Term :=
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

theorem forgetManifest_typed_and_zero_cost {Γ : Ctx} {A₀ B S : Term} {l₁ l₂ : Nat}
    (hA₀ : HasZeroType Γ A₀ (.univ l₁)) (hB : HasZeroType (A₀ :: Γ) B (.univ l₂))
    (hS : HasZeroType Γ S A₀) :
    HasQType Γ (zeroVec Γ.length) (forgetManifest A₀ (.sigma .zero A₀ B) S)
      (.pi .one (WhereStatic A₀ (.sigma .zero A₀ B) S) (rename (· + 1) (.sigma .zero A₀ B))) ∧
    erase (forgetManifest A₀ (.sigma .zero A₀ B) S) = .rLam (.rVar 0) := by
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

/-! ### 2.1 Parametric Client Representation-Independence (`CounterSig`, `natCounter` vs `listCounter`) -/

/-- Abstract linear counter signature body over an abstract representation `T = .var 0`:
`T ⊗^1 ((T ⊸ T) ⊗^ω ((T ⊸ Nat) ⊗^ω Unit))`. -/
def CounterBody : Term :=
  .sigma .one (.var 0)
    (.sigma .omega (.pi .one (.var 1) (.var 2))
      (.sigma .omega (.pi .one (.var 2) natTy) .unitTy))

/-- Existential linear counter module signature `Σ (T :^0 U₀), CounterBody T`. -/
def CounterSig : Term :=
  .sigma .zero (.univ 0) CounterBody

/-- Parametric client written strictly against `CounterSig`: unpacks the existential module
and computes `get (inc (inc init)) : Nat` without knowing `T`. -/
def counterClient : Term :=
  .lam .one CounterSig
    (.letPair .zero .one natTy (.var 0)
      (.letPair .one .one natTy (.var 0)
        (.letPair .omega .one natTy (.var 0)
          (.letPair .omega .one natTy (.var 0)
            (.unitElim natTy (.var 0)
              (.app .one (.var 1) (.app .one (.var 3) (.app .one (.var 3) (.var 5)))))))))

theorem counterClient_typed : HasQType [] [] counterClient (.pi .one CounterSig natTy) :=
  checkQType_sound (fuel := 140) (convFuel := 16) rfl

/-- Counter implementation #1 (`Nat` representation: `init = 0`, `inc = succ`, `get = id`). -/
def natCounter : Term :=
  let opsTy := Term.sigma .omega (.pi .one natTy natTy) (.sigma .omega (.pi .one natTy natTy) .unitTy)
  let impl := Term.pair .one natTy opsTy zeroNat
    (.pair .omega (.pi .one natTy natTy) (.sigma .omega (.pi .one natTy natTy) .unitTy)
      (.lam .one natTy (succNat (.var 0)))
      (.pair .omega (.pi .one natTy natTy) .unitTy (.lam .one natTy (.var 0)) .star))
  inStatic (.univ 0) CounterBody natTy impl

/-- Counter implementation #2 (`ListBool` unary-tally representation: `init = []`, `inc = cons true`, `get = length`). -/
def listCounter : Term :=
  let opsTy := Term.sigma .omega (.pi .one ListBool ListBool) (.sigma .omega (.pi .one ListBool natTy) .unitTy)
  let impl := Term.pair .one ListBool opsTy nilBool
    (.pair .omega (.pi .one ListBool ListBool) (.sigma .omega (.pi .one ListBool natTy) .unitTy)
      (.app .one consBoolFn trueB)
      (.pair .omega (.pi .one ListBool natTy) .unitTy lenListBool .star))
  inStatic (.univ 0) CounterBody ListBool impl

theorem natCounter_typed :
    HasQType [] [] natCounter (WhereStatic (.univ 0) CounterSig natTy) :=
  checkQType_sound (fuel := 160) (convFuel := 16) rfl

theorem listCounter_typed :
    HasQType [] [] listCounter (WhereStatic (.univ 0) CounterSig ListBool) := by
  have hBody_wf : HasZeroType [.univ 0] CounterBody (.univ 0) :=
    checkZeroType_sound (fuel := 80) (convFuel := 12) rfl
  have hconsT : HasQType [] [] (.app .one consBoolFn trueB) (.pi .one ListBool ListBool) := by
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, zeroVec, subst0, psubst] using
      HasQTypeM.app consBoolFn_typed HasQTypeM.trueB_typed
  have hpiLL : HasZeroType [] (.pi .one ListBool ListBool) (.univ 0) :=
    HasQTypeM.pi (HasQTypeM.box HasQTypeM.unitTy) (HasQTypeM.box HasQTypeM.unitTy)
  have hpiLN : HasZeroType [] (.pi .one ListBool natTy) (.univ 0) :=
    HasQTypeM.pi (HasQTypeM.box HasQTypeM.unitTy) HasQTypeM.natTy_wf
  have hops2_wf : HasZeroType [.pi .one ListBool ListBool] (.sigma .omega (.pi .one ListBool natTy) .unitTy) (.univ 0) :=
    HasQTypeM.sigma (HasQTypeM.pi (HasQTypeM.box HasQTypeM.unitTy) HasQTypeM.natTy_wf) HasQTypeM.unitTy
  have hops1_wf : HasZeroType [ListBool] (.sigma .omega (.pi .one ListBool ListBool) (.sigma .omega (.pi .one ListBool natTy) .unitTy)) (.univ 0) :=
    HasQTypeM.sigma (HasQTypeM.pi (HasQTypeM.box HasQTypeM.unitTy) (HasQTypeM.box HasQTypeM.unitTy))
      (HasQTypeM.sigma (HasQTypeM.pi (HasQTypeM.box HasQTypeM.unitTy) HasQTypeM.natTy_wf) HasQTypeM.unitTy)
  have hp2 : HasQType [] [] (.pair .omega (.pi .one ListBool natTy) .unitTy lenListBool .star)
      (.sigma .omega (.pi .one ListBool natTy) .unitTy) :=
    HasQTypeM.pair (σ := .one) (q := .omega) hpiLN HasQTypeM.unitTy lenListBool_typed HasQTypeM.star
  have hp1 : HasQType [] []
      (.pair .omega (.pi .one ListBool ListBool) (.sigma .omega (.pi .one ListBool natTy) .unitTy)
        (.app .one consBoolFn trueB) (.pair .omega (.pi .one ListBool natTy) .unitTy lenListBool .star))
      (.sigma .omega (.pi .one ListBool ListBool) (.sigma .omega (.pi .one ListBool natTy) .unitTy)) :=
    HasQTypeM.pair (σ := .one) (q := .omega) hpiLL hops2_wf hconsT hp2
  have himpl : HasQType [] []
      (.pair .one ListBool (.sigma .omega (.pi .one ListBool ListBool) (.sigma .omega (.pi .one ListBool natTy) .unitTy))
        nilBool
        (.pair .omega (.pi .one ListBool ListBool) (.sigma .omega (.pi .one ListBool natTy) .unitTy)
          (.app .one consBoolFn trueB) (.pair .omega (.pi .one ListBool natTy) .unitTy lenListBool .star)))
      (subst0 ListBool CounterBody) := by
    have hp0 := HasQTypeM.pair (σ := .one) (q := .one) (HasQTypeM.box HasQTypeM.unitTy) hops1_wf nilBool_typed hp1
    simpa [CounterBody, subst0, psubst, consSub, liftSub, rename, Mode.toGrade, scaleVec, addVec,
      ListBool, natTy] using hp0
  exact (inStatic_typed_and_zero_cost (HasQTypeM.univ 0) hBody_wf (HasQTypeM.box HasQTypeM.unitTy) himpl).1

/-- General β-reduction law for `counterClient`: unpacking ANY `forgetManifest`-abstracted
`inStatic` counter implementation `(T, (init, (inc, (get, ()))))` converts directly to
`get (inc (inc init))`! -/
private theorem counterClient_unpack_conv (T ops1 A1 B1 A2 B2 init inc get : Term)
    (hinit : scopedBelow 0 init = true) (hinc : scopedBelow 0 inc = true) :
    let impl := Term.pair .one T ops1 init (.pair .omega A1 B1 inc (.pair .omega A2 B2 get .star))
    let mod  := Term.app .one (forgetManifest (.univ 0) CounterSig T) (inStatic (.univ 0) CounterBody T impl)
    Conv (.app .one counterClient mod) (.app .one get (.app .one inc (.app .one inc init))) := by
  intro impl mod
  have h1 : Conv mod (.pair .zero (.univ 0) CounterBody T impl) :=
    (Conv.par (by simpa [mod, forgetManifest, refineVal, inStatic, refineIntro, subst0, psubst, consSub] using
      ParRed.appBeta (.refl (refineVal (.var 0))) (.refl (inStatic (.univ 0) CounterBody T impl)))).trans
      (Conv.par (ParRed.isectBaseBeta (.refl _)))
  have h2 : Conv (.app .one counterClient (.pair .zero (.univ 0) CounterBody T impl))
      (.app .one get (.app .one inc (.app .one inc init))) := by
    let b0 := Term.letPair .zero .one natTy (.var 0)
      (.letPair .one .one natTy (.var 0)
        (.letPair .omega .one natTy (.var 0)
          (.letPair .omega .one natTy (.var 0)
            (.unitElim natTy (.var 0)
              (.app .one (.var 1) (.app .one (.var 3) (.app .one (.var 3) (.var 5))))))))
    let b1 := Term.letPair .one .one natTy (.var 0)
      (.letPair .omega .one natTy (.var 0)
        (.letPair .omega .one natTy (.var 0)
          (.unitElim natTy (.var 0)
            (.app .one (.var 1) (.app .one (.var 3) (.app .one (.var 3) (.var 5)))))))
    let b2 := Term.letPair .omega .one natTy (.var 0)
      (.letPair .omega .one natTy (.var 0)
        (.unitElim natTy (.var 0)
          (.app .one (.var 1) (.app .one (.var 3) (.app .one (.var 3) (.var 5))))))
    let b3 := Term.letPair .omega .one natTy (.var 0)
      (.unitElim natTy (.var 0)
        (.app .one (.var 1) (.app .one (.var 3) (.app .one (.var 3) init))))
    let b4 := Term.unitElim natTy (.var 0)
      (.app .one (.var 1) (.app .one inc (.app .one inc init)))
    have p1 : ParRed (.app .one counterClient (.pair .zero (.univ 0) CounterBody T impl))
        (.letPair .zero .one natTy (.pair .zero (.univ 0) CounterBody T impl) b1) := by
      simpa [counterClient, b0, b1, subst0, psubst, consSub, liftSub, rename] using
        ParRed.appBeta (.refl b0) (.refl (.pair .zero (.univ 0) CounterBody T impl))
    have p2 : ParRed (.letPair .zero .one natTy (.pair .zero (.univ 0) CounterBody T impl) b1)
        (.letPair .one .one natTy impl b2) := by
      simpa [b1, b2, subst2, psubst, consSub, liftSub, rename] using ParRed.letPairBeta (.refl T) (.refl impl) (.refl b1)
    have p3 : ParRed (.letPair .one .one natTy impl b2)
        (.letPair .omega .one natTy (.pair .omega A1 B1 inc (.pair .omega A2 B2 get .star)) b3) := by
      simpa [impl, b2, b3, subst2, psubst, consSub, liftSub, rename, rename_closed _ hinit] using
        ParRed.letPairBeta (.refl init) (.refl (.pair .omega A1 B1 inc (.pair .omega A2 B2 get .star))) (.refl b2)
    have p4 : ParRed (.letPair .omega .one natTy (.pair .omega A1 B1 inc (.pair .omega A2 B2 get .star)) b3)
        (.letPair .omega .one natTy (.pair .omega A2 B2 get .star) b4) := by
      simpa [b3, b4, subst2, psubst, consSub, liftSub, rename, psubst_closed _ hinit, rename_closed _ hinc] using
        ParRed.letPairBeta (.refl inc) (.refl (.pair .omega A2 B2 get .star)) (.refl b3)
    have p5 : ParRed (.letPair .omega .one natTy (.pair .omega A2 B2 get .star) b4)
        (.unitElim natTy .star (.app .one get (.app .one inc (.app .one inc init)))) := by
      simpa [b4, subst2, psubst, consSub, liftSub, rename, psubst_closed _ hinit, psubst_closed _ hinc] using
        ParRed.letPairBeta (.refl get) (.refl .star) (.refl b4)
    have p6 : ParRed (.unitElim natTy .star (.app .one get (.app .one inc (.app .one inc init))))
        (.app .one get (.app .one inc (.app .one inc init))) := ParRed.unitElimBeta (.refl _)
    exact (Conv.par p1).trans <| (Conv.par p2).trans <| (Conv.par p3).trans <|
      (Conv.par p4).trans <| (Conv.par p5).trans (Conv.par p6)
  exact (Conv.app_right counterClient h1).trans h2

/-- **Parametric Client Representation-Independence Theorem**:
The SAME abstract client `counterClient : CounterSig ⊸ Nat` runs identically (`natLit 2`) on TWO
completely distinct module implementations (`natCounter` with `T = Nat` vs. `listCounter` with
`T = ListBool`), each upcast via zero-cost `forgetManifest`! -/
theorem counterClient_representation_independence :
    let natAbs  := Term.app .one (forgetManifest (.univ 0) CounterSig natTy) natCounter
    let listAbs := Term.app .one (forgetManifest (.univ 0) CounterSig ListBool) listCounter
    HasQType [] [] (.app .one counterClient natAbs) natTy ∧
    HasQType [] [] (.app .one counterClient listAbs) natTy ∧
    Conv (.app .one counterClient natAbs) (natLit 2) ∧
    Conv (.app .one counterClient listAbs) (natLit 2) := by
  intro natAbs listAbs
  have hBody_wf : HasZeroType [.univ 0] CounterBody (.univ 0) :=
    checkZeroType_sound (fuel := 80) (convFuel := 12) rfl
  have hSig_cl : scopedBelow 0 CounterSig = true := rfl
  have hNatAbs : HasQType [] [] natAbs CounterSig := by
    have hfm : HasQType [] (zeroVec 0) (forgetManifest (.univ 0) CounterSig natTy)
        (.pi .one (WhereStatic (.univ 0) CounterSig natTy) (rename (· + 1) CounterSig)) :=
      (forgetManifest_typed_and_zero_cost (HasQTypeM.univ 0) hBody_wf HasQTypeM.natTy_wf).1
    rw [rename_closed _ hSig_cl] at hfm
    simpa [natAbs, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, zeroVec, subst0,
      psubst_closed _ hSig_cl] using HasQTypeM.app hfm natCounter_typed
  have hListAbs : HasQType [] [] listAbs CounterSig := by
    have hfm : HasQType [] (zeroVec 0) (forgetManifest (.univ 0) CounterSig ListBool)
        (.pi .one (WhereStatic (.univ 0) CounterSig ListBool) (rename (· + 1) CounterSig)) :=
      (forgetManifest_typed_and_zero_cost (HasQTypeM.univ 0) hBody_wf (HasQTypeM.box HasQTypeM.unitTy)).1
    rw [rename_closed _ hSig_cl] at hfm
    simpa [listAbs, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, zeroVec, subst0,
      psubst_closed _ hSig_cl] using HasQTypeM.app hfm listCounter_typed
  have hRunNat : HasQType [] [] (.app .one counterClient natAbs) natTy := by
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0, psubst] using
      HasQTypeM.app counterClient_typed hNatAbs
  have hRunList : HasQType [] [] (.app .one counterClient listAbs) natTy := by
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0, psubst] using
      HasQTypeM.app counterClient_typed hListAbs
  have hConvNat : Conv (.app .one counterClient natAbs) (natLit 2) :=
    (counterClient_unpack_conv natTy _ _ _ _ _ zeroNat (.lam .one natTy (succNat (.var 0)))
      (.lam .one natTy (.var 0)) rfl rfl).trans
      (conv_of_cdIter (j := 4) (k := 0) rfl)
  have hConvList : Conv (.app .one counterClient listAbs) (natLit 2) := by
    have hu : Conv (.app .one counterClient listAbs)
        (.app .one lenListBool (.app .one (.app .one consBoolFn trueB) (.app .one (.app .one consBoolFn trueB) nilBool))) :=
      counterClient_unpack_conv ListBool _ _ _ _ _ nilBool (.app .one consBoolFn trueB)
        lenListBool rfl rfl
    have hc1 : Conv (.app .one (.app .one consBoolFn trueB) nilBool)
        (consRawBool (.inl .unitTy .unitTy .star) nilBool) :=
      conv_of_cdIter (j := 12) (k := 0) rfl
    have hc2 : Conv (.app .one (.app .one consBoolFn trueB) (.app .one (.app .one consBoolFn trueB) nilBool))
        (consRawBool (.inl .unitTy .unitTy .star) (consRawBool (.inl .unitTy .unitTy .star) nilBool)) :=
      (Conv.app_right (.app .one consBoolFn trueB) hc1).trans (conv_of_cdIter (j := 12) (k := 0) rfl)
    have hlen : Conv (.app .one lenListBool
        (consRawBool (.inl .unitTy .unitTy .star) (consRawBool (.inl .unitTy .unitTy .star) nilBool)))
        (natLit 2) :=
      conv_of_cdIter (j := 24) (k := 0) rfl
    exact hu.trans ((Conv.app_right lenListBool hc2).trans hlen)
  exact ⟨hRunNat, hRunList, hConvNat, hConvList⟩

/-- Ill-typed client that tries to break representation abstraction by returning `init : T` directly
as `Nat` inside `CounterSig ⊸ Nat`. -/
def leakyCounterClient : Term :=
  .lam .one CounterSig
    (.letPair .zero .one natTy (.var 0)
      (.letPair .one .one natTy (.var 0)
        (.letPair .omega .one natTy (.var 0)
          (.letPair .omega .one natTy (.var 0)
            (.unitElim natTy (.var 0) (.var 5))))))

private theorem not_conv_var_natTy (i : Nat) : ¬ Conv (.var i) natTy :=
  fun h => conv_var_ne_typeHead h (tag := .box ppolyNat) rfl

private theorem not_hasQTypeM_var0_natTy_aux {σ : Mode} {Γ : Ctx} {γ : Usage} {t T : Term}
    (h : HasQTypeM σ Γ γ t T) :
    Γ = [.var 0, .univ 0] → t = .var 0 → Conv T natTy → False := by
  induction h with
  | var hlk _ =>
      intro hΓ ht hconv
      subst hΓ
      cases ht
      simp [lookupCtx] at hlk
      subst hlk
      exact not_conv_var_natTy 1 (by simpa [rename] using hconv)
  | subType _ _ hsub ih _ =>
      intro hΓ ht hconv
      exact ih hΓ ht (subType_rigid_right hsub (H := natTy) (tag := .box ppolyNat) rfl rfl hconv)
  | subUsage _ _ ih =>
      intro hΓ ht hconv
      exact ih hΓ ht hconv
  | _ => intro _ ht _; cases ht

/-- **Parametric Client Abstraction Enforcement (`client_cannot_leak_rep`)**:
1. The verified checker rejects `leakyCounterClient` at `CounterSig ⊸ Nat`.
2. Semantically in `HasQTypeM`, under an abstract type parameter `T :^0 U₀` and value `init :^1 T`,
   `init` can NEVER be typed at `Nat` for ANY usage vector `γ`! -/
theorem client_cannot_leak_rep :
    checkQType 100 12 [] [] leakyCounterClient (.pi .one CounterSig natTy) = false ∧
    ∀ γ, ¬ HasQType [.var 0, .univ 0] γ (.var 0) natTy :=
  ⟨rfl, fun _ h => not_hasQTypeM_var0_natTy_aux h rfl rfl (.refl _)⟩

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
    Conv.map (fun hr => ParRed.eqTy (.refl _) (ParRed.indBoxCong (.refl _) (.refl _) (.refl _) hr) (.refl _)) hval_conv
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

private theorem addVec_zeroVec_right : (γ : Usage) → addVec γ (zeroVec γ.length) = γ
  | [] => rfl
  | g :: gs => by
      simp only [List.length_cons, zeroVec, addVec, addVec_zeroVec_right gs]
      cases g <;> rfl

/-- **Open-Context Internal Composition Typing (`compDepMixin_typed_open`)**:
Composing any two open `DepMixin`s in an arbitrary ambient context `(Γ, γ₂, γ₁)` yields a `DepMixin`
at usage `addVec γ₂ γ₁` (no closedness restriction!). -/
theorem compDepMixin_typed_open {Γ : Ctx} {γ₂ γ₁ : Usage} {M₂ M₁ : Term}
    (hM₂ : HasQType Γ γ₂ M₂ DepMixin) (hM₁ : HasQType Γ γ₁ M₁ DepMixin) :
    HasQType Γ (addVec γ₂ γ₁) (compDepMixin M₂ M₁) DepMixin := by
  let Γ₁ : Ctx := .univ 0 :: Γ
  let Γ₂ : Ctx := OpenObj (.var 0) :: .univ 0 :: Γ
  have hSt₁ : HasZeroType Γ₁ (.var 0) (.univ 0) := HasZeroType.varAt rfl rfl (HasQTypeM.univ 0)
  have hO₁ : HasZeroType Γ₁ (OpenObj (.var 0)) (.univ 0) := OpenObj_wf hSt₁
  have hO₂ : HasZeroType Γ₂ (rename (· + 1) (OpenObj (.var 0))) (.univ 0) := by
    simpa [Γ₂, Γ₁, HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := OpenObj (.var 0)) hO₁
  have hDep_cl : scopedBelow 0 DepMixin = true := rfl
  have wkM : ∀ {γ : Usage} {M : Term}, HasQType Γ γ M DepMixin →
      HasQType Γ₂ (.zero :: .zero :: γ) (rename (· + 2) M) DepMixin := by
    intro γ M hM
    have hw := hasQTypeM_weaken_prefix [OpenObj (.var 0), .univ 0] hM
    rw [rename_closed _ hDep_cl] at hw
    simpa [Γ₂, zeroVec] using hw
  have hM₁' := wkM hM₁
  have hM₂' := wkM hM₂
  have hv1 : HasZeroType Γ₂ (.var 1) (.univ 0) := HasZeroType.varAt rfl rfl (HasQTypeM.univ 0)
  have hsub_DM : subst0 (.var 1) (.pi .one (OpenObj (.var 0)) (rename (· + 1) (OpenObj (.var 0)))) =
      .pi .one (rename (· + 1) (OpenObj (.var 0))) (rename (· + 2) (OpenObj (.var 0))) := rfl
  have hlen₁ : γ₁.length = Γ.length := hasQTypeM_length hM₁
  have hlen₂ : γ₂.length = Γ.length := hasQTypeM_length hM₂
  have ha1 : HasQType Γ₂ (.zero :: .zero :: γ₁) (.app .zero (rename (· + 2) M₁) (.var 1))
      (.pi .one (rename (· + 1) (OpenObj (.var 0))) (rename (· + 2) (OpenObj (.var 0)))) := by
    have h := HasQTypeM.app (σ := .one) hM₁' (by simpa [Mode.ofGrade, Mode.mul, HasZeroType, zeroVec] using hv1)
    rw [hsub_DM] at h
    have hadd : addVec (.zero :: .zero :: γ₁) (zeroVec Γ₂.length) = .zero :: .zero :: γ₁ := by
      simp [Γ₂, zeroVec, addVec, Grade.add, ← hlen₁, addVec_zeroVec_right]
    simpa [Mode.toGrade, Grade.mul, scaleVec_zero, hadd] using h
  have ha2 : HasQType Γ₂ (.zero :: .zero :: γ₂) (.app .zero (rename (· + 2) M₂) (.var 1))
      (.pi .one (rename (· + 1) (OpenObj (.var 0))) (rename (· + 2) (OpenObj (.var 0)))) := by
    have h := HasQTypeM.app (σ := .one) hM₂' (by simpa [Mode.ofGrade, Mode.mul, HasZeroType, zeroVec] using hv1)
    rw [hsub_DM] at h
    have hadd : addVec (.zero :: .zero :: γ₂) (zeroVec Γ₂.length) = .zero :: .zero :: γ₂ := by
      simp [Γ₂, zeroVec, addVec, Grade.add, ← hlen₂, addVec_zeroVec_right]
    simpa [Mode.toGrade, Grade.mul, scaleVec_zero, hadd] using h
  have hv0 : HasQType Γ₂ (.one :: .zero :: zeroVec Γ.length) (.var 0) (rename (· + 1) (OpenObj (.var 0))) := by
    simpa [Γ₂, unitVec, zeroVec, Mode.toGrade] using
      HasQTypeM.var (σ := .one) (Γ := Γ₂) (i := 0) (A₀ := OpenObj (.var 0)) rfl hO₂
  have hsub21 : ∀ u, subst0 u (rename (· + 2) (OpenObj (.var 0))) = rename (· + 1) (OpenObj (.var 0)) := fun u => by
    rw [subst0, psubst_rename, rename_eq_psubst]
    exact psubst_ext (OpenObj (.var 0)) (fun _ => rfl)
  have hb1 : HasQType Γ₂ (.one :: .zero :: γ₁) (.app .one (.app .zero (rename (· + 2) M₁) (.var 1)) (.var 0))
      (rename (· + 1) (OpenObj (.var 0))) := by
    have h := HasQTypeM.app (σ := .one) ha1 hv0
    have hadd : addVec (.zero :: .zero :: γ₁) (.one :: .zero :: zeroVec Γ.length) = .one :: .zero :: γ₁ := by
      simp [addVec, Grade.add, ← hlen₁, addVec_zeroVec_right]
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_one, hadd, hsub21] using h
  have hb2 : HasQType Γ₂ (.one :: .zero :: addVec γ₂ γ₁)
      (.app .one (.app .zero (rename (· + 2) M₂) (.var 1))
        (.app .one (.app .zero (rename (· + 2) M₁) (.var 1)) (.var 0)))
      (rename (· + 1) (OpenObj (.var 0))) := by
    have h := HasQTypeM.app (σ := .one) ha2 hb1
    have hadd : addVec (.zero :: .zero :: γ₂) (.one :: .zero :: γ₁) = .one :: .zero :: addVec γ₂ γ₁ := by
      simp [addVec, Grade.add]
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_one, hadd, hsub21] using h
  have hlam2 := HasQTypeM.lam (q := .one) hO₁ hO₂ (by simpa [Mode.toGrade, Grade.one_mul] using hb2)
  exact HasQTypeM.lam (q := .zero) (HasQTypeM.univ 0) (HasQTypeM.pi (σ := .zero) hO₁ hO₂)
    (by simpa [Mode.toGrade, Grade.mul] using hlam2)

/-- Closed corollary of `compDepMixin_typed_open`. -/
theorem compDepMixin_typed {M₂ M₁ : Term}
    (hM₂ : HasQType [] [] M₂ DepMixin) (hM₁ : HasQType [] [] M₁ DepMixin) :
    HasQType [] [] (compDepMixin M₂ M₁) DepMixin :=
  compDepMixin_typed_open hM₂ hM₁

private theorem subst0_OpenObj (S : Term) :
    subst0 S (OpenObj (.var 0)) = OpenObj S := by
  simp only [OpenObj, openSuiteTy, methodSuiteTy, stateMethodTy, subst0, psubst, rename, liftRen,
    consSub, liftSub, rename_rename]

private theorem subst0_DepMixinBody (S : Term) :
    subst0 S (.pi .one (OpenObj (.var 0)) (rename (· + 1) (OpenObj (.var 0)))) =
      .pi .one (OpenObj S) (rename (· + 1) (OpenObj S)) := by
  have h1 : psubst (consSub S varSub) (OpenObj (.var 0)) = OpenObj S := subst0_OpenObj S
  have h2 : psubst (liftSub (consSub S varSub)) (rename (· + 1) (OpenObj (.var 0))) = rename (· + 1) (OpenObj S) := by
    rw [psubst_rename]
    have hcomp : (fun i => liftSub (consSub S varSub) (i + 1)) = fun i => rename (· + 1) (consSub S varSub i) := rfl
    rw [hcomp, ← rename_psubst, h1]
  simp only [subst0, psubst, h1, h2]

/-- **Open-Context Dependent Mixin Application Typing (`applyDepMixin_typed_open`)**:
Applies any open `M : DepMixin` at any open static state type `St :^0 U₀` to any open `pkg : OpenObj St`. -/
theorem applyDepMixin_typed_open {Γ : Ctx} {γ_m γ_p : Usage} {M St pkg : Term}
    (hM : HasQType Γ γ_m M DepMixin) (hSt : HasZeroType Γ St (.univ 0))
    (hpkg : HasQType Γ γ_p pkg (OpenObj St)) :
    HasQType Γ (addVec γ_m γ_p) (applyDepMixin M St pkg) (OpenObj St) := by
  have hlen_m : γ_m.length = Γ.length := hasQTypeM_length hM
  have h0 : HasQType Γ γ_m (.app .zero M St) (.pi .one (OpenObj St) (rename (· + 1) (OpenObj St))) := by
    have h := HasQTypeM.app (σ := .one) hM (by simpa [Mode.ofGrade, Mode.mul] using hSt)
    rw [subst0_DepMixinBody] at h
    have hadd : addVec γ_m (scaleVec (Grade.mul Mode.one.toGrade .zero) (zeroVec Γ.length)) = γ_m := by
      simp only [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, ← hlen_m, addVec_zeroVec_right]
    rw [hadd] at h
    exact h
  have h1 := HasQTypeM.app (σ := .one) h0 hpkg
  simpa [applyDepMixin, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec_one, subst0_rename_one] using h1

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
  | .box _ A, _, _, hmn, h => scopedBelow_mono_le A hmn h
  | .roll _ A a, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨scopedBelow_mono_le A hmn h.1, scopedBelow_mono_le a hmn h.2⟩
  | .indBox _ A M st s, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨scopedBelow_mono_le A hmn h.1.1.1, scopedBelow_mono_le M (Nat.add_le_add_right hmn 1) h.1.1.2⟩,
        scopedBelow_mono_le st hmn h.1.2⟩, scopedBelow_mono_le s hmn h.2⟩
  | .nuBox _ A, _, _, hmn, h => scopedBelow_mono_le A hmn h
  | .unfoldNu _ A S c s, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨scopedBelow_mono_le A hmn h.1.1.1, scopedBelow_mono_le S hmn h.1.1.2⟩,
        scopedBelow_mono_le c hmn h.1.2⟩, scopedBelow_mono_le s hmn h.2⟩
  | .outNu _ A t, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨scopedBelow_mono_le A hmn h.1, scopedBelow_mono_le t hmn h.2⟩
  | .ibox _ _ A i, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨scopedBelow_mono_le A hmn h.1, scopedBelow_mono_le i hmn h.2⟩
  | .iroll _ _ A i a, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨⟨scopedBelow_mono_le A hmn h.1.1, scopedBelow_mono_le i hmn h.1.2⟩, scopedBelow_mono_le a hmn h.2⟩
  | .indIBox _ _ A M st i s, _, _, hmn, h => by
      simp only [scopedBelow, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨⟨scopedBelow_mono_le A hmn h.1.1.1.1, scopedBelow_mono_le M (Nat.add_le_add_right hmn 2) h.1.1.1.2⟩,
        scopedBelow_mono_le st hmn h.1.1.2⟩, scopedBelow_mono_le i hmn h.1.2⟩, scopedBelow_mono_le s hmn h.2⟩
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
  checkQType_sound (fuel := 180) (convFuel := 24) (by decide +kernel)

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

/-- Also provide the manifest-to-abstract pipeline `abstractObjOf` proving `inStatic` +
`forgetManifest` roundtrips cleanly inside a live computation. -/
def abstractObjOf (cond : Term) : Term :=
  let Pkg := Term.sigma .zero (.univ 0) (OpenObj (.var 0))
  let transformed := applyDepMixin (.app .one selectDepMixin cond) RefinedLedgerState baseRefinedObj
  .app .one (forgetManifest (.univ 0) Pkg RefinedLedgerState)
    (inStatic (.univ 0) (OpenObj (.var 0)) RefinedLedgerState transformed)

theorem abstractObjOf_typed (cond : Term) (hcond : HasQType [] [] cond boolTy) :
    HasQType [] [] (abstractObjOf cond) (.sigma .zero (.univ 0) (OpenObj (.var 0))) := by
  have hsel : HasQType [] [] (.app .one selectDepMixin cond) DepMixin := by
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0, psubst,
      psubst_closed _ (show scopedBelow 0 DepMixin = true from rfl)] using
      HasQTypeM.app selectDepMixin_typed hcond
  have hSt : HasZeroType [] RefinedLedgerState (.univ 0) := RefinedLedgerState_wf []
  have htrans : HasQType [] [] (applyDepMixin (.app .one selectDepMixin cond) RefinedLedgerState baseRefinedObj)
      (OpenObj RefinedLedgerState) :=
    applyDepMixin_typed_open hsel hSt baseRefinedObj_typed
  have hO_wf : HasZeroType [.univ 0] (OpenObj (.var 0)) (.univ 0) :=
    OpenObj_wf (HasZeroType.varAt rfl rfl (HasQTypeM.univ 0))
  have hsub_O : subst0 RefinedLedgerState (OpenObj (.var 0)) = OpenObj RefinedLedgerState :=
    subst0_OpenObj RefinedLedgerState
  have hin := (inStatic_typed_and_zero_cost (HasQTypeM.univ 0) hO_wf hSt (hsub_O.symm ▸ htrans)).1
  have hfm := (forgetManifest_typed_and_zero_cost (HasQTypeM.univ 0) hO_wf hSt).1
  have happ := HasQTypeM.app hfm hin
  have hPkg_cl : scopedBelow 0 (.sigma .zero (.univ 0) (OpenObj (.var 0))) = true := rfl
  rw [rename_closed _ hPkg_cl] at happ
  simpa [abstractObjOf, Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, zeroVec, subst0,
    psubst_closed _ hPkg_cl] using happ

theorem runSelectedLedger_typed (cond : Term) (hcond : HasQType [] [] cond boolTy) :
    HasQType [] [] (runSelectedLedger cond) (.comp natTy) := by
  have hsel : HasQType [] [] (.app .one selectDepMixin cond) DepMixin := by
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0, psubst,
      psubst_closed _ (show scopedBelow 0 DepMixin = true from rfl)] using
      HasQTypeM.app selectDepMixin_typed hcond
  have hSt : HasZeroType [] RefinedLedgerState (.univ 0) := RefinedLedgerState_wf []
  have hSt_cl : scopedBelow 0 RefinedLedgerState = true := rfl
  have htrans : HasQType [] [] (applyDepMixin (.app .one selectDepMixin cond) RefinedLedgerState baseRefinedObj)
      (OpenObj RefinedLedgerState) :=
    applyDepMixin_typed_open hsel hSt baseRefinedObj_typed
  let St := RefinedLedgerState
  let body := Term.letPair .one .one (.comp natTy) (.var 0)
      (.letPair .omega .one (.comp natTy) (.var 0)
        (.unitElim (.comp natTy) (.var 0)
          (.bindComp .one
            (callSuiteMethod .entry St (closeSuite (methodSuiteTy St) (.var 1)) (.var 3))
            (.ret (refineVal (.var 0))))))
  let runner := Term.lam .one (OpenObj St) body
  have hrunner : HasQType [] [] runner (.pi .one (OpenObj St) (.comp natTy)) :=
    checkQType_sound (fuel := 140) (convFuel := 16) (by decide +kernel)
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

/-- **Verified Graded-Heap Machine Witness for Real Dynamic `DepMixin` Selection**:
Instantiates the EXACT same polymorphic `selectDepMixin` (`doubleHookDepMixin` vs `idDepMixin`),
`OpenObj Nat`, `closeSuite`, and `callSuiteMethod .entry` on the verified graded heap machine
(`HeapSemantics.runHeapTrace` + `heapTrace_of_runHeapTrace` + `heap_type_safety`)!
- `cond = true` dynamically selects `doubleHookDepMixin`, firing `closeSuite` + late-bound `self.hook`
  twice on linear state `2` and terminating at `.ret (natLit 5)`!
- `cond = false` dynamically selects `idDepMixin`, firing `closeSuite` + `self.hook` once on linear
  state `2` and terminating at `.ret (natLit 4)`! -/
def baseNatOpenObj : Term :=
  .pair .one natTy (.sigma .omega (openSuiteTy natMethodSuiteTy) .unitTy)
    (natLit 2)
    (.pair .omega (openSuiteTy natMethodSuiteTy) .unitTy baseSuiteGenClosed .star)

theorem baseNatOpenObj_typed : HasQType [] [] baseNatOpenObj (OpenObj natTy) :=
  checkQType_sound (fuel := 120) (convFuel := 12) rfl

def runSelectedNatLedger (cond : Term) : Term :=
  let transformed := applyDepMixin (.app .one selectDepMixin cond) natTy baseNatOpenObj
  .letPair .one .one (.comp natTy)
    transformed
    (.letPair .omega .one (.comp natTy) (.var 0)
      (.unitElim (.comp natTy) (.var 0)
        (callSuiteMethod .entry natTy (closeSuite natMethodSuiteTy (.var 1)) (.var 3))))

theorem runSelectedNatLedger_typed (cond : Term) (hcond : HasQType [] [] cond boolTy) :
    HasQType [] [] (runSelectedNatLedger cond) (.comp natTy) := by
  have hsel : HasQType [] [] (.app .one selectDepMixin cond) DepMixin := by
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0, psubst,
      psubst_closed _ (show scopedBelow 0 DepMixin = true from rfl)] using
      HasQTypeM.app selectDepMixin_typed hcond
  have htrans : HasQType [] [] (applyDepMixin (.app .one selectDepMixin cond) natTy baseNatOpenObj)
      (OpenObj natTy) :=
    applyDepMixin_typed_open hsel HasQTypeM.natTy_wf baseNatOpenObj_typed
  let body := Term.letPair .one .one (.comp natTy) (.var 0)
      (.letPair .omega .one (.comp natTy) (.var 0)
        (.unitElim (.comp natTy) (.var 0)
          (callSuiteMethod .entry natTy (closeSuite natMethodSuiteTy (.var 1)) (.var 3))))
  let runner := Term.lam .one (OpenObj natTy) body
  have hrunner : HasQType [] [] runner (.pi .one (OpenObj natTy) (.comp natTy)) :=
    checkQType_sound (fuel := 120) (convFuel := 12) rfl
  have happ : HasQType [] [] (.app .one runner (applyDepMixin (.app .one selectDepMixin cond) natTy baseNatOpenObj))
      (.comp natTy) := by
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, subst0, psubst] using
      HasQTypeM.app hrunner htrans
  have hstep : Step (.app .one runner (applyDepMixin (.app .one selectDepMixin cond) natTy baseNatOpenObj))
      (runSelectedNatLedger cond) := by
    have hb : Step (.app .one runner (applyDepMixin (.app .one selectDepMixin cond) natTy baseNatOpenObj))
        (subst0 (applyDepMixin (.app .one selectDepMixin cond) natTy baseNatOpenObj) body) := Step.appBeta
    have hsub : subst0 (applyDepMixin (.app .one selectDepMixin cond) natTy baseNatOpenObj) body =
        runSelectedNatLedger cond := rfl
    rwa [hsub] at hb
  exact subject_reductionM happ hstep

private theorem heapTrace_to_steps' {cfg cfg' : HeapConfig} {evs : List HeapEvent}
    (h : HeapTrace cfg evs cfg') : HeapSteps cfg cfg' := by
  induction h with
  | nil _ => exact .refl _
  | cons hs _ ih => exact .step ⟨_, hs⟩ ih

/-- Precomputed verified heap traces for both branches of `runSelectedNatLedger`. -/
def heapTraceSelectTrue : List HeapEvent × HeapConfig :=
  runHeapTrace 76 ⟨[], runSelectedNatLedger trueB⟩

def heapTraceSelectFalse : List HeapEvent × HeapConfig :=
  runHeapTrace 50 ⟨[], runSelectedNatLedger falseB⟩

theorem dynamic_mixin_heap_witness :
    let cfgT0 : HeapConfig := ⟨[], runSelectedNatLedger trueB⟩
    let cfgF0 : HeapConfig := ⟨[], runSelectedNatLedger falseB⟩
    HeapConfigTyped cfgT0 (.comp natTy) ∧
    HeapConfigTyped cfgF0 (.comp natTy) ∧
    HeapTrace cfgT0 heapTraceSelectTrue.1 heapTraceSelectTrue.2 ∧
    HeapTrace cfgF0 heapTraceSelectFalse.1 heapTraceSelectFalse.2 ∧
    substHeap heapTraceSelectTrue.2.heap heapTraceSelectTrue.2.term = .ret (natLit 5) ∧
    substHeap heapTraceSelectFalse.2.heap heapTraceSelectFalse.2.term = .ret (natLit 4) ∧
    HeapConfigTyped heapTraceSelectTrue.2 (.comp natTy) ∧
    HeapConfigTyped heapTraceSelectFalse.2 (.comp natTy) := by
  intro cfgT0 cfgF0
  have hT_ty : HeapConfigTyped cfgT0 (.comp natTy) :=
    initHeapConfig_typed (runSelectedNatLedger_typed trueB HasQTypeM.trueB_typed)
  have hF_ty : HeapConfigTyped cfgF0 (.comp natTy) :=
    initHeapConfig_typed (runSelectedNatLedger_typed falseB HasQTypeM.falseB_typed)
  have hT_tr : HeapTrace cfgT0 heapTraceSelectTrue.1 heapTraceSelectTrue.2 :=
    heapTrace_of_runHeapTrace (Prod.eta _).symm
  have hF_tr : HeapTrace cfgF0 heapTraceSelectFalse.1 heapTraceSelectFalse.2 :=
    heapTrace_of_runHeapTrace (Prod.eta _).symm
  have hT_val : substHeap heapTraceSelectTrue.2.heap heapTraceSelectTrue.2.term = .ret (natLit 5) := by decide
  have hF_val : substHeap heapTraceSelectFalse.2.heap heapTraceSelectFalse.2.term = .ret (natLit 4) := by decide
  have hT_safe : HeapConfigTyped heapTraceSelectTrue.2 (.comp natTy) :=
    (heap_type_safety hT_ty (heapTrace_to_steps' hT_tr)).1
  have hF_safe : HeapConfigTyped heapTraceSelectFalse.2 (.comp natTy) :=
    (heap_type_safety hF_ty (heapTrace_to_steps' hF_tr)).1
  exact ⟨hT_ty, hF_ty, hT_tr, hF_tr, hT_val, hF_val, hT_safe, hF_safe⟩

end DisplayedSelf.Mixin.PhaseModule
