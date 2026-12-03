/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Mixin.Telescope
import DisplayedSelf.Core.DependentIsect

/-!
# Bracha–Cook Open-Recursive Method Suites & Unified Mixin System (`DisplayedSelf.Mixin.OpenSuite`)

Integrates Bracha–Cook late-bound `self` open-recursive method-suite generators (`openSuiteTy`,
`mixinGenTy`, `composeMixinGen`, `closeSuite`) with **linear** state transitions
(`stateMethodTy st := st ⊸ Comp st`) into one unified 7-field dependent object telescope
(`ledgerTele` / `baseLedger`) over `natTy := box ppolyNat` and zero-cost Kopylov–Stump dependent
intersections (`SelfTrueBool`), discharging operational and definitional proofs via `Core.EvalCheck`
(`steps_of_runSteps`, `conv_of_cdIter`). The two boolean methods in `mutualMethods` call
each other through `self`. `mutual_override_dispatch` and `mutual_override_erasure` observe
the changed result in either direction when one method is replaced.
-/

namespace DisplayedSelf.Mixin.OpenSuite

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.DependentIsect
open DisplayedSelf.Mixin.Telescope

/-! ## 1. Open-Recursive Linear Method-Suite Combinators -/

def openSuiteTy (S : Term) : Term := .pi .omega (.comp S) (.comp (rename (· + 1) S))
def mixinGenTy (S : Term) : Term := .pi .omega (openSuiteTy S) (rename (· + 1) (openSuiteTy S))
def composeMixinGen (M G : Term) : Term := .app .omega M G
def closeSuite (S gen : Term) : Term := .fixComp S (.app .omega (rename (· + 1) gen) (.var 0))

theorem closeSuite_typed {S gen : Term} {l : Nat}
    (hS_closed : scopedBelow 0 S = true) (hS_wf : HasZeroType [] S (.univ l))
    (hgen : HasQType [] [] gen (openSuiteTy S)) :
    HasQType [] [] (closeSuite S gen) (.comp S) := by
  have hrenS : ∀ ξ, rename ξ S = S := fun ξ => rename_closed ξ hS_closed
  have hS_wf1 : HasZeroType [.comp S] S (.univ l) := by
    simpa [HasZeroType, zeroVec, rename, hrenS] using hasQTypeM_weaken0 (W := .comp S) hS_wf
  have hgen1 : HasQType [.comp S] [.zero] (rename (· + 1) gen) (.pi .omega (.comp S) (.comp S)) := by
    simpa [openSuiteTy, rename, hrenS] using hasQTypeM_weaken0 (W := .comp S) hgen
  have hself : HasQType [.comp S] [.one] (.var 0) (.comp S) := by
    simpa [unitVec, zeroVec, Mode.toGrade, rename, hrenS] using
      HasQTypeM.var (σ := .one) (Γ := [.comp S]) (i := 0) (A₀ := .comp S) rfl
        (by simpa [rename, hrenS] using HasQTypeM.compTy hS_wf1)
  have happ : HasQType [.comp S] [.omega] (.app .omega (rename (· + 1) gen) (.var 0)) (.comp (rename (· + 1) S)) := by
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, Grade.add,
      subst0, psubst, hrenS, psubst_closed _ hS_closed] using HasQTypeM.app hgen1 hself
  simpa [closeSuite, Mode.toGrade, Grade.mul, scaleVec] using
    HasQTypeM.fixComp (σ := .one) (Γ := []) (γ := []) rfl hS_wf happ

/-- Linear state-transition method type `st ⊸ Comp st` (`.pi .one st (.comp (rename (· + 1) st))`). -/
def stateMethodTy (st : Term) : Term := .pi .one st (.comp (rename (· + 1) st))

/-- Method suite pairing two `ω`-callable linear state methods `(entry, hook)`. -/
def methodSuiteTy (st : Term) : Term := .sigma .omega (stateMethodTy st) (stateMethodTy (rename (· + 1) st))

abbrev natMethodTy      : Term := stateMethodTy natTy
abbrev natMethodSuiteTy : Term := methodSuiteTy natTy

@[simp] private theorem psubst_natMethodSuiteTy (σ : Nat → Term) : psubst σ natMethodSuiteTy = natMethodSuiteTy := rfl
@[simp] private theorem rename_natMethodTy (ξ : Nat → Nat) : rename ξ natMethodTy = natMethodTy := rfl
@[simp] private theorem rename_natMethodSuiteTy (ξ : Nat → Nat) : rename ξ natMethodSuiteTy = natMethodSuiteTy := rfl

/-- Names of the two dynamically dispatched methods in a suite. -/
inductive SuiteMethod where
  | entry | hook

def SuiteMethod.other : SuiteMethod → SuiteMethod
  | .entry => .hook
  | .hook => .entry

private def SuiteMethod.index : SuiteMethod → Nat
  | .entry => 1
  | .hook => 0

/-- Force the suite, select a method, and pass the state to it once. -/
def callSuiteMethod (method : SuiteMethod) (st suite state : Term) : Term :=
  .bindComp .omega suite (.letPair .omega .omega (.comp (rename (· + 2) st)) (.var 0)
    (.app .one (.var method.index) (rename (· + 3) state)))

/-- Dispatch consumes its state vector exactly once. Only the shared suite is promoted. -/
theorem callSuiteMethod_typed (method : SuiteMethod) {st suite state : Term} {Γ : Ctx} {γs γ : Usage} {l : Nat}
    (hsc : scopedBelow 0 st = true) (hst : HasZeroType [] st (.univ l))
    (hs : HasQType Γ γs suite (.comp (methodSuiteTy st))) (ha : HasQType Γ γ state st) :
    HasQType Γ (addVec (scaleVec .omega γs) γ) (callSuiteMethod method st suite state) (.comp st) := by
  have hr (ξ) := rename_closed ξ hsc
  have hp (θ) := psubst_closed θ hsc
  have hw (Δ : Ctx) : HasZeroType Δ st (.univ l) := by
    simpa [HasZeroType, hr, rename, zeroVec] using hasQTypeM_weaken_prefix Δ hst
  let F := stateMethodTy st
  let S := methodSuiteTy st
  have hwF (Δ : Ctx) : HasZeroType Δ F (.univ l) := by
    simpa [F, stateMethodTy, hr, uMax] using
      HasQTypeM.pi (q := .one) (hw Δ) (HasQTypeM.compTy (σ := .zero) (hw (st :: Δ)))
  have hsimp : S = .sigma .omega F F := by simp [S, F, methodSuiteTy, hr]
  have hwS (Δ : Ctx) : HasZeroType Δ S (.univ l) := by
    rw [hsimp]; simpa [uMax] using HasQTypeM.sigma (q := .omega) (hwF Δ) (hwF (F :: Δ))
  have hrF (ξ) : rename ξ F = F := by simp [F, stateMethodTy, hr, rename]
  have hrS (ξ) : rename ξ S = S := by simp [hsimp, rename, hrF]
  let Δ := [F, F, S] ++ Γ
  have harg : HasQType Δ (.zero :: .zero :: .zero :: γ) (rename (· + 3) state) st := by
    simpa [Δ, zeroVec, hr] using hasQTypeM_weaken_prefix [F, F, S] ha
  have hfun : HasQType Δ (.omega :: .omega :: .zero :: zeroVec Γ.length) (.var method.index) F := by
    cases method <;> apply HasQTypeM.subUsage (HasQType.varAt (A₀ := F) rfl (hrF _) (hwF Δ))
    · exact .cons .zero_omega (.cons .one_omega (subUsage_refl _))
    · exact .cons .one_omega (.cons .zero_omega (subUsage_refl _))
  have happ : HasQType Δ (.omega :: .omega :: .zero :: γ)
      (.app .one (.var method.index) (rename (· + 3) state)) (.comp st) := by
    have hpi : F = .pi .one st (.comp st) := by simp [F, stateMethodTy, hr]
    have h := HasQTypeM.app (σ := .one) (q := .one) (B := .comp st) (hpi ▸ hfun) harg
    simpa [Mode.toGrade, addVec, subst0, psubst, hp, ← hasQTypeM_length ha, zero_addVec] using h
  have hv : HasQType (S :: Γ) (.one :: zeroVec Γ.length) (.var 0) S :=
    HasQType.varAt (A₀ := S) rfl (hrS _) (hwS _)
  have hv' : HasQType (S :: Γ) (.one :: zeroVec Γ.length) (.var 0) (.sigma .omega F F) := by
    rw [← hsimp]; exact hv
  have hk := HasQTypeM.letPair (σ := .one) (q := .omega) (r := .omega) (C := .comp st)
    (γ_b := .zero :: γ) (by decide) (hwF _) (hwF _) (HasQTypeM.compTy (hw _)) hv'
    (by simp only [pairMotive, psubst, hp, Mode.toGrade, Grade.mul]; exact happ)
  apply HasQTypeM.bindComp (by decide : Grade.omega ≠ .zero) (hwS Γ) (hw Γ) hs
  simpa [callSuiteMethod, Mode.toGrade, scaleVec, addVec, subst0, psubst, hr, hp,
    ← hasQTypeM_length ha, zero_addVec] using hk

/-- Unpacks `suite : Comp natMethodSuiteTy` and linearly applies `entry : natTy ⊸ Comp natTy` to `arg`. -/
def callSuiteEntry (suite arg : Term) : Term :=
  callSuiteMethod .entry natTy suite arg

/-! ## 2. Derived Positivity Predicate `isPosNat` & Unified `ledgerTele` / `baseLedger` -/

def isPosNatStep : Term :=
  .lam .one (.sumTy .unitTy boolTy) (.caseSum .one boolTy .unitTy boolTy (.var 0) falseB trueB)

def isPosNat (s : Term) : Term := foldBox ppolyNat .unitTy boolTy isPosNatStep s

theorem hasZeroType_isPosNat {Γ : Ctx} {s : Term} (hs : HasZeroType Γ s natTy) :
    HasZeroType Γ (isPosNat s) boolTy := by
  let Γ₁ := Term.sumTy .unitTy boolTy :: Γ
  have hv0 : HasZeroType Γ₁ (.var 0) (.sumTy .unitTy boolTy) :=
    HasQTypeM.var (σ := .zero) (Γ := Γ₁) (i := 0) (A₀ := .sumTy .unitTy boolTy) rfl
      (HasQTypeM.sumTy HasQTypeM.unitTy HasQTypeM.boolTy_wf)
  have hcase : HasZeroType Γ₁ (.caseSum .one boolTy .unitTy boolTy (.var 0) falseB trueB) boolTy := by
    simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, addVec_zeroVec,
      subst0, inlMotive, inrMotive, psubst, boolTy, falseB, trueB] using
      HasQTypeM.caseSum (σ := .zero) (r := .one) (by decide)
        HasQTypeM.unitTy HasQTypeM.boolTy_wf HasQTypeM.boolTy_wf hv0 HasQTypeM.falseB_typed HasQTypeM.trueB_typed
  have hstep : HasQTypeM .zero Γ (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Γ.length))
      isPosNatStep (.pi .one (interpPoly ppolyNat .unitTy boolTy) (rename (· + 1) boolTy)) := by
    simpa [isPosNatStep, interpPoly, ppolyNat, boolTy, rename, Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length] using
      HasQTypeM.lam (HasQTypeM.sumTy HasQTypeM.unitTy HasQTypeM.boolTy_wf) HasQTypeM.boolTy_wf hcase
  simpa [HasZeroType, isPosNat, Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, addVec_zeroVec] using
    foldBox_typed (σ := .zero) (γ_s := zeroVec Γ.length) (zeroVec_length Γ.length) HasQTypeM.unitTy HasQTypeM.boolTy_wf hstep hs

theorem SelfTrueBool_wf (Γ : Ctx) : HasZeroType Γ SelfTrueBool (.univ 0) :=
  selfTrueBool_wf Γ

@[simp] theorem psubst_SelfTrueBool (σ : Nat → Term) : psubst σ SelfTrueBool = SelfTrueBool := psubst_closed σ rfl
@[simp] theorem rename_SelfTrueBool (ξ : Nat → Nat) : rename ξ SelfTrueBool = SelfTrueBool := rename_closed ξ rfl
@[simp] theorem psubst_selfTrue (σ : Nat → Term) : psubst σ selfTrue = selfTrue := psubst_closed σ rfl
@[simp] theorem instEnv_SelfTrueBool (env : List Term) : instEnv env SelfTrueBool = SelfTrueBool := psubst_SelfTrueBool _
@[simp] theorem instEnv_selfTrue (env : List Term) : instEnv env selfTrue = selfTrue := psubst_selfTrue _
@[simp] theorem psubst_isPosNat (σ : Nat → Term) (s : Term) : psubst σ (isPosNat s) = isPosNat (psubst σ s) := by
  have hst : psubst σ isPosNatStep = isPosNatStep := psubst_closed σ rfl; simp [isPosNat, boolTy, psubst, hst]

/-- Unified 7-field dependent object telescope hosting `box ppolyNat`, `SelfTrueBool`,
dependent invariant & proof, and Bracha–Cook open-recursive linear method suite `(gen, methods)`. -/
def ledgerTele : Tele :=
  .cons "State"    .zero  (.univ 0)
  (.cons "init"    .one   (.var 0)
  (.cons "flag"    .one   SelfTrueBool
  (.cons "inv"     .zero  (.pi .zero (.var 2) (.pi .zero SelfTrueBool (.univ 0)))
  (.cons "init_ok" .zero  (.app .zero (.app .zero (.var 0) (.var 2)) (.var 1))
  (.cons "gen"     .omega (openSuiteTy (methodSuiteTy (.var 4)))
  (.cons "methods" .omega (.comp (methodSuiteTy (.var 5))) .nil))))))

/-- Parametric invariant `λ (s :^0 st) (f :^0 SelfTrueBool). Eq boolTy (isPosNat s) (f.base)`. -/
def ledgerInv (st : Term) : Term :=
  .lam .zero st (.lam .zero SelfTrueBool (.eqTy boolTy (isPosNat (.var 1)) (.isectBase (.var 0))))

abbrev ledgerInvRaw    : Term := ledgerInv (.var 2)
abbrev ledgerInvClosed : Term := ledgerInv natTy

/-- Parametric base open generator with linear state custody (`State ⊸ Comp State`):
`entry(s)` dispatches `s` linearly to late-bound `self.hook(s)` and threads the resulting state
through `bindComp .one` into a base `succNat` transition; `hook(s)` returns `ret (succNat s)`. -/
def baseSuiteGen (st : Term) : Term :=
  let st1 := rename (· + 1) st; let st2 := rename (· + 2) st; let st4 := rename (· + 4) st
  .lam .omega (.comp (methodSuiteTy st))
    (.ret (.pair .omega (stateMethodTy st1) (stateMethodTy st2)
      (.lam .one st1
        (.bindComp .one
          (.bindComp .omega (.var 1)
            (.letPair .omega .omega (.comp st4) (.var 0) (.app .one (.var 0) (.var 3))))
          (.ret (succNat (.var 0)))))
      (.lam .one st1 (.ret (succNat (.var 0))))))

abbrev baseSuiteGenRaw    : Term := baseSuiteGen (.var 4)
abbrev baseSuiteGenClosed : Term := baseSuiteGen natTy

/-- Parametric Bracha–Cook mixin wrapper overriding `hook` alone to compose `super.hook` twice
linearly via `bindComp .one`, forwarding late-bound `self` to `super` and leaving `super`'s
`entry` untouched. -/
def doubleStepHookMixin (st : Term) : Term :=
  let st1 := rename (· + 1) st; let st4 := rename (· + 4) st; let st5 := rename (· + 5) st; let st6 := rename (· + 6) st
  .lam .omega (openSuiteTy (methodSuiteTy st))
    (.lam .omega (.comp (methodSuiteTy st1))
      (.bindComp .omega (.app .omega (.var 1) (.var 0))
        (.letPair .omega .omega (.comp (methodSuiteTy st4)) (.var 0)
          (.ret (.pair .omega (stateMethodTy st5) (stateMethodTy st6) (.var 1)
            (.lam .one st5 (.bindComp .one (.app .one (.var 1) (.var 0)) (.app .one (.var 2) (.var 0)))))))))

abbrev doubleStepHookMixinRaw    : Term := doubleStepHookMixin (.var 4)
abbrev doubleStepHookMixinClosed : Term := doubleStepHookMixin natTy

def overriddenSuiteGenClosed : Term := composeMixinGen doubleStepHookMixinClosed baseSuiteGenClosed
def baseClosedSuite          : Term := closeSuite natMethodSuiteTy baseSuiteGenClosed
def overriddenClosedSuite    : Term := closeSuite natMethodSuiteTy overriddenSuiteGenClosed

def baseLedger : ObjVal :=
  [ mkField "State" natTy
  , mkField "init" (natLit 2)
  , mkField "flag" selfTrue
  , mkField "inv" ledgerInvRaw
  , mkField "init_ok" (.refl trueB)
  , mkField "gen" baseSuiteGenRaw
  , mkField "methods" (closeSuite (methodSuiteTy (.var 5)) (.var 0))
  ]

def overrideGenHookMixin : MixinLayer :=
  { overrides := [mkField "gen" (composeMixinGen doubleStepHookMixinRaw baseSuiteGenRaw)] }

def staleInit0Mixin : MixinLayer := { overrides := [mkField "init" (natLit 0)] }
def validInit3Mixin : MixinLayer :=
  { overrides := [mkField "init" (natLit 3), mkField "init_ok" (.refl trueB)] }

/-! ## 3. Compact QTT Typing Helpers & Derivations -/

private theorem qVar {Γ : Ctx} (i : Nat) {A : Term}
    (hlk : lookupCtx Γ i = some A) (hA_cl : scopedBelow 0 A = true) (hA_wf : HasZeroType Γ A (.univ 0)) :
    HasQType Γ (unitVec Γ.length i .one) (.var i) A :=
  HasQType.varAt hlk (rename_closed _ hA_cl) hA_wf

private theorem app0_closed {Γ : Ctx} {f a A B : Term} (hB : psubst (consSub a varSub) B = B)
    (hf : HasZeroType Γ f (.pi .zero A B)) (ha : HasZeroType Γ a A) : HasZeroType Γ (.app .zero f a) B :=
  hB ▸ HasZeroType.app hf ha

private theorem natMethodTy_wf (Γ : Ctx) : HasZeroType Γ natMethodTy (.univ 0) :=
  HasQTypeM.pi HasQTypeM.natTy_wf (HasQTypeM.compTy HasQTypeM.natTy_wf)

private theorem natMethodSuiteTy_wf (Γ : Ctx) : HasZeroType Γ natMethodSuiteTy (.univ 0) :=
  HasQTypeM.sigma (natMethodTy_wf Γ) (natMethodTy_wf (natMethodTy :: Γ))

private theorem openSuiteNat_wf (Γ : Ctx) : HasZeroType Γ (openSuiteTy natMethodSuiteTy) (.univ 0) :=
  HasQTypeM.pi (HasQTypeM.compTy (natMethodSuiteTy_wf Γ)) (HasQTypeM.compTy (natMethodSuiteTy_wf (.comp natMethodSuiteTy :: Γ)))

private theorem qApp {q : Grade} {Γ : Ctx} {γf γa γ : Usage} {f a A B : Term}
    (hq : Mode.ofGrade q = .one) (hB : scopedBelow 0 B = true) (hγ : addVec γf (scaleVec q γa) = γ)
    (hf : HasQType Γ γf f (.pi q A B)) (ha : HasQType Γ γa a A) : HasQType Γ γ (.app q f a) B := by
  have ha' : HasQTypeM (Mode.one.mul (Mode.ofGrade q)) Γ γa a A := by rw [hq]; exact ha
  simpa [Mode.toGrade, Grade.one_mul, hγ, subst0, psubst_closed _ hB] using HasQTypeM.app hf ha'

private theorem qBind {q : Grade} {Γ : Ctx} {γm γk γ : Usage} {A B m k : Term}
    (hq : q ≠ .zero) (hA : HasZeroType Γ A (.univ 0)) (hB : HasZeroType Γ B (.univ 0))
    (hBc : scopedBelow 0 B = true) (hγ : addVec (scaleVec q γm) γk = γ)
    (hm : HasQType Γ γm m (.comp A)) (hk : HasQType (A :: Γ) (q :: γk) k (.comp B)) :
    HasQType Γ γ (.bindComp q m k) (.comp B) := by
  subst hγ
  simpa [Mode.toGrade, Grade.one_mul, rename_closed _ hBc] using
    HasQTypeM.bindComp hq hA hB hm (by simpa [Mode.toGrade, Grade.one_mul, rename_closed _ hBc] using hk)

private theorem qLetPairSuite {Γ : Ctx} {γs γb γ : Usage} {C s b : Term}
    (hC : HasZeroType (natMethodSuiteTy :: Γ) C (.univ 0)) (hCc : scopedBelow 0 C = true)
    (hγ : addVec (scaleVec .omega γs) γb = γ) (hs : HasQType Γ γs s natMethodSuiteTy)
    (hb : HasQType (natMethodTy :: natMethodTy :: Γ) (.omega :: .omega :: γb) b C) :
    HasQType Γ γ (.letPair .omega .omega C s b) C := by
  subst hγ
  simpa [Mode.toGrade, Grade.mul, subst0, psubst_closed _ hCc] using
    HasQTypeM.letPair (σ := .one) (q := .omega) (r := .omega) (by decide)
      (natMethodTy_wf Γ) (natMethodTy_wf (natMethodTy :: Γ)) hC hs
      (by simpa [Mode.toGrade, Grade.mul, pairMotive, psubst_closed _ hCc] using hb)

private theorem qPairSuite {Γ : Ctx} {γa γb γ : Usage} {a b : Term} (hγ : addVec (scaleVec .omega γa) γb = γ)
    (ha : HasQType Γ γa a natMethodTy) (hb : HasQType Γ γb b natMethodTy) :
    HasQType Γ γ (.pair .omega natMethodTy natMethodTy a b) natMethodSuiteTy := by
  simpa [natMethodSuiteTy, methodSuiteTy, rename, Mode.toGrade, Mode.ofGrade, Grade.mul, hγ, subst0, psubst] using
    HasQTypeM.pair (σ := .one) (q := .omega) (natMethodTy_wf Γ) (natMethodTy_wf (natMethodTy :: Γ)) ha hb

private theorem suiteWf_var (Δ : Ctx) (k : Nat) (hlk : lookupCtx Δ k = some (.univ 0)) :
    HasZeroType Δ (methodSuiteTy (.var k)) (.univ 0) :=
  HasQTypeM.sigma
    (HasQTypeM.pi (HasZeroType.varAt hlk rfl (HasQTypeM.univ 0)) (HasQTypeM.compTy (HasZeroType.varAt (Γ := .var k :: Δ) (i := k + 1) hlk rfl (HasQTypeM.univ 0))))
    (HasQTypeM.pi (HasZeroType.varAt (Γ := stateMethodTy (.var k) :: Δ) (i := k + 1) hlk rfl (HasQTypeM.univ 0))
      (HasQTypeM.compTy (HasZeroType.varAt (Γ := .var (k + 1) :: stateMethodTy (.var k) :: Δ) (i := k + 2) hlk rfl (HasQTypeM.univ 0))))

theorem ledgerTele_wf : WfTele [] ledgerTele := by
  dsimp [WfTele, ledgerTele]
  have hSt1 : HasZeroType [.univ 0] (.var 0) (.univ 0) := HasZeroType.varAt rfl rfl (HasQTypeM.univ 0)
  let Γ₃ : Ctx := [SelfTrueBool, .var 0, .univ 0]
  have hInvTy : HasZeroType Γ₃ (.pi .zero (.var 2) (.pi .zero SelfTrueBool (.univ 0))) (.univ 1) :=
    HasQTypeM.pi (HasZeroType.varAt rfl rfl (HasQTypeM.univ 0)) (HasQTypeM.pi (SelfTrueBool_wf (.var 2 :: Γ₃)) (HasQTypeM.univ 0))
  let Γ₄ : Ctx := [.pi .zero (.var 2) (.pi .zero SelfTrueBool (.univ 0)), SelfTrueBool, .var 0, .univ 0]
  have hSt4 : HasZeroType Γ₄ (.var 3) (.univ 0) := HasZeroType.varAt rfl rfl (HasQTypeM.univ 0)
  have hInv4 : HasZeroType Γ₄ (.var 0) (.pi .zero (.var 3) (.pi .zero SelfTrueBool (.univ 0))) :=
    HasZeroType.varAt rfl (by simp [rename]) (HasQTypeM.pi hSt4 (HasQTypeM.pi (SelfTrueBool_wf (.var 3 :: Γ₄)) (HasQTypeM.univ 0)))
  have hOkTy := app0_closed rfl (app0_closed (by simp [psubst]) hInv4 (HasZeroType.varAt (i := 2) rfl rfl hSt4))
    (HasZeroType.varAt (i := 1) rfl (by simp) (SelfTrueBool_wf Γ₄))
  let Γ₅ := Term.app .zero (.app .zero (.var 0) (.var 2)) (.var 1) :: Γ₄
  have hGenTy : HasZeroType Γ₅ (openSuiteTy (methodSuiteTy (.var 4))) (.univ 0) := by
    simpa [HasZeroType, openSuiteTy, methodSuiteTy, stateMethodTy, rename, liftRen, uMax] using
      HasQTypeM.pi (HasQTypeM.compTy (σ := .zero) (suiteWf_var Γ₅ 4 rfl))
        (HasQTypeM.compTy (σ := .zero) (suiteWf_var (.comp (methodSuiteTy (.var 4)) :: Γ₅) 5 rfl))
  exact ⟨⟨1, HasQTypeM.univ 0⟩, ⟨0, hSt1⟩, ⟨0, SelfTrueBool_wf [.var 0, .univ 0]⟩, ⟨1, hInvTy⟩, ⟨0, hOkTy⟩,
    ⟨0, hGenTy⟩, ⟨0, HasQTypeM.compTy (suiteWf_var (openSuiteTy (methodSuiteTy (.var 4)) :: Γ₅) 5 rfl)⟩, trivial⟩

theorem ledgerInvClosed_typed :
    HasZeroType [] ledgerInvClosed (.pi .zero natTy (.pi .zero SelfTrueBool (.univ 0))) := by
  let Γ₂ : Ctx := [SelfTrueBool, natTy]
  exact HasQTypeM.lam HasQTypeM.natTy_wf (HasQTypeM.pi (SelfTrueBool_wf [natTy]) (HasQTypeM.univ 0))
    (HasQTypeM.lam (SelfTrueBool_wf [natTy]) (HasQTypeM.univ 0)
      (HasQTypeM.eqTy HasQTypeM.boolTy_wf (hasZeroType_isPosNat (HasZeroType.varAt (i := 1) rfl rfl HasQTypeM.natTy_wf))
        (HasQTypeM.isectBase (HasZeroType.varAt (i := 0) (A₀ := SelfTrueBool) (A := SelfTrueBool) rfl (by simp) (SelfTrueBool_wf Γ₂)))))

private theorem ledgerInitOk_typed_of_conv (n : Nat)
    (hconv : Conv (.app .zero (.app .zero ledgerInvClosed (natLit n)) selfTrue) (.eqTy boolTy trueB trueB)) :
    HasZeroType [] (.refl trueB) (.app .zero (.app .zero ledgerInvClosed (natLit n)) selfTrue) :=
  HasQTypeM.conv (HasQTypeM.refl HasQTypeM.boolTy_wf HasQTypeM.trueB_typed)
    (app0_closed rfl (app0_closed (by simp [psubst]) ledgerInvClosed_typed (HasQTypeM.natLit_typed n))
      (demote_to_zero isect_zero_cost_erasure.2.1))
    (Conv.symm hconv)

theorem baseSuiteGenClosed_typed : HasQType [] [] baseSuiteGenClosed (openSuiteTy natMethodSuiteTy) := by
  let Γ₂ : Ctx := [natTy, .comp natMethodSuiteTy]
  let Γ₃ : Ctx := [natMethodSuiteTy, natTy, .comp natMethodSuiteTy]
  let Γ₅ : Ctx := [natMethodTy, natMethodTy, natMethodSuiteTy, natTy, .comp natMethodSuiteTy]
  have hcallHook := qBind (Γ := Γ₂) (q := .omega) (γ := [.one, .omega]) (by decide)
    (natMethodSuiteTy_wf _) HasQTypeM.natTy_wf rfl rfl
    (qVar 1 rfl rfl (HasQTypeM.compTy (natMethodSuiteTy_wf _)))
    (qLetPairSuite (Γ := Γ₃) (γ := [.omega, .one, .zero]) (HasQTypeM.compTy HasQTypeM.natTy_wf) rfl rfl
      (qVar 0 rfl rfl (natMethodSuiteTy_wf _))
      (HasQTypeM.subUsage
        (qApp (Γ := Γ₅) (q := .one) (γ := [.one, .zero, .zero, .one, .zero]) rfl rfl rfl
          (qVar 0 rfl rfl (natMethodTy_wf _)) (qVar 3 rfl rfl HasQTypeM.natTy_wf))
        (.cons .one_omega (.cons .zero_omega (subUsage_refl _)))))
  have hentry : HasQType [.comp natMethodSuiteTy] [.omega] _ natMethodTy :=
    HasQTypeM.lam HasQTypeM.natTy_wf (HasQTypeM.compTy HasQTypeM.natTy_wf)
      (qBind (q := .one) (γ := [.one, .omega]) (by decide) HasQTypeM.natTy_wf HasQTypeM.natTy_wf rfl rfl hcallHook
        (HasQTypeM.ret HasQTypeM.natTy_wf (HasQTypeM.succNat_typed (qVar 0 rfl rfl HasQTypeM.natTy_wf))))
  have hhook : HasQType [.comp natMethodSuiteTy] [.zero] _ natMethodTy :=
    HasQTypeM.lam HasQTypeM.natTy_wf (HasQTypeM.compTy HasQTypeM.natTy_wf)
      (HasQTypeM.ret HasQTypeM.natTy_wf (HasQTypeM.succNat_typed (qVar 0 rfl rfl HasQTypeM.natTy_wf)))
  exact HasQTypeM.lam (HasQTypeM.compTy (natMethodSuiteTy_wf [])) (HasQTypeM.compTy (natMethodSuiteTy_wf _))
    (HasQTypeM.ret (natMethodSuiteTy_wf _) (qPairSuite (γ := [.omega]) rfl hentry hhook))

theorem doubleStepHookMixinClosed_typed :
    HasQType [] [] doubleStepHookMixinClosed (mixinGenTy natMethodSuiteTy) := by
  let Γ₂ : Ctx := [.comp natMethodSuiteTy, openSuiteTy natMethodSuiteTy]
  let Γ₃ : Ctx := [natMethodSuiteTy, .comp natMethodSuiteTy, openSuiteTy natMethodSuiteTy]
  let Γ₅ : Ctx := [natMethodTy, natMethodTy, natMethodSuiteTy, .comp natMethodSuiteTy, openSuiteTy natMethodSuiteTy]
  have hcallSuper := qApp (Γ := Γ₂) (q := .omega) (γ := [.omega, .one]) (B := .comp natMethodSuiteTy) rfl rfl rfl
    (qVar 1 rfl rfl (openSuiteNat_wf _)) (qVar 0 rfl rfl (HasQTypeM.compTy (natMethodSuiteTy_wf _)))
  have hnewHook : HasQType Γ₅ [.omega, .zero, .zero, .zero, .zero] _ natMethodTy :=
    HasQTypeM.lam HasQTypeM.natTy_wf (HasQTypeM.compTy HasQTypeM.natTy_wf)
      (qBind (q := .one) (γ := [.one, .omega, .zero, .zero, .zero, .zero]) (by decide) HasQTypeM.natTy_wf HasQTypeM.natTy_wf rfl rfl
        (qApp (Γ := natTy :: Γ₅) (q := .one) (γ := [.one, .one, .zero, .zero, .zero, .zero]) rfl rfl rfl
          (qVar 1 rfl rfl (natMethodTy_wf _)) (qVar 0 rfl rfl HasQTypeM.natTy_wf))
        (qApp (Γ := natTy :: natTy :: Γ₅) (q := .one) (γ := [.one, .zero, .one, .zero, .zero, .zero, .zero]) rfl rfl rfl
          (qVar 2 rfl rfl (natMethodTy_wf _)) (qVar 0 rfl rfl HasQTypeM.natTy_wf)))
  have hlet := qLetPairSuite (Γ := Γ₃) (γ := [.omega, .zero, .zero]) (HasQTypeM.compTy (natMethodSuiteTy_wf _)) rfl rfl
    (qVar 0 rfl rfl (natMethodSuiteTy_wf _))
    (HasQTypeM.ret (natMethodSuiteTy_wf _)
      (qPairSuite (γ := [.omega, .omega, .zero, .zero, .zero]) rfl (qVar 1 rfl rfl (natMethodTy_wf _)) hnewHook))
  exact HasQTypeM.lam (openSuiteNat_wf []) (openSuiteNat_wf _)
    (HasQTypeM.lam (HasQTypeM.compTy (natMethodSuiteTy_wf _)) (HasQTypeM.compTy (natMethodSuiteTy_wf _))
      (qBind (q := .omega) (γ := [.omega, .omega]) (by decide) (natMethodSuiteTy_wf _) (natMethodSuiteTy_wf _) rfl rfl hcallSuper hlet))

theorem overriddenSuiteGenClosed_typed : HasQType [] [] overriddenSuiteGenClosed (openSuiteTy natMethodSuiteTy) :=
  qApp (q := .omega) (B := openSuiteTy natMethodSuiteTy) rfl rfl rfl doubleStepHookMixinClosed_typed baseSuiteGenClosed_typed

/-- Open linear typing of `callSuiteEntry`: `suite` is scaled by `ω`, while `arg` is consumed at
its exact linear usage `γa` (`1 • γa = γa`). -/
theorem callSuiteEntry_typed_open {Γ : Ctx} {γs γa : Usage} {suite arg : Term}
    (hsuite : HasQType Γ γs suite (.comp natMethodSuiteTy)) (harg : HasQType Γ γa arg natTy) :
    HasQType Γ (addVec (scaleVec .omega γs) γa) (callSuiteEntry suite arg) (.comp natTy) :=
  callSuiteMethod_typed .entry rfl HasQTypeM.natTy_wf hsuite harg

theorem callSuiteEntry_typed {suite arg : Term}
    (hsuite : HasQType [] [] suite (.comp natMethodSuiteTy)) (harg : HasQType [] [] arg natTy) :
    HasQType [] [] (callSuiteEntry suite arg) (.comp natTy) :=
  callSuiteEntry_typed_open hsuite harg

/-- Open method bodies in the context of the late-bound self computation. -/
structure OpenMethods where
  entry : Term
  hook : Term

def OpenMethods.override (ms : OpenMethods) : SuiteMethod → Term → OpenMethods
  | .entry, f => { ms with entry := f }
  | .hook, f => { ms with hook := f }

def OpenMethods.generator (st : Term) (ms : OpenMethods) : Term :=
  .lam .omega (.comp (methodSuiteTy st))
    (.ret (.pair .omega (stateMethodTy (rename (· + 1) st))
      (stateMethodTy (rename (· + 2) st)) ms.entry ms.hook))

/-- On a true state, transfer control to the opposite method with a false state.
A false state terminates the interaction. Both methods use the same dynamic self. -/
def dispatchOther (side : SuiteMethod) : Term :=
  .lam .one boolTy (ifBool (.comp boolTy) (.var 0)
    (callSuiteMethod side.other boolTy (.var 1) falseB) (.ret falseB))

def mutualMethods : OpenMethods := ⟨dispatchOther .entry, dispatchOther .hook⟩

/-- A replacement that consumes its input and returns a true state. -/
def returnTrueMethod : Term :=
  .lam .one boolTy (ifBool (.comp boolTy) (.var 0) (.ret trueB) (.ret trueB))

def closeMethods (ms : OpenMethods) : Term :=
  closeSuite (methodSuiteTy boolTy) (ms.generator boolTy)

/-- Overriding either implementation changes the result of the untouched caller. -/
theorem mutual_override_dispatch (changed : SuiteMethod) :
    Steps (callSuiteMethod changed.other boolTy (closeMethods mutualMethods) trueB) (.ret falseB) ∧
    Steps (callSuiteMethod changed.other boolTy
      (closeMethods (mutualMethods.override changed returnTrueMethod)) trueB) (.ret trueB) := by
  cases changed <;> constructor <;> exact steps_of_runSteps (k := 80) rfl

private abbrev BoolSelf := Term.comp (methodSuiteTy boolTy)

private theorem boolMethod_wf (Γ : Ctx) : HasZeroType Γ (stateMethodTy boolTy) (.univ 0) :=
  HasQTypeM.pi HasQTypeM.boolTy_wf (HasQTypeM.compTy HasQTypeM.boolTy_wf)

private theorem boolSuite_wf (Γ : Ctx) : HasZeroType Γ (methodSuiteTy boolTy) (.univ 0) :=
  HasQTypeM.sigma (boolMethod_wf Γ) (boolMethod_wf _)

private def TypedBoolMethod (f : Term) : Prop :=
  HasQType [BoolSelf] [.omega] f (stateMethodTy boolTy)

private theorem dispatchOther_typed (side : SuiteMethod) : TypedBoolMethod (dispatchOther side) := by
  have hself : HasQType [boolTy, BoolSelf] [.zero, .one] (.var 1) BoolSelf :=
    HasQType.varAt (A₀ := BoolSelf) rfl rfl (HasQTypeM.compTy (boolSuite_wf _))
  have hcall := callSuiteMethod_typed side.other rfl HasQTypeM.boolTy_wf hself (HasQTypeM.falseB_typed)
  have hret : HasQType [boolTy, BoolSelf] [.zero, .omega] (.ret falseB) (.comp boolTy) :=
    HasQTypeM.subUsage (HasQTypeM.ret HasQTypeM.boolTy_wf HasQTypeM.falseB_typed) (by decide)
  exact HasQTypeM.lam HasQTypeM.boolTy_wf (HasQTypeM.compTy HasQTypeM.boolTy_wf)
    (ifBool_typed (γ_c := [.one, .zero]) (γ_b := [.zero, .omega]) rfl (HasQTypeM.compTy HasQTypeM.boolTy_wf)
      (HasQType.varAt (i := 0) (A₀ := boolTy) rfl rfl HasQTypeM.boolTy_wf) hcall hret)

private theorem returnTrueMethod_typed : TypedBoolMethod returnTrueMethod := by
  have hret : HasQType [boolTy, BoolSelf] [.zero, .omega] (.ret trueB) (.comp boolTy) :=
    HasQTypeM.subUsage (HasQTypeM.ret HasQTypeM.boolTy_wf HasQTypeM.trueB_typed) (by decide)
  exact HasQTypeM.lam HasQTypeM.boolTy_wf (HasQTypeM.compTy HasQTypeM.boolTy_wf)
    (ifBool_typed (γ_c := [.one, .zero]) (γ_b := [.zero, .omega]) rfl (HasQTypeM.compTy HasQTypeM.boolTy_wf)
      (HasQType.varAt (i := 0) (A₀ := boolTy) rfl rfl HasQTypeM.boolTy_wf) hret hret)

private theorem boolGenerator_typed {ms : OpenMethods} (he : TypedBoolMethod ms.entry)
    (hh : TypedBoolMethod ms.hook) : HasQType [] [] (ms.generator boolTy) (openSuiteTy (methodSuiteTy boolTy)) :=
  HasQTypeM.lam (HasQTypeM.compTy (boolSuite_wf [])) (HasQTypeM.compTy (boolSuite_wf _))
    (HasQTypeM.ret (boolSuite_wf _) (HasQTypeM.pair (σ := .one) (q := .omega)
      (boolMethod_wf _) (boolMethod_wf _) he hh))

/-- Both mutually recursive generators close at the same type, whichever method is replaced. -/
theorem mutual_override_typed (side : SuiteMethod) :
    HasQType [] [] (closeMethods mutualMethods) (.comp (methodSuiteTy boolTy)) ∧
    HasQType [] [] (closeMethods (mutualMethods.override side returnTrueMethod)) (.comp (methodSuiteTy boolTy)) := by
  constructor
  · exact closeSuite_typed rfl (boolSuite_wf _)
      (boolGenerator_typed (dispatchOther_typed .entry) (dispatchOther_typed .hook))
  · apply closeSuite_typed rfl (boolSuite_wf _)
    cases side with
    | entry => exact boolGenerator_typed returnTrueMethod_typed (dispatchOther_typed .hook)
    | hook => exact boolGenerator_typed (dispatchOther_typed .entry) returnTrueMethod_typed

/-- The two dispatch outcomes remain distinguishable in the erased runtime. -/
theorem mutual_override_erasure (changed : SuiteMethod) :
    RFullConv (erase (callSuiteMethod changed.other boolTy (closeMethods mutualMethods) trueB)) (.rRet (erase falseB)) ∧
    RFullConv (erase (callSuiteMethod changed.other boolTy
      (closeMethods (mutualMethods.override changed returnTrueMethod)) trueB)) (.rRet (erase trueB)) ∧
    erase falseB ≠ erase trueB := by
  obtain ⟨hb, ho⟩ := mutual_override_typed changed
  obtain ⟨sb, so⟩ := mutual_override_dispatch changed
  exact ⟨erase_simulation (callSuiteMethod_typed changed.other rfl HasQTypeM.boolTy_wf hb HasQTypeM.trueB_typed) sb,
    erase_simulation (callSuiteMethod_typed changed.other rfl HasQTypeM.boolTy_wf ho HasQTypeM.trueB_typed) so,
    by decide⟩

@[simp] theorem psubst_callSuiteMethod (θ : Nat → Term) (method : SuiteMethod) (st suite state : Term) :
    psubst θ (callSuiteMethod method st suite state) =
      callSuiteMethod method (psubst θ st) (psubst θ suite) (psubst θ state) := by
  cases method <;> simp only [callSuiteMethod, SuiteMethod.index, psubst, liftSub, ← liftSubN_add 2 θ,
    ← liftSubN_add 3 θ] <;> rfl

/-- For any state expression, the base entry takes two successors and the hook override takes three. -/
theorem ledger_entry_steps (state : Term) :
    Steps (callSuiteEntry baseClosedSuite state) (.ret (succNat (succNat state))) ∧
    Steps (callSuiteEntry overriddenClosedSuite state) (.ret (succNat (succNat (succNat state)))) := by
  have base : Steps (callSuiteEntry baseClosedSuite (.var 0)) (.ret (succNat (succNat (.var 0)))) :=
    steps_of_runSteps (k := 30) rfl
  have doubled : Steps (callSuiteEntry overriddenClosedSuite (.var 0)) (.ret (succNat (succNat (succNat (.var 0))))) :=
    steps_of_runSteps (k := 40) rfl
  exact ⟨by simpa only [callSuiteEntry, psubst_callSuiteMethod, psubst, consSub, succNat,
              show psubst (consSub state varSub) baseClosedSuite = baseClosedSuite from psubst_closed _ rfl]
            using base.psubst (consSub state varSub),
         by simpa only [callSuiteEntry, psubst_callSuiteMethod, psubst, consSub, succNat,
              show psubst (consSub state varSub) overriddenClosedSuite = overriddenClosedSuite from psubst_closed _ rfl]
            using doubled.psubst (consSub state varSub)⟩

/-! ## 4. Main Unified Mixin Theorems -/

@[simp] private theorem instEnv_ledgerInvRaw (a b : Term) : instEnv [a, b, natTy] ledgerInvRaw = ledgerInvClosed := by
  simp [instEnv, ledgerInv, psubst, envSub, liftSub, rename]
@[simp] private theorem instEnv_ledgerInvTy (a b : Term) :
    instEnv [a, b, natTy] (.pi .zero (.var 2) (.pi .zero SelfTrueBool (.univ 0))) =
      .pi .zero natTy (.pi .zero SelfTrueBool (.univ 0)) := by simp [instEnv, psubst, envSub]
@[simp] private theorem instEnv_openSuiteTy (a b c d : Term) :
    instEnv [a, b, c, d, natTy] (openSuiteTy (methodSuiteTy (.var 4))) = openSuiteTy natMethodSuiteTy := rfl
@[simp] private theorem instEnv_baseSuiteGenRaw (a b c d : Term) :
    instEnv [a, b, c, d, natTy] baseSuiteGenRaw = baseSuiteGenClosed := rfl
@[simp] private theorem instEnv_overriddenGenRaw (a b c d : Term) :
    instEnv [a, b, c, d, natTy] (composeMixinGen doubleStepHookMixinRaw baseSuiteGenRaw) = overriddenSuiteGenClosed := rfl
@[simp] private theorem instEnv_methodsTy (a b c d e : Term) :
    instEnv [a, b, c, d, e, natTy] (.comp (methodSuiteTy (.var 5))) = .comp natMethodSuiteTy := rfl
@[simp] private theorem instEnv_closeSuite_var0 (g a b c d : Term) (hc : scopedBelow 0 g = true) :
    instEnv [g, a, b, c, d, natTy] (closeSuite (methodSuiteTy (.var 5)) (.var 0)) = closeSuite natMethodSuiteTy g := by
  simp [instEnv, closeSuite, methodSuiteTy, stateMethodTy, psubst, liftSub, envSub, rename, rename_closed (· + 1) hc]

/-- Unified 7-field `baseLedger` checks cleanly over `ledgerTele`. -/
theorem baseLedger_wellTyped : WellTypedObj ledgerTele baseLedger := by
  refine ⟨ledgerTele_wf, by decide, ?_⟩
  dsimp only [WellTypedObjAux, ledgerTele, baseLedger, mkField]
  simp only [instEnv_nil, instEnv_box, instEnv_natLit, instEnv_SelfTrueBool, instEnv_selfTrue,
    instEnv_var_zero, instEnv_var_succ, instEnv_ledgerInvRaw, instEnv_ledgerInvTy,
    instEnv_refl_trueB, instEnv_app, instEnv_openSuiteTy, instEnv_baseSuiteGenRaw, instEnv_methodsTy,
    instEnv_closeSuite_var0 _ _ _ _ _ (show scopedBelow 0 baseSuiteGenClosed = true from rfl), scopedBelow_natLit]
  exact ⟨trivial, rfl, rfl, HasQTypeM.natTy_wf,
    trivial, trivial, rfl, HasQTypeM.natLit_typed 2,
    trivial, rfl, rfl, isect_zero_cost_erasure.2.1,
    trivial, rfl, rfl, ledgerInvClosed_typed,
    trivial, rfl, rfl, ledgerInitOk_typed_of_conv 2 (conv_of_cdIter (j := 10) (k := 0) rfl),
    trivial, rfl, rfl, baseSuiteGenClosed_typed,
    trivial, rfl, rfl, closeSuite_typed rfl (natMethodSuiteTy_wf []) baseSuiteGenClosed_typed, trivial⟩

/-- First-class closed graded `Σ`-reification of `baseLedger`. -/
theorem baseLedger_reifies_to_sigma : HasQType [] [] (ObjVal.toPair ledgerTele baseLedger) ledgerTele.toSigma :=
  wellTypedObj_reifies_to_sigma baseLedger_wellTyped

/-- Overriding `hook` alone via `doubleStepHookMixin` (chaining `super.hook` twice linearly via
`bindComp .one`) redirects unmodified `entry(2)` from `ret 4` to `ret 5` (in both `Steps` via
`steps_of_runSteps` and `RSteps`), frames `"init_ok"` without re-verification, and checks
incrementally via `mixin_override_wellTyped`. -/
theorem override_hook_late_binds_entry_and_frames_init_ok :
    let overriddenObj := applyMixin baseLedger overrideGenHookMixin
    WellTypedObj ledgerTele baseLedger ∧
    lookupInstField ledgerTele baseLedger "methods" = some (.omega, baseClosedSuite, .comp natMethodSuiteTy) ∧
    Steps (callSuiteEntry baseClosedSuite (natLit 2)) (.ret (natLit 4)) ∧
    RFullParSteps (erase (callSuiteEntry baseClosedSuite (natLit 2))) (.rRet (rNat 4)) ∧
    (lookupInstField ledgerTele overriddenObj "init_ok" =
      some (.zero, .refl trueB, .app .zero (.app .zero ledgerInvClosed (natLit 2)) selfTrue) ∧
     HasZeroType [] (.refl trueB) (.app .zero (.app .zero ledgerInvClosed (natLit 2)) selfTrue)) ∧
    WellTypedObj ledgerTele overriddenObj ∧
    lookupInstField ledgerTele overriddenObj "methods" = some (.omega, overriddenClosedSuite, .comp natMethodSuiteTy) ∧
    Steps (callSuiteEntry overriddenClosedSuite (natLit 2)) (.ret (natLit 5)) ∧
    RFullParSteps (erase (callSuiteEntry overriddenClosedSuite (natLit 2))) (.rRet (rNat 5)) := by
  dsimp only
  have hbase_ty : HasQType [] [] (callSuiteEntry baseClosedSuite (natLit 2)) (.comp natTy) :=
    callSuiteEntry_typed (closeSuite_typed rfl (natMethodSuiteTy_wf []) baseSuiteGenClosed_typed) (HasQTypeM.natLit_typed 2)
  have hov_ty : HasQType [] [] (callSuiteEntry overriddenClosedSuite (natLit 2)) (.comp natTy) :=
    callSuiteEntry_typed (closeSuite_typed rfl (natMethodSuiteTy_wf []) overriddenSuiteGenClosed_typed) (HasQTypeM.natLit_typed 2)
  obtain ⟨hbase_steps, hov_steps⟩ := ledger_entry_steps (natLit 2)
  have hframed := dependent_mixin_frame_zero baseLedger_wellTyped
    (show lookupInstField ledgerTele baseLedger "init_ok" =
      some (.zero, .refl trueB, .app .zero (.app .zero ledgerInvClosed (natLit 2)) selfTrue) from rfl)
    (show fieldObligationCone ledgerTele baseLedger "init_ok" = some ["init_ok", "inv", "State", "flag", "init"] from rfl)
    (all_none_of_isNone (ovs := overrideGenHookMixin.overrides) (by decide))
  have hwt_ov : WellTypedObj ledgerTele (applyMixin baseLedger overrideGenHookMixin) := by
    apply mixin_override_wellTyped overrideGenHookMixin rfl rfl baseLedger_wellTyped
    dsimp only [IncrementalMixinObligations, WellTypedObjAux, ledgerTele, baseLedger, overrideGenHookMixin, mkField]
    refine ⟨ite_true_of_all_none (by decide), ite_true_of_all_none (by decide),
      ite_true_of_all_none (by decide), ite_true_of_all_none (by decide),
      ite_true_of_all_none (by decide),
      ite_else_of_not (by decide) ⟨rfl, overriddenSuiteGenClosed_typed⟩,
      ite_else_of_not (by decide) ⟨rfl, ?_⟩, trivial⟩
    change HasQType [] [] (instEnv [overriddenSuiteGenClosed, .refl trueB, ledgerInvClosed, selfTrue, natLit 2, natTy]
      (closeSuite (methodSuiteTy (.var 5)) (.var 0))) (.comp natMethodSuiteTy)
    rw [instEnv_closeSuite_var0 _ _ _ _ _ rfl]
    exact closeSuite_typed rfl (natMethodSuiteTy_wf []) overriddenSuiteGenClosed_typed
  refine ⟨baseLedger_wellTyped, rfl, hbase_steps, erasure_soundness_comp (n := 4) hbase_ty hbase_steps,
    hframed, hwt_ov, rfl, hov_steps, erasure_soundness_comp (n := 5) hov_ty hov_steps⟩

def extendWithDownstreamProofMixin : MixinLayer :=
  { overrides       := []
    extensionTele   := .cons "recheck_ok" .zero (.app .zero (.app .zero (.var 3) (.var 5)) (.var 4)) .nil
    extensionValues := [mkField "recheck_ok" (.refl trueB)] }

def extendedLedgerTele : Tele := extendTele ledgerTele extendWithDownstreamProofMixin
def extendedLedgerObj  : ObjVal := applyMixin baseLedger extendWithDownstreamProofMixin

/-- Overriding upstream `"gen"` still frames downstream `"recheck_ok"` via its transitive dependency cone. -/
theorem upstream_disjoint_override_frames_downstream_proof :
    WellTypedObj extendedLedgerTele extendedLedgerObj ∧
    lookupInstField extendedLedgerTele (applyMixin extendedLedgerObj overrideGenHookMixin) "recheck_ok" =
      some (.zero, .refl trueB, .app .zero (.app .zero ledgerInvClosed (natLit 2)) selfTrue) ∧
    HasZeroType [] (.refl trueB) (.app .zero (.app .zero ledgerInvClosed (natLit 2)) selfTrue) := by
  have hwf_ext : WfTele (Tele.pushCtx [] ledgerTele) extendWithDownstreamProofMixin.extensionTele := by
    let Γ₇ := Tele.pushCtx [] ledgerTele
    have hSt7 : HasZeroType Γ₇ (.var 6) (.univ 0) := HasZeroType.varAt rfl rfl (HasQTypeM.univ 0)
    have hInv7 : HasZeroType Γ₇ (.var 3) (.pi .zero (.var 6) (.pi .zero SelfTrueBool (.univ 0))) :=
      HasZeroType.varAt rfl (by simp [rename]) (HasQTypeM.pi hSt7 (HasQTypeM.pi (SelfTrueBool_wf (.var 6 :: Γ₇)) (HasQTypeM.univ 0)))
    exact ⟨⟨0, app0_closed rfl (app0_closed (by simp [psubst]) hInv7 (HasZeroType.varAt (i := 5) rfl rfl hSt7))
      (HasZeroType.varAt (i := 4) rfl (by simp) (SelfTrueBool_wf Γ₇))⟩, trivial⟩
  have hwt_ext : WellTypedObj extendedLedgerTele extendedLedgerObj := by
    apply mixin_composition_wellTyped (M := extendWithDownstreamProofMixin)
      baseLedger_wellTyped hwf_ext (by decide) (by decide)
    dsimp only [IncrementalMixinObligations, ledgerTele, baseLedger, extendWithDownstreamProofMixin, mkField, WellTypedObjAux]
    exact ⟨ite_true_of_all_none (by decide), ite_true_of_all_none (by decide),
      ite_true_of_all_none (by decide), ite_true_of_all_none (by decide),
      ite_true_of_all_none (by decide), ite_true_of_all_none (by decide),
      ite_true_of_all_none (by decide), rfl, rfl, rfl,
      ledgerInitOk_typed_of_conv 2 (conv_of_cdIter (j := 10) (k := 0) rfl), trivial⟩
  have hframed := dependent_mixin_frame_zero hwt_ext
    (show lookupInstField extendedLedgerTele extendedLedgerObj "recheck_ok" =
      some (.zero, .refl trueB, .app .zero (.app .zero ledgerInvClosed (natLit 2)) selfTrue) from rfl)
    (show fieldObligationCone extendedLedgerTele extendedLedgerObj "recheck_ok" =
      some ["recheck_ok", "inv", "State", "flag", "init"] from rfl)
    (all_none_of_isNone (ovs := overrideGenHookMixin.overrides) (by decide))
  exact ⟨hwt_ext, hframed.1, hframed.2⟩

/-- Overriding `"init" := 0` while retaining stale `refl trueB` is provably ill-typed. -/
theorem stale_override_rejected : ¬ WellTypedObj ledgerTele (applyMixin baseLedger staleInit0Mixin) := by
  intro hwt
  have hok : HasZeroType [] (.refl trueB) (.app .zero (.app .zero ledgerInvClosed (natLit 0)) selfTrue) :=
    wellTypedObj_lookup hwt
      (show lookupInstField ledgerTele (applyMixin baseLedger staleInit0Mixin) "init_ok" =
        some (.zero, .refl trueB, .app .zero (.app .zero ledgerInvClosed (natLit 0)) selfTrue) from rfl)
  obtain ⟨_, hconv1⟩ := refl_typing_inv hok
  obtain ⟨_, htf, _⟩ := subType_eqTy_inv
    (SubType.trans hconv1 (SubType.conv (conv_of_cdIter (j := 8) (k := 0) rfl)))
  exact true_ne_false_conv htf

/-- Overriding `"init" := 3` together with a valid `"init_ok"` proof checks cleanly. -/
theorem valid_override_accepted : WellTypedObj ledgerTele (applyMixin baseLedger validInit3Mixin) := by
  apply mixin_override_wellTyped validInit3Mixin rfl rfl baseLedger_wellTyped
  dsimp only [IncrementalMixinObligations, WellTypedObjAux, ledgerTele, baseLedger, validInit3Mixin, mkField]
  exact ⟨ite_true_of_all_none (by decide),
    ite_else_of_not (by decide) ⟨rfl, HasQTypeM.natLit_typed 3⟩,
    ite_true_of_all_none (by decide), ite_true_of_all_none (by decide),
    ite_else_of_not (by decide)
      ⟨rfl, ledgerInitOk_typed_of_conv 3 (conv_of_cdIter (j := 10) (k := 0) rfl)⟩,
    ite_true_of_all_none (by decide), ite_true_of_all_none (by decide), trivial⟩

/-- `"State"`, `"inv"`, and `"init_ok"` are absent at runtime, `"flag"` erases in `0` steps to
`erase trueB`, and `erase (ObjVal.toPair ...)` is directly unboxed with zero `.rPair .rUnit` cells. -/
theorem baseLedger_erasure_unboxed :
    (eraseObj ledgerTele baseLedger).map Prod.fst = ["init", "flag", "gen", "methods"] ∧
    lookupRObj (eraseObj ledgerTele baseLedger) "State" = none ∧
    lookupRObj (eraseObj ledgerTele baseLedger) "inv" = none ∧
    lookupRObj (eraseObj ledgerTele baseLedger) "init_ok" = none ∧
    lookupRObj (eraseObj ledgerTele baseLedger) "flag" = some (erase trueB) ∧
    lookupRObj (eraseObj ledgerTele baseLedger) "init" = some (rNat 2) ∧
    erase (ObjVal.toPair ledgerTele baseLedger) =
      .rPair (rNat 2) (.rPair (erase trueB) (.rPair (erase baseSuiteGenClosed) (.rPair (erase baseClosedSuite) .rUnit))) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [erase_toPair_unboxed ledgerTele baseLedger]
  simp [eraseObj, evalFields, eraseEvaluatedFields, runtimeFieldsToRPair, ledgerTele, baseLedger,
    mkField, baseClosedSuite, erase_natLit, isect_zero_cost_erasure.2.2.2.1, rTrue, trueB, erase,
    instEnv_closeSuite_var0 _ _ _ _ _ (show scopedBelow 0 baseSuiteGenClosed = true from rfl)]

/-! ## 5. Parametric Open-Context Mixin Factory (`parametricLedgerObj`) -/

/-- Ambient open context for a parametric ledger factory:
- index `1`: linear initial state `s₀ :^1 natTy`,
- index `0`: erased dependent positivity proof `pf₀ :^0 ledgerInvClosed s₀ selfTrue`. -/
abbrev paramLedgerCtx : Ctx :=
  [.app .zero (.app .zero ledgerInvClosed (.var 0)) selfTrue, natTy]

/-- Ambient usage vector: `pf₀` is `0`-graded (erased), `s₀` is `1`-graded (linear custody). -/
abbrev paramLedgerUsage : Usage := [.zero, .one]

/-- Parametric 7-field open ledger object over `ledgerTele` in `paramLedgerCtx ; [.zero, .one]`:
`"init"` consumes the ambient linear state `s₀` (`.var 2` at field depth 1), while `"init_ok"`
references the ambient erased invariant proof `pf₀` (`.var 4` at field depth 4). -/
def parametricLedgerObj : ObjVal :=
  [ mkField "State" natTy
  , mkField "init" (.var 2)
  , mkField "flag" selfTrue
  , mkField "inv" ledgerInvRaw
  , mkField "init_ok" (.var 4)
  , mkField "gen" baseSuiteGenRaw
  , mkField "methods" (closeSuite (methodSuiteTy (.var 5)) (.var 0))
  ]

private theorem weakenClosed {σ : Mode} (Δ : Ctx) {t A : Term}
    (ht_cl : scopedBelow 0 t = true) (hA_cl : scopedBelow 0 A = true)
    (ht : HasQTypeM σ [] [] t A) :
    HasQTypeM σ Δ (zeroVec Δ.length) t A := by
  have hw := hasQTypeM_weaken_prefix Δ ht
  simpa [rename_closed _ ht_cl, rename_closed _ hA_cl] using hw

private theorem subUsage_right_of_add_omega {α β γ : Usage}
    (h1 : α.length = β.length) (hsub : SubUsage (addVec (scaleVec .omega α) β) γ) :
    SubUsage β γ := by
  induction α generalizing β γ with
  | nil =>
    cases β with
    | nil => exact hsub
    | cons _ _ => cases h1
  | cons a as ih =>
    cases β with
    | nil => cases h1
    | cons b bs =>
      cases γ with
      | nil => cases hsub
      | cons c cs =>
        simp only [List.length_cons, Nat.succ.injEq] at h1
        simp only [scaleVec, addVec] at hsub
        cases hsub with
        | cons hg hrest =>
          refine SubUsage.cons ?_ (ih h1 hrest)
          cases a <;> cases b <;> cases c <;> first | exact hg | exact Grade.subGrade_omega _ | cases hg

private theorem paramLedgerProofTy_wf :
    HasZeroType paramLedgerCtx (.app .zero (.app .zero ledgerInvClosed (.var 1)) selfTrue) (.univ 0) := by
  have hinv : HasZeroType paramLedgerCtx ledgerInvClosed
      (.pi .zero natTy (.pi .zero SelfTrueBool (.univ 0))) :=
    weakenClosed paramLedgerCtx rfl rfl ledgerInvClosed_typed
  have hs : HasZeroType paramLedgerCtx (.var 1) natTy :=
    HasZeroType.varAt (i := 1) rfl rfl HasQTypeM.natTy_wf
  have hfl : HasZeroType paramLedgerCtx selfTrue SelfTrueBool :=
    weakenClosed paramLedgerCtx rfl rfl (demote_to_zero isect_zero_cost_erasure.2.1)
  exact app0_closed rfl (app0_closed (by simp [psubst]) hinv hs) hfl

/-- The parametric 7-field open ledger checks in `paramLedgerCtx ; [.zero, .one]`, consuming the
ambient linear initial state `s₀` exactly once while keeping `pf₀` at erased grade `0`. -/
theorem parametricLedger_wellTyped_open :
    WellTypedObjIn paramLedgerCtx paramLedgerUsage ledgerTele parametricLedgerObj := by
  refine ⟨wfTele_weaken_closed paramLedgerCtx ledgerTele_wf, by decide, ?_⟩
  have hinit : HasQType paramLedgerCtx [.zero, .one] (.var 1) natTy :=
    HasQType.varAt (Γ := paramLedgerCtx) (i := 1) (A₀ := natTy) rfl rfl HasQTypeM.natTy_wf
  have hflag : HasQType paramLedgerCtx [.zero, .zero] selfTrue SelfTrueBool :=
    weakenClosed paramLedgerCtx rfl rfl isect_zero_cost_erasure.2.1
  have hinv : HasZeroType paramLedgerCtx ledgerInvClosed
      (.pi .zero natTy (.pi .zero SelfTrueBool (.univ 0))) :=
    weakenClosed paramLedgerCtx rfl rfl ledgerInvClosed_typed
  have hok : HasZeroType paramLedgerCtx (.var 0)
      (.app .zero (.app .zero ledgerInvClosed (.var 1)) selfTrue) :=
    HasZeroType.varAt (Γ := paramLedgerCtx) (i := 0) rfl
      (by simp [rename, rename_closed (· + 1) (show scopedBelow 0 ledgerInvClosed = true from rfl),
        rename_closed (· + 1) (show scopedBelow 0 selfTrue = true from rfl)])
      paramLedgerProofTy_wf
  have hgen : HasQType paramLedgerCtx [.zero, .zero] baseSuiteGenClosed (openSuiteTy natMethodSuiteTy) :=
    weakenClosed paramLedgerCtx rfl rfl baseSuiteGenClosed_typed
  have hmeth : HasQType paramLedgerCtx [.zero, .zero] baseClosedSuite (.comp natMethodSuiteTy) :=
    weakenClosed paramLedgerCtx rfl rfl (closeSuite_typed rfl (natMethodSuiteTy_wf []) baseSuiteGenClosed_typed)
  dsimp only [WellTypedObjAuxIn, ledgerTele, parametricLedgerObj, mkField]
  simp only [instEnv_nil, instEnv_box, instEnv_SelfTrueBool, instEnv_selfTrue,
    instEnv_var_zero, instEnv_var_succ, instEnv_ledgerInvRaw, instEnv_ledgerInvTy,
    instEnv_app, instEnv_openSuiteTy, instEnv_baseSuiteGenRaw, instEnv_methodsTy,
    instEnv_closeSuite_var0 _ _ _ _ _ (show scopedBelow 0 baseSuiteGenClosed = true from rfl)]
  exact ⟨trivial, rfl, rfl, [.zero, .zero], [.zero, .one], subUsage_refl _, HasQTypeM.natTy_wf,
    trivial, rfl, rfl, [.zero, .one], [.zero, .zero], subUsage_refl _, hinit,
    trivial, rfl, rfl, [.zero, .zero], [.zero, .zero], subUsage_refl _, hflag,
    trivial, rfl, rfl, [.zero, .zero], [.zero, .zero], subUsage_refl _, hinv,
    trivial, rfl, rfl, [.zero, .zero], [.zero, .zero], subUsage_refl _, hok,
    trivial, rfl, rfl, [.zero, .zero], [.zero, .zero], subUsage_refl _, hgen,
    trivial, rfl, rfl, [.zero, .zero], [.zero, .zero], subUsage_refl _, hmeth,
    subUsage_refl _⟩

/-- First-class open graded `Σ`-reification of `parametricLedgerObj` in `paramLedgerCtx ; [.zero, .one]`,
with the `0`-graded ambient proof parameter `pf₀` (index `0`) provably absent from its erased code. -/
theorem parametricLedger_reifies_to_sigma_open :
    HasQType paramLedgerCtx paramLedgerUsage
      (ObjVal.toPair ledgerTele parametricLedgerObj) ledgerTele.toSigma ∧
    rFreeIn 0 (erase (ObjVal.toPair ledgerTele parametricLedgerObj)) = false := by
  have hsig := wellTypedObj_reifies_to_sigma_open parametricLedger_wellTyped_open
  exact ⟨hsig, erase_unused_of_zero_grade hsig 0 rfl⟩

/-- Applying the disjoint `overrideGenHookMixin` (`doubleStepHookMixin`) to `parametricLedgerObj`
*before* instantiating ambient `s₀`/`pf₀`:
1. Frames `"init_ok"` in `paramLedgerCtx` without re-checking it (`dependent_mixin_frame_zero_open`),
2. Incrementally typechecks the overridden open object in `paramLedgerCtx ; [.zero, .one]`
   (`mixin_override_wellTyped_open`), and
3. Certifies via `erased_fields_absent_at_runtime_open` that `"init_ok"` is absent at runtime,
   `"init"` erases to `.rVar 1`, and the `0`-graded ambient proof `pf₀` never occurs free in `"init"`. -/
theorem parametricLedger_override_frames_open :
    let overriddenOpen := applyMixin parametricLedgerObj overrideGenHookMixin
    (lookupInstField ledgerTele overriddenOpen "init_ok" =
      some (.zero, .var 0, .app .zero (.app .zero ledgerInvClosed (.var 1)) selfTrue) ∧
     HasZeroType paramLedgerCtx (.var 0)
       (.app .zero (.app .zero ledgerInvClosed (.var 1)) selfTrue)) ∧
    WellTypedObjIn paramLedgerCtx paramLedgerUsage ledgerTele overriddenOpen ∧
    (lookupRObj (eraseObj ledgerTele overriddenOpen) "init_ok" = none ∧
     lookupRObj (eraseObj ledgerTele overriddenOpen) "init" = some (.rVar 1) ∧
     rFreeIn 0 (erase (.var 1)) = false) := by
  dsimp only
  have hframed := dependent_mixin_frame_zero_open parametricLedger_wellTyped_open
    (show lookupInstField ledgerTele parametricLedgerObj "init_ok" =
      some (.zero, .var 0, .app .zero (.app .zero ledgerInvClosed (.var 1)) selfTrue) from rfl)
    (show fieldObligationCone ledgerTele parametricLedgerObj "init_ok" =
      some ["init_ok", "inv", "State", "flag", "init"] from rfl)
    (all_none_of_isNone (ovs := overrideGenHookMixin.overrides) (by decide))
  have hov_gen : HasQType paramLedgerCtx [.zero, .zero] overriddenSuiteGenClosed (openSuiteTy natMethodSuiteTy) :=
    weakenClosed paramLedgerCtx rfl rfl overriddenSuiteGenClosed_typed
  have hov_meth : HasQType paramLedgerCtx [.zero, .zero] overriddenClosedSuite (.comp natMethodSuiteTy) :=
    weakenClosed paramLedgerCtx rfl rfl (closeSuite_typed rfl (natMethodSuiteTy_wf []) overriddenSuiteGenClosed_typed)
  have hwt_ov : WellTypedObjIn paramLedgerCtx paramLedgerUsage ledgerTele
      (applyMixin parametricLedgerObj overrideGenHookMixin) := by
    apply mixin_override_wellTyped_open overrideGenHookMixin rfl rfl parametricLedger_wellTyped_open
    dsimp only [IncrementalMixinObligationsIn, WellTypedObjAuxIn, ledgerTele,
      parametricLedgerObj, overrideGenHookMixin, mkField]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; intro _ _ _ _ h0; refine ⟨_, h0, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; intro _ _ _ _ h1; refine ⟨_, h1, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; intro _ _ _ _ h2; refine ⟨_, h2, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; intro _ _ _ _ h3; refine ⟨_, h3, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; intro _ _ _ _ h4; refine ⟨_, h4, ?_⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    refine ⟨rfl, fun γ_hd5 γ_tl5 hlen_hd5 hlen_tl5 h5 => ?_⟩
    refine ⟨[.zero, .zero], γ_tl5, ?_, hov_gen, ?_⟩
    · have h5' := subUsage_right_of_add_omega (hlen_hd5.trans hlen_tl5.symm) h5
      rcases γ_tl5 with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hlen_tl5
      have hz5 : addVec (scaleVec .omega [.zero, .zero]) [a, b] = [a, b] := by
        cases a <;> cases b <;> rfl
      rw [hz5]; exact h5'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
      refine ⟨rfl, fun γ_hd6 γ_tl6 hlen_hd6 hlen_tl6 h6 => ?_⟩
      refine ⟨[.zero, .zero], γ_tl6, ?_, ?_, fun hnil => hnil⟩
      · have h6' := subUsage_right_of_add_omega (hlen_hd6.trans hlen_tl6.symm) h6
        rcases γ_tl6 with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hlen_tl6
        have hz6 : addVec (scaleVec .omega [.zero, .zero]) [a, b] = [a, b] := by
          cases a <;> cases b <;> rfl
        rw [hz6]; exact h6'
      · change HasQType paramLedgerCtx [.zero, .zero]
          (instEnv [overriddenSuiteGenClosed, .var 0, ledgerInvClosed, selfTrue, .var 1, natTy]
            (closeSuite (methodSuiteTy (.var 5)) (.var 0))) (.comp natMethodSuiteTy)
        rw [instEnv_closeSuite_var0 _ _ _ _ _ rfl]
        exact hov_meth
  have her_ok := (erased_fields_absent_at_runtime_open hwt_ov hframed.1).1 rfl
  have her_init := (erased_fields_absent_at_runtime_open hwt_ov
    (show lookupInstField ledgerTele (applyMixin parametricLedgerObj overrideGenHookMixin) "init" =
      some (.one, .var 1, natTy) from rfl)).2 (by decide)
  exact ⟨hframed, hwt_ov, her_ok.1, her_init.1, her_init.2.2 0 rfl⟩

/-- Universal factory instantiation via `wellTypedObjIn_substAt` + `wellTypedObjIn_subst`:
supplying *any* closed linear initial state `s :^1 natTy` and *any* erased invariant proof
`pf :^0 ledgerInvClosed s selfTrue` instantiates both `parametricLedgerObj` and its pre-overridden
mixin layer into closed well-typed objects over `ledgerTele`. -/
theorem parametricLedger_instantiate_any {s pf : Term}
    (hs : HasQType [] [] s natTy)
    (hpf : HasZeroType [] pf (.app .zero (.app .zero ledgerInvClosed s) selfTrue)) :
    WellTypedObj ledgerTele (substObj pf (substObjAt 1 s parametricLedgerObj)) ∧
    WellTypedObj ledgerTele (substObj pf (substObjAt 1 s (applyMixin parametricLedgerObj overrideGenHookMixin))) := by
  have htele : substTele pf (substTeleAt 1 s ledgerTele) = ledgerTele := by
    rw [substTeleAt_closed 1 s ledgerTele_wf, substTele, substTeleAt_closed 0 pf ledgerTele_wf]
  have hinst : ∀ obj, WellTypedObjIn paramLedgerCtx paramLedgerUsage ledgerTele obj →
      WellTypedObj ledgerTele (substObj pf (substObjAt 1 s obj)) := by
    intro obj hopen
    have hstep1 := wellTypedObjIn_substAt
      (Γ₁ := [.app .zero (.app .zero ledgerInvClosed (.var 0)) selfTrue])
      (Γ₂ := []) (γ₁ := [.zero]) (γ₂ := []) (γ_a := []) (q := .one) (A := natTy) (a := s)
      rfl hopen hs
    have hctx1 : substCtx s [.app .zero (.app .zero ledgerInvClosed (.var 0)) selfTrue] =
        [.app .zero (.app .zero ledgerInvClosed s) selfTrue] := by
      simp [substCtx, substAt, psubst, substAtSub,
        psubst_closed _ (show scopedBelow 0 ledgerInvClosed = true from rfl)]
    rw [hctx1] at hstep1
    have hstep2 := wellTypedObjIn_subst (Γ := []) (γ := []) (γ_a := []) (q := .zero) hstep1 hpf
    simp only [List.length_cons, List.length_nil, Nat.zero_add, addVec, scaleVec] at hstep2
    rw [htele] at hstep2
    exact wellTypedObj_iff_open_nil.mpr hstep2
  exact ⟨hinst _ parametricLedger_wellTyped_open, hinst _ parametricLedger_override_frames_open.2.1⟩

/-- Concrete instantiation of the parametric open-context factory at linear state `natLit 2` and
erased proof `refl trueB`: recovers `baseLedger` and `applyMixin baseLedger overrideGenHookMixin`
definitionally (`rfl`), certifying that open framing commutes with instantiation and dispatches
`entry(2)` to `ret 5`. -/
theorem parametricLedger_instantiate_closed :
    let instBase := substObj (.refl trueB) (substObjAt 1 (natLit 2) parametricLedgerObj)
    let instOver := substObj (.refl trueB)
      (substObjAt 1 (natLit 2) (applyMixin parametricLedgerObj overrideGenHookMixin))
    substTele (.refl trueB) (substTeleAt 1 (natLit 2) ledgerTele) = ledgerTele ∧
    instBase = baseLedger ∧
    instOver = applyMixin baseLedger overrideGenHookMixin ∧
    WellTypedObj ledgerTele instBase ∧
    WellTypedObj ledgerTele instOver ∧
    Steps (callSuiteEntry overriddenClosedSuite (natLit 2)) (.ret (natLit 5)) := by
  have ⟨hb, ho⟩ := parametricLedger_instantiate_any (HasQTypeM.natLit_typed 2)
    (ledgerInitOk_typed_of_conv 2 (conv_of_cdIter (j := 10) (k := 0) rfl))
  exact ⟨rfl, rfl, rfl, hb, ho, (ledger_entry_steps (natLit 2)).2⟩

end DisplayedSelf.Mixin.OpenSuite
