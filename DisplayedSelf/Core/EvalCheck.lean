/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Erasure

/-!
# Kernel Reflection & Derived Polynomial Catamorphism (`DisplayedSelf.Core.EvalCheck`)

This module provides:
1. The pure (`fixComp`-free) operational fragment (`PureStep`, `PureSteps`) embedding simultaneously
   into operational `Steps` and definitional conversion `Conv`.
2. Parameterized single-step evaluation and fuel-bounded interpreters (`stepOptAux`,
   `pureStepOpt`/`pureRunSteps`, `stepOpt`/`runSteps`, `rStepOpt`/`rRunSteps`) with reflection
   soundness theorems (`pureSteps_of_pureRunSteps`, `steps_of_runSteps`, `conv_of_pureRunSteps`,
   `rSteps_of_rRunSteps`) and iterated complete-development reflection (`cdIter`, `conv_of_cdIter`).
3. Derived non-dependent polynomial catamorphism (`forgetAllPoly`, `foldBox`) over `Term.indBox`,
   together with QTT typing (`forgetAllPoly_typed`, `foldBox_typed`), pure β-reduction
   (`foldBox_roll_pureSteps`), and derived linear conditional (`ifBool`, `ifBool_typed`,
   `ifBool_true_pureSteps`, `ifBool_false_pureSteps`).
-/

namespace DisplayedSelf.Core

open DisplayedSelf.Core.Grades

/-! ## Pure (`fixComp`-Free) Operational Fragment (`PureStep`, `PureSteps`) -/

/-- The `fixComp`-free fragment of `Step`: every `PureStep` is simultaneously an operational
`Step` and a single parallel reduction `ParRed` (hence a definitional conversion `Conv`). -/
inductive PureStep : Term → Term → Prop where
  | appFun {q : Grade} {f f' a : Term} :
      PureStep f f' → PureStep (.app q f a) (.app q f' a)
  | appBeta {q : Grade} {A body a : Term} :
      PureStep (.app q (.lam q A body) a) (subst0 a body)
  | letPairScrut {q r : Grade} {C s s' body : Term} :
      PureStep s s' → PureStep (.letPair q r C s body) (.letPair q r C s' body)
  | letPairBeta {q r : Grade} {C A B a b body : Term} :
      PureStep (.letPair q r C (.pair q A B a b) body) (subst2 a b body)
  | eqElimScrut {A C r x y p p' : Term} :
      PureStep p p' → PureStep (.eqElim A C r x y p) (.eqElim A C r x y p')
  | eqElimBeta {A C r x y z : Term} :
      PureStep (.eqElim A C r x y (.refl z)) r
  | absurdScrut {A e e' : Term} :
      PureStep e e' → PureStep (.absurd A e) (.absurd A e')
  | unitElimScrut {C u u' body : Term} :
      PureStep u u' → PureStep (.unitElim C u body) (.unitElim C u' body)
  | unitElimBeta {C body : Term} :
      PureStep (.unitElim C .star body) body
  | caseSumScrut {r : Grade} {C A B s s' l b : Term} :
      PureStep s s' → PureStep (.caseSum r C A B s l b) (.caseSum r C A B s' l b)
  | caseSumInl {r : Grade} {C A B A₀ B₀ a l b : Term} :
      PureStep (.caseSum r C A B (.inl A₀ B₀ a) l b) (subst0 a l)
  | caseSumInr {r : Grade} {C A B A₀ B₀ a l b : Term} :
      PureStep (.caseSum r C A B (.inr A₀ B₀ a) l b) (subst0 a b)
  | indBoxScrut {P : PPolyDesc} {Pa M step s s' : Term} :
      PureStep s s' → PureStep (.indBox P Pa M step s) (.indBox P Pa M step s')
  | indBoxBeta {P : PPolyDesc} {Pa Pb M step v : Term} :
      PureStep (.indBox P Pa M step (.roll P Pb v))
        (.app .one (.app .zero step v)
          (liftAllPoly P Pa (.box P Pa) M
            (.lam .one (.box P Pa)
              (.indBox P (rename (· + 1) Pa) (rename (liftRen (· + 1)) M)
                (rename (· + 1) step) (.var 0))) v))
  | outNuScrut {P : PPolyDesc} {Pa t t' : Term} :
      PureStep t t' → PureStep (.outNu P Pa t) (.outNu P Pa t')
  | outNuBeta {P : PPolyDesc} {Pa Pb S coalg seed : Term} :
      PureStep (.outNu P Pa (.unfoldNu P Pb S coalg seed))
        (mapPoly P Pa S (.nuBox P Pa)
          (.lam .one S
            (.unfoldNu P (rename (· + 1) Pa) (rename (· + 1) S) (rename (· + 1) coalg) (.var 0)))
          (.app .one coalg seed))
  | indIBoxScrut {I : PPolyDesc} {D : IPolyDesc} {Pa M step idx s s' : Term} :
      PureStep s s' → PureStep (.indIBox I D Pa M step idx s) (.indIBox I D Pa M step idx s')
  | indIBoxBeta {I : PPolyDesc} {D : IPolyDesc} {Pa Pb M step idx idx' v : Term} :
      PureStep (.indIBox I D Pa M step idx (.iroll I D Pb idx' v))
        (.app .one (.app .zero (.app .zero step idx') v)
          (liftAllIPoly I D D Pa [idx'] M
            (.lam .zero (.box I .unitTy)
              (.lam .one (.ibox I D (rename (· + 1) Pa) (.var 0))
                (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M)
                  (rename (· + 2) step) (.var 1) (.var 0)))) v))
  | isectBaseCong {m m' : Term} :
      PureStep m m' → PureStep (.isectBase m) (.isectBase m')
  | isectBaseBeta {A B w p : Term} :
      PureStep (.isectBase (.isectIntro A B w p)) w
  | isectFiberCong {m m' : Term} :
      PureStep m m' → PureStep (.isectFiber m) (.isectFiber m')
  | isectFiberBeta {A B w p : Term} :
      PureStep (.isectFiber (.isectIntro A B w p)) p
  | retCong {e e' : Term} :
      PureStep e e' → PureStep (.ret e) (.ret e')
  | bindLeft {q : Grade} {m m' k : Term} :
      PureStep m m' → PureStep (.bindComp q m k) (.bindComp q m' k)
  | bindRet {q : Grade} {v k : Term} :
      PureStep (.bindComp q (.ret v) k) (subst0 v k)

/-- Reflexive-transitive closure of `PureStep`. -/
inductive PureSteps : Term → Term → Prop where
  | refl (t : Term) : PureSteps t t
  | step {t₁ t₂ t₃ : Term} : PureStep t₁ t₂ → PureSteps t₂ t₃ → PureSteps t₁ t₃

/-- Substitution transports an evaluation step, including evaluation in an open eliminator. -/
theorem PureStep.psubst {t u : Term} (h : PureStep t u) (θ : Nat → Term) :
    PureStep (Core.psubst θ t) (Core.psubst θ u) := by
  induction h <;>
    simp only [Core.psubst, psubst_subst0_comm, psubst_subst2_comm,
      psubst_liftAllPoly, psubst_mapPoly, psubst_liftAllIPoly, List.map_cons, List.map_nil,
      psubst_lift1_shift, psubst_lift2_shift]
  case indBoxBeta P Pa Pb M step v =>
    rw [show Core.psubst (liftSub (liftSub θ)) (rename (liftRen (· + 1)) M) = _ from liftSubN_lift_add 1 θ M]
    exact .indBoxBeta
  case outNuBeta P Pa Pb S coalg seed =>
    exact .outNuBeta
  case indIBoxBeta I D Pa Pb M step idx idx' v =>
    have hM : Core.psubst (liftSub (liftSub (liftSub (liftSub θ)))) (rename (liftRen (liftRen (· + 2))) M) =
        rename (liftRen (liftRen (· + 2))) (Core.psubst (liftSub (liftSub θ)) M) := by
      have := liftSubN_lift2_add 2 θ M; simpa [liftSubN] using this
    have hv1 : liftSub (liftSub θ) 1 = .var 1 := rfl
    rw [hM, hv1]
    exact .indIBoxBeta
  all_goals solve | constructor | constructor <;> assumption

/-- Every evaluation of an open term remains valid at arbitrary actual arguments. -/
theorem PureSteps.psubst {t u : Term} (h : PureSteps t u) (θ : Nat → Term) :
    PureSteps (Core.psubst θ t) (Core.psubst θ u) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (hs.psubst θ) ih

theorem PureSteps.single {t₁ t₂ : Term} (h : PureStep t₁ t₂) : PureSteps t₁ t₂ :=
  PureSteps.step h (PureSteps.refl t₂)

theorem PureSteps.trans {t₁ t₂ t₃ : Term} (h₁ : PureSteps t₁ t₂) (h₂ : PureSteps t₂ t₃) :
    PureSteps t₁ t₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact PureSteps.step hs (ih h₂)

theorem pureStep_to_step {t u : Term} (h : PureStep t u) : Step t u := by
  induction h with
  | appFun _ ih => exact Step.appFun ih
  | appBeta => exact Step.appBeta
  | letPairScrut _ ih => exact Step.letPairScrut ih
  | letPairBeta => exact Step.letPairBeta
  | eqElimScrut _ ih => exact Step.eqElimScrut ih
  | eqElimBeta => exact Step.eqElimBeta
  | absurdScrut _ ih => exact Step.absurdScrut ih
  | unitElimScrut _ ih => exact Step.unitElimScrut ih
  | unitElimBeta => exact Step.unitElimBeta
  | caseSumScrut _ ih => exact Step.caseSumScrut ih
  | caseSumInl => exact Step.caseSumInl
  | caseSumInr => exact Step.caseSumInr
  | indBoxScrut _ ih => exact Step.indBoxScrut ih
  | indBoxBeta => exact Step.indBoxBeta
  | outNuScrut _ ih => exact Step.outNuScrut ih
  | outNuBeta => exact Step.outNuBeta
  | indIBoxScrut _ ih => exact Step.indIBoxScrut ih
  | indIBoxBeta => exact Step.indIBoxBeta
  | isectBaseCong _ ih => exact Step.isectBaseCong ih
  | isectBaseBeta => exact Step.isectBaseBeta
  | isectFiberCong _ ih => exact Step.isectFiberCong ih
  | isectFiberBeta => exact Step.isectFiberBeta
  | retCong _ ih => exact Step.retCong ih
  | bindLeft _ ih => exact Step.bindLeft ih
  | bindRet => exact Step.bindRet

theorem pureSteps_to_steps {t u : Term} (h : PureSteps t u) : Steps t u := by
  induction h with
  | refl _ => exact Steps.refl _
  | step hs _ ih => exact Steps.step (pureStep_to_step hs) ih

theorem pureStep_to_parRed {t u : Term} (h : PureStep t u) : ParRed t u := by
  induction h with
  | appFun _ ih => exact ParRed.appCong ih (ParRed.refl _)
  | appBeta => exact ParRed.appBeta (ParRed.refl _) (ParRed.refl _)
  | letPairScrut _ ih => exact ParRed.letPairCong (ParRed.refl _) ih (ParRed.refl _)
  | letPairBeta => exact ParRed.letPairBeta (ParRed.refl _) (ParRed.refl _) (ParRed.refl _)
  | eqElimScrut _ ih =>
      exact ParRed.eqElimCong (ParRed.refl _) (ParRed.refl _) (ParRed.refl _)
        (ParRed.refl _) (ParRed.refl _) ih
  | eqElimBeta => exact ParRed.eqElimBeta (ParRed.refl _)
  | absurdScrut _ ih => exact ParRed.absurdCong (ParRed.refl _) ih
  | unitElimScrut _ ih => exact ParRed.unitElimCong (ParRed.refl _) ih (ParRed.refl _)
  | unitElimBeta => exact ParRed.unitElimBeta (ParRed.refl _)
  | caseSumScrut _ ih =>
      exact ParRed.caseSumCong (ParRed.refl _) (ParRed.refl _) (ParRed.refl _)
        ih (ParRed.refl _) (ParRed.refl _)
  | caseSumInl => exact ParRed.caseSumInl (ParRed.refl _) (ParRed.refl _)
  | caseSumInr => exact ParRed.caseSumInr (ParRed.refl _) (ParRed.refl _)
  | indBoxScrut _ ih => exact ParRed.indBoxCong (ParRed.refl _) (ParRed.refl _) (ParRed.refl _) ih
  | indBoxBeta =>
      exact ParRed.indBoxBeta (ParRed.refl _) (ParRed.refl _) (ParRed.refl _) (ParRed.refl _)
  | outNuScrut _ ih => exact ParRed.outNuCong (ParRed.refl _) ih
  | outNuBeta =>
      exact ParRed.outNuBeta (ParRed.refl _) (ParRed.refl _) (ParRed.refl _) (ParRed.refl _)
  | indIBoxScrut _ ih =>
      exact ParRed.indIBoxCong (ParRed.refl _) (ParRed.refl _) (ParRed.refl _) (ParRed.refl _) ih
  | indIBoxBeta =>
      exact ParRed.indIBoxBeta (ParRed.refl _) (ParRed.refl _) (ParRed.refl _) (ParRed.refl _)
        (ParRed.refl _)
  | isectBaseCong _ ih => exact ParRed.isectBaseCong ih
  | isectBaseBeta => exact ParRed.isectBaseBeta (ParRed.refl _)
  | isectFiberCong _ ih => exact ParRed.isectFiberCong ih
  | isectFiberBeta => exact ParRed.isectFiberBeta (ParRed.refl _)
  | retCong _ ih => exact ParRed.ret ih
  | bindLeft _ ih => exact ParRed.bindCong ih (ParRed.refl _)
  | bindRet => exact ParRed.bindRet (ParRed.refl _) (ParRed.refl _)

theorem pureSteps_to_conv {t u : Term} (h : PureSteps t u) : Conv t u := by
  induction h with
  | refl _ => exact Conv.refl _
  | step hs _ ih => exact Conv.trans (Conv.par (pureStep_to_parRed hs)) ih

theorem PureSteps.appFun {q : Grade} {f f' a : Term} (h : PureSteps f f') :
    PureSteps (.app q f a) (.app q f' a) := by
  induction h with
  | refl _ => exact PureSteps.refl _
  | step hs _ ih => exact PureSteps.step (PureStep.appFun hs) ih

theorem PureSteps.letPairScrut {q r : Grade} {C s s' body : Term} (h : PureSteps s s') :
    PureSteps (.letPair q r C s body) (.letPair q r C s' body) := by
  induction h with
  | refl _ => exact PureSteps.refl _
  | step hs _ ih => exact PureSteps.step (PureStep.letPairScrut hs) ih

theorem pureSteps_eqElimScrut {A C r x y p p' : Term} (h : PureSteps p p') :
    PureSteps (.eqElim A C r x y p) (.eqElim A C r x y p') := by
  induction h with
  | refl _ => exact PureSteps.refl _
  | step hs _ ih => exact PureSteps.step (PureStep.eqElimScrut hs) ih

theorem PureSteps.unitElimScrut {C u u' body : Term} (h : PureSteps u u') :
    PureSteps (.unitElim C u body) (.unitElim C u' body) := by
  induction h with
  | refl _ => exact PureSteps.refl _
  | step hs _ ih => exact PureSteps.step (PureStep.unitElimScrut hs) ih

theorem PureSteps.caseSumScrut {r : Grade} {C A B s s' l b : Term} (h : PureSteps s s') :
    PureSteps (.caseSum r C A B s l b) (.caseSum r C A B s' l b) := by
  induction h with
  | refl _ => exact PureSteps.refl _
  | step hs _ ih => exact PureSteps.step (PureStep.caseSumScrut hs) ih

theorem PureSteps.indBoxScrut {P : PPolyDesc} {Pa M step s s' : Term} (h : PureSteps s s') :
    PureSteps (.indBox P Pa M step s) (.indBox P Pa M step s') := by
  induction h with
  | refl _ => exact PureSteps.refl _
  | step hs _ ih => exact PureSteps.step (PureStep.indBoxScrut hs) ih

theorem PureSteps.outNuScrut {P : PPolyDesc} {Pa t t' : Term} (h : PureSteps t t') :
    PureSteps (.outNu P Pa t) (.outNu P Pa t') := by
  induction h with
  | refl _ => exact PureSteps.refl _
  | step hs _ ih => exact PureSteps.step (PureStep.outNuScrut hs) ih

theorem PureSteps.indIBoxScrut {I : PPolyDesc} {D : IPolyDesc} {Pa M step idx s s' : Term}
    (h : PureSteps s s') :
    PureSteps (.indIBox I D Pa M step idx s) (.indIBox I D Pa M step idx s') := by
  induction h with
  | refl _ => exact PureSteps.refl _
  | step hs _ ih => exact PureSteps.step (PureStep.indIBoxScrut hs) ih

theorem PureSteps.isectBaseCong {m m' : Term} (h : PureSteps m m') :
    PureSteps (.isectBase m) (.isectBase m') := by
  induction h with
  | refl _ => exact PureSteps.refl _
  | step hs _ ih => exact PureSteps.step (PureStep.isectBaseCong hs) ih

theorem PureSteps.isectFiberCong {m m' : Term} (h : PureSteps m m') :
    PureSteps (.isectFiber m) (.isectFiber m') := by
  induction h with
  | refl _ => exact PureSteps.refl _
  | step hs _ ih => exact PureSteps.step (PureStep.isectFiberCong hs) ih

theorem PureSteps.retCong {e e' : Term} (h : PureSteps e e') :
    PureSteps (.ret e) (.ret e') := by
  induction h with
  | refl _ => exact PureSteps.refl _
  | step hs _ ih => exact PureSteps.step (PureStep.retCong hs) ih

theorem PureSteps.bindLeft {q : Grade} {m m' k : Term} (h : PureSteps m m') :
    PureSteps (.bindComp q m k) (.bindComp q m' k) := by
  induction h with
  | refl _ => exact PureSteps.refl _
  | step hs _ ih => exact PureSteps.step (PureStep.bindLeft hs) ih

/-! ## Kernel Reflection for `PureSteps`, `Steps`, `RSteps`, and `Conv` -/

/-- Parameterized deterministic single-step evaluator for `λ_GDS`:
`allowFix = false` restricts to `PureStep`; `allowFix = true` covers full `Step`. -/
def stepOptAux (allowFix : Bool) : Term → Option Term
  | .app q f a =>
      match f with
      | .lam q' _ body => if q' = q then some (subst0 a body) else none
      | _ => (stepOptAux allowFix f).map (fun f' => .app q f' a)
  | .letPair q r C s body =>
      match s with
      | .pair q' _ _ a b => if q' = q then some (subst2 a b body) else none
      | _ => (stepOptAux allowFix s).map (fun s' => .letPair q r C s' body)
  | .eqElim A C r x y p =>
      match p with
      | .refl _ => some r
      | _ => (stepOptAux allowFix p).map (fun p' => .eqElim A C r x y p')
  | .absurd A e => (stepOptAux allowFix e).map (fun e' => .absurd A e')
  | .unitElim C u body =>
      match u with
      | .star => some body
      | _ => (stepOptAux allowFix u).map (fun u' => .unitElim C u' body)
  | .caseSum r C A B s l b =>
      match s with
      | .inl _ _ a => some (subst0 a l)
      | .inr _ _ a => some (subst0 a b)
      | _ => (stepOptAux allowFix s).map (fun s' => .caseSum r C A B s' l b)
  | .indBox P Pa M step s =>
      match s with
      | .roll P' _ v =>
          if P' = P then
            some (.app .one (.app .zero step v)
              (liftAllPoly P Pa (.box P Pa) M
                (.lam .one (.box P Pa)
                  (.indBox P (rename (· + 1) Pa) (rename (liftRen (· + 1)) M)
                    (rename (· + 1) step) (.var 0))) v))
          else none
      | _ => (stepOptAux allowFix s).map (fun s' => .indBox P Pa M step s')
  | .outNu P Pa t =>
      match t with
      | .unfoldNu P' _ S coalg seed =>
          if P' = P then
            some (mapPoly P Pa S (.nuBox P Pa)
              (.lam .one S
                (.unfoldNu P (rename (· + 1) Pa) (rename (· + 1) S) (rename (· + 1) coalg) (.var 0)))
              (.app .one coalg seed))
          else none
      | _ => (stepOptAux allowFix t).map (Term.outNu P Pa)
  | .indIBox I D Pa M step idx s =>
      match s with
      | .iroll I' D' _ idx' v =>
          if I' = I ∧ D' = D then
            some (.app .one (.app .zero (.app .zero step idx') v)
              (liftAllIPoly I D D Pa [idx'] M
                (.lam .zero (.box I .unitTy)
                  (.lam .one (.ibox I D (rename (· + 1) Pa) (.var 0))
                    (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M)
                      (rename (· + 2) step) (.var 1) (.var 0)))) v))
          else none
      | _ => (stepOptAux allowFix s).map (fun s' => .indIBox I D Pa M step idx s')
  | .isectBase m =>
      match m with
      | .isectIntro _ _ w _ => some w
      | _ => (stepOptAux allowFix m).map Term.isectBase
  | .isectFiber m =>
      match m with
      | .isectIntro _ _ _ p => some p
      | _ => (stepOptAux allowFix m).map Term.isectFiber
  | .ret e => (stepOptAux allowFix e).map Term.ret
  | .bindComp q m k =>
      match m with
      | .ret v => some (subst0 v k)
      | _ => (stepOptAux allowFix m).map (fun m' => .bindComp q m' k)
  | .fixComp A body => if allowFix then some (subst0 (.fixComp A body) body) else none
  | _ => none

/-- Deterministic single-step evaluator for the pure (`fixComp`-free) fragment of `λ_GDS`. -/
def pureStepOpt : Term → Option Term := stepOptAux false

/-- Deterministic single-step operational evaluator for full `λ_GDS` (including `fixComp`). -/
def stepOpt : Term → Option Term := stepOptAux true

private def StepRel : Bool → Term → Term → Prop
  | false => PureStep
  | true  => Step

private theorem of_optMap {α β : Type} {o : Option α} {f : α → β} {b : β}
    (h : o.map f = some b) : ∃ a, o = some a ∧ f a = b :=
  Option.map_eq_some_iff.mp h

private theorem stepOptAux_sound (allowFix : Bool) {t res : Term}
    (h : stepOptAux allowFix t = some res) : StepRel allowFix t res := by
  induction t generalizing res with
  | app q f a ihf _ =>
    unfold stepOptAux at h
    split at h
    · split at h
      · next hq => subst hq; cases h; cases allowFix <;> first | exact PureStep.appBeta | exact Step.appBeta
      · cases h
    · obtain ⟨f', hf', rfl⟩ := of_optMap h
      have ih := ihf hf'
      cases allowFix <;> first | exact PureStep.appFun ih | exact Step.appFun ih
  | letPair q r C s body _ ihs _ =>
    unfold stepOptAux at h
    split at h
    · split at h
      · next hq => subst hq; cases h; cases allowFix <;> first | exact PureStep.letPairBeta | exact Step.letPairBeta
      · cases h
    · obtain ⟨s', hs', rfl⟩ := of_optMap h
      have ih := ihs hs'
      cases allowFix <;> first | exact PureStep.letPairScrut ih | exact Step.letPairScrut ih
  | eqElim A C r x y p _ _ _ _ _ ihp =>
    unfold stepOptAux at h
    split at h
    · cases h; cases allowFix <;> first | exact PureStep.eqElimBeta | exact Step.eqElimBeta
    · obtain ⟨p', hp', rfl⟩ := of_optMap h
      have ih := ihp hp'
      cases allowFix <;> first | exact PureStep.eqElimScrut ih | exact Step.eqElimScrut ih
  | absurd A e _ ihe =>
    unfold stepOptAux at h
    obtain ⟨e', he', rfl⟩ := of_optMap h
    have ih := ihe he'
    cases allowFix <;> first | exact PureStep.absurdScrut ih | exact Step.absurdScrut ih
  | unitElim C u body _ ihu _ =>
    unfold stepOptAux at h
    split at h
    · cases h; cases allowFix <;> first | exact PureStep.unitElimBeta | exact Step.unitElimBeta
    · obtain ⟨u', hu', rfl⟩ := of_optMap h
      have ih := ihu hu'
      cases allowFix <;> first | exact PureStep.unitElimScrut ih | exact Step.unitElimScrut ih
  | caseSum r C A B s l b _ _ _ ihs _ _ =>
    unfold stepOptAux at h
    split at h
    · cases h; cases allowFix <;> first | exact PureStep.caseSumInl | exact Step.caseSumInl
    · cases h; cases allowFix <;> first | exact PureStep.caseSumInr | exact Step.caseSumInr
    · obtain ⟨s', hs', rfl⟩ := of_optMap h
      have ih := ihs hs'
      cases allowFix <;> first | exact PureStep.caseSumScrut ih | exact Step.caseSumScrut ih
  | indBox P Pa M step s _ _ _ ihs =>
    unfold stepOptAux at h
    split at h
    · split at h
      · next hP => subst hP; cases h; cases allowFix <;> first | exact PureStep.indBoxBeta | exact Step.indBoxBeta
      · cases h
    · obtain ⟨s', hs', rfl⟩ := of_optMap h
      have ih := ihs hs'
      cases allowFix <;> first | exact PureStep.indBoxScrut ih | exact Step.indBoxScrut ih
  | outNu P Pa t _ iht =>
    unfold stepOptAux at h
    split at h
    · split at h
      · next hP => subst hP; cases h; cases allowFix <;> first | exact PureStep.outNuBeta | exact Step.outNuBeta
      · cases h
    · obtain ⟨t', ht', rfl⟩ := of_optMap h
      have ih := iht ht'
      cases allowFix <;> first | exact PureStep.outNuScrut ih | exact Step.outNuScrut ih
  | indIBox I D Pa M step idx s _ _ _ _ ihs =>
    unfold stepOptAux at h
    split at h
    · split at h
      · next hID =>
        obtain ⟨rfl, rfl⟩ := hID
        cases h
        cases allowFix <;> first | exact PureStep.indIBoxBeta | exact Step.indIBoxBeta
      · cases h
    · obtain ⟨s', hs', rfl⟩ := of_optMap h
      have ih := ihs hs'
      cases allowFix <;> first | exact PureStep.indIBoxScrut ih | exact Step.indIBoxScrut ih
  | isectBase m ihm =>
    unfold stepOptAux at h
    split at h
    · cases h; cases allowFix <;> first | exact PureStep.isectBaseBeta | exact Step.isectBaseBeta
    · obtain ⟨m', hm', rfl⟩ := of_optMap h
      have ih := ihm hm'
      cases allowFix <;> first | exact PureStep.isectBaseCong ih | exact Step.isectBaseCong ih
  | isectFiber m ihm =>
    unfold stepOptAux at h
    split at h
    · cases h; cases allowFix <;> first | exact PureStep.isectFiberBeta | exact Step.isectFiberBeta
    · obtain ⟨m', hm', rfl⟩ := of_optMap h
      have ih := ihm hm'
      cases allowFix <;> first | exact PureStep.isectFiberCong ih | exact Step.isectFiberCong ih
  | ret e ihe =>
    unfold stepOptAux at h
    obtain ⟨e', he', rfl⟩ := of_optMap h
    have ih := ihe he'
    cases allowFix <;> first | exact PureStep.retCong ih | exact Step.retCong ih
  | bindComp q m k ihm _ =>
    unfold stepOptAux at h
    split at h
    · cases h; cases allowFix <;> first | exact PureStep.bindRet | exact Step.bindRet
    · obtain ⟨m', hm', rfl⟩ := of_optMap h
      have ih := ihm hm'
      cases allowFix <;> first | exact PureStep.bindLeft ih | exact Step.bindLeft ih
  | fixComp A body =>
    unfold stepOptAux at h
    cases allowFix with
    | false => cases h
    | true => cases h; exact Step.fixUnfold
  | _ => cases h

theorem pureStepOpt_sound {t res : Term} (h : pureStepOpt t = some res) : PureStep t res :=
  stepOptAux_sound false h

theorem stepOpt_sound {t res : Term} (h : stepOpt t = some res) : Step t res :=
  stepOptAux_sound true h

private theorem stepOptAux_enabled {b : Bool} {t u : Term} (h : StepRel b t u) : (stepOptAux b t).isSome := by
  cases b <;> induction h <;> unfold stepOptAux
  all_goals try first | rfl | simp only [and_self, ite_true, Option.isSome_some]
  all_goals try split
  all_goals first
    | rfl
    | assumption
    | (simp_all only [Option.isSome_map, stepOptAux, Option.isSome_none, reduceCtorEq])

/-- The evaluator reports a normal form exactly when the indicated step relation is stuck. -/
private theorem stepOptAux_none_iff (b : Bool) (t : Term) :
    stepOptAux b t = none ↔ ∀ u, ¬ StepRel b t u := by
  constructor
  · intro hn u hu
    have h := stepOptAux_enabled hu
    rw [hn] at h; contradiction
  · intro h
    cases e : stepOptAux b t with
    | none => rfl
    | some u =>
      cases b
      · exact False.elim (h u (pureStepOpt_sound e))
      · exact False.elim (h u (stepOpt_sound e))

theorem stepOpt_none_iff (t : Term) : stepOpt t = none ↔ ∀ u, ¬ Step t u :=
  stepOptAux_none_iff true t

theorem pureStepOpt_none_iff (t : Term) : pureStepOpt t = none ↔ ∀ u, ¬ PureStep t u :=
  stepOptAux_none_iff false t

/-- Fuel-bounded pure operational interpreter. -/
def pureRunSteps : Nat → Term → Term
  | 0, t     => t
  | k + 1, t =>
      match pureStepOpt t with
      | some t' => pureRunSteps k t'
      | none    => t

theorem pureSteps_of_pureRunSteps {k : Nat} {t u : Term} (h : pureRunSteps k t = u) :
    PureSteps t u := by
  induction k generalizing t with
  | zero => exact h ▸ PureSteps.refl t
  | succ k ih =>
    simp only [pureRunSteps] at h
    cases hs : pureStepOpt t with
    | none => rw [hs] at h; exact h ▸ PureSteps.refl t
    | some t' => rw [hs] at h; exact PureSteps.step (pureStepOpt_sound hs) (ih h)

theorem steps_of_pureRunSteps {k : Nat} {t u : Term} (h : pureRunSteps k t = u) :
    Steps t u :=
  pureSteps_to_steps (pureSteps_of_pureRunSteps h)

theorem conv_of_pureRunSteps {k : Nat} {t u : Term} (h : pureRunSteps k t = u) :
    Conv t u :=
  pureSteps_to_conv (pureSteps_of_pureRunSteps h)

/-- Fuel-bounded operational interpreter for full `λ_GDS`. -/
def runSteps : Nat → Term → Term
  | 0, t     => t
  | k + 1, t =>
      match stepOpt t with
      | some t' => runSteps k t'
      | none    => t

/-- **Operational Reflection (`steps_of_runSteps`)**:
If `runSteps k t = u` (discharged by `rfl` on concrete terms), then `Steps t u`. -/
theorem steps_of_runSteps {k : Nat} {t u : Term} (h : runSteps k t = u) : Steps t u := by
  induction k generalizing t with
  | zero => exact h ▸ Steps.refl t
  | succ k ih =>
    simp only [runSteps] at h
    cases hs : stepOpt t with
    | none => rw [hs] at h; exact h ▸ Steps.refl t
    | some t' => rw [hs] at h; exact Steps.step (stepOpt_sound hs) (ih h)

/-- Deterministic single-step evaluator for erased runtime terms `RTerm`. -/
def rStepOpt : RTerm → Option RTerm
  | .rApp f a =>
      match f with
      | .rLam body => some (rSubst0 a body)
      | _ => (rStepOpt f).map (fun f' => .rApp f' a)
  | .rLetUnit u body =>
      match u with
      | .rUnit => some body
      | _ => (rStepOpt u).map (fun u' => .rLetUnit u' body)
  | .rLetPair s body =>
      match s with
      | .rPair a b => some (rSubst2 a b body)
      | _ => (rStepOpt s).map (fun s' => .rLetPair s' body)
  | .rLet s body =>
      match rStepOpt s with
      | some s' => some (.rLet s' body)
      | none    => some (rSubst0 s body)
  | .rCaseSum s l b =>
      match s with
      | .rInl a => some (rSubst0 a l)
      | .rInr a => some (rSubst0 a b)
      | _ => (rStepOpt s).map (fun s' => .rCaseSum s' l b)
  | .rIndBox P step s =>
      match rStepOpt s with
      | some s' => some (.rIndBox P step s')
      | none    =>
          some (.rApp step (rLiftAllPoly P (.rLam (.rIndBox P (rRename (· + 1) step) (.rVar 0))) s))
  | .rOutNu P t =>
      match t with
      | .rUnfoldNu P' coalg seed =>
          if P' = P then
            some (rMapPoly P (.rLam (.rUnfoldNu P (rRename (· + 1) coalg) (.rVar 0))) (.rApp coalg seed))
          else none
      | _ => (rStepOpt t).map (RTerm.rOutNu P)
  | .rIndIBox D step s =>
      match rStepOpt s with
      | some s' => some (.rIndIBox D step s')
      | none    =>
          some (.rApp step (rLiftAllIPoly D (.rLam (.rIndIBox D (rRename (· + 1) step) (.rVar 0))) s))
  | .rRet e => (rStepOpt e).map RTerm.rRet
  | .rBind m k =>
      match m with
      | .rRet v => some (rSubst0 v k)
      | _ => (rStepOpt m).map (fun m' => .rBind m' k)
  | .rFix body => some (rSubst0 (.rFix body) body)
  | _ => none

theorem rStepOpt_sound {r₁ res : RTerm} (h : rStepOpt r₁ = some res) : RStep r₁ res := by
  induction r₁ generalizing res with
  | rApp f a ihf _ =>
    unfold rStepOpt at h
    split at h
    · cases h; exact RStep.appBeta
    · obtain ⟨f', hf', rfl⟩ := of_optMap h; exact RStep.appFun (ihf hf')
  | rLetUnit u body ihu _ =>
    unfold rStepOpt at h
    split at h
    · cases h; exact RStep.letUnitBeta
    · obtain ⟨u', hu', rfl⟩ := of_optMap h; exact RStep.letUnitScrut (ihu hu')
  | rLetPair s body ihs _ =>
    unfold rStepOpt at h
    split at h
    · cases h; exact RStep.letPairBeta
    · obtain ⟨s', hs', rfl⟩ := of_optMap h; exact RStep.letPairScrut (ihs hs')
  | rLet s body ihs _ =>
    unfold rStepOpt at h
    cases hs : rStepOpt s with
    | some s' => rw [hs] at h; cases h; exact RStep.letScrut (ihs hs)
    | none => rw [hs] at h; cases h; exact RStep.letBeta
  | rCaseSum s l b ihs _ _ =>
    unfold rStepOpt at h
    split at h
    · cases h; exact RStep.caseSumInl
    · cases h; exact RStep.caseSumInr
    · obtain ⟨s', hs', rfl⟩ := of_optMap h; exact RStep.caseSumScrut (ihs hs')
  | rIndBox P step s _ ihs =>
    unfold rStepOpt at h
    cases hs : rStepOpt s with
    | some s' => rw [hs] at h; cases h; exact RStep.indBoxScrut (ihs hs)
    | none => rw [hs] at h; cases h; exact RStep.indBoxBeta
  | rOutNu P t iht =>
    unfold rStepOpt at h
    split at h
    · split at h
      · next hP => subst hP; cases h; exact RStep.outNuBeta
      · cases h
    · obtain ⟨t', ht', rfl⟩ := of_optMap h; exact RStep.outNuScrut (iht ht')
  | rIndIBox D step s _ ihs =>
    unfold rStepOpt at h
    cases hs : rStepOpt s with
    | some s' => rw [hs] at h; cases h; exact RStep.indIBoxScrut (ihs hs)
    | none => rw [hs] at h; cases h; exact RStep.indIBoxBeta
  | rRet e ihe =>
    unfold rStepOpt at h
    obtain ⟨e', he', rfl⟩ := of_optMap h; exact RStep.retCong (ihe he')
  | rBind m k ihm _ =>
    unfold rStepOpt at h
    split at h
    · cases h; exact RStep.bindRet
    · obtain ⟨m', hm', rfl⟩ := of_optMap h; exact RStep.bindLeft (ihm hm')
  | rFix body =>
    unfold rStepOpt at h; cases h; exact RStep.fixUnfold
  | _ => cases h

/-- Fuel-bounded runtime evaluator for erased `RTerm` programs. -/
def rRunSteps : Nat → RTerm → RTerm
  | 0, r     => r
  | k + 1, r =>
      match rStepOpt r with
      | some r' => rRunSteps k r'
      | none    => r

/-- **Runtime Erasure Reflection (`rSteps_of_rRunSteps`)**:
If `rRunSteps k r₁ = r₂`, then `RSteps r₁ r₂`. -/
theorem rSteps_of_rRunSteps {k : Nat} {r₁ r₂ : RTerm} (h : rRunSteps k r₁ = r₂) :
    RSteps r₁ r₂ := by
  induction k generalizing r₁ with
  | zero => exact h ▸ RSteps.refl r₁
  | succ k ih =>
    simp only [rRunSteps] at h
    cases hs : rStepOpt r₁ with
    | none => rw [hs] at h; exact h ▸ RSteps.refl r₁
    | some r' => rw [hs] at h; exact RSteps.step (rStepOpt_sound hs) (ih h)

/-- Iterated Takahashi complete development (`k` rounds of `completeDev`). -/
def cdIter : Nat → Term → Term
  | 0, t     => t
  | k + 1, t => cdIter k (completeDev t)

theorem parSteps_cdIter (k : Nat) (t : Term) : ParSteps t (cdIter k t) := by
  induction k generalizing t with
  | zero => exact ParSteps.refl t
  | succ k ih => exact ParSteps.step (parRed_triangle (ParRed.refl t)) (ih (completeDev t))

/-- **Conversion Reflection (`conv_of_cdIter`)**:
If `cdIter j t = cdIter k u` (discharged by `rfl` on concrete terms), then `Conv t u`. -/
theorem conv_of_cdIter {j k : Nat} {t u : Term} (h : cdIter j t = cdIter k u) :
    Conv t u :=
  Conv.trans (parSteps_to_conv (parSteps_cdIter j t))
    (h ▸ Conv.symm (parSteps_to_conv (parSteps_cdIter k u)))

/-- Iterated pure complete development on `RTerm` (`k` rounds of `rCompleteDev`). -/
def rCdIter : Nat → RTerm → RTerm
  | 0, r     => r
  | k + 1, r => rCdIter k (rCompleteDev r)

theorem rParSteps_rCdIter (k : Nat) (r : RTerm) : RParSteps r (rCdIter k r) := by
  induction k generalizing r with
  | zero => exact RParSteps.refl r
  | succ k ih => exact RParSteps.step (rParRed_triangle (RParRed.refl r)) (ih (rCompleteDev r))

/-- **Pure Erased Conversion Reflection (`rConv_of_rCdIter`)**:
If `rCdIter j r₁ = rCdIter k r₂` (discharged by `rfl` on concrete erased terms), then `RConv r₁ r₂`. -/
theorem rConv_of_rCdIter {j k : Nat} {r₁ r₂ : RTerm} (h : rCdIter j r₁ = rCdIter k r₂) :
    RConv r₁ r₂ :=
  RConv.trans (rParSteps_to_rConv (rParSteps_rCdIter j r₁))
    (h ▸ RConv.symm (rParSteps_to_rConv (rParSteps_rCdIter k r₂)))

/-! ## Derived Non-Dependent Polynomial Catamorphism (`forgetAllPoly`, `foldBox`) -/

/-- Linearly strips the `0`-graded constructor-equality witnesses from
`ih : allPoly P Pa X (rename (· + 1) R) v` to produce `interpPoly P Pa R` at the exact same usage. -/
def forgetAllPoly : PPolyDesc → (Pa X R v ih : Term) → Term
  | .void, _, _, _, _, ih => ih
  | .unit, _, _, _, _, ih => .letPair .zero .one .unitTy ih (.var 0)
  | .param, _, _, _, _, ih => .isectBase ih
  | .recVar, _, _, _, _, ih => ih
  | .sum Q₁ Q₂, Pa, X, R, v, ih =>
      let A₁ := interpPoly Q₁ Pa X
      let A₂ := interpPoly Q₂ Pa X
      let S  := Term.sumTy A₁ A₂
      let R₁ := rename (· + 1) R
      let Out := interpPoly (.sum Q₁ Q₂) Pa R
      let L_ty := Term.sigma .zero A₁
        (.sigma .zero
          (.eqTy (rename (· + 1) S)
            (.inl (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0))
            (rename (· + 1) v))
          (allPoly Q₁ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) R₁) (.var 1)))
      let R_ty := Term.sigma .zero A₂
        (.sigma .zero
          (.eqTy (rename (· + 1) S)
            (.inr (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0))
            (rename (· + 1) v))
          (allPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) R₁) (.var 1)))
      .caseSum .one (rename (· + 1) Out) L_ty R_ty ih
        (.letPair .zero .one (rename (· + 2) Out) (.var 0)
          (.letPair .zero .one (rename (· + 4) Out) (.var 0)
            (.inl (interpPoly Q₁ (rename (· + 5) Pa) (rename (· + 5) R)) (interpPoly Q₂ (rename (· + 5) Pa) (rename (· + 5) R))
              (forgetAllPoly Q₁ (rename (· + 5) Pa) (rename (· + 5) X) (rename (· + 5) R) (.var 3) (.var 0)))))
        (.letPair .zero .one (rename (· + 2) Out) (.var 0)
          (.letPair .zero .one (rename (· + 4) Out) (.var 0)
            (.inr (interpPoly Q₁ (rename (· + 5) Pa) (rename (· + 5) R)) (interpPoly Q₂ (rename (· + 5) Pa) (rename (· + 5) R))
              (forgetAllPoly Q₂ (rename (· + 5) Pa) (rename (· + 5) X) (rename (· + 5) R) (.var 3) (.var 0)))))
  | .prod Q₁ Q₂, Pa, X, R, _, ih =>
      let Out := interpPoly (.prod Q₁ Q₂) Pa R
      .letPair .zero .one (rename (· + 1) Out) ih
        (.letPair .zero .one (rename (· + 3) Out) (.var 0)
          (.letPair .zero .one (rename (· + 5) Out) (.var 0)
            (.letPair .one .one (rename (· + 7) Out) (.var 0)
              (.pair .one (interpPoly Q₁ (rename (· + 8) Pa) (rename (· + 8) R))
                (rename (· + 1) (interpPoly Q₂ (rename (· + 8) Pa) (rename (· + 8) R)))
                (forgetAllPoly Q₁ (rename (· + 8) Pa) (rename (· + 8) X) (rename (· + 8) R) (.var 7) (.var 1))
                (forgetAllPoly Q₂ (rename (· + 8) Pa) (rename (· + 8) X) (rename (· + 8) R) (.var 5) (.var 0))))))

theorem psubst_forgetAllPoly (σ : Nat → Term) (Q : PPolyDesc) (Pa X R v ih : Term) :
    psubst σ (forgetAllPoly Q Pa X R v ih) =
      forgetAllPoly Q (psubst σ Pa) (psubst σ X) (psubst σ R) (psubst σ v) (psubst σ ih) := by
  have s1 := liftSubN_add 1
  simp only [liftSubN] at s1
  induction Q generalizing σ Pa X R v ih with
  | void | unit | param | recVar => rfl
  | sum L K hL hK =>
    have s2 := liftSubN_add 2 σ
    have s4 := liftSubN_add 4 σ
    have s5 := liftSubN_add 5 σ
    have sm := liftSubN_lift_add 2 σ
    simp only [liftSubN] at s2 s4 s5 sm
    simp only [forgetAllPoly, psubst, liftSub, rename, psubst_allPoly, psubst_interpPoly,
      sm, s1, s2, s4, s5, hL, hK]
  | prod L K hL hK =>
    have s3 := liftSubN_add 3 σ
    have s5 := liftSubN_add 5 σ
    have s7 := liftSubN_add 7 σ
    have s8 := liftSubN_add 8 σ
    simp only [liftSubN] at s3 s5 s7 s8
    simp only [forgetAllPoly, psubst, liftSub, rename, psubst_interpPoly, s1, s3, s5, s7, s8, hL, hK]

theorem rename_forgetAllPoly (ξ : Nat → Nat) (Q : PPolyDesc) (Pa X R v ih : Term) :
    rename ξ (forgetAllPoly Q Pa X R v ih) =
      forgetAllPoly Q (rename ξ Pa) (rename ξ X) (rename ξ R) (rename ξ v) (rename ξ ih) := by
  simpa only [rename_eq_psubst] using psubst_forgetAllPoly (fun i => .var (ξ i)) Q Pa X R v ih

/-- Step adapter lowering a non-dependent algebra `step : Π (_ :^1 interpPoly P Pa R), R↑` to an
`indBox` displayed step `indBoxStepTy P (rename (· + 1) R)`. -/
def foldBoxStep (P : PPolyDesc) (Pa R step : Term) : Term :=
  .lam .zero (interpPoly P Pa (.box P Pa))
    (.lam .one (allPoly P (rename (· + 1) Pa) (.box P (rename (· + 1) Pa)) (rename (· + 2) R) (.var 0))
      (.app .one (rename (· + 2) step)
        (forgetAllPoly P (rename (· + 2) Pa) (.box P (rename (· + 2) Pa)) (rename (· + 2) R)
          (.var 1) (.var 0))))

/-- Derived non-dependent polynomial catamorphism `foldBox P Pa R step scrut` over `box P Pa`,
defined directly via `Term.indBox` and `forgetAllPoly`. -/
def foldBox (P : PPolyDesc) (Pa R step scrut : Term) : Term :=
  .indBox P Pa (rename (· + 1) R) (foldBoxStep P Pa R step) scrut

theorem rename_foldBoxStep (ξ : Nat → Nat) (P : PPolyDesc) (Pa R step : Term) :
    rename ξ (foldBoxStep P Pa R step) = foldBoxStep P (rename ξ Pa) (rename ξ R) (rename ξ step) := by
  have hr2 : ∀ t, rename (liftRen (liftRen ξ)) (rename (· + 2) t) = rename (· + 2) (rename ξ t) :=
    fun t => by simpa [liftRenN] using liftRenN_add 2 ξ t
  dsimp only [foldBoxStep]
  simp only [rename, liftRen, rename_interpPoly, rename_allPoly, rename_forgetAllPoly, hr2,
    rename_lift1_shift]

theorem psubst_foldBoxStep (σ : Nat → Term) (P : PPolyDesc) (Pa R step : Term) :
    psubst σ (foldBoxStep P Pa R step) = foldBoxStep P (psubst σ Pa) (psubst σ R) (psubst σ step) := by
  have hs2 : ∀ t, psubst (liftSub (liftSub σ)) (rename (· + 2) t) = rename (· + 2) (psubst σ t) :=
    fun t => by simpa [liftSubN] using liftSubN_add 2 σ t
  dsimp only [foldBoxStep]
  simp only [psubst, liftSub, rename, psubst_interpPoly, psubst_allPoly, psubst_forgetAllPoly, hs2,
    psubst_lift1_shift]

@[simp] theorem rename_foldBox (ξ : Nat → Nat) (P : PPolyDesc) (Pa R step scrut : Term) :
    rename ξ (foldBox P Pa R step scrut) =
      foldBox P (rename ξ Pa) (rename ξ R) (rename ξ step) (rename ξ scrut) := by
  have hr1 : rename (liftRen ξ) (rename (· + 1) R) = rename (· + 1) (rename ξ R) := by
    simpa [liftRenN] using liftRenN_add 1 ξ R
  simp only [foldBox, rename, hr1, rename_foldBoxStep]

@[simp] theorem psubst_foldBox (σ : Nat → Term) (P : PPolyDesc) (Pa R step scrut : Term) :
    psubst σ (foldBox P Pa R step scrut) =
      foldBox P (psubst σ Pa) (psubst σ R) (psubst σ step) (psubst σ scrut) := by
  have hs1 : psubst (liftSub σ) (rename (· + 1) R) = rename (· + 1) (psubst σ R) := by
    simpa [liftSubN] using liftSubN_add 1 σ R
  simp only [foldBox, psubst, hs1, psubst_foldBoxStep]

private theorem rename_add_comp (j k : Nat) (t : Term) :
    rename (· + j) (rename (· + k) t) = rename (· + (k + j)) t := by
  rw [rename_rename]
  exact rename_ext t (fun i => Nat.add_assoc i k j)

private theorem weakenZero_prefix (Ξ : Ctx) {Δ : Ctx} {t : Term} {l : Nat}
    (h : HasZeroType Δ t (.univ l)) :
    HasZeroType (Ξ ++ Δ) (rename (· + Ξ.length) t) (.univ l) := by
  have hz : ∀ (L : Ctx), zeroVec L.length ++ zeroVec Δ.length = zeroVec (L ++ Δ).length := by
    intro L
    induction L with
    | nil => rfl
    | cons _ _ ih => exact congrArg (Grade.zero :: ·) ih
  have hw := hasQTypeM_weaken_prefix Ξ h
  simpa [HasZeroType, rename, hz Ξ] using hw

private theorem hasType_mul_one {σ : Mode} {Δ : Ctx} {γ : Usage} {t A : Term}
    (h : HasQTypeM σ Δ γ t A) :
    HasQTypeM (σ.mul (Mode.ofGrade .one)) Δ γ t A := by
  cases σ <;> exact h

private theorem var1_typed {σ : Mode} {W A₀ : Term} {Δ : Ctx} {l : Nat}
    (hA₀ : HasZeroType Δ A₀ (.univ l)) :
    HasQTypeM σ (W :: A₀ :: Δ) (.zero :: Grade.mul σ.toGrade .one :: zeroVec Δ.length)
      (.var 1) (rename (· + 2) A₀) := by
  have hwf2 : HasZeroType (W :: A₀ :: Δ) (rename (· + (1 + 1)) A₀) (.univ l) :=
    weakenZero_prefix [W, A₀] hA₀
  have hvar := HasQTypeM.var (σ := σ) (Γ := W :: A₀ :: Δ) (i := 1) (A₀ := A₀) rfl hwf2
  have huv : unitVec (Δ.length + 2) 1 σ.toGrade =
      .zero :: Grade.mul σ.toGrade .one :: zeroVec Δ.length := by
    cases σ <;> rfl
  simpa [List.length_cons, huv] using hvar

private theorem var0_typed {σ : Mode} {A₀ : Term} {Δ : Ctx} {l : Nat}
    (hA₀ : HasZeroType Δ A₀ (.univ l)) :
    HasQTypeM σ (A₀ :: Δ) (Grade.mul σ.toGrade .one :: zeroVec Δ.length)
      (.var 0) (rename (· + 1) A₀) := by
  have hvar := HasQTypeM.var (σ := σ) (Γ := A₀ :: Δ) (i := 0) (A₀ := A₀) rfl (hasQTypeM_weaken0 hA₀)
  have huv : unitVec (Δ.length + 1) 0 σ.toGrade = Grade.mul σ.toGrade .one :: zeroVec Δ.length := by
    cases σ <;> rfl
  simpa [List.length_cons, huv] using hvar

private theorem letPairZeroOne_const {σ : Mode} {Δ : Ctx} {γ_s : Usage}
    {A B C T B_ty s body : Term} {lT : Nat}
    (hT : HasZeroType Δ T (.univ lT))
    (hC_eq : C = rename (· + 1) T)
    (hB_eq : B_ty = rename (· + 2) T)
    (hsc : HasQTypeM σ Δ γ_s s (.sigma .zero A B))
    (hbody : HasQTypeM σ (B :: A :: Δ)
      (Grade.mul σ.toGrade .one :: .zero :: zeroVec Δ.length) body B_ty) :
    HasQTypeM σ Δ γ_s (.letPair .zero .one C s body) T := by
  subst hC_eq; subst hB_eq
  obtain ⟨_, hsig⟩ := qtt_type_regularity hsc
  obtain ⟨_, _, hA, hB⟩ := sigma_type_inv hsig
  have hC : HasZeroType (.sigma .zero A B :: Δ) (rename (· + 1) T) (.univ lT) :=
    hasQTypeM_weaken0 hT
  have hbody' : HasQTypeM σ (B :: A :: Δ)
      (Grade.mul σ.toGrade .one :: Grade.mul (Grade.mul σ.toGrade .one) .zero :: zeroVec Δ.length)
      body (pairMotive .zero A B (rename (· + 1) T)) := by
    rw [Grade.mul_zero, pairMotive_const]
    exact hbody
  have hlp := HasQTypeM.letPair (by decide : Grade.one ≠ .zero) hA hB hC hsc hbody'
  have hvec : addVec (scaleVec (Grade.mul σ.toGrade .one) γ_s) (zeroVec Δ.length) = γ_s := by
    cases σ
    · simp only [Mode.toGrade, Grade.mul, scaleVec_zero, hasQTypeM_length hsc, addVec_zeroVec]
      exact (zero_mode_usage hsc).symm
    · simp only [Mode.toGrade, Grade.one_mul, scaleVec_one]
      rw [← hasQTypeM_length hsc]; exact addVec_zero
  rwa [hvec, subst0_rename_one] at hlp

/-- **QTT Typing for `forgetAllPoly` (`forgetAllPoly_typed`)**:
Strips the `0`-graded equality/shape wrappers from `ih : allPoly P Pa X (rename (· + 1) R) v`
linearly to produce `interpPoly P Pa R` at the exact same usage `γ`. -/
theorem forgetAllPoly_typed (P : PPolyDesc) {σ : Mode} {Γ : Ctx} {γ : Usage}
    {Pa X R v ih : Term} {lR : Nat}
    (hPa : HasZeroType Γ Pa (.univ lR))
    (hR : HasZeroType Γ R (.univ lR))
    (hih : HasQTypeM σ Γ γ ih (allPoly P Pa X (rename (· + 1) R) v)) :
    HasQTypeM σ Γ γ (forgetAllPoly P Pa X R v ih) (interpPoly P Pa R) := by
  induction P generalizing Γ γ Pa X R v ih with
  | void => exact hih
  | unit =>
    exact letPairZeroOne_const HasQTypeM.unitTy rfl rfl hih (var0_typed HasQTypeM.unitTy)
  | param => exact HasQTypeM.isectBase hih
  | recVar =>
    dsimp only [allPoly] at hih
    rwa [subst0_rename_one] at hih
  | sum Q₁ Q₂ ih₁ ih₂ =>
    let Out := interpPoly (.sum Q₁ Q₂) Pa R
    have hOut : HasZeroType Γ Out (.univ lR) := interpPoly_wf_level (.sum Q₁ Q₂) hPa hR
    obtain ⟨_, hsum_wf⟩ := qtt_type_regularity hih
    obtain ⟨_, _, hL_wf, hR_wf⟩ := sumTy_type_inv hsum_wf
    have hBranch : ∀ (Q_sub : PPolyDesc) {Dom Eq₀ : Term} {lB : Nat}
        (hB_wf : HasZeroType Γ
          (.sigma .zero Dom
            (.sigma .zero Eq₀
              (allPoly Q_sub (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) (rename (· + 1) R)) (.var 1))))
          (.univ lB))
        (ih_sub : ∀ {Δ : Ctx} {δ : Usage} {Pa' X' R' v' ih' : Term},
          HasZeroType Δ Pa' (.univ lR) →
          HasZeroType Δ R' (.univ lR) →
          HasQTypeM σ Δ δ ih' (allPoly Q_sub Pa' X' (rename (· + 1) R') v') →
          HasQTypeM σ Δ δ (forgetAllPoly Q_sub Pa' X' R' v' ih') (interpPoly Q_sub Pa' R'))
        (inj : Term → Term)
        (hinj : ∀ {W₁ W₂ W₃ W₄ : Term} {u : Term},
          HasZeroType (W₁ :: W₂ :: W₃ :: W₄ ::
            .sigma .zero Dom
              (.sigma .zero Eq₀
                (allPoly Q_sub (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) (rename (· + 1) R)) (.var 1))) :: Γ)
            (rename (· + 5) Pa) (.univ lR) →
          HasZeroType (W₁ :: W₂ :: W₃ :: W₄ ::
            .sigma .zero Dom
              (.sigma .zero Eq₀
                (allPoly Q_sub (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) (rename (· + 1) R)) (.var 1))) :: Γ)
            (rename (· + 5) R) (.univ lR) →
          HasQTypeM σ (W₁ :: W₂ :: W₃ :: W₄ ::
            .sigma .zero Dom
              (.sigma .zero Eq₀
                (allPoly Q_sub (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) (rename (· + 1) R)) (.var 1))) :: Γ)
            (Grade.mul σ.toGrade .one :: .zero :: zeroVec
              (W₃ :: W₄ :: .sigma .zero Dom
                (.sigma .zero Eq₀
                  (allPoly Q_sub (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) (rename (· + 1) R)) (.var 1))) :: Γ).length)
            u (interpPoly Q_sub (rename (· + 5) Pa) (rename (· + 5) R)) →
          HasQTypeM σ (W₁ :: W₂ :: W₃ :: W₄ ::
            .sigma .zero Dom
              (.sigma .zero Eq₀
                (allPoly Q_sub (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) (rename (· + 1) R)) (.var 1))) :: Γ)
            (Grade.mul σ.toGrade .one :: .zero :: zeroVec
              (W₃ :: W₄ :: .sigma .zero Dom
                (.sigma .zero Eq₀
                  (allPoly Q_sub (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) (rename (· + 1) R)) (.var 1))) :: Γ).length)
            (inj u) (Term.sumTy (interpPoly Q₁ (rename (· + 5) Pa) (rename (· + 5) R)) (interpPoly Q₂ (rename (· + 5) Pa) (rename (· + 5) R)))),
        HasQTypeM σ (.sigma .zero Dom
            (.sigma .zero Eq₀
              (allPoly Q_sub (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) (rename (· + 1) R)) (.var 1))) :: Γ)
          (Grade.mul σ.toGrade .one :: zeroVec Γ.length)
          (.letPair .zero .one (rename (· + 2) Out) (.var 0)
            (.letPair .zero .one (rename (· + 4) Out) (.var 0)
              (inj (forgetAllPoly Q_sub (rename (· + 5) Pa) (rename (· + 5) X) (rename (· + 5) R)
                (.var 3) (.var 0)))))
          (rename (· + 1) Out) := by
      intro Q_sub Dom Eq₀ lB hB_wf ih_sub inj hinj
      let B_ty := Term.sigma .zero Dom
        (.sigma .zero Eq₀
          (allPoly Q_sub (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) (rename (· + 1) R)) (.var 1)))
      have hOut₁ : HasZeroType (B_ty :: Γ) (rename (· + 1) Out) (.univ lR) := hasQTypeM_weaken0 hOut
      have hv0_B := var0_typed (σ := σ) hB_wf
      obtain ⟨_, hB1_wf⟩ := qtt_type_regularity hv0_B
      obtain ⟨_, _, _, hE1⟩ := sigma_type_inv hB1_wf
      have hv0_E1 := var0_typed (σ := σ) hE1
      obtain ⟨_, hE1_wf⟩ := qtt_type_regularity hv0_E1
      obtain ⟨_, _, _, hC_wf⟩ := sigma_type_inv hE1_wf
      have hv0_C := var0_typed (σ := σ) hC_wf
      have hC_eq : rename (· + 1)
          (rename (liftRen (· + 1))
            (rename (liftRen (liftRen (· + 1)))
              (allPoly Q_sub (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) (rename (· + 1) R)) (.var 1)))) =
          allPoly Q_sub (rename (· + 5) Pa) (rename (· + 5) X) (rename (· + 1) (rename (· + 5) R))
            (.var 3) := by
        simp only [rename_allPoly, rename, liftRen]
        have hPa_eq : rename (liftRen (· + 1))
            (rename (liftRen (liftRen (· + 1))) (rename (· + 2) Pa)) = rename (· + 4) Pa := by
          repeat rw [rename_rename]
          exact rename_ext Pa (fun _ => rfl)
        have hX_eq : rename (liftRen (· + 1))
            (rename (liftRen (liftRen (· + 1))) (rename (· + 2) X)) = rename (· + 4) X := by
          repeat rw [rename_rename]
          exact rename_ext X (fun _ => rfl)
        have hM_eq : rename (liftRen (· + 1))
            (rename (liftRen (liftRen (· + 1)))
              (rename (liftRen (liftRen (liftRen (· + 1))))
                (rename (liftRen (· + 2)) (rename (· + 1) R)))) =
            rename (· + 1) (rename (· + 5) R) := by
          repeat rw [rename_rename]
          exact rename_ext R (fun _ => rfl)
        rw [hPa_eq, rename_add_comp, hX_eq, rename_add_comp, hM_eq]
      rw [hC_eq] at hv0_C
      have hR5 : ∀ {W₁ W₂ W₃ W₄ : Term},
          HasZeroType (W₁ :: W₂ :: W₃ :: W₄ :: B_ty :: Γ) (rename (· + 5) R) (.univ lR) :=
        fun {W₁ W₂ W₃ W₄} => weakenZero_prefix [W₁, W₂, W₃, W₄, B_ty] hR
      have hPa5 : ∀ {W₁ W₂ W₃ W₄ : Term},
          HasZeroType (W₁ :: W₂ :: W₃ :: W₄ :: B_ty :: Γ) (rename (· + 5) Pa) (.univ lR) :=
        fun {W₁ W₂ W₃ W₄} => weakenZero_prefix [W₁, W₂, W₃, W₄, B_ty] hPa
      have hin := hinj hPa5 hR5 (ih_sub hPa5 hR5 hv0_C)
      have hOut5 : Term.sumTy (interpPoly Q₁ (rename (· + 5) Pa) (rename (· + 5) R)) (interpPoly Q₂ (rename (· + 5) Pa) (rename (· + 5) R)) =
          rename (· + 2) (rename (· + 3) Out) := by
        rw [rename_add_comp, rename_interpPoly]; rfl
      rw [hOut5] at hin
      have hOut₃ : ∀ {W₁ W₂ : Term},
          HasZeroType (W₁ :: W₂ :: B_ty :: Γ) (rename (· + 3) Out) (.univ lR) :=
        fun {W₁ W₂} => weakenZero_prefix [W₁, W₂, B_ty] hOut
      have hlp2 := letPairZeroOne_const hOut₃ (rename_add_comp 1 3 Out).symm rfl hv0_E1 hin
      exact letPairZeroOne_const hOut₁ (rename_add_comp 1 1 Out).symm
        (rename_add_comp 2 1 Out).symm hv0_B hlp2
    have hlp1L := hBranch Q₁ hL_wf ih₁
      (Term.inl (interpPoly Q₁ (rename (· + 5) Pa) (rename (· + 5) R)) (interpPoly Q₂ (rename (· + 5) Pa) (rename (· + 5) R)))
      (fun hPa5 hR5 hu =>
        HasQTypeM.inl (interpPoly_wf_level Q₁ hPa5 hR5) (interpPoly_wf_level Q₂ hPa5 hR5) hu)
    have hlp1R := hBranch Q₂ hR_wf ih₂
      (Term.inr (interpPoly Q₁ (rename (· + 5) Pa) (rename (· + 5) R)) (interpPoly Q₂ (rename (· + 5) Pa) (rename (· + 5) R)))
      (fun hPa5 hR5 hu =>
        HasQTypeM.inr (interpPoly_wf_level Q₁ hPa5 hR5) (interpPoly_wf_level Q₂ hPa5 hR5) hu)
    -- Assemble `caseSum`
    have hcs := HasQTypeM.caseSum (by decide : Grade.one ≠ .zero)
      hL_wf hR_wf (hasQTypeM_weaken0 hOut) hih
      ((inlMotive_const _ _ Out).symm ▸ hlp1L)
      ((inrMotive_const _ _ Out).symm ▸ hlp1R)
    have hvec : addVec (scaleVec (Grade.mul σ.toGrade .one) γ) (zeroVec Γ.length) = γ := by
      cases σ
      · simp only [Mode.toGrade, Grade.mul, scaleVec_zero, hasQTypeM_length hih, addVec_zeroVec]
        exact (zero_mode_usage hih).symm
      · simp only [Mode.toGrade, Grade.one_mul, scaleVec_one]
        rw [← hasQTypeM_length hih]; exact addVec_zero
    rwa [hvec, subst0_rename_one] at hcs
  | prod Q₁ Q₂ ih₁ ih₂ =>
    let Out := interpPoly (.prod Q₁ Q₂) Pa R
    have hOut : HasZeroType Γ Out (.univ lR) := interpPoly_wf_level (.prod Q₁ Q₂) hPa hR
    obtain ⟨_, hp_wf⟩ := qtt_type_regularity hih
    obtain ⟨_, _, _, hB1_wf⟩ := sigma_type_inv hp_wf
    have hv0_2 := var0_typed (σ := σ) hB1_wf
    obtain ⟨_, hB1_r_wf⟩ := qtt_type_regularity hv0_2
    obtain ⟨_, _, _, hB2_wf⟩ := sigma_type_inv hB1_r_wf
    have hv0_4 := var0_typed (σ := σ) hB2_wf
    obtain ⟨_, hB2_r_wf⟩ := qtt_type_regularity hv0_4
    obtain ⟨_, _, _, hB3_wf⟩ := sigma_type_inv hB2_r_wf
    have hv0_6 := var0_typed (σ := σ) hB3_wf
    obtain ⟨_, hB3_r_wf⟩ := qtt_type_regularity hv0_6
    obtain ⟨_, _, hU1_wf, hU2_wf⟩ := sigma_type_inv hB3_r_wf
    have hpair_lp4 : ∀ {W₆ W₅ W₄ W₃ W₂ W₁ U₁ U₂_sh : Term} {l₁ l₂ : Nat},
        HasZeroType (W₆ :: W₅ :: W₄ :: W₃ :: W₂ :: W₁ :: Γ) U₁ (.univ l₁) →
        HasZeroType (U₁ :: W₆ :: W₅ :: W₄ :: W₃ :: W₂ :: W₁ :: Γ) U₂_sh (.univ l₂) →
        HasQTypeM σ (W₆ :: W₅ :: W₄ :: W₃ :: W₂ :: W₁ :: Γ)
          (Grade.mul σ.toGrade .one :: zeroVec (W₅ :: W₄ :: W₃ :: W₂ :: W₁ :: Γ).length)
          (.var 0) (.sigma .one U₁ U₂_sh) →
        rename (· + 2) U₁ =
          allPoly Q₁ (rename (· + 8) Pa) (rename (· + 8) X) (rename (· + 1) (rename (· + 8) R)) (.var 7) →
        rename (· + 1) U₂_sh =
          allPoly Q₂ (rename (· + 8) Pa) (rename (· + 8) X) (rename (· + 1) (rename (· + 8) R)) (.var 5) →
        HasQTypeM σ (W₆ :: W₅ :: W₄ :: W₃ :: W₂ :: W₁ :: Γ)
          (Grade.mul σ.toGrade .one :: .zero :: zeroVec (W₄ :: W₃ :: W₂ :: W₁ :: Γ).length)
          (.letPair .one .one (rename (· + 7) Out) (.var 0)
            (.pair .one (interpPoly Q₁ (rename (· + 8) Pa) (rename (· + 8) R))
              (rename (· + 1) (interpPoly Q₂ (rename (· + 8) Pa) (rename (· + 8) R)))
              (forgetAllPoly Q₁ (rename (· + 8) Pa) (rename (· + 8) X) (rename (· + 8) R) (.var 7) (.var 1))
              (forgetAllPoly Q₂ (rename (· + 8) Pa) (rename (· + 8) X) (rename (· + 8) R) (.var 5) (.var 0))))
          (rename (· + 2) (rename (· + 4) Out)) := by
      intro W₆ W₅ W₄ W₃ W₂ W₁ U₁ U₂_sh l₁ l₂ hU1 hU2 hv0_s hU1_e hU2_e
      let Γ₆ := W₆ :: W₅ :: W₄ :: W₃ :: W₂ :: W₁ :: Γ
      let Γ₈ := U₂_sh :: U₁ :: Γ₆
      have hv1 : HasQTypeM σ Γ₈ (.zero :: Grade.mul σ.toGrade .one :: zeroVec Γ₆.length)
          (.var 1) (allPoly Q₁ (rename (· + 8) Pa) (rename (· + 8) X) (rename (· + 1) (rename (· + 8) R)) (.var 7)) := by
        rw [← hU1_e]; exact var1_typed (σ := σ) (W := U₂_sh) hU1
      have hv0 : HasQTypeM σ Γ₈ (Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ₆.length)
          (.var 0) (allPoly Q₂ (rename (· + 8) Pa) (rename (· + 8) X) (rename (· + 1) (rename (· + 8) R)) (.var 5)) := by
        rw [← hU2_e]
        simpa [Γ₈, Γ₆, zeroVec, List.length_cons] using var0_typed (σ := σ) hU2
      have hR8 : HasZeroType Γ₈ (rename (· + 8) R) (.univ lR) :=
        weakenZero_prefix [U₂_sh, U₁, W₆, W₅, W₄, W₃, W₂, W₁] hR
      have hPa8 : HasZeroType Γ₈ (rename (· + 8) Pa) (.univ lR) :=
        weakenZero_prefix [U₂_sh, U₁, W₆, W₅, W₄, W₃, W₂, W₁] hPa
      have hrec1 := ih₁ hPa8 hR8 hv1
      have hrec2 := ih₂ hPa8 hR8 hv0
      have hQ1_8 : HasZeroType Γ₈ (interpPoly Q₁ (rename (· + 8) Pa) (rename (· + 8) R)) (.univ lR) :=
        interpPoly_wf_level Q₁ hPa8 hR8
      have hQ2_8 : HasZeroType (interpPoly Q₁ (rename (· + 8) Pa) (rename (· + 8) R) :: Γ₈)
          (rename (· + 1) (interpPoly Q₂ (rename (· + 8) Pa) (rename (· + 8) R))) (.univ lR) :=
        hasQTypeM_weaken0 (interpPoly_wf_level Q₂ hPa8 hR8)
      have hrec2_s : HasQTypeM σ Γ₈
          (Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ₆.length)
          (forgetAllPoly Q₂ (rename (· + 8) Pa) (rename (· + 8) X) (rename (· + 8) R) (.var 5) (.var 0))
          (subst0 (forgetAllPoly Q₁ (rename (· + 8) Pa) (rename (· + 8) X) (rename (· + 8) R) (.var 7) (.var 1))
            (rename (· + 1) (interpPoly Q₂ (rename (· + 8) Pa) (rename (· + 8) R)))) := by
        rwa [subst0_rename_one]
      have hpair8 := HasQTypeM.pair hQ1_8 hQ2_8 (hasType_mul_one hrec1) hrec2_s
      have hvec8 : addVec (scaleVec (Grade.mul σ.toGrade .one)
          (.zero :: Grade.mul σ.toGrade .one :: zeroVec Γ₆.length))
          (Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ₆.length) =
          Grade.mul σ.toGrade .one ::
            Grade.mul (Grade.mul σ.toGrade .one) .one :: zeroVec Γ₆.length := by
        cases σ <;> simp [Mode.toGrade, Grade.mul, scaleVec_zero, scaleVec_one,
          zeroVec, zeroVec_length, addVec, addVec_zeroVec]
      have hOut8_eq : Term.sigma .one (interpPoly Q₁ (rename (· + 8) Pa) (rename (· + 8) R))
          (rename (· + 1) (interpPoly Q₂ (rename (· + 8) Pa) (rename (· + 8) R))) =
          pairMotive .one U₁ U₂_sh (rename (· + 1) (rename (· + 6) Out)) := by
        symm
        rw [pairMotive_const, rename_add_comp 2 6 Out]
        exact rename_interpPoly (· + 8) (.prod Q₁ Q₂) Pa R
      rw [hvec8, hOut8_eq] at hpair8
      have hOut6 : HasZeroType Γ₆ (rename (· + 6) Out) (.univ lR) :=
        weakenZero_prefix [W₆, W₅, W₄, W₃, W₂, W₁] hOut
      have hC7 : HasZeroType (.sigma .one U₁ U₂_sh :: Γ₆) (rename (· + 1) (rename (· + 6) Out)) (.univ lR) :=
        hasQTypeM_weaken0 hOut6
      have hlp4 := HasQTypeM.letPair (by decide : Grade.one ≠ .zero)
        hU1 hU2 hC7 hv0_s hpair8
      rw [rename_add_comp 1 6 Out] at hlp4
      have hvec6 : addVec (scaleVec (Grade.mul σ.toGrade .one)
          (Grade.mul σ.toGrade .one :: zeroVec (W₅ :: W₄ :: W₃ :: W₂ :: W₁ :: Γ).length))
          (zeroVec Γ₆.length) =
          Grade.mul σ.toGrade .one :: .zero :: zeroVec (W₄ :: W₃ :: W₂ :: W₁ :: Γ).length := by
        cases σ <;> simp [Γ₆, Mode.toGrade, Grade.mul, scaleVec_zero, scaleVec_one,
          zeroVec, addVec, addVec_zeroVec]
      have hsub6 : subst0 (.var 0) (rename (· + 7) Out) = rename (· + 2) (rename (· + 4) Out) := by
        rw [← rename_add_comp 1 6 Out, subst0_rename_one, rename_add_comp]
      rwa [hvec6, hsub6] at hlp4
    have hlp4 := hpair_lp4 hU1_wf hU2_wf hv0_6
      (by
        simp only [rename_allPoly, rename, liftRen]
        congr 1 <;> (repeat rw [rename_rename]) <;> exact rename_ext _ (fun _ => rfl))
      (by
        simp only [rename_allPoly, rename, liftRen]
        congr 1 <;> (repeat rw [rename_rename]) <;> exact rename_ext _ (fun _ => rfl))
    have hOut4 : ∀ {W₄ W₃ W₂ W₁ : Term},
        HasZeroType (W₄ :: W₃ :: W₂ :: W₁ :: Γ) (rename (· + 4) Out) (.univ lR) :=
      fun {W₄ W₃ W₂ W₁} => weakenZero_prefix [W₄, W₃, W₂, W₁] hOut
    have hlp3 := letPairZeroOne_const hOut4 (rename_add_comp 1 4 Out).symm rfl hv0_4 hlp4
    have hOut2 : ∀ {W₂ W₁ : Term},
        HasZeroType (W₂ :: W₁ :: Γ) (rename (· + 2) Out) (.univ lR) :=
      fun {W₂ W₁} => weakenZero_prefix [W₂, W₁] hOut
    have hlp2 := letPairZeroOne_const hOut2 (rename_add_comp 1 2 Out).symm
      (rename_add_comp 2 2 Out).symm hv0_2 hlp3
    exact letPairZeroOne_const hOut rfl rfl hih (by simpa [zeroVec] using hlp2)

/-- **QTT Typing for Derived `foldBox` (`foldBox_typed`)**:
Derives the non-dependent polynomial catamorphism typing rule directly from `HasQTypeM.indBox`
and `forgetAllPoly_typed`. -/
theorem foldBox_typed {σ : Mode} {Γ : Ctx} {γ_s γ_n : Usage}
    {P : PPolyDesc} {Pa R step scrut : Term} {lp l : Nat}
    (hlen_s : γ_s.length = Γ.length)
    (hPa : HasZeroType Γ Pa (.univ lp))
    (hR : HasZeroType Γ R (.univ l))
    (hstep : HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ_s) step
      (.pi .one (interpPoly P Pa R) (rename (· + 1) R)))
    (hscrut : HasQTypeM σ Γ γ_n scrut (.box P Pa)) :
    HasQTypeM σ Γ (addVec (scaleVec (Grade.mul σ.toGrade .omega) γ_s) γ_n)
      (foldBox P Pa R step scrut) R := by
  have hle₁ : lp ≤ uMax lp l := Nat.le_max_left lp l
  have hle₂ : l ≤ uMax lp l := Nat.le_max_right lp l
  have hM : HasZeroType (.box P Pa :: Γ) (rename (· + 1) R) (.univ l) := hasQTypeM_weaken0 hR
  let Dom0 := interpPoly P Pa (.box P Pa)
  let Pa₁ := rename (· + 1) Pa
  let Pa₂ := rename (· + 2) Pa
  let Dom1 := allPoly P Pa₁ (.box P Pa₁) (rename (· + 2) R) (.var 0)
  have hDom0 : HasZeroType Γ Dom0 (.univ lp) := interpPoly_wf_level P hPa (HasQTypeM.box hPa)
  have hPa1 : HasZeroType (Dom0 :: Γ) Pa₁ (.univ lp) := hasQTypeM_weaken0 hPa
  have hR2_1 : HasZeroType (.box P Pa₁ :: Dom0 :: Γ) (rename (· + 2) R) (.univ l) :=
    weakenZero_prefix [.box P Pa₁, Dom0] hR
  have hv0_dom0 : HasZeroType (Dom0 :: Γ) (.var 0) (interpPoly P Pa₁ (.box P Pa₁)) := by
    have hv := var0_typed (σ := .zero) hDom0
    have hd : rename (· + 1) Dom0 = interpPoly P Pa₁ (.box P Pa₁) := by
      dsimp only [Dom0]; rw [rename_interpPoly]; rfl
    simpa [HasZeroType, Mode.toGrade, Grade.mul, zeroVec, hd] using hv
  have hDom1 : HasZeroType (Dom0 :: Γ) Dom1 (.univ (uMax lp l)) :=
    allPoly_wf P (HasQTypeM.cumul_le hle₁ hPa1) (HasQTypeM.cumul_le hle₁ (HasQTypeM.box hPa1))
      (HasQTypeM.cumul_le hle₂ hR2_1) hv0_dom0
  have hPa2 : HasZeroType (Dom1 :: Dom0 :: Γ) Pa₂ (.univ lp) :=
    weakenZero_prefix [Dom1, Dom0] hPa
  have hR2_2 : HasZeroType (Dom1 :: Dom0 :: Γ) (rename (· + 2) R) (.univ l) :=
    weakenZero_prefix [Dom1, Dom0] hR
  have hv0_dom1 : HasQTypeM σ (Dom1 :: Dom0 :: Γ)
      (Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length) (.var 0)
      (allPoly P Pa₂ (.box P Pa₂) (rename (· + 1) (rename (· + 2) R)) (.var 1)) := by
    have hv := var0_typed (σ := σ) hDom1
    have e1 : rename (· + 1) (rename (· + 1) Pa) = rename (· + 2) Pa := by rw [rename_rename]
    have e2 : rename (liftRen (· + 1)) (rename (· + 2) R) = rename (· + 1) (rename (· + 2) R) := by
      rw [rename_rename, rename_rename]
      exact rename_ext R (fun _ => rfl)
    have hd : rename (· + 1) Dom1 =
        allPoly P Pa₂ (.box P Pa₂) (rename (· + 1) (rename (· + 2) R)) (.var 1) := by
      dsimp only [Dom1, Pa₁, Pa₂]
      rw [rename_allPoly]
      show allPoly P (rename (· + 1) (rename (· + 1) Pa))
        (.box P (rename (· + 1) (rename (· + 1) Pa)))
        (rename (liftRen (· + 1)) (rename (· + 2) R)) (.var 1) = _
      rw [e1, e2]
    rwa [hd] at hv
  have hforget := forgetAllPoly_typed P (HasQTypeM.cumul_le hle₁ hPa2)
    (HasQTypeM.cumul_le hle₂ hR2_2) hv0_dom1
  have hstep2 : HasQTypeM σ (Dom1 :: Dom0 :: Γ)
      (.zero :: .zero :: scaleVec (Grade.mul σ.toGrade .omega) γ_s)
      (rename (· + 2) step)
      (.pi .one (interpPoly P Pa₂ (rename (· + 2) R)) (rename (· + 1) (rename (· + 2) R))) := by
    have hw := hasQTypeM_weaken_prefix [Dom1, Dom0] hstep
    have hty : rename (· + 2) (.pi .one (interpPoly P Pa R) (rename (· + 1) R)) =
        .pi .one (interpPoly P Pa₂ (rename (· + 2) R)) (rename (· + 1) (rename (· + 2) R)) := by
      simp only [rename, rename_interpPoly, Pa₂]
      congr 1
      have := liftRenN_add 1 (· + 2) R
      simpa [liftRenN] using this
    simpa [zeroVec, List.length_cons, hty] using hw
  have happ := HasQTypeM.app hstep2 (hasType_mul_one hforget)
  rw [subst0_rename_one] at happ
  have hv_app : addVec (.zero :: .zero :: scaleVec (Grade.mul σ.toGrade .omega) γ_s)
      (scaleVec (Grade.mul σ.toGrade .one)
        (Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length)) =
      Grade.mul σ.toGrade .one :: .zero :: scaleVec (Grade.mul σ.toGrade .omega) γ_s := by
    cases σ
    · simp only [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, List.length_cons,
        zeroVec, addVec, Grade.zero_add, hlen_s, addVec_zeroVec]
    · simp only [Mode.toGrade, Grade.one_mul, scaleVec_one, addVec, Grade.zero_add, Grade.add_zero]
      congr 2; rw [← hlen_s, ← scaleVec_length .omega γ_s]; exact addVec_zero
  rw [hv_app] at happ
  have hlam1 := HasQTypeM.lam hDom1 hR2_2 happ
  have hlam0 := HasQTypeM.lam (q := .zero) hDom0 (HasQTypeM.pi hDom1 hR2_2)
    (by rwa [Grade.mul_zero])
  have hstepTy_eq : Term.pi .zero Dom0 (.pi .one Dom1 (rename (· + 2) R)) =
      indBoxStepTy P Pa (rename (· + 1) R) := by
    dsimp only [indBoxStepTy, Dom0, Dom1, Pa₁]
    congr 2
    · congr 1
      rw [rename_rename]
      exact (rename_ext R (fun _ => rfl)).symm
    · rw [subst0, psubst_rename, psubst_rename, rename_eq_psubst (· + 2) R]
      exact (psubst_ext R (fun _ => rfl)).symm
  rw [hstepTy_eq] at hlam0
  have hind := HasQTypeM.indBox hlen_s hPa hM hlam0 hscrut
  rwa [subst0_rename_one] at hind

/-- **Pure Operational β-Law for Derived `foldBox` (`foldBox_roll_pureSteps`)**:
Unfolds `foldBox P Pa R step (.roll P Pb v)` in 3 `PureStep`s (`indBoxBeta` + two `appBeta`s). -/
theorem foldBox_roll_pureSteps (P : PPolyDesc) (Pa Pb R step v : Term) :
    PureSteps (foldBox P Pa R step (.roll P Pb v))
      (.app .one step
        (forgetAllPoly P Pa (.box P Pa) R v
          (liftAllPoly P Pa (.box P Pa) (rename (· + 1) R)
            (.lam .one (.box P Pa)
              (foldBox P (rename (· + 1) Pa) (rename (· + 1) R) (rename (· + 1) step) (.var 0)))
            v))) := by
  dsimp only [foldBox]
  refine PureSteps.step PureStep.indBoxBeta ?_
  have hrec : Term.indBox P (rename (· + 1) Pa) (rename (liftRen (· + 1)) (rename (· + 1) R))
      (rename (· + 1) (foldBoxStep P Pa R step)) (.var 0) =
      foldBox P (rename (· + 1) Pa) (rename (· + 1) R) (rename (· + 1) step) (.var 0) := by
    have hr1 : rename (liftRen (· + 1)) (rename (· + 1) R) = rename (· + 1) (rename (· + 1) R) := by
      simpa [liftRenN] using liftRenN_add 1 (· + 1) R
    rw [hr1, rename_foldBoxStep]; rfl
  rw [hrec]
  refine PureSteps.step (PureStep.appFun PureStep.appBeta) ?_
  have hsub1 : ∀ t, psubst (liftSub (consSub v varSub)) (rename (· + 2) t) = rename (· + 1) t := by
    intro t
    rw [psubst_rename, rename_eq_psubst (· + 1) t]
    exact psubst_ext t (fun _ => rfl)
  have hsub0 : ∀ (u t : Term), psubst (consSub u varSub) (rename (· + 1) t) = t :=
    subst0_rename_one
  simp only [foldBoxStep, subst0, psubst, consSub, liftSub, psubst_allPoly,
    psubst_forgetAllPoly, hsub1]
  refine PureSteps.step PureStep.appBeta ?_
  simp only [subst0, psubst, consSub, psubst_forgetAllPoly, hsub0]
  exact PureSteps.refl _

/-! ## Canonical Shape Reduction Laws for `forgetAllPoly` ∘ `liftAllPoly` -/

theorem forgetAllPoly_liftAllPoly_star (Pa X R f : Term) :
    PureSteps
      (forgetAllPoly .unit Pa X R .star (liftAllPoly .unit Pa X (rename (· + 1) R) f .star))
      .star :=
  PureSteps.step (PureStep.letPairScrut PureStep.unitElimBeta)
    (PureSteps.single PureStep.letPairBeta)

private theorem psubst_lift2_cons2_shift4 (a b t : Term) :
    psubst (liftSub (liftSub (consSub b (consSub a varSub)))) (rename (· + 4) t) =
      rename (· + 2) t := by
  rw [psubst_rename, rename_eq_psubst (· + 2) t]
  exact psubst_ext t (fun _ => rfl)

private theorem psubst_lift4_cons_shift5 (u t : Term) :
    psubst (liftSub (liftSub (liftSub (liftSub (consSub u varSub))))) (rename (· + 5) t) =
      rename (· + 4) t := by
  rw [psubst_rename, rename_eq_psubst (· + 4) t]
  exact psubst_ext t (fun _ => rfl)

theorem forgetAllPoly_liftAllPoly_inl (Q₁ Q₂ : PPolyDesc) (Pa X R f A₁₀ A₂₀ a : Term) :
    PureSteps
      (forgetAllPoly (.sum Q₁ Q₂) Pa X R (.inl A₁₀ A₂₀ a)
        (liftAllPoly (.sum Q₁ Q₂) Pa X (rename (· + 1) R) f (.inl A₁₀ A₂₀ a)))
      (.inl (interpPoly Q₁ Pa R) (interpPoly Q₂ Pa R)
        (forgetAllPoly Q₁ Pa X R a (liftAllPoly Q₁ Pa X (rename (· + 1) R) f a))) := by
  dsimp only [forgetAllPoly, liftAllPoly]
  refine PureSteps.step (PureStep.caseSumScrut PureStep.caseSumInl) ?_
  have hih : subst0 a
      (liftAllPoly Q₁ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) (rename (· + 1) R))
        (rename (· + 1) f) (.var 0)) =
      liftAllPoly Q₁ Pa X (rename (· + 1) R) f a := by
    have hr1 : rename (liftRen (· + 1)) (rename (· + 1) R) = rename (· + 1) (rename (· + 1) R) := by
      simpa [liftRenN] using liftRenN_add 1 (· + 1) R
    have hs1 : psubst (liftSub (consSub a varSub)) (rename (· + 1) (rename (· + 1) R)) =
        rename (· + 1) R := by
      have := liftSubN_add 1 (consSub a varSub) (rename (· + 1) R)
      simpa [liftSubN, psubst_cons_rename_one] using this
    rw [hr1]
    simp only [subst0, psubst_liftAllPoly, psubst, consSub, hs1, psubst_cons_rename_one]
  dsimp only [subst0, psubst, consSub]
  change PureSteps (.caseSum .one _ _ _ (.inl _ _ (.pair .zero _ _ a (.pair .zero _ _ _
    (subst0 a (liftAllPoly Q₁ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) (rename (· + 1) R))
      (rename (· + 1) f) (.var 0)))))) _ _) _
  rw [hih]
  refine PureSteps.step PureStep.caseSumInl ?_
  simp only [subst0, psubst, consSub, liftSub, rename, psubst_interpPoly, psubst_forgetAllPoly,
    psubst_lift4_cons_shift5]
  refine PureSteps.step PureStep.letPairBeta ?_
  have ha_2 : ∀ (x y : Term),
      psubst (consSub y (consSub x varSub)) (rename (· + 1) (rename (· + 1) a)) = a := by
    intro x y; rw [rename_add_comp 1 1 a]; exact psubst_cons2_rename_two x y a
  simp only [subst2, psubst, consSub, liftSub, psubst_interpPoly, psubst_forgetAllPoly,
    psubst_lift2_cons2_shift4]
  refine PureSteps.step PureStep.letPairBeta ?_
  simp only [subst2, psubst, consSub, psubst_interpPoly, psubst_forgetAllPoly,
    psubst_cons2_rename_two, ha_2]
  exact PureSteps.refl _

theorem forgetAllPoly_liftAllPoly_inr (Q₁ Q₂ : PPolyDesc) (Pa X R f A₁₀ A₂₀ b : Term) :
    PureSteps
      (forgetAllPoly (.sum Q₁ Q₂) Pa X R (.inr A₁₀ A₂₀ b)
        (liftAllPoly (.sum Q₁ Q₂) Pa X (rename (· + 1) R) f (.inr A₁₀ A₂₀ b)))
      (.inr (interpPoly Q₁ Pa R) (interpPoly Q₂ Pa R)
        (forgetAllPoly Q₂ Pa X R b (liftAllPoly Q₂ Pa X (rename (· + 1) R) f b))) := by
  dsimp only [forgetAllPoly, liftAllPoly]
  refine PureSteps.step (PureStep.caseSumScrut PureStep.caseSumInr) ?_
  have hih : subst0 b
      (liftAllPoly Q₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) (rename (· + 1) R))
        (rename (· + 1) f) (.var 0)) =
      liftAllPoly Q₂ Pa X (rename (· + 1) R) f b := by
    have hr1 : rename (liftRen (· + 1)) (rename (· + 1) R) = rename (· + 1) (rename (· + 1) R) := by
      simpa [liftRenN] using liftRenN_add 1 (· + 1) R
    have hs1 : psubst (liftSub (consSub b varSub)) (rename (· + 1) (rename (· + 1) R)) =
        rename (· + 1) R := by
      have := liftSubN_add 1 (consSub b varSub) (rename (· + 1) R)
      simpa [liftSubN, psubst_cons_rename_one] using this
    rw [hr1]
    simp only [subst0, psubst_liftAllPoly, psubst, consSub, hs1, psubst_cons_rename_one]
  dsimp only [subst0, psubst, consSub]
  change PureSteps (.caseSum .one _ _ _ (.inr _ _ (.pair .zero _ _ b (.pair .zero _ _ _
    (subst0 b (liftAllPoly Q₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) (rename (· + 1) R))
      (rename (· + 1) f) (.var 0)))))) _ _) _
  rw [hih]
  refine PureSteps.step PureStep.caseSumInr ?_
  simp only [subst0, psubst, consSub, liftSub, rename, psubst_interpPoly, psubst_forgetAllPoly,
    psubst_lift4_cons_shift5]
  refine PureSteps.step PureStep.letPairBeta ?_
  have hb_2 : ∀ (x y : Term),
      psubst (consSub y (consSub x varSub)) (rename (· + 1) (rename (· + 1) b)) = b := by
    intro x y; rw [rename_add_comp 1 1 b]; exact psubst_cons2_rename_two x y b
  simp only [subst2, psubst, consSub, liftSub, psubst_interpPoly, psubst_forgetAllPoly,
    psubst_lift2_cons2_shift4]
  refine PureSteps.step PureStep.letPairBeta ?_
  simp only [subst2, psubst, consSub, psubst_interpPoly, psubst_forgetAllPoly,
    psubst_cons2_rename_two, hb_2]
  exact PureSteps.refl _

theorem forgetAllPoly_liftAllPoly_pair (Q₁ Q₂ : PPolyDesc) (Pa X R f A₁₀ B₂₀ a₁ a₂ : Term) :
    PureSteps
      (forgetAllPoly (.prod Q₁ Q₂) Pa X R (.pair .one A₁₀ B₂₀ a₁ a₂)
        (liftAllPoly (.prod Q₁ Q₂) Pa X (rename (· + 1) R) f (.pair .one A₁₀ B₂₀ a₁ a₂)))
      (.pair .one (interpPoly Q₁ Pa R) (rename (· + 1) (interpPoly Q₂ Pa R))
        (forgetAllPoly Q₁ Pa X R a₁ (liftAllPoly Q₁ Pa X (rename (· + 1) R) f a₁))
        (forgetAllPoly Q₂ Pa X R a₂ (liftAllPoly Q₂ Pa X (rename (· + 1) R) f a₂))) := by
  dsimp only [forgetAllPoly, liftAllPoly]
  refine PureSteps.step (PureStep.letPairScrut PureStep.letPairBeta) ?_
  have hih1 : subst2 a₁ a₂
      (liftAllPoly Q₁ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) (rename (· + 1) R))
        (rename (· + 2) f) (.var 1)) =
      liftAllPoly Q₁ Pa X (rename (· + 1) R) f a₁ := by
    have hM : psubst (liftSub (consSub a₂ (consSub a₁ varSub)))
        (rename (liftRen (· + 2)) (rename (· + 1) R)) = rename (· + 1) R := by
      rw [psubst_rename, psubst_rename, rename_eq_psubst (· + 1) R]
      exact psubst_ext R (fun _ => rfl)
    simp only [subst2, psubst_liftAllPoly, psubst, consSub, hM, psubst_cons2_rename_two]
  have hih2 : subst2 a₁ a₂
      (liftAllPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) (rename (· + 1) R))
        (rename (· + 2) f) (.var 0)) =
      liftAllPoly Q₂ Pa X (rename (· + 1) R) f a₂ := by
    have hM : psubst (liftSub (consSub a₂ (consSub a₁ varSub)))
        (rename (liftRen (· + 2)) (rename (· + 1) R)) = rename (· + 1) R := by
      rw [psubst_rename, psubst_rename, rename_eq_psubst (· + 1) R]
      exact psubst_ext R (fun _ => rfl)
    simp only [subst2, psubst_liftAllPoly, psubst, consSub, hM, psubst_cons2_rename_two]
  dsimp only [subst2, psubst, consSub]
  change PureSteps (.letPair .zero .one _
    (.pair .zero _ _ a₁ (.pair .zero _ _ a₂ (.pair .zero _ _ _ (.pair .one _ _
      (subst2 a₁ a₂ (liftAllPoly Q₁ (rename (· + 2) Pa) (rename (· + 2) X)
        (rename (liftRen (· + 2)) (rename (· + 1) R)) (rename (· + 2) f) (.var 1)))
      (subst2 a₁ a₂ (liftAllPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X)
        (rename (liftRen (· + 2)) (rename (· + 1) R)) (rename (· + 2) f) (.var 0))))))) _) _
  rw [hih1, hih2]
  have hs6_8 : ∀ (x y t : Term),
      psubst (liftSub (liftSub (liftSub (liftSub (liftSub (liftSub (consSub y (consSub x varSub))))))))
        (rename (· + 8) t) = rename (· + 6) t := by
    intro x y t; rw [psubst_rename, rename_eq_psubst (· + 6) t]; exact psubst_ext t (fun _ => rfl)
  have hs4_6 : ∀ (x y t : Term),
      psubst (liftSub (liftSub (liftSub (liftSub (consSub y (consSub x varSub))))))
        (rename (· + 6) t) = rename (· + 4) t := by
    intro x y t; rw [psubst_rename, rename_eq_psubst (· + 4) t]; exact psubst_ext t (fun _ => rfl)
  have hs1_any : ∀ (τ : Nat → Term) (t : Term),
      psubst (liftSub τ) (rename (· + 1) t) = rename (· + 1) (psubst τ t) :=
    fun τ t => by simpa [liftSubN] using liftSubN_add 1 τ t
  refine PureSteps.step PureStep.letPairBeta ?_
  simp only [subst2, psubst, consSub, liftSub, rename, hs1_any, psubst_interpPoly,
    psubst_forgetAllPoly, hs6_8, rename_add_comp]
  refine PureSteps.step PureStep.letPairBeta ?_
  simp only [subst2, psubst, consSub, liftSub, rename, hs1_any, psubst_interpPoly,
    psubst_forgetAllPoly, hs4_6, rename_add_comp]
  refine PureSteps.step PureStep.letPairBeta ?_
  simp only [subst2, psubst, consSub, liftSub, rename, hs1_any, psubst_interpPoly,
    psubst_forgetAllPoly, psubst_lift2_cons2_shift4]
  refine PureSteps.step PureStep.letPairBeta ?_
  simp only [subst2, psubst, consSub, hs1_any, psubst_interpPoly, psubst_forgetAllPoly,
    psubst_cons2_rename_two]
  exact PureSteps.refl _

/-! ## Derived Polynomial `Bool` Conditional (`ifBool`) -/

/-- Conditional with a linear scrutinee and promoted branches `ifBool R cond t f` over `boolTy := box ppolyBool`
defined via derived `foldBox`. -/
def ifBool (R cond t f : Term) : Term :=
  let step := Term.lam .one (.sumTy .unitTy .unitTy)
    (.caseSum .one (rename (· + 2) R) .unitTy .unitTy (.var 0)
      (.unitElim (rename (· + 3) R) (.var 0) (rename (· + 2) t))
      (.unitElim (rename (· + 3) R) (.var 0) (rename (· + 2) f)))
  foldBox ppolyBool .unitTy R step cond

private theorem subst0_rename_shift (k : Nat) (a t : Term) :
    subst0 a (rename (· + (k + 1)) t) = rename (· + k) t := by
  rw [subst0, psubst_rename, rename_eq_psubst (· + k) t]
  exact psubst_ext t (fun _ => rfl)

@[simp] theorem psubst_ifBool (θ : Nat → Term) (R cond t f : Term) :
    psubst θ (ifBool R cond t f) = ifBool (psubst θ R) (psubst θ cond) (psubst θ t) (psubst θ f) := by
  simp only [ifBool, psubst_foldBox, psubst, liftSub, ← liftSubN_add 2 θ, ← liftSubN_add 3 θ]
  rfl

theorem ifBool_true_pureSteps (R t f : Term) : PureSteps (ifBool R trueB t f) t := by
  have h : PureSteps (ifBool (.var 2) trueB (.var 1) (.var 0)) (.var 1) :=
    pureSteps_of_pureRunSteps (k := 20) rfl
  simpa only [psubst_ifBool, trueB, psubst, consSub] using h.psubst (consSub f (consSub t (consSub R varSub)))

theorem ifBool_false_pureSteps (R t f : Term) : PureSteps (ifBool R falseB t f) f := by
  have h : PureSteps (ifBool (.var 2) falseB (.var 1) (.var 0)) (.var 0) :=
    pureSteps_of_pureRunSteps (k := 20) rfl
  simpa only [psubst_ifBool, falseB, psubst, consSub] using h.psubst (consSub f (consSub t (consSub R varSub)))

theorem ifBool_typed {σ : Mode} {Γ : Ctx} {γ_b γ_c : Usage} {R cond t f : Term} {l : Nat}
    (hlen_b : γ_b.length = Γ.length)
    (hR : HasZeroType Γ R (.univ l))
    (hcond : HasQTypeM σ Γ γ_c cond boolTy)
    (ht : HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ_b) t R)
    (hf : HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ_b) f R) :
    HasQTypeM σ Γ (addVec (scaleVec (Grade.mul σ.toGrade .omega) γ_b) γ_c)
      (ifBool R cond t f) R := by
  dsimp only [ifBool]
  have hS : HasZeroType Γ (.sumTy .unitTy .unitTy) (.univ 0) :=
    HasQTypeM.sumTy HasQTypeM.unitTy HasQTypeM.unitTy
  let Γ₁ := Term.sumTy .unitTy .unitTy :: Γ
  let Γ₂ := Term.unitTy :: Γ₁
  have hR₁ : HasZeroType Γ₁ (rename (· + 1) R) (.univ l) := hasQTypeM_weaken0 hR
  have hR₃ : HasZeroType (.unitTy :: Γ₂) (rename (· + 3) R) (.univ l) :=
    hasQTypeM_weaken_prefix [.unitTy, .unitTy, .sumTy .unitTy .unitTy] hR
  have hv0_S : HasQTypeM σ Γ₁ (Grade.mul σ.toGrade .one :: zeroVec Γ.length)
      (.var 0) (.sumTy .unitTy .unitTy) := by
    simpa [rename] using var0_typed (σ := σ) hS
  have hv0_U : HasQTypeM σ Γ₂ (Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length)
      (.var 0) .unitTy := by
    simpa [Γ₂, Γ₁, zeroVec, List.length_cons, rename] using
      var0_typed (σ := σ) (Δ := Γ₁) HasQTypeM.unitTy
  have ht₂ : HasQTypeM σ Γ₂ (.zero :: .zero :: scaleVec (Grade.mul σ.toGrade .omega) γ_b)
      (rename (· + 2) t) (subst0 .star (rename (· + 3) R)) := by
    rw [subst0_rename_shift 2 .star R]
    simpa [List.length_cons, List.length_nil, zeroVec, List.cons_append, List.nil_append] using
      hasQTypeM_weaken_prefix [.unitTy, .sumTy .unitTy .unitTy] ht
  have hf₂ : HasQTypeM σ Γ₂ (.zero :: .zero :: scaleVec (Grade.mul σ.toGrade .omega) γ_b)
      (rename (· + 2) f) (subst0 .star (rename (· + 3) R)) := by
    rw [subst0_rename_shift 2 .star R]
    simpa [List.length_cons, List.length_nil, zeroVec, List.cons_append, List.nil_append] using
      hasQTypeM_weaken_prefix [.unitTy, .sumTy .unitTy .unitTy] hf
  have hu_vec : addVec (Grade.mul σ.toGrade .one :: .zero :: zeroVec Γ.length)
      (.zero :: .zero :: scaleVec (Grade.mul σ.toGrade .omega) γ_b) =
      Grade.mul σ.toGrade .one :: .zero :: scaleVec (Grade.mul σ.toGrade .omega) γ_b := by
    simp only [addVec, Grade.add_zero]
    congr 2
    rw [← hlen_b, ← scaleVec_length (Grade.mul σ.toGrade .omega) γ_b]
    exact zero_addVec
  have hLeft := HasQTypeM.unitElim hR₃ hv0_U ht₂
  have hRight := HasQTypeM.unitElim hR₃ hv0_U hf₂
  rw [hu_vec, subst0_rename_shift 2 (.var 0) R] at hLeft hRight
  have hinl := inlMotive_const .unitTy .unitTy (rename (· + 1) R)
  have hinr := inrMotive_const .unitTy .unitTy (rename (· + 1) R)
  rw [rename_add_comp] at hinl hinr
  have hR_case : HasZeroType (.sumTy .unitTy .unitTy :: Γ₁) (rename (· + 2) R) (.univ l) := by
    simpa [HasZeroType, Γ₁, zeroVec, rename] using
      hasQTypeM_weaken_prefix [.sumTy .unitTy .unitTy, .sumTy .unitTy .unitTy] hR
  have hcase := HasQTypeM.caseSum (by decide : Grade.one ≠ .zero)
    HasQTypeM.unitTy HasQTypeM.unitTy hR_case
    hv0_S (hinl.symm ▸ hLeft) (hinr.symm ▸ hRight)
  rw [subst0_rename_shift 1 (.var 0) R] at hcase
  have hcase_vec : addVec (scaleVec (Grade.mul σ.toGrade .one)
      (Grade.mul σ.toGrade .one :: zeroVec Γ.length))
      (.zero :: scaleVec (Grade.mul σ.toGrade .omega) γ_b) =
      Grade.mul σ.toGrade .one :: scaleVec (Grade.mul σ.toGrade .omega) γ_b := by
    cases σ
    · simp only [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, List.length_cons,
        zeroVec, addVec, Grade.zero_add, hlen_b, addVec_zeroVec]
    · simp only [Mode.toGrade, Grade.one_mul, scaleVec_one, addVec, Grade.add_zero]
      congr 1; rw [← hlen_b, ← scaleVec_length .omega γ_b]; exact zero_addVec
  rw [hcase_vec] at hcase
  have hstep : HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ_b) _
      (.pi .one (interpPoly ppolyBool .unitTy R) (rename (· + 1) R)) :=
    HasQTypeM.lam hS hR₁ hcase
  exact foldBox_typed hlen_b HasQTypeM.unitTy hR hstep hcond

end DisplayedSelf.Core
