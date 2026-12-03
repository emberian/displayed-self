/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Grades
import DisplayedSelf.Core.Syntax
import DisplayedSelf.Core.Reduction
import DisplayedSelf.Core.Typing
import DisplayedSelf.Core.Weakening
import DisplayedSelf.Core.Metatheory
import DisplayedSelf.Core.Preservation
import DisplayedSelf.Core.Erasure
import DisplayedSelf.Core.EvalCheck
import DisplayedSelf.Core.DependentIsect
import DisplayedSelf.Core.FunctorialBox
import DisplayedSelf.Core.LogicalRel
import DisplayedSelf.Core.Consistency
import DisplayedSelf.Core.Checker
import DisplayedSelf.Core.HeapSemantics
import DisplayedSelf.Core.Safety
import DisplayedSelf.Core.Parametricity
import DisplayedSelf.Core.PolarizedData
import DisplayedSelf.Core.OpenErasure
import DisplayedSelf.Core.OpenNorm
import DisplayedSelf.Core.CheckerComplete
import DisplayedSelf.Core.CheckerCompleteFinal

/-!
# Unified Graded Dependent Core Barrel (`DisplayedSelf.Core`)

This top-level barrel imports and exposes the complete unified Graded Dependent Calculus (`λ_GDS`)
with countable cumulative universes `U_l` (`l : Nat`), primitive dependent displayed-algebra
induction (`indBox` + `allPoly`), kernel evaluation reflection (`EvalCheck`), zero-cost dependent
intersections, and constructive logical consistency, canonicity, and universal linearity proofs:

* `DisplayedSelf.Core.Grades` — resource semiring `{0, 1, ω}`, usage vectors, sub-usage laws
* `DisplayedSelf.Core.Syntax` — de Bruijn AST, `PolyDesc` functorial & predicate-lifting actions (`interpPoly`, `allPoly`, `liftAllPoly`, `indBoxStepTy`), derived polynomial `boolTy`/`natTy`, `rename`/`psubst`, `RTerm`, `erase`
* `DisplayedSelf.Core.Reduction` — operational `Step`/`Steps`, `fixComp`-opaque `ParRed`/`Conv`, confluence, injectivity
* `DisplayedSelf.Core.Typing` — `HasQTypeM`, `HasQType`, `HasZeroType`, countable cumulative universes `univ l`/`cumul`, `indBox`, mode demotion, canonical inversions
* `DisplayedSelf.Core.Weakening` — context shifting and general QTT weakening (`hasQTypeM_weaken_aux`)
* `DisplayedSelf.Core.Metatheory` — general QTT substitution (`qtt_substitution`), `allPoly_wf`, `indBoxStepTy_wf`, and type regularity
* `DisplayedSelf.Core.Preservation` — `liftAllPoly_typing`, `subject_reduction`, `subject_reductionM_steps`, linear conservation, general `fixComp` resource safety (`linear_capture_in_fixComp_rejected_any`)
* `DisplayedSelf.Core.Erasure` — untyped `RStep`/`RSteps`, zero-grade variable absence, unboxed `0`-graded `Σ` erasure (`zero_sigma_unboxed_erasure`), `erasure_soundness`
* `DisplayedSelf.Core.EvalCheck` — pure operational reduction (`PureStep`/`PureSteps`), parameterized kernel reflection checkers (`stepOptAux`, `steps_of_runSteps`, `rSteps_of_rRunSteps`, `conv_of_cdIter`), derived polynomial catamorphism (`forgetAllPoly`, `foldBox`, `foldBox_typed`, `foldBox_roll_pureSteps`), and derived linear conditional (`ifBool`, `ifBool_typed`)
* `DisplayedSelf.Core.DependentIsect` — erased equality evidence (`trueEvidence_typed`), Stump induction at every motive universe, open β-laws and numeral evaluation (`stump_isect_induction`, `indCNat_toNat_all`)
* `DisplayedSelf.Core.FunctorialBox` — linear duplication (`linear_dup_box`, `dupBox_reifyMu_pureSteps`), faithful reification (`reifyMu_conv_iff`), open induction (`internal_displayed_induction_open`), and `direct_indBox_zero_ne_one`
* `DisplayedSelf.Core.LogicalRel` — unified cumulative `InterpLayer` operational reducibility across `l : Nat` and `allPoly`/`liftAllPoly` semantic soundness
* `DisplayedSelf.Core.Consistency` — fundamental lemma, operational observations (`closed_bool_canonicity_steps`, `closed_nat_canonicity_steps`), unique polynomial representatives (`closed_box_canonicity_unique`), `closed_nat_eq_iff`, `no_surjection_closed_box_to_fun`, and universal linearity at every level (`universal_linear_metatheory_summary`, `universal_linear_id_apply`)
* `DisplayedSelf.Core.Checker` — executable bidirectional type checking with a soundness proof for successful checks.
* `DisplayedSelf.Core.HeapSemantics` — graded heap reduction, preservation, zero-grade non-interference, and single consumption of linear cells.
* `DisplayedSelf.Core.Safety` — progress, stuck-freedom, closed data evaluation, computation divergence, and constant polynomial observations.
* `DisplayedSelf.Core.Parametricity` — linear Church collapse, swap and binary pair classification, and arity-indexed functions by polynomial induction.
* `DisplayedSelf.Core.PolarizedData` — parametric duplicability lifting over `ListBox A`, parameterized `Fin n` / `Vec A n` with zero-cost index erasure, `fin_zero_empty`, `vuncons`, and polymorphic linear non-duplicability of lists and coinductive streams.
* `DisplayedSelf.Core.OpenErasure` — mechanized `Ω` obstruction (`omegaTerm_wellTyped`) for relaxed `isectIntro` in open contexts, and its closed sharpening via `(λ x. x x x)(λ x. x x x)`.
* `DisplayedSelf.Core.OpenNorm` — Kripke open-term weak normalization (`open_normalization`), choice-free normalizer and decidable conversion for well-typed terms (`normalizeWellTyped`, `decidable_conv_wellTyped`).
* `DisplayedSelf.Core.CheckerComplete` / `CheckerCompleteFinal` — completeness of the bidirectional checker (`inferTypeM_complete`, `checkQType_complete`) and its discharge from open normalization.
-/
