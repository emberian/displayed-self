/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Audit
import DisplayedSelf.Functorial
import DisplayedSelf.Core
import DisplayedSelf.Core.Refinement
import DisplayedSelf.Mixin
import DisplayedSelf.Bridge
import DisplayedSelf.FIP
import DisplayedSelf.CensusCheck

/-!
# Compile-Time Axiom & Constructivity Census (`DisplayedSelf.Census`)

This module runs kernel-environment verification at compile time over the complete
inventory of headline theorems across all parts of the formalization:

* **Part I (`DisplayedSelf.Audit`)**: Bidirectional Self Types (`SelfTypesAreGreat`),
  `pi_sigma_self` (`PiSigmaSelf`), and Graded MLTT (`GradedMLTT`).
* **Part II (`DisplayedSelf.Functorial`)**: Strictly positive descriptions and the
  Awodey–Gambino–Sojakova theorem (`Desc`), indexed strictly positive descriptions
  (`IDesc`), induction-recursion and Tarski universes (`IndRec`), finitary
  induction-induction (`IndInd`), the two-horn function-space dilemma (`Dilemma`),
  constructive M-types and `Mu`/`Nu` duality (`Coind`), and formal polynomial
  derivatives / Huet zippers (`Derivative`).
* **Part IIIa (`DisplayedSelf.Core`)**: Unified Graded Dependent Calculus (`λ_GDS`)
  with a minimal 37-constructor AST (boxes, coinductive boxes and indexed boxes parameterized by a
  payload type `Param : U_l`), countable cumulative universes `U_l` (`l : Nat`),
  primitive open-variable displayed-algebra induction (`indBox` + `allPoly`), derived
  polynomial `Bool`/`Nat`/`foldBox`, kernel evaluation reflection (`EvalCheck`),
  confluence, QTT substitution, type regularity, subject reduction, linear conservation,
  unboxed erasure soundness, Kopylov–Stump dependent intersections (`DependentIsect`),
  functorial `box P` initial algebras (`FunctorialBox`), constructive logical consistency,
  closed canonicity, and universal linear resource safety (`Consistency`), verified
  executable bidirectional QTT typechecking (`Checker`), usage-aware graded heap
  operational semantics (`HeapSemantics`), progress/type safety and `Comp` non-interference
  (`Safety`), and linear parametricity / arity-indexed large elimination (`Parametricity`).
  Also a Kripke logical relation giving open normalization, a choice-free decidable conversion
  and head normalization (`OpenNorm`), checker completeness (`CheckerComplete`), the erased-Omega
  obstruction (`OpenErasure`), payload-parameterized lists, indexed vectors and coinductive streams
  with their non-duplicability theorems (`PolarizedData`), and universal zero-cost refinements and
  ornaments, monomorphic and payload-polymorphic (`Refinement`).
* **Part IIIb (`DisplayedSelf.Mixin`)**: Stratified graded dependent telescopes with
  mixin monoid algebra, multi-layer framing, unboxed `Σ`-reification (`Telescope`),
  and linear stateful Bracha–Cook open-recursive suites with two-way mutual dispatch
  (`OpenSuite`), phase-separated modules (`PhaseModule`), and the bridge from telescopes
  to the core calculus (`TelescopeBridge`).
* **Part IV (`DisplayedSelf.FIP`)**: The uniqueness/linearity skew rig (`SkewRig`), graded
  indexed descriptions and zero-cost ornaments (`GIDesc`), derivative arity preservation and
  zipper frames (`DerivativeFIP`), the reuse-credit calculus over a fixed physical store
  with progress, preservation, store conservation, termination by a ghost measure, mode-`0`
  credit irrelevance and ghost non-interference (`CreditStore`), the compilation of
  descriptions to signatures (`Compile`), conversion and closures (`Conversion`,
  `Closure`), whole-structure ornament forgetting (`OrnamentHeap`), and verified
  zero-allocation programs over arbitrary depth (`Examples`).
* **Cross-Part Synthesis (`DisplayedSelf.Bridge`)**: Rig homomorphism, field-level
  canonicity transport, and five end-to-end synthesis bridges connecting Parts I–III.

Every declaration listed in `headlineDeclarations` is verified via
`DisplayedSelf.CensusCheck.auditDeclarations` (0 `sorryAx`, 0 custom axioms, 0 compiler
trust axioms), and every declaration in `constructiveDeclarations` is additionally
certified strictly constructive (`0 Classical.choice`) via
`DisplayedSelf.CensusCheck.auditConstructiveDeclarations`.
-/

namespace DisplayedSelf.Census

open Lean
open DisplayedSelf.CensusCheck

/-- Complete inventory of headline theorems verified across all parts. -/
def headlineDeclarations : List Name :=
  [ -- Part I: Mechanized Audit (DisplayedSelf.Audit)
    `DisplayedSelf.Audit.SelfTypesAreGreat.subject_reduction_fails_selfLet_in_context
  , `DisplayedSelf.Audit.SelfTypesAreGreat.subject_reduction_fails_selfLet
  , `DisplayedSelf.Audit.SelfTypesAreGreat.subject_reduction_fails_selfLet_headStep
  , `DisplayedSelf.Audit.SelfTypesAreGreat.subject_reduction_fails_propagating_app
  , `DisplayedSelf.Audit.SelfTypesAreGreat.subject_reduction_fails_propagating_app_headStep
  , `DisplayedSelf.Audit.SelfTypesAreGreat.dec1RawReduct_checks_at_selfRef_self
  , `DisplayedSelf.Audit.SelfTypesAreGreat.skolem_self_blocks_internal_unfold
  , `DisplayedSelf.Audit.SelfTypesAreGreat.ParRedStar.confluence
  , `DisplayedSelf.Audit.SelfTypesAreGreat.not_defEq_var_selfTy
  , `DisplayedSelf.Audit.PiSigmaSelf.bootstrap_deadlock_checkNone
  , `DisplayedSelf.Audit.PiSigmaSelf.bootstrap_deadlock_checkNone_unconditional
  , `DisplayedSelf.Audit.PiSigmaSelf.false_inhabited_skolem
  , `DisplayedSelf.Audit.PiSigmaSelf.curry_paradox_lambda_guarded
  , `DisplayedSelf.Audit.PiSigmaSelf.curry_paradox_lambda_guarded_stable
  , `DisplayedSelf.Audit.PiSigmaSelf.displayed_unit_pkg_checks
  , `DisplayedSelf.Audit.PiSigmaSelf.equalState_self_diverges_of_domain_cycle
  , `DisplayedSelf.Audit.PiSigmaSelf.displayed_unit_equal_diverges
  , `DisplayedSelf.Audit.PiSigmaSelf.displayed_unit_id_never_checks
  , `DisplayedSelf.Audit.PiSigmaSelf.displayed_unit_nbe_diverges_for_all_fuel
  , `DisplayedSelf.Audit.PiSigmaSelf.oct12_equalState_exact
  , `DisplayedSelf.Audit.PiSigmaSelf.oct12_pair_rule_breaks_self_invariant
  , `DisplayedSelf.Audit.PiSigmaSelf.oct12_pair_rule_accepts_illTyped_subSelf
  , `DisplayedSelf.Audit.PiSigmaSelf.oct12_closed_surface_accepted
  , `DisplayedSelf.Audit.GradedMLTT.pi_codomain_grade_leak
  , `DisplayedSelf.Audit.GradedMLTT.formation_grade_exact
  , `DisplayedSelf.Audit.GradedMLTT.regularity_refuted_of_grade_ne_two
  , `DisplayedSelf.Audit.GradedMLTT.regularity_refuted_any_type
  , `DisplayedSelf.Audit.GradedMLTT.regularity_refuted
  , `DisplayedSelf.Audit.NatByJ.wrap_elim
  , `DisplayedSelf.Audit.NatByJ.wrap_mod
  , `DisplayedSelf.Audit.NatByJ.wrap_mod_self
  , `DisplayedSelf.Audit.NatByJ.wrapInd_zero_std
  , `DisplayedSelf.Audit.NatByJ.wrapInd_succ_std
  , `DisplayedSelf.Audit.NatByJ.predicative_level_obstruction_natByJ
  , `DisplayedSelf.Audit.NatByJ.prop_natByJ_collapses_under_PI
  , `DisplayedSelf.Audit.NatByJ.decEq_total_comparisons_quadratic
  , `DisplayedSelf.Audit.NatByJ.no_queryTree_decEq_nat_bool
  , `DisplayedSelf.Audit.NatByJ.no_singleOracle_decEq_nat_bool
  , `DisplayedSelf.Audit.NatByJ.natByJ_vs_linear_box_contrast

    -- Part II: Functorial Descriptions, Indexed Induction, Duality, Derivatives & Dilemma (DisplayedSelf.Functorial)
  , `DisplayedSelf.Functorial.Desc.initiality_implies_displayed_sections
  , `DisplayedSelf.Functorial.Desc.displayed_sections_imply_initiality
  , `DisplayedSelf.Functorial.Desc.initiality_equiv_unique_displayed_sections
  , `DisplayedSelf.Functorial.Desc.displayed_section_equiv_induction
  , `DisplayedSelf.Functorial.Desc.displayed_sections_iff_induction
  , `DisplayedSelf.Functorial.Desc.mu_isInitial
  , `DisplayedSelf.Functorial.Desc.mu_has_displayed_sections
  , `DisplayedSelf.Functorial.Desc.mu_initial_unique
  , `DisplayedSelf.Functorial.Desc.dupMu_diag
  , `DisplayedSelf.Functorial.Desc.functorial_duplicable
  , `DisplayedSelf.Functorial.Desc.function_space_not_linearly_duplicable
  , `DisplayedSelf.Functorial.Desc.natMu_zero_ne_succ
  , `DisplayedSelf.Functorial.Desc.trueMu_ne_falseMu
  , `DisplayedSelf.Functorial.IDesc.indexed_initiality_implies_displayed_sections
  , `DisplayedSelf.Functorial.IDesc.indexed_initiality_equiv_unique_displayed_sections
  , `DisplayedSelf.Functorial.IDesc.imu_isInitial
  , `DisplayedSelf.Functorial.IDesc.imu_has_displayed_sections
  , `DisplayedSelf.Functorial.IDesc.imu_section_unique
  , `DisplayedSelf.Functorial.IDesc.dupIMu_diag
  , `DisplayedSelf.Functorial.IDesc.finIMu_zero_empty
  , `DisplayedSelf.Functorial.IDesc.vcons_vhead_vtail
  , `DisplayedSelf.Functorial.IndRec.boolPackedAlg_equiv_twoSortedAlg
  , `DisplayedSelf.Functorial.IndRec.unconstrained_el_collapses_pi_codomain
  , `DisplayedSelf.Functorial.IndRec.partialTarski_some_model_observes_family
  , `DisplayedSelf.Functorial.IndRec.churchTarski_zero_empty
  , `DisplayedSelf.Functorial.IndRec.symmetric_el_pi_contradiction
  , `DisplayedSelf.Functorial.IndRec.no_small_equiv_type
  , `DisplayedSelf.Functorial.IndRec.predicative_church_tarski_obstruction
  , `DisplayedSelf.Functorial.IndRec.SelfTarski.inhabit
  , `DisplayedSelf.Functorial.IndRec.no_unstratified_tarski_self_universe
  , `DisplayedSelf.Functorial.IndRec.irInitiality_equiv_unique_displayed_sections
  , `DisplayedSelf.Functorial.IndRec.irLayerEquiv
  , `DisplayedSelf.Functorial.IndRec.irMuDec_irRoll
  , `DisplayedSelf.Functorial.IndRec.irFold_unique
  , `DisplayedSelf.Functorial.IndRec.irMu_isInitial
  , `DisplayedSelf.Functorial.IndRec.irMu_has_displayed_sections
  , `DisplayedSelf.Functorial.IndRec.elimIRMu
  , `DisplayedSelf.Functorial.IndRec.elimIRMu_beta
  , `DisplayedSelf.Functorial.IndRec.elimIRMu_unique
  , `DisplayedSelf.Functorial.IndRec.smallLayerEquiv
  , `DisplayedSelf.Functorial.IndRec.irSmallAlg_isInitial
  , `DisplayedSelf.Functorial.IndRec.irSmall_equiv_imu
  , `DisplayedSelf.Functorial.IndRec.irSmall_equiv_imu_dec
  , `DisplayedSelf.Functorial.IndRec.TU.ind
  , `DisplayedSelf.Functorial.IndRec.TU.ind_sigma
  , `DisplayedSelf.Functorial.IndRec.TU.ind_pi
  , `DisplayedSelf.Functorial.IndRec.TU.el_false_ne_true
  , `DisplayedSelf.Functorial.IndRec.TU.no_self_code
  , `DisplayedSelf.Functorial.IndRec.TarskiLevel.el_univ
  , `DisplayedSelf.Functorial.IndRec.TarskiLevel.el_up
  , `DisplayedSelf.Functorial.IndRec.el_polyIdCode
  , `DisplayedSelf.Functorial.IndInd.TermII
  , `DisplayedSelf.Functorial.IndInd.elimII
  , `DisplayedSelf.Functorial.IndInd.elim_snoc
  , `DisplayedSelf.Functorial.IndInd.elim_extSub
  , `DisplayedSelf.Functorial.IndInd.elim_pi
  , `DisplayedSelf.Functorial.IndInd.elim_q
  , `DisplayedSelf.Functorial.IndInd.elim_lam
  , `DisplayedSelf.Functorial.IndInd.elim_app
  , `DisplayedSelf.Functorial.IndInd.elim_codePi
  , `DisplayedSelf.Functorial.IndInd.section_ctx
  , `DisplayedSelf.Functorial.IndInd.section_sub
  , `DisplayedSelf.Functorial.IndInd.section_ty
  , `DisplayedSelf.Functorial.IndInd.section_tm
  , `DisplayedSelf.Functorial.IndInd.ii_section_unique
  , `DisplayedSelf.Functorial.IndInd.termII_isInitial
  , `DisplayedSelf.Functorial.IndInd.termII_displayed_sections
  , `DisplayedSelf.Functorial.IndInd.IIHom.comp
  , `DisplayedSelf.Functorial.IndInd.IIHom.comp_assoc
  , `DisplayedSelf.Functorial.IndInd.ii_initiality_implies_displayed_sections
  , `DisplayedSelf.Functorial.IndInd.ii_displayed_sections_imply_initiality
  , `DisplayedSelf.Functorial.IndInd.iiInitiality_equiv_unique_displayed_sections
  , `DisplayedSelf.Functorial.IndInd.preEquiv
  , `DisplayedSelf.Functorial.IndInd.embedPre_injective
  , `DisplayedSelf.Functorial.IndInd.decWfCtx
  , `DisplayedSelf.Functorial.IndInd.decWfTm
  , `DisplayedSelf.Functorial.IndInd.piCodeEquiv
  , `DisplayedSelf.Functorial.IndInd.stdModel
  , `DisplayedSelf.Functorial.IndInd.evalII
  , `DisplayedSelf.Functorial.IndInd.evalII_beta
  , `DisplayedSelf.Functorial.IndInd.ii_consistent
  , `DisplayedSelf.Functorial.IndInd.ii_consistent_code
  , `DisplayedSelf.Functorial.IndInd.Example.polyId
  , `DisplayedSelf.Functorial.IndInd.Example.eval_polyId
  , `DisplayedSelf.Functorial.IndInd.Example.eval_polyIdUnit
  , `DisplayedSelf.Functorial.IndInd.Example.eval_negUnit
  , `DisplayedSelf.Functorial.IndInd.Example.codeUnit_ne_codeEmpty
  , `DisplayedSelf.Functorial.IndInd.Example.star_app_star_ill_formed
  , `DisplayedSelf.Functorial.Dilemma.finTrie_iso
  , `DisplayedSelf.Functorial.Dilemma.dupFinDomFunc_diag
  , `DisplayedSelf.Functorial.Dilemma.cantor_nat_bool
  , `DisplayedSelf.Functorial.Dilemma.descMu_enumerable
  , `DisplayedSelf.Functorial.Dilemma.no_surjection_desc_adt_to_fun
  , `DisplayedSelf.Functorial.Dilemma.no_surjection_desc_adt_to_nat_bool
  , `DisplayedSelf.Functorial.Dilemma.no_iso_desc_adt_to_nat_bool
  , `DisplayedSelf.Functorial.Dilemma.finitaryMu_enumerable
  , `DisplayedSelf.Functorial.Dilemma.no_surjection_finitary_adt_to_nat_bool
  , `DisplayedSelf.Functorial.Dilemma.no_iso_poly_adt_to_nat_bool
  , `DisplayedSelf.Functorial.Dilemma.QueryTree.free_coordinate
  , `DisplayedSelf.Functorial.Dilemma.QueryTree.collision
  , `DisplayedSelf.Functorial.Dilemma.QueryTree.no_section
  , `DisplayedSelf.Functorial.Dilemma.boundedQuery_collision
  , `DisplayedSelf.Functorial.Dilemma.no_boundedQuery_id
  , `DisplayedSelf.Functorial.Dilemma.no_boundedQuery_dup
  , `DisplayedSelf.Functorial.Dilemma.no_boundedQuery_dup_nat_bool
  , `DisplayedSelf.Functorial.Dilemma.no_oneQuery_dup
  , `DisplayedSelf.Functorial.Dilemma.no_single_query_dup_nat_bool
  , `DisplayedSelf.Functorial.Dilemma.no_peano_of_list_enumerable
  , `DisplayedSelf.Functorial.Dilemma.no_peano_in_finDom
  , `DisplayedSelf.Functorial.Dilemma.no_injective_muNat_to_finDom
  , `DisplayedSelf.Functorial.Coind.nu_lambek_iso
  , `DisplayedSelf.Functorial.Coind.nu_bisim_eq
  , `DisplayedSelf.Functorial.Coind.unfoldNu_unique
  , `DisplayedSelf.Functorial.Coind.streamBoolNu_equiv_nat_bool
  , `DisplayedSelf.Functorial.Coind.mu_nu_duplicability_duality
  , `DisplayedSelf.Functorial.Derivative.derivPoly_focus_equiv
  , `DisplayedSelf.Functorial.Derivative.shapeOf_plugPoly
  , `DisplayedSelf.Functorial.Derivative.zipUp_zipDown
  , `DisplayedSelf.Functorial.Derivative.zipRebuild_zipDown
  , `DisplayedSelf.Functorial.Derivative.zipUp_zipModify_zipDown
  , `DisplayedSelf.Functorial.Derivative.zipModify_leaf

    -- Part IIIa: Unified Graded Dependent Core (DisplayedSelf.Core)
  , `DisplayedSelf.Core.parSteps_confluence
  , `DisplayedSelf.Core.conv_confluence
  , `DisplayedSelf.Core.qtt_substitution
  , `DisplayedSelf.Core.allPoly_wf
  , `DisplayedSelf.Core.indBoxStepTy_wf
  , `DisplayedSelf.Core.qtt_type_regularity
  , `DisplayedSelf.Core.zero_grade_double_occurrence_regular
  , `DisplayedSelf.Core.liftAllPoly_typing
  , `DisplayedSelf.Core.subject_reduction
  , `DisplayedSelf.Core.subject_reductionM
  , `DisplayedSelf.Core.subject_reductionM_steps
  , `DisplayedSelf.Core.subject_reduction_and_linear_conservation
  , `DisplayedSelf.Core.linear_capture_in_fixComp_rejected_any
  , `DisplayedSelf.Core.linear_capture_in_fixComp_rejected
  , `DisplayedSelf.Core.erase_unused_of_zero_grade
  , `DisplayedSelf.Core.erase_simulation
  , `DisplayedSelf.Core.erasure_soundness
  , `DisplayedSelf.Core.erasure_soundness_comp
  , `DisplayedSelf.Core.zero_sigma_unboxed_erasure
  , `DisplayedSelf.Core.polyIdAppSeven_typed_and_simulated
  , `DisplayedSelf.Core.steps_of_runSteps
  , `DisplayedSelf.Core.pureSteps_of_pureRunSteps
  , `DisplayedSelf.Core.conv_of_pureRunSteps
  , `DisplayedSelf.Core.rSteps_of_rRunSteps
  , `DisplayedSelf.Core.conv_of_cdIter
  , `DisplayedSelf.Core.foldBox_typed
  , `DisplayedSelf.Core.foldBox_roll_pureSteps
  , `DisplayedSelf.Core.ifBool_typed
  , `DisplayedSelf.Core.ifBool_true_pureSteps
  , `DisplayedSelf.Core.ifBool_false_pureSteps
  , `DisplayedSelf.Core.DependentIsect.trueEvidence_typed
  , `DisplayedSelf.Core.DependentIsect.isect_zero_cost_erasure
  , `DisplayedSelf.Core.DependentIsect.stump_isect_induction
  , `DisplayedSelf.Core.DependentIsect.indCNat_indZero_pureSteps
  , `DisplayedSelf.Core.DependentIsect.indCNat_indSucc_pureSteps
  , `DisplayedSelf.Core.DependentIsect.indCNat_toNat_all
  , `DisplayedSelf.Core.FunctorialBox.linear_dup_box
  , `DisplayedSelf.Core.FunctorialBox.internal_displayed_induction_open
  , `DisplayedSelf.Core.FunctorialBox.internal_displayed_induction
  , `DisplayedSelf.Core.FunctorialBox.elimBox_roll_beta
  , `DisplayedSelf.Core.FunctorialBox.reifyMu_typed
  , `DisplayedSelf.Core.FunctorialBox.reifyMu_conv_iff
  , `DisplayedSelf.Core.FunctorialBox.dupBox_reifyMu_pureSteps
  , `DisplayedSelf.Core.FunctorialBox.dupBox_reifyMu_steps
  , `DisplayedSelf.Core.FunctorialBox.box_is_whnf_and_unit_id_checks
  , `DisplayedSelf.Core.FunctorialBox.direct_indBox_zero_ne_one
  , `DisplayedSelf.Core.Consistency.fundamental_lemma
  , `DisplayedSelf.Core.Consistency.logical_consistency
  , `DisplayedSelf.Core.Consistency.closed_unit_canonicity_steps
  , `DisplayedSelf.Core.Consistency.closed_eq_reflection
  , `DisplayedSelf.Core.Consistency.closed_selfTrue_base
  , `DisplayedSelf.Core.Consistency.closed_nat_eq_iff
  , `DisplayedSelf.Core.Consistency.closed_box_canonicity_steps
  , `DisplayedSelf.Core.Consistency.closed_indBox_canonicity_steps
  , `DisplayedSelf.Core.Consistency.closed_foldBox_canonicity_steps
  , `DisplayedSelf.Core.Consistency.closed_bool_canonicity_steps
  , `DisplayedSelf.Core.Consistency.closed_bool_whnf_boundary
  , `DisplayedSelf.Core.Consistency.closed_nat_canonicity_steps
  , `DisplayedSelf.Core.Consistency.NatObservation.unique
  , `DisplayedSelf.Core.Consistency.closed_box_canonicity_mu
  , `DisplayedSelf.Core.Consistency.closed_box_duplication_steps
  , `DisplayedSelf.Core.Consistency.closed_box_canonicity_unique
  , `DisplayedSelf.Core.Consistency.closed_bool_canonicity
  , `DisplayedSelf.Core.Consistency.closed_nat_canonicity
  , `DisplayedSelf.Core.Consistency.no_surjection_closed_box_to_fun
  , `DisplayedSelf.Core.Consistency.no_surjection_closed_box_to_nat_bool
  , `DisplayedSelf.Core.Consistency.universal_linear_no_contraction
  , `DisplayedSelf.Core.Consistency.universal_linear_no_weakening
  , `DisplayedSelf.Core.Consistency.universal_linear_no_box_discard
  , `DisplayedSelf.Core.Consistency.universal_linear_no_bool_discard
  , `DisplayedSelf.Core.Consistency.universal_linear_no_omega_promotion
  , `DisplayedSelf.Core.Consistency.universal_zero_no_unbox
  , `DisplayedSelf.Core.Consistency.universal_linear_id_apply
  , `DisplayedSelf.Core.Consistency.universal_linear_id_steps
  , `DisplayedSelf.Core.Consistency.universal_linear_metatheory_summary
  , `DisplayedSelf.Core.Checker.inferTypeM_sound
  , `DisplayedSelf.Core.Checker.checkTypeM_sound
  , `DisplayedSelf.Core.Checker.checkTypeOfUniv_sound
  , `DisplayedSelf.Core.Checker.checkQType_sound
  , `DisplayedSelf.Core.Checker.checkZeroType_sound
  , `DisplayedSelf.Core.Checker.reflected_dupBox_polyNat
  , `DisplayedSelf.Core.Checker.reflected_directBoxZeroNeOne
  , `DisplayedSelf.Core.Checker.reflected_indCNat
  , `DisplayedSelf.Core.Checker.reject_linear_duplication
  , `DisplayedSelf.Core.Checker.reject_linear_discard
  , `DisplayedSelf.Core.Checker.reject_linear_fixComp_capture
  , `DisplayedSelf.Core.Checker.reject_mismatched_isectIntro
  , `DisplayedSelf.Core.OpenErasure.omegaTerm_wellTyped
  , `DisplayedSelf.Core.OpenErasure.erase_omegaTerm_eq_rOmega
  , `DisplayedSelf.Core.OpenErasure.rOmega_loops
  , `DisplayedSelf.Core.OpenErasure.rConvCheck_rD3_false_all_fuel
  , `DisplayedSelf.Core.OpenErasure.closedD3Isect_typed
  , `DisplayedSelf.Core.OpenErasure.closed_isectIntro_completeness_fails
  , `DisplayedSelf.Core.OpenNorm.kSemEnv_id
  , `DisplayedSelf.Core.OpenNorm.open_normalization
  , `DisplayedSelf.Core.OpenNorm.normalizeWellTyped
  , `DisplayedSelf.Core.OpenNorm.decidable_conv_wellTyped
  , `DisplayedSelf.Core.CheckerComplete.subTypeNf_iff
  , `DisplayedSelf.Core.CheckerComplete.infer_complete
  , `DisplayedSelf.Core.CheckerComplete.check_complete
  , `DisplayedSelf.Core.CheckerComplete.inferTypeM_complete
  , `DisplayedSelf.Core.CheckerComplete.checkQType_complete
  , `DisplayedSelf.Core.CheckerComplete.NormHyps.ofInterface
  , `DisplayedSelf.Core.CheckerComplete.normHyps
  , `DisplayedSelf.Core.CheckerComplete.inferTypeM_complete'
  , `DisplayedSelf.Core.CheckerComplete.checkQType_complete'
  , `DisplayedSelf.Core.CheckerComplete.rNormalizingIsect_of_syntacticIsect
  , `DisplayedSelf.Core.CheckerComplete.inferTypeM_complete_syntactic
  , `DisplayedSelf.Core.CheckerComplete.checkQType_complete_syntactic
  , `DisplayedSelf.Core.OpenNorm.head_normalization
  , `DisplayedSelf.Core.Standardization.parSteps_head_normalization
  , `DisplayedSelf.Core.PolarizedData.dupBox_parametric_typed
  , `DisplayedSelf.Core.PolarizedData.mapList_typed
  , `DisplayedSelf.Core.PolarizedData.mapList_linear_fn_typed
  , `DisplayedSelf.Core.PolarizedData.dupList_bool_conv
  , `DisplayedSelf.Core.PolarizedData.dupList_nil_conv
  , `DisplayedSelf.Core.PolarizedData.vcons_typed
  , `DisplayedSelf.Core.PolarizedData.vnil_typed
  , `DisplayedSelf.Core.PolarizedData.vuncons_typed
  , `DisplayedSelf.Core.PolarizedData.vunroll_typed
  , `DisplayedSelf.Core.PolarizedData.fzero_typed
  , `DisplayedSelf.Core.PolarizedData.fsucc_typed
  , `DisplayedSelf.Core.PolarizedData.erase_vnil
  , `DisplayedSelf.Core.PolarizedData.erase_vcons
  , `DisplayedSelf.Core.PolarizedData.erase_fzero
  , `DisplayedSelf.Core.PolarizedData.erase_fsucc
  , `DisplayedSelf.Core.PolarizedData.erase_vec_eq_erase_list
  , `DisplayedSelf.Core.PolarizedData.finDropLeft_typed
  , `DisplayedSelf.Core.PolarizedData.finDropRight_typed
  , `DisplayedSelf.Core.PolarizedData.finDrop_typed
  , `DisplayedSelf.Core.PolarizedData.funroll_typed
  , `DisplayedSelf.Core.PolarizedData.fin_zero_empty
  , `DisplayedSelf.Core.PolarizedData.list_poly_not_linearly_duplicable
  , `DisplayedSelf.Core.PolarizedData.stream_poly_not_linearly_duplicable
  , `DisplayedSelf.Core.PolarizedData.streamNu_wf
  , `DisplayedSelf.Core.PolarizedData.unconsStream_typed_and_zero_cost
  , `DisplayedSelf.Core.HeapSemantics.heap_simulates_step
  , `DisplayedSelf.Core.HeapSemantics.heap_adequacy
  , `DisplayedSelf.Core.HeapSemantics.heap_erasure_adequacy
  , `DisplayedSelf.Core.HeapSemantics.heap_preservation
  , `DisplayedSelf.Core.HeapSemantics.heap_preservation_trace
  , `DisplayedSelf.Core.HeapSemantics.heap_no_zero_deref
  , `DisplayedSelf.Core.HeapSemantics.heap_progress
  , `DisplayedSelf.Core.HeapSemantics.heap_type_safety
  , `DisplayedSelf.Core.HeapSemantics.zero_heap_noninterference
  , `DisplayedSelf.Core.HeapSemantics.single_pointer_consumption
  , `DisplayedSelf.Core.HeapSemantics.proofLinearUnpack_heap_witness
  , `DisplayedSelf.Core.HeapSemantics.dupBox_polyNat_heap_witness
  , `DisplayedSelf.Core.Safety.progress
  , `DisplayedSelf.Core.Safety.type_safety
  , `DisplayedSelf.Core.Safety.closed_canonical_values
  , `DisplayedSelf.Core.Safety.closed_value_type_whnf
  , `DisplayedSelf.Core.Safety.pure_closed_whnf
  , `DisplayedSelf.Core.Safety.omegaComp_typed_and_diverges
  , `DisplayedSelf.Core.Safety.comp_no_escape
  , `DisplayedSelf.Core.Safety.comp_observer_constant
  , `DisplayedSelf.Core.Safety.comp_observer_noninterference
  , `DisplayedSelf.Core.Parametricity.linear_church_numeral_collapse
  , `DisplayedSelf.Core.Parametricity.church_head_bound_is_sharp
  , `DisplayedSelf.Core.Parametricity.box_vs_linear_church_separation
  , `DisplayedSelf.Core.Parametricity.linear_swap_free_theorem
  , `DisplayedSelf.Core.Parametricity.linear_pair_combinators_s2
  , `DisplayedSelf.Core.Parametricity.linear_pair_uniform
  , `DisplayedSelf.Core.Parametricity.pair_results_disjoint
  , `DisplayedSelf.Core.Parametricity.nary_typed
  , `DisplayedSelf.Core.Parametricity.nary_zero
  , `DisplayedSelf.Core.Parametricity.nary_succ
  , `DisplayedSelf.Core.Parametricity.naryId_typed
  , `DisplayedSelf.Core.Parametricity.naryApply
  , `DisplayedSelf.Core.Refinement.Refined_wf
  , `DisplayedSelf.Core.Refinement.refineIntro_typed
  , `DisplayedSelf.Core.Refinement.refineVal_typed
  , `DisplayedSelf.Core.Refinement.refineProof_typed
  , `DisplayedSelf.Core.Refinement.refine_zero_cost_erasure
  , `DisplayedSelf.Core.Refinement.refine2_tower_typed_and_zero_cost
  , `DisplayedSelf.Core.Refinement.VecBool_wf
  , `DisplayedSelf.Core.Refinement.v2l_typed_and_zero_cost
  , `DisplayedSelf.Core.Refinement.l2v_typed_and_zero_cost
  , `DisplayedSelf.Core.Refinement.appL2appV_typed_and_zero_cost
  , `DisplayedSelf.Core.Refinement.listBoolElim_typed
  , `DisplayedSelf.Core.Refinement.lenAppProof_typed
  , `DisplayedSelf.Core.Refinement.appL2appV_unconditional
  , `DisplayedSelf.Core.Refinement.vunconsWithProof_typed
  , `DisplayedSelf.Core.Refinement.repackUnrollProof_typed
  , `DisplayedSelf.Core.Refinement.vuncons_typed
  , `DisplayedSelf.Core.Refinement.vunconsTrueFalse_typed
  , `DisplayedSelf.Core.Refinement.vunconsTrueFalse_head_and_tail_steps
  , `DisplayedSelf.Core.Refinement.isectWidthSubLin_typed_and_zero_cost
  , `DisplayedSelf.Core.Refinement.isect_additive_choice_typed
  , `DisplayedSelf.Core.Refinement.additive_both_projections_require_omega
  , `DisplayedSelf.Core.Refinement.lenListPoly_typed
  , `DisplayedSelf.Core.Refinement.lenList0_typed
  , `DisplayedSelf.Core.Refinement.VecRefined_wf
  , `DisplayedSelf.Core.Refinement.v2lParam_typed_and_zero_cost
  , `DisplayedSelf.Core.Refinement.l2vParam_typed_and_zero_cost

    -- Part IIIb: Graded Modal Dependent Mixins (DisplayedSelf.Mixin)
  , `DisplayedSelf.Mixin.Telescope.composeMixin_assoc
  , `DisplayedSelf.Mixin.Telescope.applyMixin_compose
  , `DisplayedSelf.Mixin.Telescope.extendTele_compose
  , `DisplayedSelf.Mixin.Telescope.dependent_mixin_frame
  , `DisplayedSelf.Mixin.Telescope.dependent_mixin_frame_zero
  , `DisplayedSelf.Mixin.Telescope.dependent_mixin_frame_layers
  , `DisplayedSelf.Mixin.Telescope.eraseObj_frame_layers
  , `DisplayedSelf.Mixin.Telescope.mixin_composition_wellTyped
  , `DisplayedSelf.Mixin.Telescope.mixin_override_wellTyped
  , `DisplayedSelf.Mixin.Telescope.erased_fields_absent_at_runtime
  , `DisplayedSelf.Mixin.Telescope.wfTele_toSigma
  , `DisplayedSelf.Mixin.Telescope.wellTypedObj_reifies_to_sigma
  , `DisplayedSelf.Mixin.Telescope.erase_toPair_unboxed
  , `DisplayedSelf.Mixin.Telescope.wellTypedObj_iff_open_nil
  , `DisplayedSelf.Mixin.Telescope.dependent_mixin_frame_open
  , `DisplayedSelf.Mixin.Telescope.dependent_mixin_frame_zero_open
  , `DisplayedSelf.Mixin.Telescope.dependent_mixin_frame_layers_open
  , `DisplayedSelf.Mixin.Telescope.mixin_composition_wellTyped_open
  , `DisplayedSelf.Mixin.Telescope.mixin_override_wellTyped_open
  , `DisplayedSelf.Mixin.Telescope.wellTypedObj_reifies_to_sigma_open
  , `DisplayedSelf.Mixin.Telescope.erased_fields_absent_at_runtime_open
  , `DisplayedSelf.Mixin.Telescope.wellTypedObjIn_substAt
  , `DisplayedSelf.Mixin.Telescope.wellTypedObjIn_subst
  , `DisplayedSelf.Mixin.OpenSuite.closeSuite_typed
  , `DisplayedSelf.Mixin.OpenSuite.callSuiteMethod_typed
  , `DisplayedSelf.Mixin.OpenSuite.callSuiteEntry_typed
  , `DisplayedSelf.Mixin.OpenSuite.ledger_entry_steps
  , `DisplayedSelf.Mixin.OpenSuite.mutual_override_typed
  , `DisplayedSelf.Mixin.OpenSuite.mutual_override_dispatch
  , `DisplayedSelf.Mixin.OpenSuite.mutual_override_erasure
  , `DisplayedSelf.Mixin.OpenSuite.baseLedger_wellTyped
  , `DisplayedSelf.Mixin.OpenSuite.baseLedger_reifies_to_sigma
  , `DisplayedSelf.Mixin.OpenSuite.override_hook_late_binds_entry_and_frames_init_ok
  , `DisplayedSelf.Mixin.OpenSuite.upstream_disjoint_override_frames_downstream_proof
  , `DisplayedSelf.Mixin.OpenSuite.stale_override_rejected
  , `DisplayedSelf.Mixin.OpenSuite.valid_override_accepted
  , `DisplayedSelf.Mixin.OpenSuite.baseLedger_erasure_unboxed
  , `DisplayedSelf.Mixin.OpenSuite.parametricLedger_wellTyped_open
  , `DisplayedSelf.Mixin.OpenSuite.parametricLedger_reifies_to_sigma_open
  , `DisplayedSelf.Mixin.OpenSuite.parametricLedger_override_frames_open
  , `DisplayedSelf.Mixin.OpenSuite.parametricLedger_instantiate_any
  , `DisplayedSelf.Mixin.OpenSuite.parametricLedger_instantiate_closed
  , `DisplayedSelf.Mixin.PhaseModule.projStatic_typed
  , `DisplayedSelf.Mixin.PhaseModule.projStatic_beta_conv
  , `DisplayedSelf.Mixin.PhaseModule.WhereStatic_wf
  , `DisplayedSelf.Mixin.PhaseModule.inStatic_typed_and_zero_cost
  , `DisplayedSelf.Mixin.PhaseModule.forgetManifest_typed_and_zero_cost
  , `DisplayedSelf.Mixin.PhaseModule.whereStatic_sharing_proof
  , `DisplayedSelf.Mixin.PhaseModule.counterClient_typed
  , `DisplayedSelf.Mixin.PhaseModule.natCounter_typed
  , `DisplayedSelf.Mixin.PhaseModule.listCounter_typed
  , `DisplayedSelf.Mixin.PhaseModule.counterClient_representation_independence
  , `DisplayedSelf.Mixin.PhaseModule.client_cannot_leak_rep
  , `DisplayedSelf.Mixin.PhaseModule.mkPosState_typed
  , `DisplayedSelf.Mixin.PhaseModule.succRefinedState_typed_and_zero_cost
  , `DisplayedSelf.Mixin.PhaseModule.reject_zero_state_checker
  , `DisplayedSelf.Mixin.PhaseModule.no_proof_isPosNat_zero
  , `DisplayedSelf.Mixin.PhaseModule.reject_zero_state_refinement
  , `DisplayedSelf.Mixin.PhaseModule.idDepMixin_typed
  , `DisplayedSelf.Mixin.PhaseModule.compDepMixin_typed_open
  , `DisplayedSelf.Mixin.PhaseModule.compDepMixin_typed
  , `DisplayedSelf.Mixin.PhaseModule.applyDepMixin_typed_open
  , `DisplayedSelf.Mixin.PhaseModule.compDepMixin_monoid_laws
  , `DisplayedSelf.Mixin.PhaseModule.doubleHookDepMixin_typed
  , `DisplayedSelf.Mixin.PhaseModule.baseRefinedObj_typed
  , `DisplayedSelf.Mixin.PhaseModule.selectDepMixin_typed
  , `DisplayedSelf.Mixin.PhaseModule.abstractObjOf_typed
  , `DisplayedSelf.Mixin.PhaseModule.runSelectedLedger_typed
  , `DisplayedSelf.Mixin.PhaseModule.dynamic_mixin_selection_steps_and_conv
  , `DisplayedSelf.Mixin.PhaseModule.baseNatOpenObj_typed
  , `DisplayedSelf.Mixin.PhaseModule.runSelectedNatLedger_typed
  , `DisplayedSelf.Mixin.PhaseModule.dynamic_mixin_heap_witness
  , `DisplayedSelf.Mixin.TelescopeBridge.reify_applyMixin_commutes_steps
  , `DisplayedSelf.Mixin.TelescopeBridge.reify_applyMixin_commutes_conv
  , `DisplayedSelf.Mixin.TelescopeBridge.compiledLedgerPolyMixin_typed
  , `DisplayedSelf.Mixin.TelescopeBridge.ledger_commuting_square

    -- Cross-Part Synthesis (DisplayedSelf.Bridge)
  , `DisplayedSelf.Bridge.evalAuditGrade_hom
  , `DisplayedSelf.Bridge.evalAuditGrade_preserves_step
  , `DisplayedSelf.Bridge.evalAuditGrade_eq_of_gradeEq
  , `DisplayedSelf.Bridge.graded_regularity_bridge
  , `DisplayedSelf.Bridge.isectBase_selfTrue_preserves_and_erases_zero_steps
  , `DisplayedSelf.Bridge.self_reduction_vs_isect_bridge
  , `DisplayedSelf.Bridge.no_closed_eq_box_zero_one
  , `DisplayedSelf.Bridge.nbe_divergence_vs_box_consistency_bridge
  , `DisplayedSelf.Bridge.functorial_adequacy_dilemma_bridge
  , `DisplayedSelf.Bridge.framed_box_field_canonicity
  , `DisplayedSelf.Bridge.selfTrue_field_base
  , `DisplayedSelf.Bridge.ledger_init_after_hook
  , `DisplayedSelf.Bridge.full_stack_open_mixin_bridge

    -- Part IV: Fully-In-Place Reuse (DisplayedSelf.FIP)
  , `DisplayedSelf.FIP.SkewRig.FIPGrade.uniqueness_linearity_opposite
  , `DisplayedSelf.FIP.SkewRig.FIPGrade.mul_skew_assoc
  , `DisplayedSelf.FIP.SkewRig.FIPGrade.mul_not_assoc
  , `DisplayedSelf.FIP.SkewRig.FIPGrade.closure_lock
  , `DisplayedSelf.FIP.SkewRig.FIPGrade.forgetUniq_hom
  , `DisplayedSelf.FIP.SkewRig.aliasing_corrupts_naive_linear_overwrite
  , `DisplayedSelf.FIP.GIDesc.Orn₀.runtimeArity_eq
  , `DisplayedSelf.FIP.GIDesc.Orn₀.words_forget
  , `DisplayedSelf.FIP.GIDesc.orn₀_arity_invariance
  , `DisplayedSelf.FIP.GIDesc.vecG_arities_eq_listG
  , `DisplayedSelf.FIP.GIDesc.boundedTreeG_arities_eq_treeG
  , `DisplayedSelf.FIP.DerivativeFIP.plugEquiv
  , `DisplayedSelf.FIP.DerivativeFIP.frameEquiv
  , `DisplayedSelf.FIP.DerivativeFIP.derivGIDesc_arity_preservation
  , `DisplayedSelf.FIP.DerivativeFIP.zipGIDesc_frame_arity
  , `DisplayedSelf.FIP.CreditStore.fip_progress
  , `DisplayedSelf.FIP.CreditStore.fip_preservation
  , `DisplayedSelf.FIP.CreditStore.fip_store_conservation
  , `DisplayedSelf.FIP.CreditStore.fip_terminates_callFree
  , `DisplayedSelf.FIP.CreditStore.fip_terminates_of_measure
  , `DisplayedSelf.FIP.CreditStore.fip_total
  , `DisplayedSelf.FIP.CreditStore.reuse_overwrites_free_slot_of_exact_width
  , `DisplayedSelf.FIP.CreditStore.match_reads_live_cell
  , `DisplayedSelf.FIP.CreditStore.storeTyped_disjoint
  , `DisplayedSelf.FIP.CreditStore.dmatch_demands_uniq
  , `DisplayedSelf.FIP.CreditStore.free_slot_origin
  , `DisplayedSelf.FIP.CreditStore.runtime_credit_backed
  , `DisplayedSelf.FIP.CreditStore.mode_zero_credit_irrelevance
  , `DisplayedSelf.FIP.CreditStore.zero_ghost_noninterference
  , `DisplayedSelf.FIP.CreditStore.zero_ghost_noninterference_steps
  , `DisplayedSelf.FIP.Compile.compile_frame_arity
  , `DisplayedSelf.FIP.Compile.hasTy_reuse_of_frame
  , `DisplayedSelf.FIP.Compile.hasTy_reuse_from_frame
  , `DisplayedSelf.FIP.Compile.zipper_compiled_widths
  , `DisplayedSelf.FIP.Conversion.hasTy_conv
  , `DisplayedSelf.FIP.Conversion.progTyped_conv
  , `DisplayedSelf.FIP.Closure.capture_many_iff
  , `DisplayedSelf.FIP.Closure.capture_many_rejects_owned
  , `DisplayedSelf.FIP.Closure.view_many_owned_differs
  , `DisplayedSelf.FIP.Closure.hasTy_callMany
  , `DisplayedSelf.FIP.Closure.hasTy_mkClosMany
  , `DisplayedSelf.FIP.Closure.capture_twice_rejected
  , `DisplayedSelf.FIP.OrnamentHeap.vec_repr_forget_list
  , `DisplayedSelf.FIP.Examples.sig_arities
  , `DisplayedSelf.FIP.Examples.vrev_typed
  , `DisplayedSelf.FIP.Examples.vrev_fip
  , `DisplayedSelf.FIP.Examples.vrev_fip_total
  , `DisplayedSelf.FIP.Examples.vrev_star_typed
  , `DisplayedSelf.FIP.Examples.get_typed
  , `DisplayedSelf.FIP.Examples.adder_many
  , `DisplayedSelf.FIP.Examples.owned_not_many
  , `DisplayedSelf.FIP.Examples.vrev_concrete
  , `DisplayedSelf.FIP.Examples.zipper_typed
  , `DisplayedSelf.FIP.Examples.tree_zipper_fip_total
  , `DisplayedSelf.FIP.Examples.zipper_concrete
  , `DisplayedSelf.FIP.Examples.zipNodeL_arity_eq_node
  , `DisplayedSelf.FIP.Examples.borrow_peek_fip
  , `DisplayedSelf.FIP.Examples.aliased_reuse_corrupts_machine
  ]

/-- Strictly constructive declarations certified to depend on zero `Classical.choice`,
    zero `sorryAx`, and zero custom axioms (encompassing all headline theorems across
    Audit, Functorial, Core, Mixin, Bridge, and FIP). -/
def constructiveDeclarations : List Name :=
  headlineDeclarations

/-- Total count of headline declarations certified by `auditDeclarations`. -/
def headlineCount : Nat :=
  headlineDeclarations.length

/-- Total count of strictly constructive declarations certified by
    `auditConstructiveDeclarations`. -/
def constructiveCount : Nat :=
  constructiveDeclarations.length

#eval auditDeclarations headlineDeclarations
#eval auditConstructiveDeclarations constructiveDeclarations

end DisplayedSelf.Census
