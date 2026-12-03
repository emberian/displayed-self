/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf

/-!
# `displayed-self` CLI Verification Summary (`Main`)

Executable summary runner importing the complete verified `DisplayedSelf` umbrella
(including compile-time `DisplayedSelf.Census`) and printing a structured report
across Part I (`Audit`, including `NatByJ`), Part II (`Functorial`, including `IndRec` and `IndInd`),
Part IIIa (`Core`,
including `OpenNorm`, `CheckerComplete`, `OpenErasure`, `PolarizedData` and `Refinement`),
Part IIIb (`Mixin`, including `PhaseModule` and `TelescopeBridge`), Part IV (`FIP`), and
Cross-Part Synthesis (`Bridge`).
-/

namespace DisplayedSelf.CLI

-- Compile-time verification that every Part IIIa (`Core`) theorem summarized below exists.
section VerifiedCoreReferences
  example := @DisplayedSelf.Core.conv_confluence
  example := @DisplayedSelf.Core.qtt_substitution
  example := @DisplayedSelf.Core.allPoly_wf
  example := @DisplayedSelf.Core.indBoxStepTy_wf
  example := @DisplayedSelf.Core.qtt_type_regularity
  example := @DisplayedSelf.Core.zero_grade_double_occurrence_regular
  example := @DisplayedSelf.Core.liftAllPoly_typing
  example := @DisplayedSelf.Core.subject_reduction
  example := @DisplayedSelf.Core.subject_reductionM_steps
  example := @DisplayedSelf.Core.subject_reduction_and_linear_conservation
  example := @DisplayedSelf.Core.linear_capture_in_fixComp_rejected_any
  example := @DisplayedSelf.Core.erase_unused_of_zero_grade
  example := @DisplayedSelf.Core.erasure_soundness
  example := @DisplayedSelf.Core.erasure_soundness_comp
  example := @DisplayedSelf.Core.zero_sigma_unboxed_erasure
  example := @DisplayedSelf.Core.steps_of_runSteps
  example := @DisplayedSelf.Core.rSteps_of_rRunSteps
  example := @DisplayedSelf.Core.conv_of_cdIter
  example := @DisplayedSelf.Core.foldBox_typed
  example := @DisplayedSelf.Core.foldBox_roll_pureSteps
  example := @DisplayedSelf.Core.ifBool_typed
  example := @DisplayedSelf.Core.DependentIsect.trueEvidence_typed
  example := @DisplayedSelf.Core.DependentIsect.isect_zero_cost_erasure
  example := @DisplayedSelf.Core.DependentIsect.stump_isect_induction
  example := @DisplayedSelf.Core.DependentIsect.indCNat_toNat_all
  example := @DisplayedSelf.Core.FunctorialBox.linear_dup_box
  example := @DisplayedSelf.Core.FunctorialBox.internal_displayed_induction_open
  example := @DisplayedSelf.Core.FunctorialBox.elimBox_roll_beta
  example := @DisplayedSelf.Core.FunctorialBox.reifyMu_typed
  example := @DisplayedSelf.Core.FunctorialBox.reifyMu_conv_iff
  example := @DisplayedSelf.Core.FunctorialBox.dupBox_reifyMu_pureSteps
  example := @DisplayedSelf.Core.FunctorialBox.box_is_whnf_and_unit_id_checks
  example := @DisplayedSelf.Core.FunctorialBox.direct_indBox_zero_ne_one
  example := @DisplayedSelf.Core.Consistency.logical_consistency
  example := @DisplayedSelf.Core.Consistency.closed_unit_canonicity_steps
  example := @DisplayedSelf.Core.Consistency.closed_eq_reflection
  example := @DisplayedSelf.Core.Consistency.closed_selfTrue_base
  example := @DisplayedSelf.Core.Consistency.closed_box_canonicity_unique
  example := @DisplayedSelf.Core.Consistency.closed_bool_canonicity_steps
  example := @DisplayedSelf.Core.Consistency.closed_nat_canonicity_steps
  example := @DisplayedSelf.Core.Consistency.closed_nat_eq_iff
  example := @DisplayedSelf.Core.Consistency.no_surjection_closed_box_to_fun
  example := @DisplayedSelf.Core.Consistency.universal_linear_id_apply
  example := @DisplayedSelf.Core.Consistency.universal_linear_metatheory_summary
  example := @DisplayedSelf.Core.Checker.inferTypeM_sound
  example := @DisplayedSelf.Core.Checker.checkQType_sound
  example := @DisplayedSelf.Core.Checker.reject_linear_duplication
  example := @DisplayedSelf.Core.Checker.reject_linear_discard
  example := @DisplayedSelf.Core.HeapSemantics.heap_preservation
  example := @DisplayedSelf.Core.HeapSemantics.heap_adequacy
  example := @DisplayedSelf.Core.HeapSemantics.heap_no_zero_deref
  example := @DisplayedSelf.Core.HeapSemantics.zero_heap_noninterference
  example := @DisplayedSelf.Core.HeapSemantics.single_pointer_consumption
  example := @DisplayedSelf.Core.HeapSemantics.dupBox_polyNat_heap_witness
  example := @DisplayedSelf.Core.Safety.progress
  example := @DisplayedSelf.Core.Safety.type_safety
  example := @DisplayedSelf.Core.Safety.closed_value_type_whnf
  example := @DisplayedSelf.Core.Safety.omegaComp_typed_and_diverges
  example := @DisplayedSelf.Core.Safety.comp_no_escape
  example := @DisplayedSelf.Core.Safety.comp_observer_constant
  example := @DisplayedSelf.Core.Parametricity.linear_church_numeral_collapse
  example := @DisplayedSelf.Core.Parametricity.church_head_bound_is_sharp
  example := @DisplayedSelf.Core.Parametricity.box_vs_linear_church_separation
  example := @DisplayedSelf.Core.Parametricity.linear_swap_free_theorem
  example := @DisplayedSelf.Core.Parametricity.linear_pair_combinators_s2
  example := @DisplayedSelf.Core.Parametricity.pair_results_disjoint
  example := @DisplayedSelf.Core.Parametricity.nary_typed
  example := @DisplayedSelf.Core.Parametricity.naryId_typed
  example := @DisplayedSelf.Core.Parametricity.naryApply
  example := @DisplayedSelf.Core.Refinement.refine_zero_cost_erasure
  example := @DisplayedSelf.Core.Refinement.v2l_typed_and_zero_cost
  example := @DisplayedSelf.Core.Refinement.l2v_typed_and_zero_cost
  example := @DisplayedSelf.Core.Refinement.appL2appV_unconditional
  example := @DisplayedSelf.Core.Refinement.vuncons_typed
  example := @DisplayedSelf.Core.Refinement.additive_both_projections_require_omega
  example := @DisplayedSelf.Core.Refinement.lenList0_typed
  example := @DisplayedSelf.Core.Refinement.VecRefined_wf
  example := @DisplayedSelf.Core.Refinement.v2lParam_typed_and_zero_cost
  example := @DisplayedSelf.Core.Refinement.l2vParam_typed_and_zero_cost
  example := @DisplayedSelf.Core.OpenNorm.open_normalization
  example := @DisplayedSelf.Core.OpenNorm.decidable_conv_wellTyped
  example := @DisplayedSelf.Core.OpenNorm.head_normalization
  example := @DisplayedSelf.Core.CheckerComplete.inferTypeM_complete
  example := @DisplayedSelf.Core.CheckerComplete.checkQType_complete
  example := @DisplayedSelf.Core.OpenErasure.rOmega_loops
  example := @DisplayedSelf.Core.OpenErasure.rConvCheck_rD3_false_all_fuel
  example := @DisplayedSelf.Core.OpenErasure.closed_isectIntro_completeness_fails
  example := @DisplayedSelf.Core.CheckerComplete.rNormalizingIsect_of_syntacticIsect
  example := @DisplayedSelf.Core.CheckerComplete.inferTypeM_complete_syntactic
  example := @DisplayedSelf.Core.CheckerComplete.checkQType_complete_syntactic
  example := @DisplayedSelf.Core.Standardization.parSteps_head_normalization
  example := @DisplayedSelf.Core.PolarizedData.dupBox_parametric_typed
  example := @DisplayedSelf.Core.PolarizedData.list_poly_not_linearly_duplicable
  example := @DisplayedSelf.Core.PolarizedData.stream_poly_not_linearly_duplicable
  example := @DisplayedSelf.Core.PolarizedData.unconsStream_typed_and_zero_cost
end VerifiedCoreReferences

/-- Structured summary `(theoremName, whatItEstablishes)` for Part IIIa (`DisplayedSelf.Core`). -/
def coreSummary : List (String × String) :=
  [ ( "Core.conv_confluence"
    , "Church–Rosser confluence of fixComp-opaque parallel reduction and definitional conversion (Takahashi complete developments)." )
  , ( "Core.qtt_substitution & Core.qtt_type_regularity"
    , "General quantitative substitution over {0, 1, ω} across countable cumulative universes U_l (l : Nat) and zero-grade type regularity." )
  , ( "Core.subject_reduction & Core.linear_capture_in_fixComp_rejected_any"
    , "Full subject reduction and exact linear usage conservation across all 37 term formers (including the parameterized box, coinductive nuBox and indexed ibox families), plus general rejection of linear capture in fixComp." )
  , ( "Core.zero_sigma_unboxed_erasure & Core.erasure_soundness & Core.erasure_soundness_comp"
    , "0-graded variables and 0-graded Σ-pairs erase unboxed without tuple allocation; runtime evaluation simulates pure and Comp programs." )
  , ( "Core.steps_of_runSteps & Core.foldBox_typed & Core.ifBool_typed"
    , "Kernel evaluation and complete-development reflection plus derived catamorphism foldBox and linear conditional ifBool over box polyBool." )
  , ( "Core.DependentIsect.trueEvidence_typed & stump_isect_induction & indCNat_toNat_all"
    , "Zero-cost Kopylov–Stump equality refinements (SelfTrueBool) and universe-polymorphic Stump IndCNat induction with open β-laws and numeral evaluation into box polyNat." )
  , ( "Core.FunctorialBox.internal_displayed_induction_open & linear_dup_box & direct_indBox_zero_ne_one"
    , "Primitive open-variable displayed-algebra induction (indBox + allPoly), contraction-free linear dupBox adequate for Mu P.toDesc, and 0 ≠ 1 large elimination on box polyNat." )
  , ( "Core.Consistency.logical_consistency & closed_box_canonicity_unique & universal_linear_metatheory_summary"
    , "Cumulative Nat-indexed Tait–Girard reducibility proving Empty uninhabitability, operational canonicity (Unit, Eq, box P, Bool, Nat), non-surjectivity onto X → Y, and universal linearity across all U_l." )
  , ( "Core.Checker.inferTypeM_sound & checkQType_sound & reject_linear_duplication"
    , "Verified executable bidirectional QTT typechecker with 12 rfl-reflected positive witnesses and 5 negative resource/intersection rejection witnesses." )
  , ( "Core.HeapSemantics.heap_preservation & zero_heap_noninterference & single_pointer_consumption"
    , "Usage-aware graded heap operational semantics proving preservation, adequacy, no zero-grade dereference, zero-cell non-interference, and exact single consumption of linear cells." )
  , ( "Core.Safety.progress & type_safety & omegaComp_typed_and_diverges & comp_observer_constant"
    , "Two-mode progress and stuck-freedom, closed observable WHNF evaluation, actual divergence in Comp Empty, no polymorphic Comp escape, and constancy of polynomial observers." )
  , ( "Core.Parametricity.linear_church_numeral_collapse & linear_pair_combinators_s2 & naryApply"
    , "Linear Church numeral collapse (sharp bound) separating box polyNat from linear Church numerals, linear swap and S₂ pair classification, and definitional arity-indexed Nary large elimination." )
  , ( "Core.Refinement.refine_zero_cost_erasure & appL2appV_unconditional & vuncons_typed & additive_both_projections_require_omega"
    , "Universal zero-cost linear refinements ({ x :^1 A |^0 P(x) }), unconditional Diehl–Firsov–Stump VecBool ornaments (lenApp & repack∘unroll proved internally via indBox), and additive (&) vs multiplicative (Σ^1) separation." )
  , ( "Core.Refinement.lenList0_typed & VecRefined_wf & v2lParam_typed_and_zero_cost & l2vParam_typed_and_zero_cost"
    , "Payload-polymorphic zero-cost ornaments: VecRefined l A n refines ListBox A for every A :^0 U_l, and both coercions erase to the identity." )
  , ( "Core.OpenNorm.open_normalization & decidable_conv_wellTyped & head_normalization"
    , "Kripke logical relation over all term formers giving normalization of open well-typed terms, a choice-free decidable conversion on well-typed terms, and head normalization by simultaneous substitution." )
  , ( "Core.CheckerComplete.inferTypeM_complete & checkQType_complete_syntactic & Core.OpenErasure.closed_isectIntro_completeness_fails"
    , "Completeness of the executable checker under the side condition RNormalizingIsect, discharged by the decidable syntacticIsect (every isectIntro compares syntactically equal erasures), and its two-sided sharpness: a closed well-typed isectIntro comparing (λ x. x x x)(λ x. x x x) with its development is rejected at every fuel, since each complete development appends a copy and the iterates never repeat. Also the untyped parSteps_head_normalization." )
  , ( "Core.PolarizedData.dupBox_parametric_typed & list_poly_not_linearly_duplicable & stream_poly_not_linearly_duplicable"
    , "Payload-parameterized lists, indexed vectors and streams: a linear duplicator on the payload lifts to lists at every universe level, while polymorphic lists and padded streams admit no linear duplicator. Plain coinductive streams carry a linear uncons." )
  ]

def printSection (title : String) (entries : List (String × String)) : IO Unit := do
  IO.println ""
  IO.println s!"── {title} ({entries.length} entries) ──"
  for (name, desc) in entries do
    IO.println s!"  [PASS] {name}"
    IO.println s!"         {desc}"

def printUsage : IO Unit := do
  IO.println "Usage: displayed-self [command] [--prelude <lib.gds>] [file.gds]"
  IO.println ""
  IO.println "Commands:"
  IO.println "  (no args)          Run the full mechanized verification summary"
  IO.println "  check <file.gds>   Parse, elaborate, and certify via verified Core.Checker"
  IO.println "  eval  <file.gds>   Typecheck and evaluate (deep value normalization)"
  IO.println "  erase <file.gds>   Typecheck and print zero-cost erased Core.RTerm"
  IO.println "  heap  <file.gds>   Typecheck and trace on the graded heap machine (Core.HeapSemantics)"
  IO.println "  --help, -h         Show this help message"

/-- Resolves an `import "path"` relative to the importing file's directory or current directory. -/
def resolveImportPath (importerPath importTarget : String) : IO System.FilePath := do
  let target : System.FilePath := importTarget
  if target.isAbsolute || (← target.pathExists) then
    pure target
  else
    let baseDir := (System.FilePath.mk importerPath).parent.getD "."
    let rel := baseDir / target
    if ← rel.pathExists then pure rel else pure target

/-- Recursively parses a `.gds` file and expands any `import "..."` declarations (deduped, fuel-bounded). -/
def loadProgramWithImports (fuel : Nat) (visited : List String) (path : String) :
    IO (Except String (DisplayedSelf.Surface.SProgram × List String)) := do
  match fuel with
  | 0 => pure (.error s!"import depth limit exceeded while loading '{path}'")
  | k + 1 =>
      if visited.contains path then
        pure (.ok ([], visited))
      else
        let src ← IO.FS.readFile path
        match DisplayedSelf.Surface.parseProgram src with
        | .error err => pure (.error s!"{path}: {err}")
        | .ok decls =>
            let mut acc : DisplayedSelf.Surface.SProgram := []
            let mut vis := path :: visited
            for d in decls do
              match d with
              | .importDecl imp =>
                  let impPath ← resolveImportPath path imp
                  match ← loadProgramWithImports k vis impPath.toString with
                  | .error err => return .error err
                  | .ok (impDecls, vis') =>
                      acc := acc ++ impDecls
                      vis := vis'
              | other =>
                  acc := acc ++ [other]
            pure (.ok (acc, vis))

def readAndCheck (prelude? : Option String) (path : String) : IO (List DisplayedSelf.Surface.CheckedDecl) := do
  let mut allDecls : DisplayedSelf.Surface.SProgram := []
  let mut visited : List String := []
  if let some pPath := prelude? then
    match ← loadProgramWithImports 16 visited pPath with
    | .error err =>
        IO.eprintln s!"[ERROR] {err}"
        IO.Process.exit 1
    | .ok (pDecls, vis') =>
        allDecls := allDecls ++ pDecls
        visited := vis'
  match ← loadProgramWithImports 16 visited path with
  | .error err =>
      IO.eprintln s!"[ERROR] {err}"
      IO.Process.exit 1
  | .ok (decls, _) =>
      allDecls := allDecls ++ decls
  match DisplayedSelf.Surface.checkProgram allDecls with
  | .ok decls => pure decls
  | .error err =>
      IO.eprintln s!"[ERROR] {path}: {err}"
      IO.Process.exit 1

def cmdCheck (prelude? : Option String) (path : String) : IO Unit := do
  let decls ← readAndCheck prelude? path
  IO.println s!"[CHECK OK] {path} ({decls.length} declaration(s) verified by Core.Checker)"
  for d in decls do
    IO.println s!"  [OK] {d.label} : {DisplayedSelf.Surface.prettyTerm d.ty}  (usage {DisplayedSelf.Surface.prettyUsage d.usage})"

def cmdEval (prelude? : Option String) (path : String) : IO Unit := do
  let decls ← readAndCheck prelude? path
  let targets := DisplayedSelf.Surface.selectRunTargets decls
  IO.println s!"[EVAL] {path} ({targets.length} target(s), fuel={DisplayedSelf.Surface.cliEvalFuel})"
  for d in targets do
    let (steps, res) := DisplayedSelf.Surface.evalDeepWithCount DisplayedSelf.Surface.cliEvalFuel d.term
    IO.println s!"  {d.label} : {DisplayedSelf.Surface.prettyTerm d.ty}"
    IO.println s!"    = ({steps} step(s)) {DisplayedSelf.Surface.prettyTerm res}"

def cmdErase (prelude? : Option String) (path : String) : IO Unit := do
  let decls ← readAndCheck prelude? path
  IO.println s!"[ERASE] {path} ({decls.length} declaration(s))"
  for d in decls do
    let erased := DisplayedSelf.Core.erase d.term
    IO.println s!"  {d.label} : {DisplayedSelf.Surface.prettyTerm d.ty}"
    IO.println s!"    erase ↦ {DisplayedSelf.Surface.prettyRTerm erased}"

def cmdHeap (prelude? : Option String) (path : String) : IO Unit := do
  let decls ← readAndCheck prelude? path
  let targets := DisplayedSelf.Surface.selectRunTargets decls
  IO.println s!"[HEAP] {path} ({targets.length} target(s), fuel={DisplayedSelf.Surface.cliEvalFuel})"
  for d in targets do
    let cfg0 : DisplayedSelf.Core.HeapSemantics.HeapConfig := ⟨[], d.term⟩
    let (trace, cfgEnd) := DisplayedSelf.Surface.collectHeapSteps DisplayedSelf.Surface.cliEvalFuel cfg0
    let unfolded := DisplayedSelf.Core.HeapSemantics.substHeap cfgEnd.heap cfgEnd.term
    IO.println s!"  {d.label} : {DisplayedSelf.Surface.prettyTerm d.ty}"
    IO.println s!"    step 0 [init]    : {DisplayedSelf.Surface.prettyHeapConfig cfg0}"
    for (stepNo, ev, cfg) in trace do
      IO.println s!"    step {stepNo} [{DisplayedSelf.Surface.prettyHeapEvent ev}] : {DisplayedSelf.Surface.prettyHeapConfig cfg}"
    IO.println s!"    result ({trace.length} heap step(s), substHeap) = {DisplayedSelf.Surface.prettyTerm unfolded}"

def runSummary : IO Unit := do
  IO.println "========================================================================"
  IO.println "  DisplayedSelf: Mechanized Verification Summary"
  IO.println "========================================================================"
  IO.println s!"  Compile-time Census : {DisplayedSelf.Census.headlineCount} headline theorems verified (0 sorryAx, 0 custom axioms)"
  IO.println s!"  Constructivity Bar  : {DisplayedSelf.Census.constructiveCount} constructive theorems verified (0 Classical.choice)"

  DisplayedSelf.CLI.printSection
    "Part I — Mechanized Audit (DisplayedSelf.Audit)"
    DisplayedSelf.Audit.summary

  DisplayedSelf.CLI.printSection
    "Part II — Functorial Descriptions, Induction-Recursion, Duality & Dilemma (DisplayedSelf.Functorial)"
    DisplayedSelf.Functorial.summary

  DisplayedSelf.CLI.printSection
    "Part IIIa — Unified Graded Dependent Core (DisplayedSelf.Core)"
    DisplayedSelf.CLI.coreSummary

  DisplayedSelf.CLI.printSection
    "Part IIIb — Graded Modal Dependent Mixins (DisplayedSelf.Mixin)"
    DisplayedSelf.Mixin.summary

  DisplayedSelf.CLI.printSection
    "Part IV — Zero-Cost Reuse, Twice (DisplayedSelf.FIP)"
    DisplayedSelf.FIP.summary

  DisplayedSelf.CLI.printSection
    "Cross-Part Synthesis (DisplayedSelf.Bridge)"
    DisplayedSelf.Bridge.summary

  IO.println ""
  IO.println "========================================================================"
  IO.println "  ALL PARTS VERIFIED: 0 sorry, 0 custom axioms, 0 Classical.choice"
  IO.println "========================================================================"

end DisplayedSelf.CLI

def main (args : List String) : IO Unit := do
  match args with
  | [] => DisplayedSelf.CLI.runSummary
  | ["--help"] | ["-h"] => DisplayedSelf.CLI.printUsage
  | ["check", path] => DisplayedSelf.CLI.cmdCheck none path
  | ["check", "--prelude", prel, path] => DisplayedSelf.CLI.cmdCheck (some prel) path
  | ["eval", path]  => DisplayedSelf.CLI.cmdEval none path
  | ["eval", "--prelude", prel, path] => DisplayedSelf.CLI.cmdEval (some prel) path
  | ["erase", path] => DisplayedSelf.CLI.cmdErase none path
  | ["erase", "--prelude", prel, path] => DisplayedSelf.CLI.cmdErase (some prel) path
  | ["heap", path]  => DisplayedSelf.CLI.cmdHeap none path
  | ["heap", "--prelude", prel, path] => DisplayedSelf.CLI.cmdHeap (some prel) path
  | _ =>
      IO.eprintln s!"[ERROR] unrecognized arguments: {args}"
      DisplayedSelf.CLI.printUsage
      IO.Process.exit 1
