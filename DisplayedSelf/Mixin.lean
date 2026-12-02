/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Mixin.Telescope
import DisplayedSelf.Mixin.OpenSuite
import DisplayedSelf.Mixin.PhaseModule
import DisplayedSelf.Mixin.TelescopeBridge

/-!
# Part III (Mixin Layer): Graded Modal Dependent Mixins (`DisplayedSelf.Mixin`)

Umbrella module for the dependent object telescope and Bracha–Cook open-recursive mixin layer
(`λ_GMix`) built over `DisplayedSelf.Core`, exporting:
- `DisplayedSelf.Mixin.Telescope`: stratified graded prefix telescopes, transitive obligation
  cones, dependent proof framing, incremental mixin composition, unboxed `Σ`-reification, and
  runtime erasure.
- `DisplayedSelf.Mixin.OpenSuite`: Bracha–Cook open-recursive `Comp` method-suite generators with
  linear state custody (`State ⊸ Comp State`) integrated with `box polyNat` and zero-cost
  Kopylov–Stump dependent intersections (`SelfTrueBool`) inside one unified dependent object
  (`ledgerTele` / `baseLedger`).
-/

namespace DisplayedSelf.Mixin

export DisplayedSelf.Mixin.Telescope
  (Tele WfTele NoDupLabels FieldEntry mkField ObjVal WellTypedField WellTypedObj
   WellTypedFieldIn WellTypedObjAuxIn WellTypedObjIn wellTypedObj_iff_open_nil wellTypedObjIn_lookup
   envSub_ge instEnv_eq_of_coneOfTerm_disjoint_open
   lookupInstField computeObligationCones fieldObligationCone MixinLayer extendTele applyMixin
   identityMixin composeMixin composeMixins composeMixin_assoc applyMixin_compose extendTele_compose
   applyMixin_identity identity_composeMixin composeMixin_identity applyMixin_composeMixins extendTele_composeMixins
   dependent_mixin_frame dependent_mixin_frame_zero dependent_mixin_frame_layers eraseObj_frame_layers
   dependent_mixin_frame_open dependent_mixin_frame_zero_open dependent_mixin_frame_layers_open
   IncrementalMixinObligations mixin_composition_wellTyped mixin_override_wellTyped
   IncrementalMixinObligationsIn mixin_composition_wellTyped_open mixin_override_wellTyped_open
   RObjVal eraseObj lookupRObj erased_fields_absent_at_runtime erased_fields_absent_at_runtime_open
   wfTele_toSigma wellTypedObj_reifies_to_sigma wellTypedObj_reifies_to_sigma_open
   runtimeFieldsToRPair erase_toPair_unboxed
   substTeleAt substTele substObjAt substObj wfTele_subst wellTypedObjIn_substAt wellTypedObjIn_subst
   wfTele_weaken_closed substTeleAt_closed)

export DisplayedSelf.Mixin.OpenSuite
  (openSuiteTy mixinGenTy composeMixinGen closeSuite closeSuite_typed
   SuiteMethod callSuiteMethod callSuiteMethod_typed OpenMethods mutualMethods closeMethods
   mutual_override_typed mutual_override_dispatch mutual_override_erasure ledger_entry_steps
   stateMethodTy methodSuiteTy natMethodTy natMethodSuiteTy
   callSuiteEntry callSuiteEntry_typed_open callSuiteEntry_typed
   isPosNat ledgerTele ledgerInv ledgerInvRaw ledgerInvClosed
   baseSuiteGen baseSuiteGenRaw baseSuiteGenClosed
   doubleStepHookMixin doubleStepHookMixinRaw doubleStepHookMixinClosed
   overriddenSuiteGenClosed baseClosedSuite overriddenClosedSuite
   baseLedger overrideGenHookMixin staleInit0Mixin validInit3Mixin
   extendWithDownstreamProofMixin extendedLedgerTele extendedLedgerObj
   baseLedger_wellTyped baseLedger_reifies_to_sigma
   override_hook_late_binds_entry_and_frames_init_ok
   upstream_disjoint_override_frames_downstream_proof
   stale_override_rejected valid_override_accepted baseLedger_erasure_unboxed
   paramLedgerCtx paramLedgerUsage parametricLedgerObj
   parametricLedger_wellTyped_open parametricLedger_reifies_to_sigma_open
   parametricLedger_override_frames_open parametricLedger_instantiate_any
   parametricLedger_instantiate_closed)

export DisplayedSelf.Mixin.PhaseModule
  (projStatic projStatic_typed projStatic_beta_conv
   WhereStatic inStatic forgetManifest WhereStatic_wf inStatic_typed_and_zero_cost
   forgetManifest_typed_and_zero_cost whereStatic_sharing_proof
   CounterBody CounterSig counterClient counterClient_typed natCounter listCounter
   natCounter_typed listCounter_typed counterClient_representation_independence
   leakyCounterClient client_cannot_leak_rep
   RefinedLedgerState RefinedLedgerState_wf isPosNat_succ_conv mkPosState mkPosState_typed
   succRefinedState succRefinedState_typed_and_zero_cost
   reject_zero_state_checker no_proof_isPosNat_zero reject_zero_state_refinement
   OpenObj DepMixin idDepMixin compDepMixin applyDepMixin
   idDepMixin_typed DepMixin_wf compDepMixin_typed_open compDepMixin_typed applyDepMixin_typed_open
   applyDepMixin_comp_steps applyDepMixin_id_steps
   compDepMixin_monoid_laws doubleHookDepMixin doubleHookDepMixin_typed
   baseRefinedSuiteGen baseRefinedObj baseRefinedObj_typed
   selectDepMixin selectDepMixin_typed runSelectedLedger runSelectedLedger_typed
   abstractObjOf abstractObjOf_typed dynamic_mixin_selection_steps_and_conv
   baseNatOpenObj baseNatOpenObj_typed runSelectedNatLedger runSelectedNatLedger_typed
   heapTraceSelectTrue heapTraceSelectFalse dynamic_mixin_heap_witness)

export DisplayedSelf.Mixin.TelescopeBridge
  (compileRebuild compileUnpack compileMixinTerm TeleOvsScoped ConeClosedOverrides
   reify_applyMixin_commutes_steps reify_applyMixin_commutes_conv
   polyHookSuiteGen overridePolyGenAndMethodsMixin compiledLedgerPolyMixin
   compiledLedgerPolyMixin_typed ledger_commuting_square)

/-- Dependent object and method results displayed by the project executable. -/
def summary : List (String × String) :=
  [ ("Telescope.composeMixin_assoc",
     "Mixin composition is associative with a two-sided identity and acts on telescopes and object values.")
  , ("Telescope.dependent_mixin_frame_layers & eraseObj_frame_layers",
     "Any finite sequence of overrides disjoint from a field’s transitive dependencies preserves its instantiated field and its runtime lookup.")
  , ("Telescope.dependent_mixin_frame_layers_open & wellTypedObjIn_subst",
     "Open-context polymorphic objects support multi-layer proof framing, incremental checking, Σ-reification, ambient erasure, and graded factory instantiation.")
  , ("Telescope.wellTypedObj_reifies_to_sigma & erase_toPair_unboxed",
     "Well-typed objects elaborate to graded dependent tuples. Erasing a tuple gives the spine of its runtime fields.")
  , ("OpenSuite.baseLedger_wellTyped & baseLedger_erasure_unboxed",
     "The ledger combines a polynomial natural, a boolean refined by equality, a dependent invariant and a linear method suite. Erasure removes the evidence.")
  , ("OpenSuite.parametricLedger_override_frames_open & parametricLedger_instantiate_closed",
     "The open-context parametric ledger frames and composes overrides before instantiating its linear state and erased proof parameters, recovering the closed ledger definitionally.")
  , ("OpenSuite.ledger_entry_steps",
     "For every state s, replacing the hook makes the unchanged entry method return three successors of s in place of two.")
  , ("OpenSuite.mutual_override_typed & mutual_override_dispatch & mutual_override_erasure",
     "The two linear boolean methods call one another through self. Replacing either changes its caller’s result, in the source calculus and after erasure.")
  , ("OpenSuite.stale_override_rejected & valid_override_accepted",
     "Changing the initial state to zero invalidates its retained proof. Replacing the state and proof together gives a well-typed override.")
  , ("TelescopeBridge.reify_applyMixin_commutes_steps & ledger_commuting_square",
     "Meta-to-object commuting square compiling cone-closed pure-override MixinLayers into first-class T.toSigma ⊸ T.toSigma functions and certifying the 7-field ledgerTele instance.")
  , ("PhaseModule.WhereStatic & counterClient_representation_independence & dynamic_mixin_heap_witness",
     "Phase-separated translucent modules, parametric representation-independence across Nat vs ListBool counters, open-context DepMixin monoid laws, and real dynamic selectDepMixin + OpenObj + closeSuite execution certified down to HeapSemantics.")
  ]

end DisplayedSelf.Mixin
