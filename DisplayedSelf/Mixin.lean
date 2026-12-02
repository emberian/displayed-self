/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Mixin.Telescope
import DisplayedSelf.Mixin.OpenSuite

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
   lookupInstField computeObligationCones fieldObligationCone MixinLayer extendTele applyMixin
   identityMixin composeMixin composeMixins composeMixin_assoc applyMixin_compose extendTele_compose
   applyMixin_identity identity_composeMixin composeMixin_identity applyMixin_composeMixins extendTele_composeMixins
   dependent_mixin_frame dependent_mixin_frame_zero dependent_mixin_frame_layers eraseObj_frame_layers
   IncrementalMixinObligations mixin_composition_wellTyped mixin_override_wellTyped
   RObjVal eraseObj lookupRObj erased_fields_absent_at_runtime
   wfTele_toSigma wellTypedObj_reifies_to_sigma runtimeFieldsToRPair erase_toPair_unboxed)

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
   stale_override_rejected valid_override_accepted baseLedger_erasure_unboxed)

/-- Dependent object and method results displayed by the project executable. -/
def summary : List (String × String) :=
  [ ("Telescope.composeMixin_assoc",
     "Mixin composition is associative with a two-sided identity and acts on telescopes and object values.")
  , ("Telescope.dependent_mixin_frame_layers & eraseObj_frame_layers",
     "Any finite sequence of overrides disjoint from a field’s transitive dependencies preserves its instantiated field and its runtime lookup.")
  , ("Telescope.wellTypedObj_reifies_to_sigma & erase_toPair_unboxed",
     "Well-typed objects elaborate to graded dependent tuples. Erasing a tuple gives the spine of its runtime fields.")
  , ("OpenSuite.baseLedger_wellTyped & baseLedger_erasure_unboxed",
     "The ledger combines a polynomial natural, a boolean refined by equality, a dependent invariant and a linear method suite. Erasure removes the evidence.")
  , ("OpenSuite.ledger_entry_steps",
     "For every state s, replacing the hook makes the unchanged entry method return three successors of s in place of two.")
  , ("OpenSuite.mutual_override_typed & mutual_override_dispatch & mutual_override_erasure",
     "The two linear boolean methods call one another through self. Replacing either changes its caller’s result, in the source calculus and after erasure.")
  , ("OpenSuite.stale_override_rejected & valid_override_accepted",
     "Changing the initial state to zero invalidates its retained proof. Replacing the state and proof together gives a well-typed override.")
  ]

end DisplayedSelf.Mixin
