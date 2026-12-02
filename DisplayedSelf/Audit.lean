/-
Copyright (c) 2026. All rights reserved.
-/

import DisplayedSelf.Audit.SelfTypesAreGreat
import DisplayedSelf.Audit.PiSigmaSelf
import DisplayedSelf.Audit.GradedMLTT
import DisplayedSelf.Audit.NatByJ

/-!
# Part I Mechanized Audit Umbrella (`DisplayedSelf.Audit`)

Umbrella module for Part I of the mechanized audit, importing:
- `DisplayedSelf.Audit.SelfTypesAreGreat` (`self_types_are_great.md`, gist `2678516b536fadd44f8c4836b1007bfe`, and December 1, 2025 self-propagating application rule)
- `DisplayedSelf.Audit.PiSigmaSelf` (`pi_sigma_self.ml`, gist `22b1082094e7bfcd09c605db41c79f34`; `pi-sigma-self.md`, gist `1fc25bd5a03eb51d72ac8eb23e535c42`; and October 12, 2025 displayed pair rule)
- `DisplayedSelf.Audit.GradedMLTT` (`graded_mltt.md`, gist `6b7769d070177e1bea46d1c7da56266f`)
- `DisplayedSelf.Audit.NatByJ` (`nat_by_j.v`, gist `8ba5eebda8ae9d52f98801e7f6d925ee` — Awodey–Frey–Speight Hedberg-retract `Nat` via `J`)
-/

namespace DisplayedSelf.Audit

-- Compile-time verification that every theorem summarized below is present.
section VerifiedReferences
  example := @SelfTypesAreGreat.subject_reduction_fails_selfLet_in_context
  example := @SelfTypesAreGreat.subject_reduction_fails_selfLet
  example := @SelfTypesAreGreat.subject_reduction_fails_selfLet_headStep
  example := @SelfTypesAreGreat.subject_reduction_fails_propagating_app
  example := @SelfTypesAreGreat.subject_reduction_fails_propagating_app_headStep
  example := @SelfTypesAreGreat.dec1RawReduct_checks_at_selfRef_self
  example := @SelfTypesAreGreat.skolem_self_blocks_internal_unfold
  example := @PiSigmaSelf.bootstrap_deadlock_checkNone
  example := @PiSigmaSelf.bootstrap_deadlock_checkNone_unconditional
  example := @PiSigmaSelf.false_inhabited_skolem
  example := @PiSigmaSelf.curry_paradox_lambda_guarded
  example := @PiSigmaSelf.curry_paradox_lambda_guarded_stable
  example := @PiSigmaSelf.displayed_unit_pkg_checks
  example := @PiSigmaSelf.displayed_unit_equal_diverges
  example := @PiSigmaSelf.displayed_unit_id_never_checks
  example := @PiSigmaSelf.equalState_self_diverges_of_domain_cycle
  example := @PiSigmaSelf.displayed_unit_nbe_diverges_for_all_fuel
  example := @PiSigmaSelf.oct12_pair_rule_breaks_self_invariant
  example := @PiSigmaSelf.oct12_pair_rule_accepts_illTyped_subSelf
  example := @PiSigmaSelf.oct12_closed_surface_accepted
  example := @GradedMLTT.pi_codomain_grade_leak
  example := @GradedMLTT.regularity_refuted
  example := @GradedMLTT.formation_grade_exact
  example := @GradedMLTT.regularity_refuted_any_type
  example := @NatByJ.wrap_elim
  example := @NatByJ.wrap_mod
  example := @NatByJ.wrap_mod_self
  example := @NatByJ.wrapInd_zero_std
  example := @NatByJ.wrapInd_succ_std
  example := @NatByJ.predicative_level_obstruction_natByJ
  example := @NatByJ.prop_natByJ_collapses_under_PI
  example := @NatByJ.decEq_total_comparisons_quadratic
  example := @NatByJ.no_queryTree_decEq_nat_bool
  example := @NatByJ.natByJ_vs_linear_box_contrast
end VerifiedReferences

/-- Structured summary `(theoremName, whatItEstablishes)` of all mechanized
Part I audit theorems. -/
def summary : List (String × String) :=
  [ ( "SelfTypesAreGreat.subject_reduction_fails_selfLet_in_context"
    , "In every context the closed self-let term checks against Type. One CBV head step produces a reduct that fails at every classifier and under every self." )
  , ( "SelfTypesAreGreat.subject_reduction_fails_propagating_app_headStep"
    , "Dec 1 self-propagating application rule (with symmetric idTySym and lamTy) types (λ(unit : Unit) => self(u) -> (unit == u))(fix(u) => refl()), whose 1-step CBV HeadStep reducts fail CheckDec1 and variable-self CheckSelfDec1 via DefEq confluence (with dec1AnnotReduct failing for all S)." )
  , ( "SelfTypesAreGreat.skolem_self_blocks_internal_unfold"
    , "Under check-to-check-with-self + self-form, standalone self(x) -> x.@ assigns x a neutral skolem variable rather than a self type, blocking x.@." )
  , ( "PiSigmaSelf.bootstrap_deadlock_checkNone_unconditional"
    , "With self = None in check (gist 22b1082094e7bfcd09c605db41c79f34, line 345), checking @(x) -> B fails with missingSelf and no surface term—even using T_with_self—can ever elaborate CoreTerm.self or construct V_self." )
  , ( "PiSigmaSelf.false_inhabited_skolem"
    , "With the skolem rule of pi-sigma-self.md (gist 1fc25bd5a03eb51d72ac8eb23e535c42, lines 60-62), (@(x) => x.@) inhabits False := ∀ C : Type, C." )
  , ( "PiSigmaSelf.curry_paradox_lambda_guarded"
    , "Even restricting every fixpoint @(x) => body to have λ at its head, non-strictly-positive Curry/Lawvere retraction inhabits False in finite fuel." )
  , ( "PiSigmaSelf.displayed_unit_pkg_checks"
    , "Displayed-category Unit package (PkgTy, P : PkgTy, Unit := P.@.0) is accepted by inferSkolem at finite fuel." )
  , ( "PiSigmaSelf.displayed_unit_equal_diverges"
    , "Unit := P.@.0 evaluates to .ok vUnit, and NbE conversion equal k id vUnit vUnit = .error .outOfFuel (disjoint from .unboundCoreVar) for all fuel k : Nat and counter id : Nat." )
  , ( "PiSigmaSelf.displayed_unit_id_never_checks"
    , "Typechecking the identity function ((x : Unit) => x : (x : Unit) -> Unit) on displayed Unit returns .error .outOfFuel for all k : Nat." )
  , ( "PiSigmaSelf.oct12_pair_rule_breaks_self_invariant & oct12_pair_rule_accepts_illTyped_subSelf & oct12_closed_surface_accepted"
    , "Oct 12 displayed pair rule accepts [true, @(u) -> Type] against [b : Bool, Fiber b] (including from closed surface syntax in ctx0) by passing sub-self p.1 : Fiber(p.0) against Fiber(true) = Type, even though Fiber(p.0) clashes (.ok false) at all fuel ≥ 2." )
  , ( "GradedMLTT.pi_codomain_grade_leak"
    , "In graded_mltt.md (gist 6b7769d070177e1bea46d1c7da56266f, lines 49-60), Π(a : Type $ 0) -> B allows codomain grade H = 1 + 1 while app scales Δ by 0, leaking two occurrences of z into B{a := z} at grade 0." )
  , ( "GradedMLTT.regularity_refuted & regularity_refuted_any_type"
    , "For ctx0 ⊢ M(z) : B{a := z} (with z at grade 0), typing B{a := z} against any type T requires z at semiring grade 2, refuting both general regularity (ctxT ≤ ctx0) and QTT 0-scaled regularity (ctx0 * 0)." )
  , ( "NatByJ.wrap_elim & wrap_mod & wrapInd_succ_std"
    , "Positive proof-relevant Type-u mechanization of nat_by_j.v (gist 8ba5eebda8ae9d52f98801e7f6d925ee): Hedberg-retract proof irrelevance and propositional Wrap-induction hold strictly from MLTT J with zero Axiom K." )
  , ( "NatByJ.predicative_level_obstruction_natByJ & prop_natByJ_collapses_under_PI"
    , "The C_Nat/W_Nat self-instantiation fails in any predicative hierarchy (u_A + 1 ≤ u_A); keeping Nat : Prop in default Rocq blocks Set/Type elimination and collapses zero = succ zero under consistent ProofIrrelevance." )
  , ( "NatByJ.decEq_total_comparisons_quadratic & no_queryTree_decEq_nat_bool & natByJ_vs_linear_box_contrast"
    , "Per-step c_next_dec incurs quadratic comparison cost, no well-founded QueryTree decides equality on Nat → Bool (blocking higher-order inductives), and Church C_Nat collapses under QTT linearity unlike box polyNat." )
  ]

end DisplayedSelf.Audit
