/-
  DisplayedSelf.Audit

  Umbrella module for Part I of the mechanized audit, importing:
  - `DisplayedSelf.Audit.SelfTypesAreGreat` (`self_types_are_great.md`, gist `2678516b536fadd44f8c4836b1007bfe`, and Dec 1 self-propagating application rule)
  - `DisplayedSelf.Audit.PiSigmaSelf` (`pi_sigma_self.ml`, gist `22b1082094e7bfcd09c605db41c79f34`; `pi-sigma-self.md`, gist `1fc25bd5a03eb51d72ac8eb23e535c42`; and Oct 12 displayed pair rule)
  - `DisplayedSelf.Audit.GradedMLTT` (`graded_mltt.md`, gist `6b7769d070177e1bea46d1c7da56266f`)
-/

import DisplayedSelf.Audit.SelfTypesAreGreat
import DisplayedSelf.Audit.PiSigmaSelf
import DisplayedSelf.Audit.GradedMLTT

namespace DisplayedSelf.Audit

-- Compile-time verification that every theorem summarized below is present.
section VerifiedReferences
  example := @SelfTypesAreGreat.subject_reduction_fails_selfLet
  example := @SelfTypesAreGreat.subject_reduction_fails_propagating_app
  example := @SelfTypesAreGreat.skolem_self_blocks_internal_unfold
  example := @PiSigmaSelf.bootstrap_deadlock_checkNone
  example := @PiSigmaSelf.false_inhabited_skolem
  example := @PiSigmaSelf.curry_paradox_lambda_guarded
  example := @PiSigmaSelf.displayed_unit_pkg_checks
  example := @PiSigmaSelf.displayed_unit_equal_diverges
  example := @PiSigmaSelf.displayed_unit_id_never_checks
  example := @PiSigmaSelf.displayed_unit_nbe_diverges_for_all_fuel
  example := @PiSigmaSelf.oct12_pair_rule_breaks_self_invariant
  example := @GradedMLTT.pi_codomain_grade_leak
  example := @GradedMLTT.regularity_refuted
end VerifiedReferences

/-- Structured summary `(theoremName, whatItEstablishes)` of all mechanized
Part I audit theorems. -/
def summary : List (String × String) :=
  [ ( "SelfTypesAreGreat.subject_reduction_fails_selfLet"
    , "Closed well-typed self-let term steps in 1 substitution step to an untypable reduct (gist 2678516b536fadd44f8c4836b1007bfe, lines 354-363 & 428-475)." )
  , ( "SelfTypesAreGreat.subject_reduction_fails_propagating_app"
    , "Dec 1 self-propagating application rule types (λ(unit : Unit) => self(u) -> (unit == u))(fix(u) => refl()), whose 1-step β-reduct is untypable modulo full conversion." )
  , ( "SelfTypesAreGreat.skolem_self_blocks_internal_unfold"
    , "Under check-to-check-with-self + self-form, standalone self(x) -> x.@ assigns x a neutral skolem variable rather than a self type, blocking x.@." )
  , ( "PiSigmaSelf.bootstrap_deadlock_checkNone"
    , "With self = None in check (gist 22b1082094e7bfcd09c605db41c79f34, line 345), checking @(x) -> B fails with missingSelf and no with_self-free term can construct V_self." )
  , ( "PiSigmaSelf.false_inhabited_skolem"
    , "With the skolem rule of pi-sigma-self.md (gist 1fc25bd5a03eb51d72ac8eb23e535c42, lines 60-62), (@(x) => x.@) inhabits False := ∀ C : Type, C." )
  , ( "PiSigmaSelf.curry_paradox_lambda_guarded"
    , "Even restricting every fixpoint @(x) => body to have λ at its head, non-strictly-positive Curry/Lawvere retraction inhabits False in finite fuel." )
  , ( "PiSigmaSelf.displayed_unit_pkg_checks"
    , "Displayed-category Unit package (PkgTy, P : PkgTy, Unit := P.@.0) is accepted by inferSkolem at finite fuel." )
  , ( "PiSigmaSelf.displayed_unit_equal_diverges"
    , "Unit := P.@.0 evaluates to some vUnit, and NbE conversion equal k id vUnit vUnit = none for ALL fuel k : Nat and counter id : Nat." )
  , ( "PiSigmaSelf.displayed_unit_id_never_checks"
    , "Typechecking the identity function ((x : Unit) => x : (x : Unit) -> Unit) on displayed Unit runs out of fuel for ALL k : Nat." )
  , ( "PiSigmaSelf.oct12_pair_rule_breaks_self_invariant"
    , "Oct 12 displayed pair rule checks N with sub-self p.1 : Fiber(p.0) against expected type Fiber(true), which clash under equal (some false)." )
  , ( "GradedMLTT.pi_codomain_grade_leak"
    , "In graded_mltt.md (gist 6b7769d070177e1bea46d1c7da56266f, lines 49-60), Π(a : Type $ 0) -> B allows codomain grade H = 1 + 1 while app scales Δ by 0, leaking two occurrences of z into B{a := z} at grade 0." )
  , ( "GradedMLTT.regularity_refuted"
    , "For ctx0 ⊢ M(z) : B{a := z} (with z at grade 0), typing B{a := z} : Type requires z at semiring grade 2, refuting type regularity (∃ ctxT ≤ ctx0, ctxT ⊢ B{a := z} : Type)." )
  ]

end DisplayedSelf.Audit
