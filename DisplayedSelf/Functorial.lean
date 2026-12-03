/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Functorial.Desc
import DisplayedSelf.Functorial.Dilemma
import DisplayedSelf.Functorial.IDesc
import DisplayedSelf.Functorial.IndRec
import DisplayedSelf.Functorial.IndInd
import DisplayedSelf.Functorial.Coind
import DisplayedSelf.Functorial.Derivative

/-!
# Part II Functorial Descriptions, Induction, Duality & Derivatives (`DisplayedSelf.Functorial`)

Umbrella module for Part II of the mechanized formalization, importing:
- `DisplayedSelf.Functorial.Desc` (strictly positive descriptions `Desc`, Awodey–Gambino–Sojakova
  initiality `≃` unique displayed sections, large elimination, and contraction-free `dupMu`)
- `DisplayedSelf.Functorial.IDesc` (indexed strictly positive descriptions `IDesc`, indexed
  initiality `≃` displayed sections over `totalSpaceLifting`, `Sort`-polymorphic `elimIMu`, and `dupIMu`)
- `DisplayedSelf.Functorial.IndInd` (finitary induction-induction for a four-sort intrinsic dependent
  object calculus: raw syntax with well-formedness predicates, eliminator with definitional
  computation rules, initiality `≃` unique displayed sections, standard model and consistency)
- `DisplayedSelf.Functorial.Dilemma` (finite-domain generalized tries `finTrie_iso` vs. full-`Desc`
  Cantor countability, adaptive `QueryTree`/`BoundedQuery` non-duplicability, and finite-domain Peano obstruction)
- `DisplayedSelf.Functorial.IndRec` (audit of Church-style Tarski encodings including Hurkens's
  paradox, Dybjer–Setzer induction-recursion codes, their reduction to indexed trees over the
  decoding, finite codes as `IDesc` families, and stratified `Π`-closed Tarski universes)
- `DisplayedSelf.Functorial.Coind` (internal Abbott–Altenkirch–Ghani M-types `Nu D`, container
  bisimulation extensionality, `Nat → Bool` stream finality, and `Mu`/`Nu` duplicability duality)
- `DisplayedSelf.Functorial.Derivative` (formal polynomial derivatives `derivPoly`, universe-polymorphic
  one-hole context isomorphism `derivPoly_focus_equiv`, and Huet zippers)
-/

namespace DisplayedSelf.Functorial

-- Compile-time verification that every Part II theorem summarized below exists.
section VerifiedReferences
  example := @Desc.initiality_implies_displayed_sections
  example := @Desc.displayed_sections_imply_initiality
  example := @Desc.initiality_equiv_unique_displayed_sections
  example := @Desc.displayed_section_equiv_induction
  example := @Desc.mu_has_displayed_sections
  example := @Desc.mu_initial_unique
  example := @Desc.dupMu_diag
  example := @Desc.function_space_not_linearly_duplicable
  example := @IDesc.indexed_initiality_implies_displayed_sections
  example := @IDesc.indexed_initiality_equiv_unique_displayed_sections
  example := @IDesc.imu_has_displayed_sections
  example := @IDesc.imu_section_unique
  example := @IDesc.dupIMu_diag
  example := @IndInd.termII_isInitial
  example := @IndInd.ii_section_unique
  example := @IndInd.elim_snoc
  example := @IndInd.elim_lam
  example := @IndInd.elim_app
  example := @IndInd.iiInitiality_equiv_unique_displayed_sections
  example := @IndInd.preEquiv
  example := @IndInd.embedPre_injective
  example := @IndInd.evalII_beta
  example := @IndInd.ii_consistent
  example := @IndInd.piCodeEquiv
  example := @IndInd.Example.eval_polyId
  example := @Dilemma.finTrie_iso
  example := @Dilemma.dupFinDomFunc_diag
  example := @Dilemma.no_surjection_desc_adt_to_fun
  example := @Dilemma.QueryTree.free_coordinate
  example := @Dilemma.no_boundedQuery_dup
  example := @Dilemma.no_peano_of_list_enumerable
  example := @Dilemma.no_peano_in_finDom
  example := @IndRec.boolPackedAlg_equiv_twoSortedAlg
  example := @IndRec.unconstrained_el_collapses_pi_codomain
  example := @IndRec.partialTarski_some_model_observes_family
  example := @IndRec.churchTarski_zero_empty
  example := @IndRec.symmetric_el_pi_contradiction
  example := @IndRec.no_small_equiv_type
  example := @IndRec.predicative_church_tarski_obstruction
  example := @IndRec.SelfTarski.inhabit
  example := @IndRec.no_unstratified_tarski_self_universe
  example := @IndRec.irInitiality_equiv_unique_displayed_sections
  example := @IndRec.irLayerEquiv
  example := @IndRec.irMuDec_irRoll
  example := @IndRec.irFold_unique
  example := @IndRec.irMu_isInitial
  example := @IndRec.irMu_has_displayed_sections
  example := @IndRec.elimIRMu
  example := @IndRec.elimIRMu_beta
  example := @IndRec.elimIRMu_unique
  example := @IndRec.smallLayerEquiv
  example := @IndRec.irSmallAlg_isInitial
  example := @IndRec.irSmall_equiv_imu
  example := @IndRec.irSmall_equiv_imu_dec
  example := @IndRec.TU.ind
  example := @IndRec.TU.ind_sigma
  example := @IndRec.TU.ind_pi
  example := @IndRec.TU.el_false_ne_true
  example := @IndRec.TU.no_self_code
  example := @IndRec.TarskiLevel.el_univ
  example := @IndRec.TarskiLevel.el_up
  example := @IndRec.el_polyIdCode
  example := @Coind.nu_bisim_eq
  example := @Coind.unfoldNu_unique
  example := @Coind.streamBoolNu_equiv_nat_bool
  example := @Coind.mu_nu_duplicability_duality
  example := @Derivative.derivPoly_focus_equiv
  example := @Derivative.shapeOf_plugPoly
  example := @Derivative.zipUp_zipDown
  example := @Derivative.zipRebuild_zipDown
  example := @Derivative.zipUp_zipModify_zipDown
  example := @Derivative.zipModify_leaf
end VerifiedReferences

/-- Structured summary `(theoremName, whatItEstablishes)` of all mechanized
Part II (`DisplayedSelf.Functorial`) theorems. -/
def summary : List (String × String) :=
  [ ( "Functorial.Desc.initiality_implies_displayed_sections & initiality_equiv_unique_displayed_sections"
    , "Awodey–Gambino–Sojakova theorem: non-dependent initiality of an F-algebra in Type u is constructively equivalent to unique displayed sections over its total-space lifting (alongside currying packaging displayed_section_equiv_induction)." )
  , ( "Functorial.Desc.mu_has_displayed_sections & mu_initial_unique"
    , "Small initial algebras Mu D : Type 0 of strictly positive descriptions D : Desc admit unique displayed sections into arbitrary universe levels (large elimination)." )
  , ( "Functorial.Desc.dupMu_diag & function_space_not_linearly_duplicable"
    , "Every D : Desc admits a contraction-free catamorphic diagonal dupMu D (tabulating finite strict products .pi A B once per index via splitPi and splitting base values via dupBase/splitSigma), whereas affine arrows Bool ⊸ Bool fail single-invocation duplication." )
  , ( "Functorial.IDesc.indexed_initiality_implies_displayed_sections & imu_section_unique & dupIMu_diag"
    , "Indexed initiality implies unique displayed sections over totalSpaceLifting; IMu F supports Sort-polymorphic indexed induction and contraction-free fiberwise duplication (including Fin and Vec)." )
  , ( "Functorial.IndInd.termII_isInitial & ii_section_unique & iiInitiality_equiv_unique_displayed_sections"
    , "A quotient-free four-sort inductive-inductive syntax (contexts, substitutions, types, terms), built from annotated raw syntax and well-formedness predicates, has an eliminator into any sort computing by rfl and exactly one section per displayed algebra; for any four-sort algebra, initiality is equivalent to unique same-universe displayed sections." )
  , ( "Functorial.IndInd.evalII_beta & ii_consistent & Example.eval_polyId"
    , "The recursor into the standard set model, with BaseCode as object universe, validates semantic beta by rfl, shows the empty type has no closed term, and evaluates the object-language polymorphic identity." )
  , ( "Functorial.Dilemma.finTrie_iso & dupFinDomFunc_diag"
    , "Unrestricted finite-domain functions evalBase A → Mu D are isomorphic to Mu (trieDesc A D) by evaluating all |evalBase A| inputs via toTrie, after which the stored trie duplicates linearly via dupMu." )
  , ( "Functorial.Dilemma.no_surjection_desc_adt_to_fun & QueryTree.free_coordinate & no_peano_of_list_enumerable"
    , "Every Mu D injects into Nat and misses functions X → Y over infinite domains; every run of a well-founded adaptive QueryTree leaves a coordinate free (giving no_boundedQuery_dup); no finite list-covered domain admits HasPeano." )
  , ( "Functorial.IndRec.boolPackedAlg_equiv_twoSortedAlg & unconstrained_el_collapses_pi_codomain & no_unstratified_tarski_self_universe"
    , "Boolean-dispatched Tarski signatures repackage the two-sorted (Code, El) one; without clauses for El there are models with El empty; no code sort in a Type u model is equivalent to Type u; a Pi-closed universe with a self-code has no empty code (Hurkens)." )
  , ( "Functorial.IndRec.irInitiality_equiv_unique_displayed_sections & irMu_isInitial & elimIRMu_beta & irSmall_equiv_imu"
    , "Initiality for Dybjer-Setzer codes is equivalent to unique displayed sections; the initial algebra is built as indexed trees over its decoding, with induction into every sort; finite codes yield IDesc.IMu families." )
  , ( "Functorial.IndRec.TU.ind & TarskiLevel.el_univ & TU.no_self_code"
    , "Universe operators closed under Sigma, Pi and a named family give a Tarski hierarchy indexed by universe level, with definitional decoding of the previous universe, cumulative lifting, dependent induction, and no self-code at any stratum." )
  , ( "Functorial.Coind.nu_bisim_eq & unfoldNu_unique & mu_nu_duplicability_duality"
    , "Constructive Abbott–Altenkirch–Ghani M-types Nu D satisfy container bisimulation extensionality and universal finality, with Nu streamBoolDesc ≃ (Nat → Bool) witnessing μ/ν countability and duplicability duality." )
  , ( "Functorial.Derivative.derivPoly_focus_equiv & zipUp_zipDown & zipUp_zipModify_zipDown & zipModify_leaf"
    , "Universe-polymorphic formal polynomial derivative isomorphism (∂P(X) × X) ≃ FocusedLayer P X, shape preservation under plugPoly, and Huet zipper navigation/focal-edit laws." )
  ]

end DisplayedSelf.Functorial
