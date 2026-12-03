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
import DisplayedSelf.Census
import DisplayedSelf.Surface

/-!
# Displayed Self: Root Umbrella Module (`DisplayedSelf`)

Top-level entry point assembling the complete mechanized formalization:

* **Part I (`DisplayedSelf.Audit`)**: Counterexample-driven audit of bidirectional
  Self types, `pi_sigma_self` (bootstrap deadlock, skolem inconsistency, `λ`-guarded
  Curry paradox, unbounded NbE divergence, displayed pair invariant break), and
  Graded MLTT (codomain grade leak and exact-grade type-regularity refutation).
* **Part II (`DisplayedSelf.Functorial`)**: Strictly positive functor descriptions
  (`Desc`) and indexed descriptions (`IDesc`), Awodey–Gambino–Sojakova initiality `≃`
  unique displayed sections, contraction-free catamorphic duplication, a four-sort
  inductive-inductive object calculus with its standard model (`IndInd`), finite-domain
  generalized tries, the two-horn function-space impossibility dilemma (`Dilemma`),
  constructive Abbott–Altenkirch–Ghani M-types and `Mu`/`Nu` duality (`Coind`), and
  formal polynomial derivatives / Huet zippers (`Derivative`).
* **Part IIIa (`DisplayedSelf.Core`)**: Unified Graded Dependent Calculus (`λ_GDS`)
  with a minimal 37-constructor AST (boxes, coinductive boxes and indexed
  boxes parameterized by a payload type `Param : U_l`) combining QTT grades `{0, 1, ω}`, countable
  cumulative universes `U_l`, Kopylov–Stump zero-cost dependent intersections,
  strictly positive functorial `box P` initial algebras with primitive open-variable
  displayed-algebra induction (`indBox`), lax `Comp`/`fixComp` recursion, confluence,
  subject reduction, erasure soundness, constructive logical consistency, closed
  canonicity, verified executable bidirectional typechecking (`Checker`), usage-aware
  graded heap semantics (`HeapSemantics`), progress/type safety and `Comp` isolation
  (`Safety`), and linear parametricity / definitional `Nary` large elimination
  (`Parametricity`). Further modules give open normalization and head normalization via a
  Kripke logical relation (`OpenNorm`), checker completeness (`CheckerComplete`), the erased-Omega
  obstruction (`OpenErasure`), payload-parameterized lists, indexed vectors and coinductive
  streams with their non-duplicability theorems (`PolarizedData`), and zero-cost refinements and
  ornaments, monomorphic and payload-polymorphic (`Refinement`).
* **Part IIIb (`DisplayedSelf.Mixin`)**: Graded modal dependent mixin telescopes
  (`Telescope`) with associative mixin composition, multi-layer obligation-cone framing,
  unboxed `Σ`-reification, and linear stateful Bracha–Cook open-recursive suites with
  two-way mutual dispatch (`OpenSuite`), phase-separated modules (`PhaseModule`), and the bridge
  from telescopes to the core calculus (`TelescopeBridge`).
* **Part IV (`DisplayedSelf.FIP`)**: Fully-in-place reuse over indexed data. A skew rig
  separating uniqueness from linearity and borrowing (`SkewRig`), graded indexed
  descriptions whose erased fields occupy no words (`GIDesc`), derivatives whose zipper
  frames are exactly as wide as the constructors they suspend (`DerivativeFIP`), a calculus
  of sized reuse credits over a store of fixed capacity with progress, preservation and
  conservation of cells and words (`CreditStore`), and two verified zero-allocation
  programs (`Examples`).
* **Cross-Part Synthesis (`DisplayedSelf.Bridge`)**: Machine-checked bridges linking
  all four layers end-to-end.
* **Compile-Time Audit (`DisplayedSelf.Census`)**: Environment-level proof census
  enforcing zero `sorryAx`, zero custom axioms, and zero `Classical.choice` across all
  headline theorems.
-/
