# Displayed Algebras, Self Types, and Graded Modal Mixins

**A Mechanized Audit, Polarity Theory, and Constructive Synthesis in Lean 4**

**Author:** Ember Arlynx

This repository is a self-contained Lean 4 mechanization (`v4.36.0`, `autoImplicit = false`, zero external dependencies; `41,653` lines across `55` `.lean` files), accompanied by standalone OCaml and Rocq reproducers (`repros/`), an executable `.gds` surface language and CLI (`DisplayedSelf/Surface/`, `stdlib/prelude.gds`, `examples/`), and companion manuscripts (`paper/`). Every headline theorem (`381` declarations) is verified at compile time by `DisplayedSelf.Census` with **zero `sorryAx`**, **zero custom axioms**, **zero `Classical.choice`**, and **zero `native_decide`**.

---

## Central Question & Architectural Thesis

Can a dependently typed, resource-aware systems language dispense with primitive inductive schemas via intrinsic Church-style *self types* and *displayed algebras* while supporting linear and unique resource tracking, zero-cost proof erasure, destructive in-place memory reuse, and open-recursive prototype/mixin objects?

The formalization answers that question in two connected halves, linked end-to-end in `DisplayedSelf.Bridge`:

1. **Why an unpolarized core breaks (`Part I: Audit` & `Part II: Functorial`)**:
   Asking a single unpolarized space of functions and intrinsic self-referential types to deliver both *dependent elimination* and *duplicability/reuse* triggers structural failures:
   - Intrinsic bidirectional self-binding and self-propagating application lose subject reduction even under strict CBV/WHNF `HeadStep` modulo confluent definitional equality; NbE elaboration either deadlocks (`self = None`), admits `λ`-guarded Curry/Lawvere paradoxes once skolemized, or diverges for *every* fuel bound on benign displayed `Unit`; and single-judgment graded `Π`-types whose codomain grade is decoupled from the function grade leak multiplicities into types and refute type regularity.
   - Impredicative Hedberg-retract encodings via `J` (`nat_by_j.v`) avoid Axiom K, but pay predicative universe obstructions (`u + 1 ≤ u`), `Prop`-collapse (`zero = succ zero` under consistent `ProofIrrelevance`), open stuckness with quadratic per-step comparisons, `QueryTree` undecidability on higher-order domains, and collapse under QTT linearity.
   - Along the polarity boundary, strictly positive descriptions (`Desc`, `IDesc`) satisfy the Awodey–Gambino–Sojakova equivalence between initiality and unique displayed sections and admit contraction-free catamorphic diagonals, whereas infinite function spaces cannot be absorbed into initial algebras (`no_surjection_desc_adt_to_fun`, `QueryTree.no_section`) — they are absorbed instead by terminal coalgebras (`Nu streamBoolDesc ≃ (Nat → Bool)`), exhibiting a sharp `μ`/`ν` countability and duplicability duality.

2. **What works when polarized (`Part IIIa: Core`, `Part IIIb: Mixin`, `Part IV: FIP`, & `Surface`)**:
   Separating the design along four clean axes resolves every obstruction without ad-hoc patches:
   - **Mode separation (`0` vs. `1`)**: Contemplative `0`-mode type/index/proof formation is isolated from material `1`-mode resource accounting over `{0, 1, ω}`, restoring type regularity, exact linear conservation, and unboxed `0`-erasure.
   - **Data/codata/effect polarity**: Strictly positive `box P` initial algebras with open-variable displayed induction (`indBox`) provide `U₀`-smallness, arbitrary-`U_l` large elimination (`0 ≠ 1`, `nary`), and linear duplication (`dupBox`), while general recursion is confined to an opaque lax partiality modality `Comp A` / `fixComp` that rejects linear capture and preserves pure consistency.
   - **Extrinsic zero-cost intersections & phase-separated mixins**: Additive Kopylov–Stump dependent intersections `ι(x : A), B(x)` share linear budget `γ` across a value and an erased proof (`Refined A P`, `VecBool` ornaments, `WhereStatic` translucent signatures) with `rfl`-identical erasures, while open-context dependent telescopes (`Telescope`), Bracha–Cook open-recursive linear suites (`OpenSuite`), first-class `DepMixin` transformers (`PhaseModule`), and a verified meta-to-object commuting square (`TelescopeBridge`) give compositional, representation-independent stateful modules.
   - **"Zero-Cost Reuse²" (`DisplayedSelf.FIP`)**: Unifies *type-theoretic* zero-cost ornament reuse (`0`-graded indices and proofs occupy `0` physical words, sharing exact heap representations) with *operational* functional-but-in-place (FBIP) cell reuse: a 5-point skew-semiring separates uniqueness (`uniq ≤ ω` freeze) from linearity (`ω ≤ lin` read-once) with closure lock `ω · uniq = bot`, polynomial differentiation preserves exact physical constructor cell width (`frame_arity`) across arbitrary `0`-graded indices, and an ANF calculus with mode-`0`-irrelevant reuse credits (`♢_k`) over a fixed-capacity store proves total, zero-allocation correctness for recursive vector reversal (`vrev_fip_total`) and arbitrary-depth tree-zipper traversal (`tree_zipper_fip_total`).

---

## Architecture Overview

1. **Part I — Mechanized Audit of Intrinsic Self Types, Graded MLTT, & Impredicative `J`-Retracts (`DisplayedSelf.Audit` + `repros/`)**:
   - Formalizes verbatim `self_types_are_great.md` (including the Dec 1 self-propagating application rule), `pi_sigma_self.ml` / `pi-sigma-self.md` (including the Oct 12 displayed pair rule), `graded_mltt.md`, and `nat_by_j.v`.
   - Proves contextual CBV `HeadStep` subject-reduction failures modulo confluent `DefEq`, unconditional `self = None` bootstrap deadlock, `λ`-guarded Curry inconsistency, all-fuel NbE divergence on displayed `Unit` and arbitrary finite `Π`-domain self-cycles, Oct 12 sub-self type clashes, exact-grade refutation of type regularity (`grade ≠ 2`), and both the positive `Id`/`J` proof of `Wrap`/`wrap_mod` and its five structural boundaries (`Audit.NatByJ`), cross-checked against four standalone OCaml reproducers and Rocq 9.3.0 (`repros/`).

2. **Part II — Strictly Positive Descriptions, Indexed Families, Coinductive M-Types, Derivatives & Polarity Dilemma (`DisplayedSelf.Functorial`)**:
   - Predicative `Desc : Type 0` and indexed `IDesc I` with genuine Awodey–Gambino–Sojakova equivalences (`initiality_equiv_unique_displayed_sections`, `indexed_initiality_equiv_unique_displayed_sections`), `Sort`-polymorphic elimination (`elimIMu`), contraction-free catamorphic duplication (`dupMu_diag`, `dupIMu_diag`), and `Fin`/`Vec`.
   - Constructive Abbott–Altenkirch–Ghani M-types `Nu D` (`nu_lambek_iso`, `nu_bisim_eq`, `unfoldNu_unique`, `streamBoolNu_equiv_nat_bool`, `mu_nu_duplicability_duality`), universe-polymorphic polynomial derivatives and Huet zippers (`derivPoly_focus_equiv`, `zipUp_zipModify_zipDown`), and finite-domain tries (`finTrie_iso`) vs. the two-horn infinite function-space dilemma (`no_surjection_desc_adt_to_fun`, `QueryTree.no_section`, `no_peano_of_list_enumerable`).

3. **Part IIIa — Polarized Quantitative Core `λ_GDS` (`DisplayedSelf.Core`)**:
   - Two-mode QTT (`{0, 1, ω}`) over countable cumulative universes `U_l`, `box P` / `indBox` / `allPoly` / `liftAllPoly`, zero-cost `isect`, and `Comp` / `fixComp`: Church–Rosser confluence (`conv_confluence`), QTT substitution, `0`-mode type regularity, subject reduction with exact linear conservation, and unboxed `0`-`Σ` erasure simulation (`Erasure`, `EvalCheck`).
   - Cumulative `Nat`-indexed Tait–Girard reducibility (`LogicalRel`, `Consistency`) proving logical consistency, unique closed canonicity (`Unit`, `Eq`, `box P`, `Bool`, `Nat`), `no_surjection_closed_box_to_fun`, and universal linearity across all `U_l`; Wright–Felleisen progress, stuck-freedom, and `Comp` effect isolation (`Safety`); linear Church numeral collapse (`linear_church_numeral_collapse`), `S₂` pair classification, and `nary` large elimination (`Parametricity`).
   - Universal zero-cost linear refinements `Refined A P`, iterated `Refined2`, unconditional zero-cost `VecBool` ornaments (`v2l`, `l2v`, `appL2appV_unconditional`, `vuncons_typed` proved internally via `listBoolElim`), and additive `&` choice laws (`Refinement`).
   - Verified executable bidirectional QTT typechecker (`Checker`: compressed to `1,379` LOC, `inferTypeM_sound`, `checkQType_sound`) and Choudhury / Abel–Danielsson usage-aware graded heap machine (`HeapSemantics`: direct `heap_progress`, `heap_type_safety`, `heap_no_zero_deref`, `zero_heap_noninterference`, `single_pointer_consumption`).

4. **Part IIIb — Graded Open-Context & Phase-Separated Mixins `λ_GMix` (`DisplayedSelf.Mixin`)**:
   - Open-context dependent object telescopes (`WellTypedObjIn Γ γ T obj`), associative mixin monoid (`composeMixin_assoc`), multi-layer transitive obligation-cone framing (`dependent_mixin_frame_layers_open`), unboxed `Σ`-reification, and graded factory instantiation (`wellTypedObjIn_subst`) (`Telescope`).
   - Stateful Bracha–Cook open-recursive suites, open-context `parametricLedgerObj`, and symmetric two-way mutual dispatch (`OpenSuite`), linked to first-class `Core.Term` functions by the general meta-to-object **Commuting Square Theorem** (`TelescopeBridge.reify_applyMixin_commutes_steps`, `ledger_commuting_square`).
   - Non-destructive `projStatic`, Sterling–Harper translucent `WhereStatic` & `forgetManifest`, parametric client representation-independence (`counterClient_representation_independence` across `natCounter` vs. `listCounter`, `client_cannot_leak_rep`), invariant-preserving `RefinedLedgerState`, and first-class open-context `DepMixin` with dynamic `selectDepMixin` certified on `HeapSemantics` (`PhaseModule`).

5. **Part IV — "Zero-Cost Reuse²": Uniqueness Skew-Rig, Graded Indexed Derivatives, & Verified In-Place Reuse (`DisplayedSelf.FIP`)**:
   - 5-point resource algebra `{zero, uniq, lin, omega, bot}` proving opposite sub-grading (`uniq ≤ ω` freeze vs. `ω ≤ lin` read-once), strict skew-associativity, closure lock `ω · uniq = bot`, `forgetUniq` homomorphism onto `Core.Grades`, and `aliasing_corrupts_naive_linear_overwrite` (`SkewRig`, `Closure`).
   - Graded indexed descriptions `GIDesc` (`0`-graded indices/proofs occupy `0` words; `Orn₀.runtimeArity_eq`, `OrnamentHeap.vec_repr_forget_list`), polynomial derivatives (`plugEquiv`, `derivGIDesc_arity_preservation`, `zipGIDesc_frame_arity`), and `GIBranch → CtorSig` compilation (`Compile.hasTy_reuse_of_frame`).
   - Fixed-capacity store calculus with mode-`0`-irrelevant reuse credits (`♢_k`, `Conversion.hasTy_conv`, `mode_zero_credit_irrelevance`), disjoint footprint invariant (`storeTyped_disjoint`), progress, preservation, cell/word conservation (`fip_store_conservation`), ghost-measure termination (`fip_terminates_of_measure`, `fip_total`), and total zero-allocation `vrev_fip_total` & arbitrary-depth `tree_zipper_fip_total` (`CreditStore`, `Examples`).

---

## Quick Start & Surface `.gds` CLI

### Prerequisites

- **Lean 4** (`leanprover/lean4:v4.36.0`, managed automatically via [`elan`](https://github.com/leanprover/elan) and `lean-toolchain`)
- **OCaml** (`ocaml`, optional, to run the four standalone `pi_sigma_self.ml` reproducers)
- **Rocq** (`coqc` 9.x, optional, to check `repros/nat_by_j.v`)

### Build & Verification Commands

```bash
# 1. Build the entire zero-dependency Lean 4 library, CLI executable, and 381-declaration Census
lake build

# 2. Run the full structured verification summary across Parts I–IV & Bridge
lake exe displayed-self

# 3. Run the .gds surface language CLI (check, deep eval, zero-cost erase, graded heap trace)
lake exe displayed-self check examples/zero_cost_vec.gds
lake exe displayed-self eval  examples/phase_mixin.gds
lake exe displayed-self erase examples/self_true.gds
lake exe displayed-self heap  examples/heap_linear.gds

# 4. Verify actionable per-binder QTT linearity diagnostics (exits 1 as expected)
lake exe displayed-self check examples/ill_linear_dup.gds

# 5. Run all four standalone OCaml reproducers against unmodified pi_sigma_self.ml
bash repros/run_repros.sh
```

Individual library layers can also be built independently:

```bash
lake build DisplayedSelf.Audit
lake build DisplayedSelf.Functorial
lake build DisplayedSelf.Core
lake build DisplayedSelf.Mixin
lake build DisplayedSelf.FIP
lake build DisplayedSelf.Bridge
lake build DisplayedSelf.Surface
```

### Example `.gds` Surface Session

The `.gds` surface language (`DisplayedSelf/Surface/`) features a zero-dependency parser, $O(n)$ contextual elaborator with transparent type-alias handling, bidirectional type/grade synthesis, `import "stdlib/prelude.gds"`, deep value normalization under constructors, zero-cost erasure inspection, and live step-by-step execution on the verified graded heap machine (`Core.HeapSemantics`):

```gds
import "stdlib/prelude.gds"

def refinedSeven : Refined Nat (n => Eq Nat n 7) :=
  refineIntro 7 (refl 7)

def appendedVec : VecBool 3 :=
  appL2appV 2 1 vecTrueFalse (l2v (consBool true nilBool))

def unconsHeadAndTailLen : Bool * Nat :=
  let (hd, tl) = vuncons 2 appendedVec in
  pair^1 (hd, lenListBool (v2l 2 tl))

eval refinedSeven.val
eval unconsHeadAndTailLen
```

---

## Repository Layout

```text
displayed-self/
├── lean-toolchain                        # Lean v4.36.0
├── lakefile.toml                         # Zero external dependencies; autoImplicit = false
├── CITATION.cff                          # Citation & Zenodo archival metadata
├── LICENSE                               # Apache-2.0
├── DisplayedSelf.lean                    # Root umbrella importing Parts I–IV, Bridge, Surface & Census
├── Main.lean                             # CLI runner (`displayed-self [check|eval|erase|heap]`)
├── stdlib/
│   └── prelude.gds                       # Standard .gds prelude (Refined, VecBool ornaments, OpenObj, DepMixin)
├── examples/                             # Executable .gds programs (basics, zero_cost_vec, phase_mixin, heap_linear, ...)
├── DisplayedSelf/
│   ├── CensusCheck.lean                  # Kernel environment auditor (rejects sorryAx, custom axioms, Classical.choice)
│   ├── Census.lean                       # Compile-time constructivity gate over 381 headline declarations
│   ├── Audit.lean                        # Part I umbrella & verified summary
│   ├── Audit/
│   │   ├── SelfTypesAreGreat.lean        # Bidirectional self types, contextual CBV HeadStep failures & Dec 1 propApp
│   │   ├── PiSigmaSelf.lean              # Fuel-indexed model of pi_sigma_self.ml, deadlock, NbE cycles, Curry & Oct 12 pair
│   │   ├── GradedMLTT.lean               # Codomain multiplicity leak & exact-grade refutation of type regularity
│   │   └── NatByJ.lean                   # Positive Id/J Wrap retract & predicative, Prop-collapse, quadratic & QueryTree bounds
│   ├── Functorial.lean                   # Part II umbrella & verified summary
│   ├── Functorial/
│   │   ├── Desc.lean                     # Strictly positive Desc : Type 0, AGS initiality ≃ displayed sections & dupMu
│   │   ├── IDesc.lean                    # Indexed IDesc I, indexed initiality ≃ displayed sections, elimIMu, Fin & Vec
│   │   ├── Dilemma.lean                  # Finite tries, full-Desc countability, adaptive QueryTree & finite Peano obstruction
│   │   ├── Coind.lean                    # Constructive M-types Nu D, bisimulation extensionality & Mu/Nu duality
│   │   └── Derivative.lean               # Formal polynomial derivatives derivPoly_focus_equiv & Huet zipper laws
│   ├── Core.lean                         # Part IIIa umbrella
│   ├── Core/
│   │   ├── Grades.lean                   # {0, 1, ω} QTT resource rig, strict linear SubGrade & usage vectors
│   │   ├── Syntax.lean                   # Minimal 31-constructor de Bruijn λ_GDS AST, allPoly/liftAllPoly, RTerm & erase
│   │   ├── Reduction.lean                # Small-step Step, fixComp-opaque ParRed, complete development & confluence
│   │   ├── Typing.lean                   # Mode-indexed QTT judgment HasQTypeM, cumulative U_l & canonical inversions
│   │   ├── Weakening.lean                # Structural weakening & grade/usage preservation
│   │   ├── Metatheory.lean               # QTT substitution, allPoly well-formedness & zero-mode type regularity
│   │   ├── Preservation.lean             # Subject reduction, exact linear conservation & fixComp linear-capture rejection
│   │   ├── Erasure.lean                  # Zero-grade absence, unboxed 0-Σ erasure & RTerm operational simulation
│   │   ├── EvalCheck.lean                # Kernel reflection checkers & derived foldBox / ifBool over box P
│   │   ├── DependentIsect.lean           # Equality-refined SelfTrueBool & universe-polymorphic Stump IndCNat induction
│   │   ├── FunctorialBox.lean            # Linear dupBox, Mu adequacy, open indBox & 0 ≠ 1 large elimination
│   │   ├── LogicalRel.lean               # Cumulative operational reducibility InterpLayer over l : Nat (0 Classical.choice)
│   │   ├── Consistency.lean              # Logical consistency, unique closed canonicity & universal linear metatheory
│   │   ├── Checker.lean                  # Verified executable bidirectional QTT typechecker (1,379 LOC)
│   │   ├── HeapSemantics.lean            # Usage-aware graded heap machine: heap_progress, heap_type_safety & 1 ↦ 0 consumption
│   │   ├── Safety.lean                   # Progress, stuck-freedom, Comp Empty divergence & polynomial observer constancy
│   │   ├── Parametricity.lean            # Linear Church collapse, S₂ pair classification & definitional Nary large elimination
│   │   └── Refinement.lean               # Universal zero-cost Refined A P, unconditional VecBool ornaments & additive & laws
│   ├── Mixin.lean                        # Part IIIb umbrella & verified summary
│   ├── Mixin/
│   │   ├── Telescope.lean                # Open-context dependent telescopes WellTypedObjIn, mixin monoid & cone framing
│   │   ├── OpenSuite.lean                # Stateful Bracha–Cook suites, parametricLedgerObj & 2-way mutual dispatch
│   │   ├── PhaseModule.lean              # projStatic, WhereStatic, forgetManifest, client rep-independence & first-class DepMixin
│   │   └── TelescopeBridge.lean          # Meta-to-object commuting square compiling MixinLayers to first-class Core.Term
│   ├── FIP.lean                          # Part IV ("Zero-Cost Reuse²") umbrella & verified references
│   ├── FIP/
│   │   ├── SkewRig.lean                  # 5-point uniqueness/linearity skew-rig, closure_lock & forgetUniq homomorphism
│   │   ├── GIDesc.lean                   # Graded indexed descriptions, runtimeArity & 0-cost ornament width invariance
│   │   ├── DerivativeFIP.lean            # One-hole plugEquiv & universal zipper frame physical arity preservation
│   │   ├── CreditStore.lean              # Sized reuse credits ♢_k, fixed-capacity store safety & ghost-measure fip_total
│   │   ├── Compile.lean                  # Verified GIBranch → CtorSig realization & frame_arity-discharged reuse typing
│   │   ├── Conversion.lean               # Admissible mode-0 conversion Conv₀ in HasTy
│   │   ├── Closure.lean                  # Defunctionalized closures & ω · uniq = bot many-shot capture lock
│   │   ├── OrnamentHeap.lean             # Whole-structure heap representation identity forgetting vector length
│   │   └── Examples.lean                 # Total zero-allocation vrev_fip_total & arbitrary-depth tree_zipper_fip_total
│   ├── Surface.lean                      # .gds O(n) contextual checker, actionable QTT diagnostics & deep evaluator
│   ├── Surface/
│   │   ├── Syntax.lean                   # Surface AST (STerm, SDecl)
│   │   ├── Parser.lean                   # Zero-dependency recursive-descent parser (ASCII & Unicode)
│   │   ├── Elaborate.lean                # Bidirectional type/grade-directed elaborator
│   │   └── Pretty.lean                   # Readable pretty-printer for Term, RTerm & HeapConfig
│   └── Bridge.lean                       # Cross-part homomorphisms, field canonicity transport & five synthesis bridges
├── repros/
│   ├── pi_sigma_self.ml                  # Unmodified reference OCaml prototype (gist 22b1082094e7bfcd09c605db41c79f34)
│   ├── typer_skolem.ml                   # Shared skolemized typer harness for reproducers
│   ├── repro_deadlock.ml                 # Reproduces self = None bootstrap deadlock
│   ├── repro_inconsistency.ml            # Reproduces 3-node & λ-guarded Curry/Lawvere inhabitations of False
│   ├── repro_divergence.ml               # Reproduces NbE Stack_overflow checking id on displayed Unit
│   ├── repro_oct12_pair.ml               # Reproduces closed-surface acceptance & sub-self clash of Oct 12 pair rule
│   ├── nat_by_j.v                        # Archived impredicative Hedberg-retract Nat in Rocq (gist 8ba5eebda8ae9d52f98801e7f6d925ee)
│   └── run_repros.sh                     # Automated runner for all four OCaml reproducers
└── paper/                                # Companion paper sources & bibliography
```

---

## Headline Mechanized Results

| Part | Lean 4 Module & Declaration | Mechanized Result |
| :--- | :--- | :--- |
| **I** | `Audit.SelfTypesAreGreat.subject_reduction_fails_selfLet_in_context` & `subject_reduction_fails_propagating_app_headStep` | Closed well-typed `self-let` and Dec 1 `propApp` terms step under strict CBV/WHNF `HeadStep` to reducts untypable modulo confluent `DefEq`. |
| **I** | `Audit.PiSigmaSelf.bootstrap_deadlock_checkNone_unconditional`, `curry_paradox_lambda_guarded_stable`, & `displayed_unit_nbe_diverges_for_all_fuel` | `self = None` deadlocks bootstrapping; skolemization admits a fuel-stable `λ`-guarded Curry retraction; displayed `Unit` NbE conversion returns `.outOfFuel` for all fuel bounds (`repros/`). |
| **I** | `Audit.GradedMLTT.pi_codomain_grade_leak` & `regularity_refuted_of_grade_ne_two` | `0`-graded `Π`-application leaks codomain grade `1 + 1` into `B{a := z}`, refuting type regularity at every context grade `≠ 2`. |
| **I** | `Audit.NatByJ.wrap_mod`, `predicative_level_obstruction_natByJ`, `prop_natByJ_collapses_under_PI`, & `decEq_total_comparisons_quadratic` | Proof-relevant `Id`/`J` Hedberg retract holds without Axiom K, while facing predicative universe impossibility, `Prop`-collapse under `ProofIrrelevance`, quadratic `c_next_dec` cost, and `QueryTree` non-decidability. |
| **II** | `Functorial.Desc.initiality_equiv_unique_displayed_sections`, `dupMu_diag`, & `IDesc.indexed_initiality_equiv_unique_displayed_sections` | Non-dependent and indexed initiality are constructively equivalent to unique displayed sections over total-space liftings; `Mu D` and `IMu F` support large elimination and fold-defined contraction-free diagonals. |
| **II** | `Functorial.Dilemma.finTrie_iso`, `no_surjection_desc_adt_to_fun`, `QueryTree.no_section`, & `no_peano_of_list_enumerable` | Finite-domain functions tabulate into tries, whereas every `Mu D` injects into `Nat` (missing infinite function spaces), no well-founded `QueryTree` has a section, and no list-enumerable domain hosts Peano `Nat`. |
| **II** | `Functorial.Coind.streamBoolNu_equiv_nat_bool`, `mu_nu_duplicability_duality`, & `Derivative.derivPoly_focus_equiv` | Constructive M-types `Nu D` satisfy bisimulation extensionality and absorb `Nat → Bool` (`μ`/`ν` duality); polynomial derivatives classify one-hole contexts with verified Huet zipper laws. |
| **IIIa** | `Core.conv_confluence`, `qtt_type_regularity`, `subject_reduction_and_linear_conservation`, & `erasure_soundness` | Church–Rosser confluence, `0`-mode type regularity, subject reduction with exact linear conservation, `fixComp` linear-capture rejection, and unboxed `0`-`Σ` runtime erasure simulation. |
| **IIIa** | `Core.Consistency.logical_consistency`, `closed_box_canonicity_unique`, `Safety.type_safety`, & `Parametricity.linear_church_numeral_collapse` | Constructive consistency, unique closed canonicity, two-mode progress & `Comp` isolation, sharp linear Church numeral collapse vs. `box polyNat`, `S₂` pair classification, and `nary` large elimination. |
| **IIIa** | `Core.Refinement.refine_zero_cost_erasure`, `appL2appV_unconditional`, `vuncons_typed`, & `additive_both_projections_require_omega` | Universal zero-cost linear refinements (`erase = rfl`), unconditional `VecBool` ornament append and `vuncons` proved internally via `listBoolElim`, and exact additive `&` resource bounds. |
| **IIIa** | `Core.Checker.inferTypeM_sound`, `checkQType_sound`, `HeapSemantics.heap_progress`, & `heap_type_safety` | Verified executable bidirectional QTT checker and usage-aware graded heap machine proving direct progress, preservation, zero-dereference freedom, zero non-interference, and single linear cell consumption. |
| **IIIb** | `Mixin.Telescope.dependent_mixin_frame_layers_open`, `wellTypedObjIn_subst`, & `TelescopeBridge.reify_applyMixin_commutes_steps` | Open-context polymorphic mixin framing, graded factory instantiation, and the meta-to-object commuting square compiling `MixinLayer` overrides into first-class `Core.Term` transformers (`ledger_commuting_square`). |
| **IIIb** | `Mixin.PhaseModule.WhereStatic_wf`, `counterClient_representation_independence`, `client_cannot_leak_rep`, & `dynamic_mixin_heap_witness` | Translucent phase-separated signatures, parametric representation-independence (`natCounter` vs. `listCounter`), invariant-preserving `RefinedLedgerState`, and dynamic `selectDepMixin` execution on `HeapSemantics`. |
| **IV** | `FIP.SkewRig.FIPGrade.uniqueness_linearity_opposite`, `closure_lock`, & `DerivativeFIP.zipGIDesc_frame_arity` | Uniqueness (`uniq ≤ ω`) vs. linearity (`ω ≤ lin`) skew-semiring with `ω · uniq = bot` closure lock, `0`-word erased ornament invariance, and exact physical cell-width preservation for derivative zipper frames. |
| **IV** | `FIP.CreditStore.fip_total`, `Compile.hasTy_reuse_of_frame`, `OrnamentHeap.vec_repr_forget_list`, `Examples.vrev_fip_total`, & `tree_zipper_fip_total` | Mode-`0`-irrelevant reuse credits `♢_k` (`hasTy_conv`), fixed-capacity store safety & ghost-measure termination, whole-structure vector-to-list heap identity, and total zero-allocation vector reversal & arbitrary-depth tree-zipper traversal. |
| **All** | `Bridge.{graded_regularity_bridge, self_reduction_vs_isect_bridge, nbe_divergence_vs_box_consistency_bridge, functorial_adequacy_dilemma_bridge, full_stack_open_mixin_bridge}` | Semiring evaluation homomorphisms, framed polynomial canonicity transport, and five synthesis theorems connecting Parts I–III end-to-end. |

---

## Proof Hygiene & Exact Scope

- **Zero external dependencies**: Only Lean `v4.36.0` core (`Init` / `Lean`) is used in `lakefile.toml`; the `.gds` parser, elaborator, pretty-printer, checker, and heap machine contain zero `partial` definitions.
- **Strictly constructive, compile-time audited**: `DisplayedSelf.CensusCheck.auditConstructiveDeclarations` walks the transitive constant closure of all `381` headline declarations during `lake build`, rejecting `sorryAx`, custom axioms, `native_decide`, and `Classical.choice` (only Lean's standard `propext` and `Quot.sound` appear).
- **Explicit separation of resource regimes**: `Core.Grades` (`{0, 1, ω}` with `SubGrade .one .omega`) models future-linear consumption suitable for single-consumption heap tracking (`HeapSemantics`), whereas destructive in-place cell overwrite requires past-uniqueness (`uniq ≤ ω`, `ω ≰ uniq`) mechanized in `DisplayedSelf.FIP.SkewRig` and `CreditStore` (connected via the forgetful homomorphism `FIPGrade.forgetUniq_hom`).

---

## Selected References

- Michael Abbott, Thorsten Altenkirch, and Neil Ghani (2005). *Containers: Constructing Strictly Positive Types*. TCS 342(1).
- Michael Abbott, Thorsten Altenkirch, Conor McBride, and Neil Ghani (2005). *∂ for Data: Differentiating Data Structures*. Fundamenta Informaticae 65(1–2).
- Andreas Abel, Nils Anders Danielsson, and Oskar Eriksson (2023). *A Graded Modal Dependent Type Theory with a Universe and Erasure, Formalized*. PACMPL 7 (ICFP).
- Benedikt Ahrens and Peter LeFanu Lumsdaine (2019). *Displayed Categories*. LMCS 15(1).
- Robert Atkey (2018). *Syntax and Semantics of Quantitative Type Theory*. LICS 2018.
- Robert Atkey (2024). *Polynomial Time and Dependent Types*. PACMPL 8 (POPL).
- Steve Awodey, Jonas Frey, and Sam Speight (2018). *Impredicative Encodings of (Higher) Inductive Types*. LICS 2018.
- Steve Awodey, Nicola Gambino, and Kristina Sojakova (2012). *Inductive Types in Homotopy Type Theory*. LICS 2012.
- Gilad Bracha and William Cook (1990). *Mixin-Based Inheritance*. OOPSLA/ECOOP 1990.
- Chris Casinghino, Vilhelm Sjöberg, and Stephanie Weirich (2014). *Combining Proofs and Programs in a Dependently Typed Language*. POPL 2014.
- James Chapman, Pierre-Évariste Dagand, Conor McBride, and Peter Morris (2010). *The Gentle Art of Levitation*. ICFP 2010.
- Pritam Choudhury, Harley Eades III, Richard A. Eisenberg, and Stephanie Weirich (2021). *A Graded Dependent Type System with a Usage-Aware Semantics*. PACMPL 5 (POPL).
- Larry Diehl, Denis Firsov, and Aaron Stump (2018). *Generic Zero-Cost Reuse for Dependent Types*. PACMPL 2 (ICFP).
- Oskar Eriksson, Andreas Abel, and Nils Anders Danielsson (2026). *Formalizing Resource-Aware Operational Semantics for Graded Modal Type Theory*. PACMPL 10 (ICFP).
- Peng Fu and Aaron Stump (2014). *Self Types for Dependently Typed Lambda Encodings*. RTA-TLCA 2014.
- Herman Geuvers (2001). *Induction Is Not Derivable in Second Order Dependent Type Theory*. TLCA 2001.
- Michael Hedberg (1998). *A Coherence Theorem for Martin-Löf's Type Theory*. JFP 8(4).
- Jason J. Hickey (1996). *Formal Objects in Type Theory Using Very Dependent Types*. FOOL 3.
- Ralf Hinze (2000). *Generalizing Generalized Tries*. JFP 10(4).
- Gérard Huet (1997). *The Zipper*. JFP 7(5).
- Ambrus Kaposi, András Kovács, and Thorsten Altenkirch (2019). *Constructing Quotient Inductive-Inductive Types*. PACMPL 3 (POPL).
- Alexei Kopylov (2003). *Dependent Intersection: A New Way of Defining Records in Type Theory*. LICS 2003.
- Anton Lorenzen, Daan Leijen, and Wouter Swierstra (2023). *FP²: Fully in-Place Functional Programming*. PACMPL 7 (ICFP).
- Anton Lorenzen, Daan Leijen, Wouter Swierstra, and Sam Lindley (2024). *The Functional Essence of Imperative Binary Search Trees*. PLDI 2024.
- Daniel Marshall, Michael Vollmer, and Dominic Orchard (2022). *Linearity and Uniqueness: An Entente Cordiale*. ESOP 2022.
- Conor McBride (2001). *The Derivative of a Regular Type is its Type of One-Hole Contexts*. University of Durham.
- Conor McBride (2016). *I Got Plenty o' Nuttin'*. LNCS 9600.
- Eduardo Rafael (2025–2026). *Pi-Sigma-Self*, *Self Types for Better Languages*, *Graded MLTT*, and *`nat_by_j.v`*.
- Tiark Rompf and Nada Amin (2016). *Type Soundness for Dependent Object Types (DOT)*. OOPSLA 2016.
- Jonathan Sterling and Robert Harper (2021). *Logical Relations as Types: Proof-Relevant Parametricity for Program Modules*. JACM 68(6).
- Aaron Stump (2018). *From Realizability to Induction via Dependent Intersection*. APAL 169(7).
- Masako Takahashi (1995). *Parallel Reductions in λ-Calculus*. Information and Computation 118(1).
