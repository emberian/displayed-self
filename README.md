# Displayed Algebras, Self Types, and Graded Modal Mixins

**A Mechanized Audit, Impossibility Analysis, and Constructive Synthesis in Lean 4**

**Author:** Ember Arlynx

This repository contains a self-contained Lean 4 mechanization (`v4.36.0`, `autoImplicit = false`, zero external dependencies, 29,855 lines across 36 `.lean` files), paired with four standalone OCaml reproducers (`repros/`) and a companion Typst manuscript (`paper/displayed-self.typ` → `paper/displayed-self.pdf`), investigating whether a dependently typed systems language can dispense with primitive inductive schemas via Church-style *self types* and *displayed algebras* while supporting linear resource accounting, zero-cost proof erasure, and open-recursive prototype/mixin objects.

Motivated by Eduardo Rafael's design notes and prototypes (`self_types_are_great.md`, `pi-sigma-self.md` / `pi_sigma_self.ml`, `graded_mltt.md`, and functorial `box` / function-space decomposition), the development is organized into four formally connected parts bridged in `DisplayedSelf.Bridge` and verified at compile time by `DisplayedSelf.Census` (240 headline theorems, 0 `sorryAx`, 0 custom axioms, 0 `Classical.choice`):

1. **Part I — Mechanized Audit of Published Calculi (`DisplayedSelf.Audit` + `repros/`)**: Formalizes verbatim the bidirectional self-type rules, December 1 self-propagating application rule (including symmetric equality and lambda checking plus a sharpness witness), call-by-value NbE prototype `pi_sigma_self.ml`, October 12 displayed pair rule, and `graded_mltt.md`. Proves strict CBV/WHNF `HeadStep` subject-reduction failures in arbitrary contexts, unconditional `self = None` bootstrap deadlock, arbitrary-cycle NbE conversion divergence on displayed `Unit` (strictly separating `.outOfFuel` from `.unboundCoreVar`), `λ`-guarded Curry/Lawvere inconsistency, closed-surface October 12 pair clashes, and full refutation of QTT type regularity for every context grade `≠ 2`, cross-checked against four standalone OCaml reproducers (`bash repros/run_repros.sh`).
2. **Part II — Functorial Descriptions, Indexed Induction, Duality, Derivatives & Dilemma (`DisplayedSelf.Functorial`)**:
   - Constructs a predicative strictly positive universe `Desc : Type 0` over finite base codes `BaseCode`, proves the Awodey–Gambino–Sojakova equivalence between non-dependent initiality and unique displayed sections (`initiality_equiv_unique_displayed_sections`, `mu_isInitial`), constructs genuinely contraction-free catamorphic duplication (`dupMu_diag` via `splitPi`/`dupBase`/`splitSigma`), and extends the entire development to indexed strictly positive families `IDesc I` (`indexed_initiality_equiv_unique_displayed_sections`, `Sort`-polymorphic `elimIMu`, `dupIMu_diag`, `Fin`, and `Vec`).
   - Constructs Abbott–Altenkirch–Ghani M-types `Nu D` via coherent depth truncations (`nu_lambek_iso`, `nu_bisim_eq`, `unfoldNu_unique`), proving `Nu streamBoolDesc ≃ (Nat → Bool)` and the `Mu`/`Nu` countability and duplicability duality (`mu_nu_duplicability_duality`).
   - Formalizes polynomial one-hole derivatives (`derivPoly_focus_equiv`, `shapeOf_plugPoly`) and Huet zippers (`zipUp_zipDown`, `zipRebuild_zipDown`, `zipUp_zipModify_zipDown`, `zipModify_leaf`).
   - Proves finite-domain trie isomorphisms (`finTrie_iso`) alongside a sharp **two-horn impossibility dilemma**: every `Mu D` across full `Desc` retracts constructively onto `Nat`, ruling out surjections onto arbitrary infinite function spaces (`no_surjection_desc_adt_to_fun`) and showing no well-founded adaptive `QueryTree` has a left inverse or duplicates `Nat → Bool` (`QueryTree.no_section`, `no_boundedQuery_dup`); conversely, no list-enumerable type (without requiring `DecidableEq`) — and in particular no finite `evalBase A` — admits a Peano `(zero, succ)` structure (`no_peano_of_list_enumerable`, `no_peano_in_finDom`).
3. **Part IIIa — Unified Graded Dependent Core `λ_GDS` (`DisplayedSelf.Core`)**: Synthesizes a minimal 31-constructor two-mode Quantitative Type Theory (`{0, 1, ω}`) with a countable cumulative universe hierarchy (`U₀ : U₁ : U₂ : ⋯`), primitive strictly positive polynomial initial algebras `box P` with open-variable dependent displayed-algebra induction (`indBox` / `allPoly` / `liftAllPoly`, deriving `boolTy := box polyBool`, `natTy := box polyNat`, `ifBool`, and `foldBox`), zero-cost Kopylov–Stump dependent intersections `ι(x : A), B(x)` (including equality-refined `SelfTrueBool` and universe-polymorphic Stump `IndCNat` induction with open zero/successor β-laws), and an opaque lax partiality modality `Comp A` with guarded open recursion `fixComp`. Proves:
   - Church–Rosser confluence (`conv_confluence`), QTT substitution (`qtt_substitution`), type regularity (`qtt_type_regularity`), subject reduction with exact linear conservation (`subject_reduction_and_linear_conservation`), unboxed `0`-graded `Σ` erasure & operational simulation (`erasure_soundness`, `zero_sigma_unboxed_erasure`), and kernel reflection (`EvalCheck`).
   - Constructive logical consistency (`logical_consistency`), operational and definitional closed canonicity (`closed_unit_canonicity_steps`, `closed_eq_reflection`, `closed_box_canonicity_unique`, `closed_bool_canonicity_steps`, `closed_nat_canonicity_steps`, `closed_nat_eq_iff`), non-surjectivity onto arbitrary infinite function spaces (`no_surjection_closed_box_to_fun`), and universal linear non-contraction / non-weakening / parametricity across all universe levels (`universal_linear_metatheory_summary`, `universal_linear_id_apply`).
   - Progress, stuck-freedom, observable closed WHNF evaluation, actual divergence in `Comp Empty`, no polymorphic `Comp` escape, and constancy of polynomial observers (`Safety`).
   - Linear Church numeral collapse with a sharp witness separating `box polyNat` from linear Church numerals, linear swap and `S₂` binary pair classification, and definitional arity-indexed large elimination `nary` / `naryTy` (`Parametricity`).
   - A verified executable bidirectional QTT typechecker (`Checker`: `inferTypeM_sound`, `checkQType_sound`, 12 positive `rfl` reflected witnesses, and 5 negative resource/intersection rejection witnesses).
   - A Choudhury / Abel–Danielsson usage-aware graded heap machine (`HeapSemantics`: `heap_simulates_step`, `heap_adequacy`, `heap_preservation`, `heap_no_zero_deref`, `zero_heap_noninterference`, `single_pointer_consumption`, and concrete linear/erased heap traces).
4. **Part IIIb — Graded Dependent Mixins `λ_GMix` & Cross-Part Synthesis (`DisplayedSelf.Mixin` + `DisplayedSelf.Bridge`)**: Mechanizes graded dependent object telescopes (`Tele`, `WfTele`), an associative mixin monoid (`composeMixin_assoc`), multi-layer transitive obligation-cone framing (`dependent_mixin_frame_layers`, `eraseObj_frame_layers`), first-class unboxed `Σ`-reification (`wellTypedObj_reifies_to_sigma`, `erase_toPair_unboxed`), a unified 7-field linear stateful Bracha–Cook open-recursive ledger and symmetric two-way mutual dispatch suite (`OpenSuite`: `callSuiteMethod_typed`, `ledger_entry_steps`, `mutual_override_dispatch`, `mutual_override_erasure`, `stale_override_rejected`), and five cross-part synthesis theorems plus field-level canonicity transport (`DisplayedSelf.Bridge`).

---

## Quick Start & Reproduction

### Prerequisites

- **Lean 4** (`leanprover/lean4:v4.36.0`, managed automatically via [`elan`](https://github.com/leanprover/elan) and `lean-toolchain`)
- **OCaml** (`ocaml`, optional, to run the four standalone `pi_sigma_self.ml` counterexample scripts)
- **Typst** (`typst`, optional, to recompile the companion paper from `paper/displayed-self.typ`)

### Commands

```bash
# 1. Build the full Lean 4 library and compile-time axiom census (240 headline theorems)
lake build

# 2. Run the end-to-end verification summary executable
lake exe displayed-self

# 3. Run all four standalone OCaml reproducers against unmodified pi_sigma_self.ml
bash repros/run_repros.sh

# 4. Compile the companion paper from Typst source
typst compile paper/displayed-self.typ paper/displayed-self.pdf
```

Individual parts can be built independently:

```bash
lake build DisplayedSelf.Audit
lake build DisplayedSelf.Functorial
lake build DisplayedSelf.Core
lake build DisplayedSelf.Mixin
lake build DisplayedSelf.Bridge
```

---

## Repository Layout

```text
displayed-self/
├── lean-toolchain                        # Lean v4.36.0
├── lakefile.toml                         # Zero external dependencies; autoImplicit = false
├── DisplayedSelf.lean                    # Top-level library entry point
├── Main.lean                             # Executable verification runner (`lake exe displayed-self`)
├── DisplayedSelf/
│   ├── CensusCheck.lean                  # Compile-time kernel axiom auditor (rejects sorryAx, custom axioms, Classical.choice)
│   ├── Census.lean                       # Compile-time audit over 240 headline theorems across Parts I–III + Bridge
│   ├── Audit.lean                        # Part I umbrella & summary
│   ├── Audit/
│   │   ├── SelfTypesAreGreat.lean        # Bidirectional self types, contextual CBV HeadStep failures, Dec 1 propApp & confluence
│   │   ├── PiSigmaSelf.lean              # Fuel-indexed model of pi_sigma_self.ml, deadlock, NbE cycles, Curry paradox & Oct 12 pair rule
│   │   └── GradedMLTT.lean               # Codomain multiplicity leak & exact-grade refutation of type regularity
│   ├── Functorial.lean                   # Part II umbrella & summary
│   ├── Functorial/
│   │   ├── Desc.lean                     # Strictly positive Desc : Type 0 over BaseCode, AGS initiality ≃ displayed sections, dupMu
│   │   ├── IDesc.lean                    # Indexed descriptions IDesc I, indexed initiality ≃ displayed sections, elimIMu, Fin & Vec
│   │   ├── Dilemma.lean                  # Finite tries over BaseCode, full-Desc countability, adaptive QueryTree & Horn B pigeonhole
│   │   ├── Coind.lean                    # Constructive M-types Nu D, container bisimulation extensionality & Mu/Nu duality
│   │   └── Derivative.lean               # Formal polynomial derivatives derivPoly_focus_equiv & Huet zipper navigation/edit laws
│   ├── Core.lean                         # Part IIIa umbrella & summary
│   ├── Core/
│   │   ├── Grades.lean                   # {0, 1, ω} QTT resource rig, strict linear SubGrade & usage vectors
│   │   ├── Syntax.lean                   # Minimal 31-constructor de Bruijn λ_GDS syntax (U_l, indBox/allPoly, isect, Comp), RTerm & erase
│   │   ├── Reduction.lean                # Small-step Step, fixComp-opaque ParRed, complete development & Church–Rosser confluence
│   │   ├── Typing.lean                   # Mode-indexed QTT judgment HasQTypeM, cumulativity & canonical inversions
│   │   ├── Weakening.lean                # Structural weakening & grade/usage preservation
│   │   ├── Metatheory.lean               # Substitution, type regularity & conversion-invariant typing
│   │   ├── Preservation.lean             # Subject reduction with exact linear conservation & fixComp confinement
│   │   ├── Erasure.lean                  # Zero-grade absence, unboxed 0-Σ erasure & RTerm operational simulation
│   │   ├── EvalCheck.lean                # Kernel reflection checkers & derived foldBox / ifBool over box P
│   │   ├── DependentIsect.lean           # Equality-refined SelfTrueBool & universe-polymorphic Stump IndCNat induction
│   │   ├── FunctorialBox.lean            # Linear catamorphic duplication dupBox, Mu adequacy, open indBox & 0 ≠ 1 large elimination
│   │   ├── LogicalRel.lean               # Cumulative operational reducibility InterpLayer over l : Nat (0 Classical.choice)
│   │   ├── Consistency.lean              # Fundamental lemma, logical consistency, closed canonicity & universal linear metatheory
│   │   ├── Checker.lean                  # Verified executable bidirectional QTT typechecker (12 positive + 5 negative rfl witnesses)
│   │   ├── HeapSemantics.lean            # Usage-aware graded heap machine: preservation, zero non-interference & single linear consumption
│   │   ├── Safety.lean                   # Progress, type safety, observable WHNF, Comp Empty divergence & polynomial observer constancy
│   │   └── Parametricity.lean            # Linear Church collapse, swap & S₂ pair classification, and definitional Nary large elimination
│   ├── Mixin.lean                        # Part IIIb umbrella & summary
│   ├── Mixin/
│   │   ├── Telescope.lean                # Graded dependent object telescopes, mixin monoid, multi-layer framing & unboxed Σ-reification
│   │   └── OpenSuite.lean                # Linear stateful Bracha–Cook open-recursive ledger & symmetric 2-way mutual dispatch suite
│   └── Bridge.lean                       # Cross-part field canonicity transport & five synthesis bridges connecting Parts I–III
├── repros/
│   ├── pi_sigma_self.ml                  # Unmodified reference OCaml prototype (gist 22b1082094e7bfcd09c605db41c79f34)
│   ├── typer_skolem.ml                   # Shared skolemized typer harness for reproducers
│   ├── repro_deadlock.ml                 # Reproduces self = None bootstrap deadlock on @(x) -> Type : Type
│   ├── repro_inconsistency.ml            # Reproduces 3-node & λ-guarded Curry/Lawvere inhabitations of False
│   ├── repro_divergence.ml               # Reproduces NbE Stack_overflow checking id on displayed Unit
│   ├── repro_oct12_pair.ml               # Reproduces closed-surface acceptance & sub-self type clash of Oct 12 pair rule
│   └── run_repros.sh                     # Automated runner for all four OCaml reproducers
└── paper/
    ├── displayed-self.typ                # Companion Typst manuscript
    ├── displayed-self.pdf                # Compiled PDF paper
    └── refs.bib                          # BibTeX bibliography
```

---

## Headline Mechanized Results

| Part | Lean 4 Module & Declaration | Mechanized Result |
| :--- | :--- | :--- |
| **I (§2.1)** | `DisplayedSelf.Audit.SelfTypesAreGreat.subject_reduction_fails_selfLet_in_context` | Closed well-typed `self-let` term steps under strict CBV/WHNF `HeadStep` to a reduct untypable in any context, at any classifier, and under any self-witness. |
| **I (§2.1)** | `DisplayedSelf.Audit.SelfTypesAreGreat.subject_reduction_fails_propagating_app_headStep` | Dec 1 `propApp` term checks cleanly (with symmetric `idTySym` and `lamTy`), while raw and annotated `HeadStep` β-reducts fail modulo `DefEq` confluence (sharpness witness: `dec1RawReduct_checks_at_selfRef_self`). |
| **I (§2.1)** | `DisplayedSelf.Audit.SelfTypesAreGreat.skolem_self_blocks_internal_unfold` | Under `check-to-self` + `self-form`, standalone `self(x) -> x.@` binds `x` to a neutral skolem rather than a self type, blocking `x.@`. |
| **I (§2.2)** | `DisplayedSelf.Audit.PiSigmaSelf.bootstrap_deadlock_checkNone_unconditional` | Passing `self = None` in `Typer.check` unconditionally prevents any surface term (even using `T_with_self`) from elaborating `CoreTerm.self` or constructing `V_self` (`repro_deadlock.ml`). |
| **I (§2.2)** | `DisplayedSelf.Audit.PiSigmaSelf.false_inhabited_skolem` & `curry_paradox_lambda_guarded_stable` | Under the `pi-sigma-self.md` skolem rule, `False` is inhabited both by `@(x) => x.@` and by a `λ`-guarded Curry retraction whose value is fuel-stable (`repro_inconsistency.ml`). |
| **I (§2.2)** | `DisplayedSelf.Audit.PiSigmaSelf.displayed_unit_nbe_diverges_for_all_fuel` & `equalState_self_diverges_of_domain_cycle` | Displayed `Unit` checks (`fuel = 30`), yet `equal` returns `.error .outOfFuel` (distinct from `.unboundCoreVar`) for all fuel on any finite Π-domain self-cycle (`repro_divergence.ml`). |
| **I (§2.2)** | `DisplayedSelf.Audit.PiSigmaSelf.oct12_pair_rule_breaks_self_invariant` & `oct12_closed_surface_accepted` | Oct 12 displayed pair rule accepts closed surface syntax in `ctx0` while passing sub-self `p.1 : Fiber(p.0)` against `Fiber(true)`, clashing at all fuel ≥ 2 (`repro_oct12_pair.ml`). |
| **I (§2.3)** | `DisplayedSelf.Audit.GradedMLTT.pi_codomain_grade_leak`, `formation_grade_exact`, & `regularity_refuted_of_grade_ne_two` | `0`-graded Π-application leaks codomain usage `H = 1 + 1` into `B{a := z}`, refuting type regularity against any classifier for every context grade `≠ 2`. |
| **II (§3.1)** | `DisplayedSelf.Functorial.Desc.initiality_equiv_unique_displayed_sections` & `dupMu_diag` | Non-dependent initiality is constructively equivalent (`Equiv`) to unique displayed sections over total-space lifting (`mu_isInitial`); every `Mu D` admits contraction-free duplication (`dupMu_diag` via `splitPi`/`dupBase`/`splitSigma`). |
| **II (§3.1)** | `DisplayedSelf.Functorial.IDesc.indexed_initiality_equiv_unique_displayed_sections`, `dupIMu_diag`, & `vcons_vhead_vtail` | Indexed strictly positive families `IDesc I` satisfy indexed initiality `≃` unique displayed sections, `Sort`-polymorphic elimination (`elimIMu`), fiberwise duplication, and `Fin`/`Vec` laws. |
| **II (§3.2)** | `DisplayedSelf.Functorial.Dilemma.finTrie_iso`, `no_surjection_desc_adt_to_fun`, `QueryTree.no_section`, & `no_peano_of_list_enumerable` | Finite-domain functions tabulate into tries (`finTrie_iso`); conversely, every `Mu D` retracts constructively onto `Nat` (missing infinite function spaces), no adaptive `QueryTree` has a section (`no_boundedQuery_dup`), and no list-covered domain admits `HasPeano`. |
| **II (§3.3)** | `DisplayedSelf.Functorial.Coind.nu_bisim_eq`, `unfoldNu_unique`, & `mu_nu_duplicability_duality` | Constructive M-types `Nu D` satisfy Lambek's isomorphism (`nu_lambek_iso`), container bisimulation extensionality, and finality, with `Nu streamBoolDesc ≃ (Nat → Bool)` witnessing `μ`/`ν` duplicability duality. |
| **II (§3.3)** | `DisplayedSelf.Functorial.Derivative.derivPoly_focus_equiv`, `zipUp_zipDown`, & `zipUp_zipModify_zipDown` | Universe-polymorphic formal polynomial derivatives `(∂P(X) × X) ≃ FocusedLayer P X`, shape preservation (`shapeOf_plugPoly`), and Huet zipper navigation/edit laws. |
| **III (§4.1)** | `DisplayedSelf.Core.conv_confluence`, `qtt_type_regularity`, `subject_reduction_and_linear_conservation`, & `erasure_soundness` | Church–Rosser confluence, zero-grade type regularity, subject reduction with exact linear conservation across all 31 term formers and countable `U_l`, and unboxed `0`-`Σ` runtime erasure simulation. |
| **III (§4.2)** | `DisplayedSelf.Core.DependentIsect.trueEvidence_typed`, `stump_isect_induction`, `FunctorialBox.internal_displayed_induction_open`, & `direct_indBox_zero_ne_one` | Equality-refined zero-cost `SelfTrueBool`, universe-polymorphic Stump `IndCNat` induction with open β-laws, primitive open-variable `indBox` induction (with derived `foldBox_typed`), linear `dupBox`, and `0 ≠ 1` large elimination. |
| **III (§4.3)** | `DisplayedSelf.Core.Consistency.logical_consistency`, `closed_box_canonicity_unique`, `closed_nat_eq_iff`, & `universal_linear_metatheory_summary` | Cumulative `Nat`-indexed Tait–Girard reducibility proving `Empty` uninhabitability, closed operational/unique canonicity (`Unit`, `Eq`, `box P`, `Bool`, `Nat`), non-surjectivity onto `X → Y`, and universal linearity across all `U_l`. |
| **III (§4.4)** | `DisplayedSelf.Core.Safety.progress`, `type_safety`, `omegaComp_typed_and_diverges`, & `comp_observer_constant` | Two-mode progress and stuck-freedom, pure closed observable evaluation, actual divergence in `Comp Empty`, no polymorphic `Comp` escape (`comp_no_escape`), and constancy of polynomial observers. |
| **III (§4.5)** | `DisplayedSelf.Core.Parametricity.linear_church_numeral_collapse`, `linear_pair_combinators_s2`, & `naryApply` | Sharp linear Church numeral collapse separating `box polyNat` from linear Church numerals (`box_vs_linear_church_separation`), linear swap & `S₂` pair classification, and definitional `nary` large elimination. |
| **III (§4.6)** | `DisplayedSelf.Core.Checker.inferTypeM_sound`, `checkQType_sound`, `reflected_dupBox_polyNat`, & `reject_linear_duplication` | Sound executable bidirectional QTT typechecker discharging 12 positive typing witnesses and 5 negative resource/intersection rejection witnesses by kernel `rfl`. |
| **III (§4.7)** | `DisplayedSelf.Core.HeapSemantics.heap_preservation`, `heap_no_zero_deref`, `zero_heap_noninterference`, & `single_pointer_consumption` | Usage-aware graded heap machine proving substitution adequacy, type/usage preservation, zero-dereference freedom, zero-cell non-interference, and exact single consumption of linear heap cells. |
| **III (§5)** | `DisplayedSelf.Mixin.Telescope.composeMixin_assoc`, `dependent_mixin_frame_layers`, `wellTypedObj_reifies_to_sigma`, & `OpenSuite.mutual_override_dispatch` | Associative mixin monoid, multi-layer cone framing, unboxed `Σ`-reification (`erase_toPair_unboxed`), 7-field linear stateful ledger (`ledger_entry_steps`), symmetric two-way mutual dispatch (`mutual_override_erasure`), and stale-override rejection. |
| **All** | `DisplayedSelf.Bridge.{graded_regularity_bridge, self_reduction_vs_isect_bridge, nbe_divergence_vs_box_consistency_bridge, functorial_adequacy_dilemma_bridge, full_stack_open_mixin_bridge}` | Field-level canonicity transport (`framed_box_field_canonicity`, `selfTrue_field_base`, `ledger_init_after_hook`) and five formal synthesis bridges connecting Parts I–III end-to-end. |

---

## Proof Hygiene & Scope Boundaries

- **Zero external dependencies**: Only Lean `v4.36.0` core (`Init` / `Lean`) is used.
- **Strictly constructive, zero `sorry`, zero custom axioms**: `DisplayedSelf.CensusCheck.auditConstructiveDeclarations` inspects the transitive constant closure of all 240 headline theorems at compile time, rejecting `sorryAx`, custom axioms, `native_decide`, and `Classical.choice` across the entire formalization (only standard Lean `propext` and `Quot.sound` appear).
- **Explicit scope boundaries**:
  - `DisplayedSelf.Core` establishes Church–Rosser confluence, progress/type safety, WHNF `box P`, constructive logical consistency, closed operational/definitional canonicity, and universal linear resource safety — not strong normalization of open parallel reduction.
  - `box P` inside `DisplayedSelf.Core.Term` hosts finitary non-indexed polynomial descriptions (`PolyDesc`), while indexed strictly positive families (`IDesc I`), coinductive M-types (`Nu D`), and polynomial derivatives/zippers (`derivPoly`) are formalized in Part II (`DisplayedSelf.Functorial`).
  - `DisplayedSelf.Core.Checker` proves soundness (`checkQType_sound`, `inferTypeM_sound`) of executable bidirectional QTT checking with respect to declarative `HasQTypeM`, not completeness.

---

## Selected References

- Michael Abbott, Thorsten Altenkirch, and Neil Ghani (2005). *Containers: Constructing Strictly Positive Types*. TCS 342(1).
- Michael Abbott, Thorsten Altenkirch, Conor McBride, and Neil Ghani (2005). *∂ for Data: Differentiating Data Structures*. Fundamenta Informaticae 65(1–2).
- Andreas Abel and Nils Anders Danielsson (2026). *On Recursion in Graded Modal Type Theory*. Preprint.
- Andreas Abel, Nils Anders Danielsson, and Oskar Eriksson (2023). *A Graded Modal Dependent Type Theory with a Universe and Erasure, Formalized*. PACMPL 7 (ICFP).
- Benedikt Ahrens and Peter LeFanu Lumsdaine (2019). *Displayed Categories*. LMCS 15(1).
- Robert Atkey (2018). *Syntax and Semantics of Quantitative Type Theory*. LICS 2018.
- Steve Awodey, Nicola Gambino, and Kristina Sojakova (2012). *Inductive Types in Homotopy Type Theory*. LICS 2012.
- Gilad Bracha and William Cook (1990). *Mixin-Based Inheritance*. OOPSLA/ECOOP 1990.
- Chris Casinghino, Vilhelm Sjöberg, and Stephanie Weirich (2014). *Combining Proofs and Programs in a Dependently Typed Language*. POPL 2014.
- James Chapman, Pierre-Évariste Dagand, Conor McBride, and Peter Morris (2010). *The Gentle Art of Levitation*. ICFP 2010.
- Pritam Choudhury, Harley Eades III, Richard A. Eisenberg, and Stephanie Weirich (2021). *A Graded Dependent Type System with a Usage-Aware Semantics*. PACMPL 5 (POPL).
- Peng Fu and Aaron Stump (2014). *Self Types for Dependently Typed Lambda Encodings*. RTA-TLCA 2014.
- Herman Geuvers (2001). *Induction Is Not Derivable in Second Order Dependent Type Theory*. TLCA 2001.
- Jason J. Hickey (1996). *Formal Objects in Type Theory Using Very Dependent Types*. FOOL 3.
- Ralf Hinze (2000). *Generalizing Generalized Tries*. JFP 10(4).
- Gérard Huet (1997). *The Zipper*. JFP 7(5).
- Christopher Jenkins, Andrew Marmaduke, and Aaron Stump (2022). *Simulating Large Eliminations in Cedille*. TYPES 2021 (LIPIcs 239).
- Ambrus Kaposi, András Kovács, and Thorsten Altenkirch (2019). *Constructing Quotient Inductive-Inductive Types*. PACMPL 3 (POPL).
- Alexei Kopylov (2003). *Dependent Intersection: A New Way of Defining Records in Type Theory*. LICS 2003.
- Conor McBride (2001). *The Derivative of a Regular Type is its Type of One-Hole Contexts*. University of Durham.
- Conor McBride (2016). *I Got Plenty o' Nuttin'*. LNCS 9600.
- Eugenio Moggi (1991). *Notions of Computation and Monads*. Information and Computation 93(1).
- Eduardo Rafael (2025–2026). *Pi-Sigma-Self*, *Self Types for Better Languages*, and *Graded MLTT*.
- Aaron Stump (2018). *From Realizability to Induction via Dependent Intersection*. APAL 169(7).
- Masako Takahashi (1995). *Parallel Reductions in λ-Calculus*. Information and Computation 118(1).
