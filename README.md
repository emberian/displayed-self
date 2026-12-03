# Displayed Algebras, Self Types, and Graded Modal Mixins

Can a dependently typed systems language drop primitive `inductive` declarations in favor of *self types* and *displayed algebras*, while also tracking linear and unique resources, erasing compile-time proofs, reusing constructor cells in place, and supporting open-recursive mixin objects?

This repository works through both halves of that question in Lean 4 (`v4.36.0`), alongside a small `.gds` surface language and standalone OCaml and Rocq reproducers.

---

## What Is in Here

### 1. Where unpolarized encodings break (`DisplayedSelf/Audit/`, `repros/`)

A line of recent language designs (`self_types_are_great.md`, `pi_sigma_self.ml`, `graded_mltt.md`) tries to get dependent induction and cheap data duplication from a single unpolarized space of functions and intrinsic Church-style self types. Formalizing the rules and the OCaml NbE prototype as written turns up four concrete failure modes:

- **Subject reduction**: In bidirectional self-type checking (`SelfTypesAreGreat.lean`), self-binding and self-propagating application record local equations in the context that are not preserved by $\beta$-reduction, even under weak-head call-by-value steps modulo confluent conversion.
- **Bootstrapping vs. consistency**: In `pi_sigma_self.ml` (`PiSigmaSelf.lean`), clearing the self witness in `check` (`self = None`) prevents any closed surface term from ever constructing a first self type (`repro_deadlock.ml`). Restoring the skolem rule from the specification makes `False` inhabitable both directly and via a $\lambda$-guarded Curry retraction (`repro_inconsistency.ml`).
- **Conversion divergence on positive data**: Checking the identity function on the prototype's own displayed-algebra encoding of `Unit` sends NbE conversion into a cycle through the motive domain, exhausting every fuel bound (`repro_divergence.ml`). A separate October 12 rule for displayed pairs passes a sub-self projection at the wrong fiber type (`repro_oct12_pair.ml`).
- **Multiplicity leaks in single-judgment grading**: In `graded_mltt.md` (`GradedMLTT.lean`), decoupling a $\Pi$-type's codomain grade from the grade of the function type lets a $0$-graded type application leak runtime occurrences into the substituted codomain, breaking type regularity at every context grade other than $2$.

`Audit/NatByJ.lean` (paired with `repros/nat_by_j.v`) examines a sound relative that avoids self types altogether: an impredicative retract encoding of `Nat` using Hedberg's theorem so that only the `J` rule is needed (no `FunExt`, no Axiom `K`). The retract and its propositional induction principle go through over a proof-relevant identity type, with clear trade-offs: the encoding requires impredicativity (`Nat : Prop` in default Rocq, where consistent `ProofIrrelevance` identifies `zero` and `succ zero`, or `-impredicative-set` when lifted to `Set`), open successor reduction blocks on an $O(n^2)$ decidable-equality normalizer, higher-order inductives hit undecidability of function equality, and Church numerals collapse to $0$ and $1$ under linear typing.

### 2. Polarity between positive data and function spaces (`DisplayedSelf/Functorial/`)

Why not decompose function spaces into algebraic data types—say via $(A + B) \to C \cong (A \to C) \times (B \to C)$—so that functions inherit the catamorphic duplication of positive data?

- **What strictly positive descriptions give (`Desc.lean`, `IDesc.lean`)**: For strictly positive codes (both plain `Desc` and indexed `IDesc I`), non-dependent initiality is equivalent to the existence of unique displayed-algebra sections (Awodey–Gambino–Sojakova), giving dependent elimination into every universe and a fold-defined diagonal (`dupMu`, `dupIMu`) without contracting recursive payloads.
- **Finitary induction-induction (`IndInd.lean`)**: Contexts, substitutions, types and terms of a small intrinsic dependent calculus are mutually indexed. Following Kaposi–Kovács–Lafont, the syntax is annotated raw syntax (a strictly positive indexed description) with well-formedness predicates in `Prop`. Its eliminator reaches every sort, computes by `rfl`, and is the unique section of each displayed algebra; for any algebra of the signature, initiality is equivalent to unique displayed sections. The standard model, with `BaseCode` as the object universe, gives semantic β by `rfl` and consistency. The syntax imposes no equations, so it has no conversion: a function returned by `app` has a formally substituted type and cannot be applied again.
- **Where function spaces separate (`Dilemma.lean`, `Coind.lean`)**: Over *finite* domains, functions tabulate into generalized tries (`finTrie_iso`). Over infinite domains they do not: every initial algebra `Mu D` is countable and admits no surjection onto `Nat → Bool`, no well-founded adaptive query tree has a section or duplicates `Nat → Bool`, and no list-enumerable domain can host Peano arithmetic. Terminal coalgebras (`Nu D`, M-types) sit on the opposite side of the duality: `Nu streamBoolDesc ≃ (Nat → Bool)` absorbs infinite streams, while losing catamorphic duplication.
- **Induction-recursion and Tarski universes (`IndRec.lean`)**: A Church-style Tarski signature that gives `El` no clauses has models with `El` empty, and a $\Pi$-closed universe containing its own code has no empty code (Hurkens's paradox). Dybjer–Setzer codes satisfy the same initiality/displayed-section equivalence; displaying the inductive sort over its decoding builds the initial algebra as indexed trees (as `IDesc.IMu` families when the codes are finite). This yields $\Sigma$/$\Pi$-closed Tarski universes stratified by Lean universe level, each containing a code for the previous one.
- **One-hole contexts (`Derivative.lean`)**: Formal derivatives $\partial P$ of polynomial functors classify one-hole contexts (`(∂P(X) × X) ≃ FocusedLayer P X`) and Huet zippers—machinery that reappears operationally in `DisplayedSelf/FIP/` as the frame layout for in-place traversal.

### 3. A polarized quantitative core, $\lambda_{\mathrm{GDS}}$ (`DisplayedSelf/Core/`)

Separating contemplative $0$-mode type formation from $1$-mode resource tracking over $\{0, 1, \omega\}$—and internalizing parameterized initial algebras (`box`), coinductive M-types (`nuBox`), Forded indexed families (`ibox`), extrinsic dependent intersections (`isect`), and lax partiality (`Comp` / `fixComp`) across cumulative universes `U_l`—puts the pieces together cleanly:

- **Metatheory and open normalization (`Grades`, `Syntax`, `Reduction`, `Typing`, `Metatheory`, `Preservation`, `Erasure`, `OpenNorm/`)**: Confluence of `fixComp`-opaque parallel reduction, covariant `SubType` cumulativity, substitution, $0$-mode type regularity, subject reduction with linear conservation, rejection of linear capture inside `fixComp`, unboxed $0$-erasure, and a Kripke reducibility relation proving open-term weak normalization (`open_normalization`), decidability of `ParRed`-conversion on well-typed terms (`decidable_conv_wellTyped`), and head normalization (`Standardization.lean`).
- **Consistency, safety, parametricity, and polarized data (`LogicalRel`, `Consistency`, `Safety`, `Parametricity`, `PolarizedData`)**: Operational reducibility across `U_l` establishes consistency, closed canonicity, two-mode progress, `Comp` isolation, collapse of linear Church numerals vs. `box`, $S_2$ linear pair classification, arity-indexed `nary`, functorial duplicability lifting `(A ⊸ A ⊗ A) →_ω ListBox A ⊸ ListBox A ⊗ ListBox A`, parameterized `Fin` (`fin_zero_empty`) and `Vec` (`vuncons`), `StreamNu A`, and linear non-duplicability of polymorphic lists and padded streams.
- **Zero-cost linear refinements (`DependentIsect`, `Refinement`)**: Because `isectIntro` shares a single linear usage vector $\gamma$ across both branches, `Refined A P := ι(x : A), Σ(_ :^0 P x), A` refines $1$-graded linear values with `erase = id` by `rfl` (`VecRefined A n` at any `A :^0 U_l`, plus `VecBool` `appL2appV_unconditional` and `vuncons_typed` with proof obligations discharged internally via `indBox`).
- **Sound and complete bidirectional checker & graded heap machine (`Checker`, `CheckerComplete`, `OpenErasure`, `HeapSemantics`)**: Bidirectional QTT synthesis and checking (`inferTypeM_sound`, `checkQType_sound`, `inferTypeM_complete'`, `checkQType_complete'`), paired with the open-context `Eq U₀ Bool (Bool →_ω Bool)` term whose source `ParRed` normalizes while its erasure reduces to $\Omega$ (`OpenErasure.omegaTerm_wellTyped`, isolating why `isectIntro` erasure checking tracks `RNormalizingIsect`); plus a usage-aware heap machine tracking $1 \mapsto 0$ cell consumption, progress, preservation, and $0$-cell non-interference.

### 4. Dependent telescopes, phase distinction, and mixins (`DisplayedSelf/Mixin/`, `DisplayedSelf/Bridge.lean`)

- **Open-context telescopes and framing (`Telescope.lean`, `OpenSuite.lean`)**: Stratified object telescopes (`WellTypedObjIn`) in open contexts, associative mixin composition, obligation-cone framing (overriding a method leaves proofs whose dependency cones are disjoint untouched), unboxed $\Sigma$-reification, and Bracha–Cook open-recursive `Comp` method suites with linear state custody and mutual self-dispatch.
- **Telescope-to-term compilation (`TelescopeBridge.lean`)**: Compiles cone-closed `MixinLayer` overrides into first-class $\lambda_{\mathrm{GDS}}$ functions `T.toSigma ⊸ T.toSigma` commuting with object reification (`reify_applyMixin_commutes_steps`).
- **Translucent modules and representation independence (`PhaseModule.lean`)**: Non-destructive `0`-mode projection `projStatic` out of linear existentials, Sterling–Harper `WhereStatic` manifest types and `forgetManifest`, parametric client representation-independence (`counterClient` produces identical results on `Nat`-backed and `ListBool`-backed counters, and cannot leak the carrier type), invariant-preserving `RefinedLedgerState`, and runtime mixin selection (`selectDepMixin`) traced on `HeapSemantics`.

### 5. In-place reuse over indexed data (`DisplayedSelf/FIP/`)

"Zero-cost reuse" means two different things in the literature: *ornamental* reuse (a vector and a list share one runtime representation because indices and proofs erase) and *in-place* reuse (destroying a uniquely owned `k`-word constructor cell yields a `k`-word slot for the next constructor). `DisplayedSelf/FIP/` connects them:

- **Uniqueness vs. linearity (`SkewRig.lean`, `Closure.lean`)**: In `Core.Grades`, $\omega$ flows into $1$ (`SubGrade .one .omega`—a shared value may be consumed once), which is sound for linear accounting but unsound if $1$ licenses destructive overwrite (`aliasing_corrupts_naive_linear_overwrite`). `FIPGrade` splits `uniq` (`uniq ≤ ω`, freeze) from `lin` (`ω ≤ lin`, read-once), with skew-associative scaling and closure lock `ω · uniq = bot` barring many-shot closures from capturing unique cells.
- **Graded indexed descriptions and derivative width (`GIDesc.lean`, `DerivativeFIP.lean`, `OrnamentHeap.lean`)**: Fields at grade $0$ (indices, Fordism equations, invariants) contribute $0$ words to `runtimeArity`, so $0$-ornaments preserve constructor cell widths and heap layouts (`vec_repr_forget_list`). Differentiating any branch at a recursive child removes $1$ child pointer and adds $1$ parent pointer (`(m + r - 1) + 1 = m + r`), so every zipper frame has the exact word width of the constructor it suspends (`zipGIDesc_frame_arity`).
- **Reuse-credit machine (`CreditStore.lean`, `Compile.lean`, `Conversion.lean`, `Examples.lean`)**: An ANF calculus with Atkey-style mode-$0$-irrelevant reuse credits $\diamondsuit_k$ over a fixed-capacity store (`|S'| = |S|`), proving progress, preservation, cell/word conservation, ghost-measure termination (`fip_total`), and two zero-allocation recursive programs: in-place vector reversal (`vrev_fip_total`) and arbitrary-depth tree-zipper descent/ascent (`tree_zipper_fip_total`, retyping `Node` cells in place as `NodeL` frames via `frame_arity`).

---

## Building and Running

Requires Lean `v4.36.0` (installed automatically via [`elan`](https://github.com/leanprover/elan) from `lean-toolchain`; `lakefile.toml` has no external dependencies). OCaml (`ocaml`) and Rocq (`coqc`) are optional for the standalone scripts in `repros/`.

```bash
# Build library and CLI
lake build

# Print structured summary of theorems across all parts
lake exe displayed-self

# Typecheck, evaluate, erase, and heap-trace .gds programs
lake exe displayed-self check examples/zero_cost_vec.gds
lake exe displayed-self eval  examples/polarized_list.gds
lake exe displayed-self eval  examples/phase_mixin.gds
lake exe displayed-self erase examples/self_true.gds
lake exe displayed-self heap  examples/heap_linear.gds

# Example of a rejected linear program (prints per-binder usage diagnostic)
lake exe displayed-self check examples/ill_linear_dup.gds

# Run the four standalone OCaml reproducers on unmodified pi_sigma_self.ml
bash repros/run_repros.sh
```

To build a single directory while reading or editing:

```bash
lake build DisplayedSelf.Audit
lake build DisplayedSelf.Functorial
lake build DisplayedSelf.Core
lake build DisplayedSelf.Mixin
lake build DisplayedSelf.FIP
lake build DisplayedSelf.Surface
```

### A Taste of `.gds`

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

Running `lake exe displayed-self erase` on `Refined` or `VecBool` definitions shows the erased untyped term (`RTerm`) after `0`-graded proofs, indices, and intersection wrappers disappear (`v2l`, `l2v`, and `.val` erase to `λ x. x`). Running `lake exe displayed-self heap` steps the program on `Core.HeapSemantics` and prints cell allocations and $1 \mapsto 0$ linear consumptions.

---

## Directory Guide

```text
displayed-self/
├── DisplayedSelf.lean             # Top-level library imports
├── Main.lean                      # CLI entry point (summary, check, eval, erase, heap)
├── stdlib/prelude.gds             # Standard prelude (Refined, VecBool, OpenObj, DepMixin)
├── examples/                      # Sample .gds programs (including negative linearity tests)
├── repros/                        # Standalone pi_sigma_self.ml OCaml reproducers & nat_by_j.v
├── paper/                         # Manuscript sources and bibliography
└── DisplayedSelf/
    ├── Audit/                     # SelfTypesAreGreat, PiSigmaSelf, GradedMLTT, NatByJ
    ├── Functorial/                # Desc, IDesc, IndRec, IndInd, Dilemma, Coind, Derivative
    ├── Core/                      # λ_GDS: Grades, Syntax, Reduction, Typing, Metatheory,
    │   │                          #   Preservation, Erasure, OpenErasure, EvalCheck,
    │   │                          #   DependentIsect, FunctorialBox, PolarizedData,
    │   │                          #   LogicalRel, Consistency, Safety, Parametricity,
    │   │                          #   Refinement, Checker, CheckerComplete, HeapSemantics
    │   └── OpenNorm/              # Kripke open normalization, decidable Conv & standardization
    ├── Mixin/                     # Telescope, OpenSuite, PhaseModule, TelescopeBridge
    ├── FIP/                       # SkewRig, GIDesc, DerivativeFIP, CreditStore, Compile,
    │                              #   Conversion, Closure, OrnamentHeap, Examples
    ├── Surface/                   # .gds Syntax, Parser, Elaborate, Pretty
    ├── Bridge.lean                # Cross-part homomorphisms and transport lemmas
    └── Census.lean                # Compile-time axiom check (#print axioms equivalents)
```

---

## References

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
