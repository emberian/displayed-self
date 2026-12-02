// Displayed Algebras, Self Types, and Graded Modal Mixins
// A Mechanized Audit, Impossibility Analysis, and Constructive Synthesis in Lean 4

#set document(
  title: "Displayed Algebras, Self Types, and Graded Modal Mixins: A Mechanized Audit, Impossibility Analysis, and Constructive Synthesis in Lean 4",
  author: "Ember Arlynx",
)

#set page(
  paper: "us-letter",
  margin: (top: 0.88in, bottom: 0.92in, left: 0.92in, right: 0.92in),
  numbering: "1",
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 8.5pt, fill: luma(95))
      #grid(
        columns: (1fr, auto),
        align: (left, right),
        smallcaps[Displayed Algebras, Self Types, and Graded Modal Mixins],
        [Ember Arlynx],
      )
      #v(-4pt)
      #line(length: 100%, stroke: 0.4pt + luma(190))
    ]
  },
)

#set text(
  font: ("New Computer Modern", "Libertinus Serif", "Times New Roman"),
  size: 10pt,
  lang: "en",
)

#set par(
  justify: true,
  leading: 0.56em,
  spacing: 0.8em,
)

#set heading(numbering: "1.1")

#show heading.where(level: 1): it => block(above: 1.35em, below: 0.6em, sticky: true)[
  #set text(size: 12.2pt, weight: "bold")
  #it
]

#show heading.where(level: 2): it => block(above: 1.05em, below: 0.45em, sticky: true)[
  #set text(size: 10.5pt, weight: "bold")
  #it
]

#show heading.where(level: 3): it => block(above: 0.8em, below: 0.35em, sticky: true)[
  #set text(size: 9.9pt, weight: "bold", style: "italic")
  #it
]

#show raw.where(block: false): set text(
  font: ("Menlo", "Monaco", "Courier New"),
  size: 8.3pt,
  fill: rgb("#162a45"),
)

#show raw.where(block: true): it => block(
  width: 100%,
  fill: rgb("#f8f9fb"),
  stroke: (left: 2pt + rgb("#4a607a"), top: 0.4pt + luma(220), right: 0.4pt + luma(220), bottom: 0.4pt + luma(220)),
  inset: (x: 8pt, y: 6pt),
  radius: (right: 2.5pt),
  breakable: true,
)[
  #set text(font: ("Menlo", "Monaco", "Courier New"), size: 7.9pt, fill: rgb("#111827"))
  #set par(leading: 0.48em, justify: false)
  #it
]

// Normalize BibTeX LaTeX escapes in bibliography titles
#show "\\lambda": $lambda$
#show "\\partial": $partial$
#show regex("\\\\texttt\\{([^}]+)\\}"): it => raw(it.text.slice(8, -1))

// Math helpers for side-attached grades and modes on relations
#let gcol(q) = math.attach(math.colon, tr: q)
#let gturn(m) = math.attach(math.tack, tr: m)
#let eqbeta = math.attach(math.eq, br: math.beta)

// Theorem / Lemma / Counterexample boxes
#let envbox(kind, title, leanref: none, accent: rgb("#2c5282"), bg: rgb("#f7fafc"), body) = block(
  width: 100%,
  fill: bg,
  stroke: (left: 2.4pt + accent, top: 0.4pt + luma(215), right: 0.4pt + luma(215), bottom: 0.4pt + luma(215)),
  inset: (x: 9pt, y: 6.5pt),
  radius: (right: 2.5pt),
  above: 0.8em,
  below: 0.8em,
  breakable: true,
)[
  #set par(justify: false)
  #block(sticky: true, below: 3pt)[
    #set par(justify: false, leading: 0.45em)
    *#kind*#if title != none [ (#title)].
    #if leanref != none [
      #linebreak()
      #text(size: 7.4pt, fill: luma(85))[Mechanized in Lean 4: #raw(leanref)]
    ]
  ]
  #body
]

#let thm(title, leanref: none, body) = envbox(
  "Theorem", title, leanref: leanref,
  accent: rgb("#1e4e8c"), bg: rgb("#f6f9fd"), body
)

#let lem(title, leanref: none, body) = envbox(
  "Lemma", title, leanref: leanref,
  accent: rgb("#2b6cb0"), bg: rgb("#f8fafd"), body
)

#let counterex(title, leanref: none, body) = envbox(
  "Counterexample", title, leanref: leanref,
  accent: rgb("#9b2c2c"), bg: rgb("#fff8f8"), body
)

// Exact-width inference rule helper
#let infrule(label, premises, conclusion) = box(inset: (x: 2.5pt, y: 2pt))[
  #grid(
    columns: (auto, auto),
    column-gutter: 4.5pt,
    align: (center + horizon, left + horizon),
    table(
      columns: auto,
      align: center,
      inset: (x: 3.2pt, y: 2.8pt),
      stroke: (_, y) => if y == 0 { (bottom: 0.55pt + black) } else { none },
      premises,
      conclusion,
    ),
    text(size: 7.6pt, fill: luma(65))[#label],
  )
]

// Compact module + theorem formatter for traceability table
#let declcell(modname, ..decls) = {
  set par(justify: false, leading: 0.42em)
  show raw.where(block: false): set text(size: 6.5pt)
  stack(
    dir: ttb,
    spacing: 2pt,
    text(fill: luma(85), raw(modname)),
    ..decls.pos().map(d => text(fill: rgb("#162a45"), raw(d))),
  )
}

// Symbols for design-space feature matrix
#let yes  = text(fill: rgb("#1b6535"), weight: "bold")[✓]
#let no   = text(fill: rgb("#9b2c2c"), weight: "bold")[✗]
#let part = text(fill: rgb("#8a5a00"), weight: "bold")[◐]

// Title Block
#align(center)[
  #v(0.08in)
  #text(size: 15.2pt, weight: "bold")[
    Displayed Algebras, Self Types, and Graded Modal Mixins
  ]
  #v(3pt)
  #text(size: 11.1pt, fill: luma(55))[
    A Mechanized Audit, Impossibility Analysis, and Constructive Synthesis in Lean 4
  ]
  #v(9pt)
  #text(size: 10.6pt, weight: "semibold")[Ember Arlynx]
  #v(2pt)
  #text(size: 8.8pt, fill: luma(85))[
    December 2026 #h(6pt) · #h(6pt) #link("https://github.com/emberian/displayed-self")[`github.com/emberian/displayed-self`]
  ]
  #v(8pt)
]

#block(
  width: 100%,
  inset: (x: 15pt, y: 8.5pt),
  fill: luma(249),
  stroke: 0.5pt + luma(215),
  radius: 3pt,
)[
  #set text(size: 9.05pt)
  #align(center)[*Abstract*]
  #v(3pt)
  Can a dependently typed systems language dispense with primitive inductive schemas via Church-style _self types_ and _displayed algebras_ while simultaneously supporting linear resource accounting, zero-cost proof erasure, and open-recursive prototype/mixin objects? Recent design notes and prototypes by Eduardo Rafael investigate this question through bidirectional self types (`self_types_are_great.md`, `pi-sigma-self`), displayed-algebra induction, a single-judgment Graded MLTT (`graded_mltt.md`), and a functorial data sub-universe intended to decompose function spaces into algebraic data types (ADTs) so positive values become contraction-free duplicable.

  We present a self-contained Lean 4 mechanization (29,855 lines across 36 modules on Lean `v4.36.0`, zero external dependencies, 240 compile-time certified constructive headline theorems) paired with four standalone OCaml reproducers that evaluates every link of this program and constructs a sound alternative. *Part I* (`DisplayedSelf.Audit`) formalizes the published calculi verbatim and proves exact failures of call-by-value subject reduction (in arbitrary contexts and under December 1 self-propagating application modulo full conversion), standalone unfolding, unconditional bootstrap deadlock under `self = None`, logical consistency even under syntactic $lambda$-guardedness, universal normalization-by-evaluation (NbE) divergence on displayed `Unit`, sub-self typing breakdown in the October 12 displayed pair rule, and refutation of type regularity in `graded_mltt.md` for every context grade $!= 2$. *Part II* (`DisplayedSelf.Functorial`) formalizes strictly positive descriptions (`Desc`) and indexed families (`IDesc`), proves the Awodey–Gambino–Sojakova equivalence between initiality and unique displayed sections, constructs contraction-free catamorphic duplication (`dupMu` / `dupIMu`), formalizes Abbott–Altenkirch–Ghani M-types (`Nu`) and polynomial one-hole derivatives/zippers (`derivPoly`), and proves a sharp *two-horn impossibility dilemma* refuting global function-space-to-ADT decomposition. *Part III* (`DisplayedSelf.Core`, `DisplayedSelf.Mixin`, `DisplayedSelf.Bridge`) synthesizes a minimal 31-constructor graded dependent calculus $lambda_"GDS"$ and open-recursive mixin layer $lambda_"GMix"$—combining two-mode Quantitative Type Theory (`{0, 1, ω}`), countable cumulative universes `U_l`, primitive open-variable displayed induction (`indBox`), zero-cost Kopylov–Stump dependent intersections, and an opaque lax partiality modality `Comp A`—establishing confluence, subject reduction, unboxed erasure, logical consistency, closed canonicity, progress and `Comp` isolation, linear parametricity and arity-indexed large elimination (`nary`), a sound executable bidirectional checker (`Checker`), a usage-aware graded heap machine (`HeapSemantics`), and cone-framed linear stateful Bracha–Cook mixins (`OpenSuite`).
]

#v(4pt)

= Introduction

Modern intensional proof assistants—Rocq, Agda, and Lean—rest on two distinct pillars: a core dependent $Pi$/$Sigma$/universe calculus and a kernel schema generator for _strictly positive inductive families_ @coquand1990inductively. Because Geuvers proved that dependent induction is not derivable in second-order or impredicative polymorphic dependent type theory @geuvers2001induction, language designers either internalize strictly positive data codes in the kernel @chapman2010levitation @abbott2005containers or, following Kopylov @kopylov2003dependent and Fu and Stump's Cedille @fu2014self @stump2018cedille, adopt an _extrinsic Curry-style_ type theory enriched with _self types_ ($iota x : A. thin B(x)$) over untyped erasure.

In a sequence of design documents and prototypes @rafael2025pisigmaself @rafael2026selftypes @rafael2026graded, Eduardo Rafael explores whether self types, displayed categories @ahrens2019displayed, quantitative grading, and functorial descriptions can instead be unified inside an _intrinsic Church-style_ bidirectional language capable of hosting open-recursive, resource-aware systems software. Four architectural intuitions animate that program:
+ *Deferred neutral self-resolution*: Keep self-referential fixpoints from unfolding eagerly during bidirectional checking by pushing neutral variables equipped with self-equations (`a : A, a == S`) into the context @rafael2026selftypes.
+ *Induction via displayed algebras*: Formulate dependent elimination on self-encoded packages as sections of _displayed algebras_ over a base signature @rafael2025pisigmaself @kaposi2019qiits.
+ *Graded multiplicity accounting*: Track variable consumption via semiring grades inside terms and types so compile-time proofs (`0`) coexist with linear runtime values (`1`) @rafael2026graded.
+ *Functorial `box` and function-space decomposition*: Isolate a strictly positive functorial universe closed under initial algebras (`box`) whose values duplicate catamorphically without contraction, and attempt to decompose function spaces $A -> B$ into ADTs via exponentiation laws (`(A + B) -> C ≅ (A -> C) × (B -> C)`) so functions inherit linear duplicability.

Each of these intuitions touches a real mathematical phenomenon: generalized tries do tabulate functions over _finite_ sums and products @hinze2000tries; strictly positive initial algebras do admit contraction-free catamorphic diagonals; displayed-algebra sections do characterize initiality and dependent induction @awodey2012inductive @kaposi2019qiits; and separating contemplative (`0`) type formation from linear (`1`) custody and partial recursion is indeed the right discipline for dependent mixins. Yet combining them directly inside an unguarded Church-style calculus—without separating pure conversion from general `fix`, without strict positivity on self-referential types, and without isolating `0`-graded type formation from runtime multiplicities—triggers structural failures at every boundary.

== Contributions and Paper Roadmap

Every definition, counterexample, impossibility theorem, semantic construction, and operational machine in this paper is mechanized in Lean 4 (`v4.36.0`, `autoImplicit = false`, zero external dependencies) and verified at compile time by an environment-level axiom auditor (`DisplayedSelf.Census`, certifying all 240 headline theorems with zero `sorryAx`, zero custom axioms, and zero `Classical.choice`):

- *Part I — Mechanized Audit of Published Calculi (§2, `DisplayedSelf.Audit` + `repros/`)*: We formalize verbatim the bidirectional self-type rules and December 1 self-propagating application rule (`SelfTypesAreGreat.lean`), the OCaml NbE prototype and skolem/October 12 pair rules (`PiSigmaSelf.lean`, cross-checked against four standalone OCaml scripts `repros/*.ml`), and the graded calculus of `graded_mltt.md` (`GradedMLTT.lean`), proving exact failures of subject reduction, internal unfolding, bootstrap inhabitation, consistency, NbE termination, sub-self typing, and type regularity.
- *Part II — Functorial Descriptions, Indexed Induction, Duality, Derivatives, and the Function-Space Dilemma (§3, `DisplayedSelf.Functorial`)*: We construct predicative strictly positive universes `Desc` and `IDesc I`, prove the Awodey–Gambino–Sojakova equivalence between non-dependent initiality and unique displayed sections in both non-indexed and indexed settings, construct genuinely contraction-free `dupMu`/`dupIMu`, formalize constructive M-types (`Nu D`) with `Mu`/`Nu` duplicability duality (`Coind.lean`) and formal polynomial derivatives with Huet zippers (`Derivative.lean`), and establish a constructive *two-horn dilemma* (`Dilemma.lean`) pairing full-`Desc` countability and well-founded adaptive `QueryTree` non-duplicability against a decidability-free finite-domain Peano obstruction.
- *Part IIIa — Unified Graded Dependent Core $lambda_"GDS"$ (§4, `DisplayedSelf.Core`)*: We design a minimal 31-constructor calculus unifying two-mode Quantitative Type Theory (`{0, 1, ω}`) @mcbride2016rig @atkey2018qtt @abel2023graded, countable cumulative universes `U_l`, primitive strictly positive `box P` with open-variable displayed-algebra induction `indBox` (deriving `Bool`, `Nat`, `ifBool`, and `foldBox`), shared-budget 0-step-erased Kopylov–Stump dependent intersections $iota(x : A), B(x)$ (including Stump's `IndCNat`), and an opaque lax partiality modality `Comp A` @moggi1991notions @casinghino2014combining. Beyond confluence, substitution, type regularity, subject reduction, unboxed erasure, logical consistency, closed canonicity, and universal linearity, we prove progress/type safety and `Comp` non-interference (`Safety.lean`), linear Church numeral collapse, $S_2$ pair classification, and Jenkins–Marmaduke–Stump @jenkins2021large arity-indexed `nary` large elimination (`Parametricity.lean`), a sound executable bidirectional QTT typechecker (`Checker.lean`), and a Choudhury/Abel–Danielsson @choudhury2021grad @abel2026recursion usage-aware graded heap machine (`HeapSemantics.lean`).
- *Part IIIb — Graded Dependent Mixins $lambda_"GMix"$ and End-to-End Synthesis (§5, `DisplayedSelf.Mixin` + `DisplayedSelf.Bridge`)*: Over $lambda_"GDS"$, we mechanize stratified dependent object telescopes (`Telescope.lean`) forming an associative mixin monoid with multi-layer transitive obligation-cone framing and unboxed $Sigma$-reification, build a unified 7-field linear stateful Bracha–Cook @bracha1990mixin open-recursive ledger and symmetric two-way mutual dispatch suite (`OpenSuite.lean`), and link all four parts through five formal synthesis bridges and field-level canonicity transport (`Bridge.lean`).

= Part I: Mechanized Audit of Published Self-Type and Graded Calculi <sec-audit>

We audit the three calculi of @rafael2026selftypes, @rafael2025pisigmaself, and @rafael2026graded by encoding their published inference rules and OCaml elaboration logic faithfully, proving both positive typing derivations (confirming that intended terms check before reduction or unfolding) and refutation theorems pinpointing the exact invariants that fail.

== Bidirectional Self Types (`self_types_are_great.md`) and Self-Propagating Application

In `SYSTEM: Bidirectional Self Types` @rafael2026selftypes, standard synthesis $Gamma tack M => A$ and checking $Gamma tack M <= A$ are accompanied by _self-carrying_ judgments $Gamma bar.v S tack M => A$ and $Gamma bar.v S tack M <= A$, where $S$ records the subject term whose self-type is being inhabited. Four rules govern self-binding, local `self-let`, and the December 1 _self-propagating application_ extension (`propApp`):

#align(center)[
  #stack(
    dir: ttb,
    spacing: 5pt,
    grid(
      columns: (auto, auto),
      column-gutter: 16pt,
      infrule([`check-to-self`],
        $Gamma, a : A bar.v a tack M <= A$,
        $Gamma tack M <= A$),
      infrule([`self-form`],
        $Gamma tack A <= "Type" quad Gamma, a : A tack B <= "Type"$,
        $Gamma bar.v A tack "self"(a) -> B => "Type"$),
    ),
    infrule([`self-let`],
      $Gamma, a : A bar.v S tack K => B quad Gamma, a : A, S == K bar.v a tack N <= A$,
      $Gamma bar.v S tack (a = N; K) => B{a := N}$),
    infrule([`propApp`],
      $Gamma, a : A bar.v S tack M(a) <= B(a) quad Gamma, a : A, S == M(a) bar.v a tack N <= A$,
      $Gamma bar.v S tack M(N) <= B(N)$),
  )
]

In Curry-style Cedille @fu2014self, self-introduction is erased prior to reduction, so operational $beta$-steps never place an unannotated `fix` term in synthesis head position. In a Church-style operational semantics, by contrast, `self-let` and `propApp` validate `M.@` or `fix` only while `a` remains a neutral variable in $Gamma$ carrying a contextual equation (`S == K` or `S == M(a)`). A single strict call-by-value `HeadStep` replaces `a` by `N = fix(...)`, erasing both the neutral variable and its contextual equation.

#counterex([Contextual Subject Reduction Fails for `self-let`], leanref: "Audit.SelfTypesAreGreat.subject_reduction_fails_selfLet_in_context")[
  Let $"selfLetTerm" := (a = ("fix"(\_) => "Type"); "self"(u) -> a."@")$. In *every* context $Gamma$, $"Check" thin Gamma thin "selfLetTerm" thin "Type"$ holds: `self-let` binds $a : "self"(\_) -> "Type"$, allowing $a."@"$ to synthesize $"Type"$ via `Infer.unfold`, while $"fix"(\_) => "Type"$ checks against $"self"(\_) -> "Type"$. Yet one strict call-by-value `HeadStep` reduces $"selfLetTerm"$ to $"selfLetReduct" := "self"(u) -> ("fix"(\_) => "Type")."@"$, where $"fix"(\_) => "Type"$ sits in synthesis position under `unfold` and fails checking at *every* classifier $T$ and *every* self witness $S$:
  $ forall Gamma, thin "Check" thin Gamma thin "selfLetTerm" thin "Type" quad and quad "HeadStep" thin "selfLetTerm" thin "selfLetReduct" \
    and quad (forall T, thin not "Check" thin Gamma thin "selfLetReduct" thin T) quad and quad (forall S thin T, thin not "CheckSelf" thin Gamma thin S thin "selfLetReduct" thin T). $
]

The December 1 `propApp` extension attempts to eliminate explicit `self-let` by propagating equations into application arguments, paired with a type-annotating $beta$-rule $((lambda(a : A) => K)(N) ~> K{a := (N : A)})$ intended to restore synthesizability after reduction. Even when the December 1 judgment is enriched with symmetric equality formation (`InferDec1.idTySym`) and lambda checking (`CheckSelfDec1.lamTy`), subject reduction still fails for both raw and annotated `HeadStep` reducts modulo unrestricted $(beta + "fix" + "letSelf" + "annot")$ definitional equality `DefEq`:

#thm([Subject Reduction Fails for Self-Propagating Application], leanref: "Audit.SelfTypesAreGreat.subject_reduction_fails_propagating_app_headStep")[
  In context $"dec1Ctx" = ["Unit" : "Type"]$ with self $S = "Unit"$, let
  $ "dec1AppTerm" := (lambda("unit" : "Unit") => "self"(u) -> ("unit" == u))("fix"(u) => "refl"()). $
  Prior to $beta$-reduction, `propApp` introduces $a : "Unit"$ and equation $"Unit" == M(a) thin eqbeta thin "self"(u) -> (a == u)$, letting $"fix"(u) => "refl"()$ convert `Unit` into a self type and check cleanly. After one `HeadStep`:
  + The unannotated reduct `dec1RawReduct` fails `CheckDec1` and fails `CheckSelfDec1` for every variable self `var v` (`dec1RawReduct_untypable_var_self`), with sharpness witness `dec1RawReduct_checks_at_selfRef_self` showing why the failure is specifically tied to the neutral-variable self discipline.
  + The annotated reduct `dec1AnnotReduct` fails `CheckDec1` and fails `CheckSelfDec1` for *every* self term $S$, because checking `fix(u) => refl()` against `Unit` in an equation-free context (`eqs = []`) requires equating the rigid variable `Unit` with `self(u) -> B`.
]

To refute typing on the annotated reduct modulo arbitrary `DefEq` chains, we project `DefEq` over empty equation lists onto joinability of annotation-erased terms (`eraseAnnot : Term -> Term`, commuting with de Bruijn shifting and substitution) under annotation-free parallel reduction `ParRedStar`. Takahashi's complete development operator @takahashi1995parallel simultaneously contracts $beta$, `fix`-unfold, and `letSelf` redexes and satisfies the triangle lemma, yielding `ParRedStar.confluence`. Because `.var i` and `.selfTy B` preserve their outer head constructors across `ParRedStar`, they have no common reduct (`not_defEq_var_selfTy`). In addition, `skolem_self_blocks_internal_unfold` documents a dual typing gap: checking standalone `self(x) -> x.@` against `Type` via `check-to-self` and `self-form` binds `x` to a neutral skolem rather than a self type, blocking `x.@` inside its own body.

== `pi-sigma-self` (`pi_sigma_self.ml`) and the October 12 Displayed Pair Rule

The OCaml prototype `pi_sigma_self.ml` and companion note `pi-sigma-self.md` @rafael2025pisigmaself combine dependent functions (`forall`), dependent pairs (`exists`), self types (`@(x) -> B`, `@(x) => body`, `m.@`), `Type : Type`, and an untyped call-by-value NbE conversion checker `Core.equal`. In `DisplayedSelf.Audit.PiSigmaSelf`, we formalize the full elaborator, closure evaluator, state-threading NbE equality checker `equalState`, and bidirectional `Typer` in a fuel-indexed `Except TyError` model that strictly separates `.outOfFuel` from `.unboundCoreVar`, cross-validated by four standalone OCaml scripts (`repros/repro_{deadlock,inconsistency,divergence,oct12_pair}.ml`). Four distinct failures arise:

#thm([Bootstrap Deadlock, $lambda$-Guarded Inconsistency, NbE Divergence, & Pair Clashes], leanref: "Audit.PiSigmaSelf")[
  + *Unconditional Bootstrap Deadlock (`bootstrap_deadlock_checkNone_unconditional`)*: In unmodified `pi_sigma_self.ml`, `Typer.check` invokes `check_with_self ctx term expected None`, whereas the `T_self` branch aborts with `missingSelf` whenever `self = None`. By mutual induction over `ValNoSelf`, `EnvNoSelf`, and `ClosNoSelf`, *no* surface term—even using `T_with_self`—in standard context `ctx0` can ever elaborate `CoreTerm.self` or evaluate to `Value.self` at any fuel bound (`repro_deadlock.ml`).
  + *Inhabitation of `False`, Direct and $lambda$-Guarded (`false_inhabited_skolem`, `curry_paradox_lambda_guarded`, `curry_paradox_lambda_guarded_stable`)*: Under the skolem rule of `pi-sigma-self.md` (which introduces `sk : T` with `self = Some (V_var sk)`), `False := ∀ (C : Type), C` is inhabited both by the 3-node loop `let loop : (@(_) -> False) = (@(x) => x.@) in loop.@` and by a syntactically $lambda$-guarded Curry/Lawvere retraction (`IsLambdaGuarded curryParadoxTerm = true`) whose elaborated core term and value remain fuel-stable (`repro_inconsistency.ml`).
  + *Universal NbE Divergence on Displayed `Unit` (`displayed_unit_pkg_checks`, `equalState_self_diverges_of_domain_cycle`, `displayed_unit_nbe_diverges_for_all_fuel`)*: The displayed-category `Unit` package
    $ "PkgTy" &= "@"(P) -> ["Unit" : "Type", thin "unit" : "Unit"], \
      P : "PkgTy" &= "@"(P) => ["@"(u) -> (K : P."@".0 -> "Type") -> K(P."@".1) -> K(u), \
      &#h(3.6em) "@"(\_) => (K => r => r)] $
    elaborates cleanly at `fuel = 30`, and `Unit := P.@.0` evaluates to `.ok vUnit`. Yet for *every* finite $Pi$-domain self-cycle—and in particular for `vUnit`—`equal` exhausts fuel (`equal k id0 vUnit vUnit = .error .outOfFuel`, disjoint from `.unboundCoreVar`), so checking `(x : Unit) => x : (x : Unit) -> Unit` returns `.error .outOfFuel` for every `k : Nat` (`repro_divergence.ml` deterministically raises `Stack_overflow`).
  + *October 12 Displayed Pair Rule Breakdown (`oct12_pair_rule_breaks_self_invariant`, `oct12_equalState_exact`, `oct12_closed_surface_accepted`)*: Checking `T_pair (M, N)` against `[x : A, B(x)]` with `self = Some S` passes sub-self `S.1` when checking `N` against `B(eval M)`. From closed surface syntax in `ctx0`, `[true, @(u) -> Type]` is accepted against `[b : Bool, Fiber b]` even though the neutral sub-self `p.1 : Fiber(p.0)` clashes with expected `Fiber(true) = Type` (`equalState (k + 2) id ... = .ok (false, id)` for all `k`, verified in `repro_oct12_pair.ml`).
]

Proving universal divergence across all `k : Nat` in a state-threading elaborator requires showing that larger fuel never changes earlier fresh-variable identifiers. We separate the proof into two invariants: `equalState_self_diverges_of_domain_cycle` establishes by strong induction on `k` generalizing `id0` that any `vSelf` whose $Pi$-domain evaluates back to itself peels two $Pi$-binders in an exact 3-fuel recurrence ($k + 7 |-> k + 4$), while joint fuel monotonicity (`FuelMono`) shows that because the prefix package elaborates deterministically at `fuel = 30`, any arbitrary fuel `k` either runs out of fuel earlier or reaches the exact state entering the diverging equality check.

== Naive Graded MLTT (`graded_mltt.md`) and Codomain Multiplicity Leaks

Rafael's `graded_mltt.md` @rafael2026graded tracks multiplicities inside a single judgment $Gamma tack M : A$ over grade terms $G, H ::= 0 | 1 | G + H | G * H$. Its $Pi$-formation and application rules read:

#align(center)[
  #stack(
    dir: ttb,
    spacing: 5pt,
    infrule([`piForm`],
      $Gamma tack A : "Type" quad Delta tack G : "Grade" quad Phi, a : A thin \$ thin H tack B : "Type"$,
      $Gamma + Delta + Phi tack Pi(a : A thin \$ thin G) -> B : "Type"$),
    infrule([`appElim`],
      $Gamma tack M : Pi(a : A thin \$ thin G) -> B quad Delta tack N : A$,
      $Gamma + (Delta * G) tack M(N) : B{a := N}$),
  )
]

Because `piForm` lets the codomain $B$ consume $a$ at an arbitrary type-level grade $H$ decoupled from the runtime binder grade $G$, while `appElim` scales the argument context $Delta$ only by $G$, applying a `0`-graded function leaks unbounded occurrences of $N$ into its result type $B\{a := N\}$.

#thm([Codomain Multiplicity Leak & Exact-Grade Regularity Refutation], leanref: "Audit.GradedMLTT.regularity_refuted_of_grade_ne_two")[
  In context $"ctx0" = [z : "Type" thin \$ thin 0]$, let $B := Pi(b : a thin \$ thin 0) -> Pi(c : a thin \$ thin 0) -> "Type"$ (consuming $a$ at grade $H = 1 + 1$), $M := lambda(a : "Type" thin \$ thin 0) => lambda(b : a thin \$ thin 0) => lambda(c : a thin \$ thin 0) => "Type"$, and $"resTy" := B\{a := z\}$. Then:
  + $"HasType" thin "ctx0" thin (M(z)) thin "resTy"$ holds with `z` at context grade `0` (`pi_codomain_grade_leak`).
  + By exact formation-grade accounting (`formation_grade_exact`), any derivation $"HasType" thin "ctxT" thin "resTy" thin T$ for *any* classifier $T$ forces `z` to have semiring grade `2`.
  + Consequently, type regularity fails for every context grade $!= 2$ (`regularity_refuted_of_grade_ne_two`, `regularity_refuted_any_type`)—refuting both bounded regularity ($"ctxT" <= "ctx0"$) and QTT $0$-scaled regularity ($"ctx0" * 0$).
]

As McBride @mcbride2016rig and Atkey @atkey2018qtt showed, sound quantitative type formation must occur in a contemplative `0`-mode so substituting $N$ into $B$ scales $N$'s usage by `0` (or carry a separate codomain usage annotation @abel2023graded). Section 4.1 bridges this audit directly to our two-mode QTT core.

= Part II: Functorial Descriptions, Indexed Induction, Duality, Derivatives, and the Function-Space Dilemma <sec-functorial>

We now examine the deeper semantic program behind Part I: (1) characterizing dependent induction via displayed algebras on strictly positive descriptions and indexed families, (2) determining precisely when function spaces decompose into linearly duplicable ADTs, and (3) mapping the coinductive (`Nu`) and differential (`derivPoly`) geometry of the same functor universe. All five modules of `DisplayedSelf.Functorial` are strictly constructive (zero `Classical.choice`).

== Strictly Positive Descriptions (`Desc`), Indexed Families (`IDesc`), and Displayed Algebras

In `DisplayedSelf.Functorial.Desc`, we build a predicative universe `Desc : Type 0` of strictly positive endofunctor codes over finite base codes `BaseCode` (`void`, `unit`, `bool`, `prod`, `sum`), closed under constants (`const A`), nested already-formed initial algebras (`ind E`), the recursive slot (`recVar`), binary products and sums (`prod`, `sum`), and finite-index dependent sums and products (`sigma A B`, `pi A B`) @chapman2010levitation. Via an Abbott–Altenkirch–Ghani container translation @abbott2005containers into Martin-Löf `W`-types, every `D : Desc` yields a small initial algebra `Mu D : Type 0` satisfying Lambek's isomorphism (`Mu.out_mk`, `Mu.mk_out`) and `Sort`-polymorphic dependent elimination `elimMu` (`elimMu_beta` via Hedberg UIP).

To test the displayed-category characterization of induction @ahrens2019displayed @awodey2012inductive @kaposi2019qiits rigorously—without conflating it with definitional currying—we formalize general endofunctors `Endofunctor.{u}`, `FAlgebra F`, `IsInitial alg` (unique non-dependent fold out of `alg` into every algebra in `Type u`), and `DisplayedAlgebra` / `DisplayedSection` over the canonical total-space lifting $Sigma(x : A), P(x)$. We also extend the entire framework in `DisplayedSelf.Functorial.IDesc` to indexed strictly positive families `IDesc I` (`IFam I := I -> IDesc I`, `IMu F : I -> Type 0`, with `totalSpaceLifting` and `Sort`-polymorphic `elimIMu`), instantiating both `Fin` (`finIMu_zero_empty`) and `Vec` (`vcons_vhead_vtail`).

#thm([Awodey–Gambino–Sojakova Initiality $tilde.equiv$ Unique Displayed Sections], leanref: "Functorial.Desc & Functorial.IDesc")[
  + *Non-Indexed Equivalence (`initiality_equiv_unique_displayed_sections`, `mu_isInitial`)*: For every `F : Endofunctor.{u}` and `alg : FAlgebra F`, non-dependent initiality `IsInitial alg` is constructively equivalent (`Equiv`) to the existence of a unique displayed section over `alg`'s total-space lifting for every displayed algebra (`initiality_implies_displayed_sections`, `displayed_sections_imply_initiality`). Every small `Mu D` is initial (`mu_isInitial`) and supports large elimination into arbitrary `Type v` (`mu_has_displayed_sections`, `mu_initial_unique`, `natMu_zero_ne_succ`, `trueMu_ne_falseMu`).
  + *Indexed Equivalence (`indexed_initiality_equiv_unique_displayed_sections`, `imu_isInitial`, `imu_section_unique`)*: For every indexed functor `H : IndexedFunctor.{u} I` and algebra `alg : Algebra H`, indexed initiality is constructively equivalent to unique displayed sections over `totalSpaceLifting`, with `IMu F` initial and supporting `Sort`-polymorphic elimination (`elimIMu`, `finIMu_zero_empty`, `vcons_vhead_vtail`).
]

Whereas `displayed_section_equiv_induction` is merely definitional currying packaging between `InductionPrinciple` and `DisplayedAlgebra`, `initiality_equiv_unique_displayed_sections` and its indexed counterpart carry genuine mathematical content: given only non-dependent initiality, one forms the total-space algebra $Sigma(x : A), P(x)$, obtains a mediating morphism $h : A -> Sigma(x : A), P(x)$, and proves $pi_1 compose h = "id"_A$ by uniqueness of the algebra endomorphism on $A$. This also clarifies why displayed algebras are not a shortcut around strict positivity: obtaining unique sections into `Type v` (for `0 ≠ 1`) still requires strictly positive initiality with large elimination.

Where strictly positive descriptions *do* shine is contraction-free structural duplication. Both `Desc.dupMu` and `IDesc.dupIMu` fold an algebra layer into a pair without contracting any recursive variable, closure, or base value: finite strict products `.pi A B` tabulate each index once via `splitPi`, and base constants/dependent pairs split linearly via `dupBase` and `splitSigma`:

#thm([Contraction-Free Catamorphic Duplication on `Mu D` and `IMu F`], leanref: "Functorial.Desc.dupMu_diag & Functorial.IDesc.dupIMu_diag")[
  Every `D : Desc` and every indexed family `F : IFam I` admit contraction-free catamorphic diagonals satisfying $forall x, thin "dupMu" thin D thin x = (x, x)$ and $forall i thin x, thin "dupIMu" thin F thin x = (x, x)$. By contrast, an affine single-invocation consumer of a function `Bool ⊸ Bool` cannot duplicate arbitrary boolean functions (`function_space_not_linearly_duplicable`).
]

Note the exact reconciliation of multiplicities: an unrestricted function `f : evalBase A -> Mu D` can be tabulated into a trie via `toTrie` by evaluating `f` on all $|"evalBase" thin A|$ finite inputs ($omega$-graded consumption of `f`), after which the resulting stored trie `Mu (trieDesc A D)` duplicates linearly via `dupMu`; a strictly linear single-invocation function `Bool ⊸ Bool`, by contrast, cannot even be tabulated.

== The Two-Horn Function-Space Dilemma

Can one go further and decompose *all* function spaces inside a functorial universe into ADTs via exponentiation identities (`0 -> X ≅ 1`, `1 -> X ≅ X`, `(A + B) -> X ≅ (A -> X) × (B -> X)`, `(A × B) -> X ≅ A -> B -> X`)? In `DisplayedSelf.Functorial.Dilemma`—unified directly over `Desc.BaseCode` without duplicate domain grammars—we prove both where this succeeds (`finTrie_iso`: Hinze's generalized tries @hinze2000tries giving `Equiv (evalBase A -> Mu D) (Mu (trieDesc A D))` and `dupFinDomFunc_diag`) and an inescapable two-horn impossibility theorem once infinite domains such as `Nat` enter the language.

#block(breakable: false)[#thm([The Functorial Function-Space Dilemma — Horns A & B], leanref: "Functorial.Dilemma")[
  Let `PolyDesc` be the finitary polynomial fragment of `Desc` (`void`, `unit`, `recVar`, `sum`, `prod`, covering `Empty`, `Unit`, `Bool`, `Nat`, lists, and trees).
  + *Horn A — Infinite Domains Permitted*:
    - *Full-`Desc` cardinality obstruction (`descMu_enumerable`, `no_surjection_desc_adt_to_fun`, `no_iso_desc_adt_to_nat_bool`, `no_iso_poly_adt_to_nat_bool`)*: Every `Mu D` across the *entire* `Desc` universe retracts constructively onto `Nat`. By Cantor diagonalization (`cantor_nat_bool`), no `Mu D` surjects onto `X -> Y` whenever `X` receives an injection from `Nat` and `Y` has two distinct elements—in particular, $forall D : "Desc", thin not "Nonempty" thin ("Equiv" thin ("Mu" thin D) thin ("Nat" -> "Bool"))$.
    - *Adaptive query obstruction (`QueryTree.free_coordinate`, `QueryTree.no_section`, `no_boundedQuery_dup`, `no_oneQuery_dup`)*: Let `QueryTree X Y R` be the inductive type of arbitrary well-founded adaptive decision trees querying an oracle `f : X -> Y`. Whenever `X` has a fresh element outside every finite list, every run of `d : QueryTree X Y R` leaves a coordinate unqueried, yielding distinct functions with identical output (`QueryTree.collision`) and ruling out any section (`QueryTree.no_section`). Specializing to `BoundedQuery k` (including `OneQuery := BoundedQuery 1`) proves that no bounded-query program can copy `Nat -> Bool` (`no_boundedQuery_dup_nat_bool`, `no_oneQuery_dup`).
  + *Horn B — $Pi$-Domains Restricted to Finite Types (`no_peano_of_list_enumerable`, `no_peano_in_finDom`, `no_injective_muNat_to_finDom`)*: By constructive list pigeonhole (`pigeonhole_list_bound`)—requiring no `DecidableEq` assumption—no type covered by a finite list `xs : List X` can host a Dedekind-infinite Peano `(zero, succ)` structure (`HasPeano X`). In particular, no `evalBase A` admits `HasPeano` or an injection from `Mu .natDesc`: confining $Pi$-domains to finite trie-decomposable types outlaws `Nat` domains altogether.
]]

To keep Horn A entirely free of `Classical.choice`—avoiding `Classical.choose` when inverting an injection into `Nat`—we build an explicit computable partial retraction `decodeDescNat (encodeDescNat m) = some m` (`descMu_enumerable`) over full `Desc`. Each `Mu.mk` layer serializes into a delimiter-free Polish prefix bit-stream (`true` tag followed by constructor bits, finite base codes, and unseparated sub-streams for `.prod`, `.sigma`, `.pi`, and nested `.ind`), whose arity is fixed uniquely by the descriptor; a fueled parser `decodeDescMu` recovers the unique `(val, rest)` whenever fuel reaches stream length, and composes with a bijective dyadic codec between `List Bool` and `Nat`.

== Coinductive M-Types (`Coind`) and Formal Polynomial Derivatives (`Derivative`)

Two companion constructions complete the geometry of Part II and illuminate the positive/negative polarity boundary uncovered by the dilemma:

#thm([Constructive M-Types, $mu$/$nu$ Duplicability Duality, & Polynomial Zippers], leanref: "Functorial.Coind & Functorial.Derivative")[
  + *Coinductive M-Types & $mu$/$nu$ Duality (`nu_lambek_iso`, `nu_bisim_eq`, `unfoldNu_unique`, `streamBoolNu_equiv_nat_bool`, `mu_nu_duplicability_duality`)*: Following Abbott, Altenkirch, and Ghani @abbott2005containers, `Nu D` is constructed internally as coherent sequences of finite depth truncations `MApprox D n`. Every `Nu D` satisfies Lambek's isomorphism, container bisimulation extensionality (`nu_bisim_eq`), and finality (`unfoldNu_unique`). For boolean streams `streamBoolDesc`, `Nu streamBoolDesc ≃ (Nat -> Bool)`: whereas every initial algebra `Mu D` is countable and linearly duplicable (`dupMu`), the terminal coalgebra `Nu streamBoolDesc` is uncountable (receiving no surjection from any `Mu D`) and inherits the `QueryTree` non-duplicability obstruction (`mu_nu_duplicability_duality`).
  + *Formal Derivatives & Huet Zippers (`derivPoly_focus_equiv`, `shapeOf_plugPoly`, `zipUp_zipDown`, `zipRebuild_zipDown`, `zipUp_zipModify_zipDown`, `zipModify_leaf`)*: Following McBride @mcbride2001derivative, Abbott et al. @abbott2005derivatives, and Huet @huet1997zipper, formal differentiation `derivPoly : PolyDesc -> PolyDesc` satisfies the universe-polymorphic one-hole context isomorphism `(Interp (derivPoly P).toDesc X × X) ≃ FocusedLayer P X`, preserves node shapes across hole replacement (`shapeOf_plugPoly`), and validates Huet zipper navigation and focal-edit round-trip laws over `Mu P.toDesc`.
]

The semantic verdict of Part II is clear: *positive inductive data (`Mu` / `box`) and negative computation or coinductive spaces (`Pi`, `Nu`, `Comp`) are fundamentally polarized*. Positive `box P` gives contraction-free duplication, large elimination, and one-hole derivatives; negative functions and open recursion require explicit quantitative grading and modal isolation.

= Part IIIa: The Unified Graded Dependent Core $lambda_"GDS"$ <sec-gds>

Guided by Parts I and II, we construct $lambda_"GDS"$ (`DisplayedSelf.Core`)—a minimal 31-constructor de Bruijn calculus that unifies two-mode Quantitative Type Theory, countable cumulative universes, primitive polynomial initial algebras with open-variable displayed induction, zero-cost Kopylov–Stump dependent intersections, and an opaque lax partiality modality.

== Minimal Syntax, Two-Mode QTT, and Core Metatheory

`Core.Grades` defines the three-element resource rig `Grade := {0, 1, ω}` (`zero` = erased/compile-time, `one` = strict linear custody, `omega` = unrestricted) ordered by `SubGrade` ($0 subset.eq.sq 0$, $1 subset.eq.sq 1$, $g subset.eq.sq omega$), so `1`-custody assumptions allow neither weakening ($0 cancel(subset.eq.sq) 1$) nor contraction ($1 + 1 cancel(subset.eq.sq) 1$) nor promotion ($omega dot g cancel(subset.eq.sq) 1$). `Core.Syntax` defines the 31-constructor AST `Term`: variables, countable cumulative universes `univ (l : Nat)` ($U_0 : U_1 : U_2 : dots.c$), graded `pi`/`lam`/`app`, graded `sigma`/`pair`/`letPair`, intensional `eqTy`/`refl`/`eqElim`, `empty`/`absurd`, `unitTy`/`star`/`unitElim`, coproducts `sumTy`/`inl`/`inr`/`caseSum`, polynomial initial algebras `box`/`roll`/`indBox` indexed directly by Part II's `PolyDesc`, dependent intersections `isect`/`isectIntro`/`isectBase`/`isectFiber`, and partial computations `comp`/`ret`/`bindComp`/`fixComp`. Notice what is *absent*: neither primitive `Bool`/`Nat` AST nodes nor separate primitive catamorphic or functorial-map AST constructors exist—`boolTy := box polyBool`, `natTy := box polyNat`, `ifBool`, and `foldBox` are all derived.

Typing $Gamma ; gamma gturn(sigma) t : A$ (`HasQTypeM σ Γ γ t A`) is indexed by Atkey's mode $sigma in {0, 1}$ @atkey2018qtt @mcbride2016rig @abel2023graded. At contemplative mode $sigma = 0$ (`HasZeroType Γ t A`), usage is identically zero (`γ = zeroVec Γ.length`), while material mode $sigma = 1$ (`HasQType Γ γ t A`) enforces exact runtime accounting. Key typing rules read:

#align(center)[
  #stack(
    dir: ttb,
    spacing: 5pt,
    grid(
      columns: (auto, auto),
      column-gutter: 12pt,
      infrule([`pi`],
        $0 dot Gamma gturn(0) A : U_(l_1) quad 0 dot Gamma, x gcol(0) A gturn(0) B : U_(l_2)$,
        $0 dot Gamma gturn(sigma) Pi(x gcol(q) A), B : U_(max(l_1, l_2))$),
      infrule([`app`],
        $Gamma ; gamma_1 gturn(sigma) f : Pi(x gcol(q) A), B quad Gamma ; gamma_2 gturn(sigma dot q) a : A$,
        $Gamma ; gamma_1 + (sigma dot q) dot gamma_2 gturn(sigma) f ^q a : B[a]$),
    ),
    infrule([`indBox`],
      $0 dot Gamma, x gcol(0) "box" thin P gturn(0) M : U_l \ Gamma ; (sigma dot omega) dot gamma_s gturn(sigma) "step" : "indBoxStepTy" thin P thin M quad Gamma ; gamma_n gturn(sigma) s : "box" thin P$,
      $Gamma ; (sigma dot omega) dot gamma_s + gamma_n gturn(sigma) "indBox" thin P thin M thin "step" thin s : M[s]$),
    infrule([`isectIntro`],
      $0 dot Gamma gturn(0) A : U_(l_1) quad 0 dot Gamma, x gcol(0) A gturn(0) B : U_(l_2) \ Gamma ; gamma gturn(sigma) w : A quad Gamma ; gamma gturn(sigma) p : B[w] quad "erase" thin w = "erase" thin p$,
      $Gamma ; gamma gturn(sigma) [w bar.v p] : iota(x : A), B$),
    infrule([`fixComp`],
      $0 dot Gamma gturn(0) A : U_l quad Gamma, "self" gcol(sigma dot omega) "Comp" thin A ; (sigma dot omega) dot gamma, sigma dot omega gturn(sigma) "body" : "Comp" thin A$,
      $Gamma ; (sigma dot omega) dot gamma gturn(sigma) "fixComp" thin A thin "body" : "Comp" thin A$),
  )
]

Because every material derivation demotes to mode $0$ (`demote_to_zero`), substituting any term $a$ into a `0`-formed type family preserves well-formedness regardless of how often $a$ appears in $B$ (`qtt_type_regularity`, witnessed on a double-occurring `0`-graded `Nat` equality in `zero_grade_double_occurrence_regular`). In `DisplayedSelf.Bridge`, `evalAuditGrade_hom` and `evalAuditGrade_eq_of_gradeEq` embed `Audit.GradedMLTT`'s grade terms into `{0, 1, ω}`, formally contrasting Part I's regularity failure against Part III's repair (`graded_regularity_bridge`).

#thm([Confluence, Substitution, Subject Reduction, & Unboxed Erasure], leanref: "Core.{Reduction,Metatheory,Preservation,Erasure,EvalCheck}")[
  + *Church–Rosser Confluence (`conv_confluence`)*: Operational `Step` unfolds `fixComp`, whereas definitional parallel reduction `ParRed` treats `fixComp` purely congruentially. Takahashi's complete development establishes confluence of `Conv` and head-constructor injectivity across all type formers.
  + *Substitution, Regularity, & Subject Reduction (`qtt_substitution`, `qtt_type_regularity`, `subject_reduction_and_linear_conservation`)*: General QTT substitution holds across all grades and countable levels `U_l`. Every `Steps t t'` preserves both dependent types and exact linear usage vectors across all 31 term formers (including `indBox` via `liftAllPoly_typing`). Furthermore, no `fixComp` body can capture a `1`-graded variable at any context position (`linear_capture_in_fixComp_rejected_any`).
  + *Unboxed Erasure & Operational Simulation (`zero_sigma_unboxed_erasure`, `erasure_soundness`, `erasure_soundness_comp`)*: Zero-graded variables are absent from `erase t` (`erase_unused_of_zero_grade`), `0`-graded lambdas and applications erase directly, `0`-graded $Sigma$-pairs `.pair .zero _ _ _ b` erase unboxed to `erase b` (and `letPair .zero` to `rLet`), and runtime `RSteps` simulates both pure and `Comp` evaluations.
  + *Kernel Reflection (`steps_of_runSteps`, `pureSteps_of_pureRunSteps`, `rSteps_of_rRunSteps`, `conv_of_cdIter`)*: Certified executable steppers and iterated complete developments discharge concrete operational and conversion proofs by kernel `rfl`.
]

Two invariants keep subject reduction and erasure coherent. First, because operational `Step` unfolds `fixComp` while `Conv` does not, `nonComp_step_to_conv` proves via head-constructor disjointness that every `Step` at a non-`Comp` type embeds into `ParRed`, allowing dependent types to stay conversion-invariant under operational steps. Second, in `isectIntro`, sharing `γ` between `w` and `p` never duplicates linear resources because `erase [w | p] = erase w = erase p`: the single erased runtime term simultaneously realizes both `.isectBase` and `.isectFiber` in zero `RStep` transitions.

== Primitive Displayed Induction (`indBox`) and Zero-Cost Dependent Intersections

Inside `Core.Syntax`, `allPoly P M arg` constructs the displayed-algebra predicate lifting of a motive `M` over a polynomial layer `arg : interpPoly P (box P)` using `Unit`, coproduct `caseSum`, and `1`-graded tensor pairs, while `indBoxStepTy P M` types an open-variable displayed algebra step $Pi(x gcol(1) "interpPoly" thin P thin ("box" thin P)), thin "allPoly" thin P thin M thin x multimap M["roll" thin P thin x]$. Eliminating `indBox P M step (roll P v)` reduces operationally via `liftAllPoly`, which maps the recursive eliminator over `v` to assemble the inductive hypotheses for `step`.

#thm([Open Displayed Induction, Derived `foldBox`, Linear `dupBox`, & Stump `IndCNat`], leanref: "Core.{EvalCheck,FunctorialBox,DependentIsect}")[
  + *Open-Variable `indBox` & Derived Eliminators (`internal_displayed_induction_open`, `elimBox_roll_beta`, `foldBox_typed`, `foldBox_roll_pureSteps`, `ifBool_typed`, `direct_indBox_zero_ne_one`)*: Primitive `indBox` types dependent displayed-algebra induction over open contexts into arbitrary `U_l` with open `roll` $beta$-reduction. Non-dependent catamorphism `foldBox` and linear conditional `ifBool` are derived cleanly via `forgetAllPoly`, and direct large elimination on `box polyNat` into `U_0` proves internal Peano discrimination `0 ≠ 1` (`direct_indBox_zero_ne_one`).
  + *Internal Linear Duplication & `Mu` Adequacy (`linear_dup_box`, `reifyMu_typed`, `reifyMu_conv_iff`, `dupBox_reifyMu_pureSteps`)*: Every `P : PolyDesc` admits internal linear duplication `dupBox P : box P ⊸ box P ⊗^1 box P` adequate for Part II's `Mu P.toDesc`, while `box P` is already a weak-head normal form (`box_is_whnf_and_unit_id_checks`).
  + *Zero-Cost Intersections & Stump Induction (`trueEvidence_typed`, `isect_zero_cost_erasure`, `stump_isect_induction`, `indCNat_indZero_pureSteps`, `indCNat_indSucc_pureSteps`, `indCNat_toNat_all`)*: Refining booleans via `SelfTrueBool := ι(b : boolTy), Σ(_ :^0 Eq boolTy b trueB), boolTy` yields an erased equality certificate (`trueEvidence_typed`) while erasing `selfTrue`, `.isectBase selfTrue`, and `.isectFiber selfTrue` directly to `rTrue` with zero pair allocations. Following Stump @stump2018cedille, `IndCNat` derives dependent induction on Church numerals at every motive universe `l : Nat` with both open zero and successor $beta$-laws and exact evaluation into `box polyNat`.
]

== Cumulative Reducibility, Logical Consistency, Canonicity, and Universal Linearity

To establish logical consistency, closed canonicity, and universal linear resource safety across the countable hierarchy `U_l` without classical axioms, `Core.LogicalRel` defines a `Nat`-indexed cumulative Tait–Girard reducibility interpretation `InterpLayer (l : Nat)` by structural recursion on universe level `l`, pairing each semantic type with a conversion-closed set of terms (including `allPoly` / `liftAllPoly` soundness for `indBox` and an opaque `Comp` interpretation admitting diverging computations). `Core.Consistency` proves the fundamental lemma (`fundamental_lemma`) across both modes, yielding:

#thm([Consistency, Closed Canonicity, Non-Surjectivity, & Universal Linearity], leanref: "Core.Consistency")[
  + *Logical Consistency & Equality Reflection (`logical_consistency`, `closed_eq_reflection`, `closed_selfTrue_base`, `closed_nat_eq_iff`)*: No closed term in either mode inhabits `Empty`. Every closed equality proof `p : Eq A x y` implies `Conv x y`; every closed `t : SelfTrueBool` satisfies `Conv (.isectBase t) trueB`; and `Eq natTy (natLit m) (natLit n)` is inhabited if and only if `m = n`.
  + *Closed Operational & Unique Canonicity (`closed_unit_canonicity_steps`, `closed_box_canonicity_unique`, `closed_bool_canonicity_steps`, `closed_bool_whnf_boundary`, `closed_nat_canonicity_steps`, `NatObservation.unique`, `closed_indBox_canonicity_steps`, `closed_foldBox_canonicity_steps`, `closed_box_duplication_steps`)*: Every closed `t : box P` converts to `reifyMu P m` for a *unique* `m : Mu P.toDesc`, every closed `boolTy` and `natTy` reduces operationally to its unique canonical observation, and closed `indBox`, `foldBox`, and `dupBox` applications evaluate operationally to their expected canonical forms.
  + *Internal Non-Surjectivity (`no_surjection_closed_box_to_fun`, `no_surjection_closed_box_to_nat_bool`)*: Combining unique `Mu P.toDesc` reification with Part II's Horn A proves that no `Conv`-respecting map out of closed `box P` terms can surject onto `X -> Y` for any infinite `X` (in particular `Nat -> Bool`).
  + *Universal Linear Metatheory (`universal_linear_metatheory_summary`, `universal_linear_id_apply`)*: Quantified over *every* universe level `l : Nat` and *every* raw `t : Term`, $lambda_"GDS"$ rules out polymorphic linear contraction (`A ⊸ A ⊗^1 A`), linear weakening (`A ⊸ B ⊸ B`), linear `box` or `boolTy` discard, `1`-to-`ω` promotion, and `0`-grade unboxing—while proving that every polymorphic linear identity `Π(A :^0 U_l), A ⊸ A` reduces on arbitrary open actuals `a` to `a`.
]

== Progress, Type Safety, and `Comp` Isolation

`Core.Safety` complements reducibility with direct operational progress and modal confinement for `Comp`:

#thm([Progress, Type Safety, Divergence, & `Comp` Non-Interference], leanref: "Core.Safety")[
  + *Two-Mode Progress & Safety (`progress`, `type_safety`, `closed_canonical_values`, `closed_value_type_whnf`, `pure_closed_whnf`)*: Every closed well-typed term in mode `0` or `1` is either a value (`IsValue`) or takes a `Step`, never gets stuck along any `Steps` trace, satisfies canonical-forms inversion at every type head, and evaluates purely to a value at observable types.
  + *Divergence & Non-Escape (`omegaComp_typed_and_diverges`, `comp_no_escape`)*: The open loop `omegaComp Empty : Comp Empty` is well-typed and steps exclusively to itself forever, never reaching `ret v`. Conversely, no closed term of any mode or grade `q` inhabits `Π(A :^0 U_l), Comp A →_q A`.
  + *Polynomial Observer Non-Interference (`comp_observer_constant`, `comp_observer_noninterference`)*: Every typed observer `f : Comp A →_q box P` is semantically constant across *all* raw inputs `a, b : Term` (`∃ m, ∀ a, Conv (f ^q a) (reifyMu P m)`), proving that partial `Comp` computations cannot leak information into pure polynomial data.
]

== Linear Parametricity and Definitional Large Elimination (`Nary`)

`Core.Parametricity` exploits the semantic reducibility layer to establish sharp linear free theorems @wadler1989theorems alongside the Cedille large-elimination benchmark of Jenkins, Marmaduke, and Stump @jenkins2021large:

#thm([Linear Church Collapse, $S_2$ Pair Classification, & Arity-Indexed `Nary`], leanref: "Core.Parametricity")[
  + *Linear Church Collapse & Separation (`linear_church_numeral_collapse`, `church_head_bound_is_sharp`, `box_vs_linear_church_separation`)*: Every closed term of linear Church numeral type `Π(X :^0 U_l), (X ⊸ X) ⊸ X ⊸ X` collapses up to conversion to Church numeral `1` (`f ^1 x`)—evaluating the head to `f ^1 a` and argument `a` to `x`, a step bound proved sharp by an explicit typed witness (`church_head_bound_is_sharp`). By contrast, `box polyNat` inhabits infinitely many provably distinct numerals with linear duplication and dependent induction (`box_vs_linear_church_separation`), demonstrating why linear type theories need primitive positive data rather than linear Church encodings.
  + *Swap & $S_2$ Pair Classification (`linear_swap_free_theorem`, `linear_pair_combinators_s2`, `linear_pair_uniform`, `pair_results_disjoint`)*: Every closed inhabitant of `Π(X Y :^0 U_l), X ⊸ Y ⊸ Y ⊗^1 X` swaps its arguments, and every inhabitant of `Π(X :^0 U_l), X ⊸ X ⊸ X ⊗^1 X` behaves uniformly as one of the two disjoint permutations in $S_2$.
  + *Definitional Large Elimination `Nary` (`nary_typed`, `nary_zero`, `nary_succ`, `naryId_typed`, `naryApply`)*: Using `indBox` into `U_0`, we define `nary : natTy ⊸ U_0 →_ω U_0` computing $n$-ary linear arrow types with definitional zero and successor equations (`Conv (naryTy (natLit 0) A) A` and `Conv (naryTy (natLit (k+1)) A) (A ⊸ naryTy (natLit k) A)`), typing unary identity `naryId` and arity-lowering application `naryApply` directly without Cedille-style encodings or axioms.
]

== Verified Executable Bidirectional Typechecker (`Checker`)

Declarative typing judgments alone can hide subtle ambiguity in algorithmic usage splitting. `Core.Checker` implements an executable, fuel-indexed bidirectional QTT typechecker (`inferTypeM`, `checkTypeM`, `checkQType`, `checkZeroType`) performing structural conversion (`convCheck`), WHNF head normalization (`whnfCheck`), and algorithmic usage synthesis with sub-usage joining, and proves full soundness against `HasQTypeM`:

#thm([Sound Bidirectional QTT Typechecking & Reflected Test Suite], leanref: "Core.Checker")[
  Whenever `inferTypeM` or `checkTypeM` returns `some`, the corresponding declarative typing derivation `HasQTypeM` holds (`inferTypeM_sound`, `checkTypeM_sound`, `checkTypeOfUniv_sound`, `checkQType_sound`, `checkZeroType_sound`). Using kernel reflection (`rfl`), the checker certifies 12 positive programs across the full language—including `reflected_dupBox_polyNat`, `reflected_directBoxZeroNeOne`, `reflected_indCNat`, `reflected_zeroSigmaUnpack`, and `reflected_omegaFixLoop`—and rejects 5 ill-typed linear and intersection counterexamples (`reject_linear_duplication`, `reject_linear_discard`, `reject_linear_fixComp_capture`, `reject_open_linear_fixComp_capture`, `reject_mismatched_isectIntro`).
]

== Usage-Aware Graded Heap Semantics (`HeapSemantics`)

Small-step substitution (`Step`) contracts redexes eagerly and therefore certifies syntactic usage conservation rather than physical single-pointer consumption. Following Choudhury, Eades, Eisenberg, and Weirich @choudhury2021grad and Abel and Danielsson @abel2026recursion, `Core.HeapSemantics` mechanizes a de Bruijn usage-aware graded heap machine (`HeapCell := { val : Term, grade : Grade }`, `HeapConfig := ⟨H, t⟩`) where `consumeAt p g` faults on `0`-graded cells (`none`), decrements `1`-graded cells in place (`.one ↦ some .zero`), and preserves `ω`-graded cells (`.omega ↦ some .omega`), satisfying the exact conservation law `consumeAt_conservation`.

#thm([Graded Heap Preservation, Zero Non-Interference, & Single-Pointer Consumption], leanref: "Core.HeapSemantics")[
  + *Simulation, Adequacy, & Preservation (`heap_simulates_step`, `heap_adequacy`, `heap_erasure_adequacy`, `heap_preservation`, `heap_preservation_trace`)*: Every heap transition simulates via 0 or 1 core `Step`s under heap substitution `substHeap` and preserves both closed dependent typing and exact per-cell heap usage invariants (`WellTypedHeap H γ`) across arbitrary traces.
  + *Zero-Grade Fault Freedom & Non-Interference (`heap_no_zero_deref`, `zero_heap_noninterference`)*: No well-typed configuration ever places a `0`-graded or already-consumed linear cell in dereference position; mutating the payload `val` inside any `0`-graded cell produces identical single-step and multi-step heap traces and identical runtime erasures.
  + *Single-Pointer Linear Safety (`single_pointer_consumption`, `proofLinearUnpack_heap_witness`, `dupBox_polyNat_heap_witness`)*: Once a `1`-graded heap cell at physical address `addr` is dereferenced, its grade transitions strictly `.one ↦ .zero`, stays `.zero` across every subsequent `HeapTrace`, and is never dereferenced again—exercised on concrete verified traces unpacking an erased equality proof alongside a linear value and linearly duplicating a polynomial numeral.
]

= Part IIIb: Graded Dependent Mixins ($lambda_"GMix"$) and Cross-Part Synthesis <sec-mixins>

We now apply $lambda_"GDS"$ to open-recursive prototype and mixin objects @bracha1990mixin @hickey1996objects whose fields combine `0`-graded type members, `1`-graded linear state, `0`-graded dependent invariants and proofs, and `ω`-graded general-recursive `Comp` methods.

== Stratified Telescopes, Mixin Monoid, Multi-Layer Framing, and Unboxed $Sigma$-Reification

In `DisplayedSelf.Mixin.Telescope`, a graded dependent telescope `Tele` is a sequence of labeled bindings $(l gcol(q) "ty")$ verified via `WfTele Γ T` so each field type forms at zero grade in the context extended by upstream fields. An object value `ObjVal := List FieldEntry` pairs each label with its uninstantiated `body : Term` (`mkField label body`), checked sequentially under closed prefix instantiation (`WellTypedObj T obj`). A `MixinLayer` bundles in-place `overrides` with downstream `extensionTele` and `extensionValues`, forming an associative monoid with two-sided identity (`identityMixin`, `composeMixin_assoc`, `applyMixin_compose`, `extendTele_compose`).

To prevent untouched `0`-graded specifications from being re-proved when unrelated methods change, `computeObligationCones` propagates de Bruijn vectors of transitive free-variable dependency cones (`fieldObligationCone`). By parallel substitution locality (`psubst_agree_of_freeIn`), whenever a sequence of mixin layers overrides no label inside a field's obligation cone, every upstream variable referenced by that field's body and type instantiates to the syntactically identical closed term before and after override, transporting typing and runtime lookup verbatim.

#thm([Multi-Layer Mixin Framing, Incremental Checking, & Unboxed $Sigma$-Reification], leanref: "Mixin.Telescope")[
  + *Multi-Layer Dependent & Erasure Framing (`dependent_mixin_frame_layers`, `eraseObj_frame_layers`)*: For any `WellTypedObj T obj`, field `ok` with transitive cone `cone`, and *arbitrary list* `layers : List MixinLayer` overriding no label in `cone`, `ok` retains its identical instantiated `(q, v, A)`, its `WellTypedField q v A` proof, and its erased runtime lookup across all `layers`. Incremental composition (`mixin_composition_wellTyped`, `mixin_override_wellTyped`) discharges every framed field automatically.
  + *First-Class Unboxed $Sigma$-Reification (`wfTele_toSigma`, `wellTypedObj_reifies_to_sigma`, `erase_toPair_unboxed`, `erased_fields_absent_at_runtime`)*: Every well-formed `Tele` elaborates to a core graded $Sigma$-type (`Tele.toSigma`) at some `U_l`, every `WellTypedObj T obj` reifies into a core `HasQType [] [] (ObjVal.toPair T obj) T.toSigma`, and erasing the reified core pair equals the nested runtime spine of non-zero fields directly (`erase_toPair_unboxed`), with every `0`-graded type and proof field absent from `eraseObj`.
]

== Linear Stateful Open-Recursive Suites (`OpenSuite`) and End-to-End Bridges (`Bridge`)

In `DisplayedSelf.Mixin.OpenSuite`, open-recursive method-suite generators have type `openSuiteTy S := Comp S →_ω Comp S`, mixins wrap generators (`composeMixinGen`), and `closeSuite S gen := fixComp S (gen self)` ties the recursive knot inside `Comp` (`closeSuite_typed`). Crucially, each method takes state linearly (`stateMethodTy st := st ⊸ Comp st`), and `callSuiteMethod_typed` dispatches a method while consuming the state vector at exact linear grade `1` and promoting only the shared suite handle.

As a unified end-to-end witness, `ledgerTele` and `baseLedger` combine all seven dependent field kinds in one telescope:
```lean
def ledgerTele : Tele :=
  .cons "State"    .zero  (.univ 0)
  (.cons "init"    .one   (.var 0)
  (.cons "flag"    .one   SelfTrueBool
  (.cons "inv"     .zero  (.pi .zero (.var 2) (.pi .zero SelfTrueBool (.univ 0)))
  (.cons "init_ok" .zero  (.app .zero (.app .zero (.var 0) (.var 2)) (.var 1))
  (.cons "gen"     .omega (openSuiteTy (methodSuiteTy (.var 4)))
  (.cons "methods" .omega (.comp (methodSuiteTy (.var 5))) .nil))))))
```
Here `"State" := box polyNat`, `"init" := 2`, `"flag" := selfTrue`, `"inv"` checks `Eq boolTy (isPosNat s) (f.base)`, `"init_ok"` proves `inv 2 selfTrue`, `"gen"` is the open-recursive linear suite generator where `entry(s)` late-binds `self.hook(s)` and steps `succNat`, and `"methods"` closes the suite via `closeSuite`.

#thm([Late-Bound Linear Dispatch, Two-Way Mutual Recursion, & Stale-Override Rejection], leanref: "Mixin.OpenSuite & Bridge")[
  + *Unified Ledger & Parametric Late Binding (`baseLedger_wellTyped`, `baseLedger_reifies_to_sigma`, `ledger_entry_steps`, `override_hook_late_binds_entry_and_frames_init_ok`, `upstream_disjoint_override_frames_downstream_proof`)*: Overriding `"gen"` via `doubleStepHookMixin` (which wraps `super.hook` twice linearly while leaving `super.entry` untouched) frames `"init_ok"` without re-proving it—even when a downstream proof sits after `"gen"`—and for *every* state `s : Term`, calling `"entry"` steps to `ret (s + 3)` in place of `ret (s + 2)` (`ledger_entry_steps`).
  + *Symmetric Two-Way Mutual Self-Dispatch (`mutual_override_typed`, `mutual_override_dispatch`, `mutual_override_erasure`)*: In a two-method linear boolean suite `mutualMethods` where `entry` and `hook` invoke each other through `self`, overriding either method observably changes its caller's result both in source `Steps` and after erasure in `RSteps`.
  + *Stale-Override Rejection & Unboxed Erasure (`stale_override_rejected`, `valid_override_accepted`, `baseLedger_erasure_unboxed`)*: Overriding `"init"` to `0` while retaining `"init_ok"` is provably rejected (`¬ WellTypedObj`), whereas updating `"init"` to `3` with a matching proof is accepted. Runtime erasure removes `"State"`, `"inv"`, and `"init_ok"`, leaving only `["init", "flag", "gen", "methods"]`.
  + *Cross-Part Transport & Synthesis (`framed_box_field_canonicity`, `selfTrue_field_base`, `ledger_init_after_hook`, `no_closed_eq_box_zero_one`)*: `DisplayedSelf.Bridge` proves that any framed `box P` field retains its unique `Mu P.toDesc` representative through disjoint overrides, any `SelfTrueBool` field projects to `trueB`, `Eq natTy 0 1` is uninhabited in both modes, and packages all four parts into five end-to-end bridges (`graded_regularity_bridge`, `self_reduction_vs_isect_bridge`, `nbe_divergence_vs_box_consistency_bridge`, `functorial_adequacy_dilemma_bridge`, `full_stack_open_mixin_bridge`).
]

= Related Work, Scope Boundaries, and Traceability <sec-related>

== Design-Space Comparison

Table 1 situates $lambda_"GDS" + lambda_"GMix"$ relative to four neighboring points in the dependent-type design space:

- *Intensional MLTT with Inductive Schemas (Rocq, Agda, Lean 4)* @coquand1990inductively @chapman2010levitation @abbott2005containers: Kernel-checked strictly positive inductive families deliver logical consistency, terminating conversion, and large elimination (`0 ≠ 1`), and admit structural copying by recursion. Standard proof-assistant kernels, however, neither enforce `1`-graded linear custody with usage-aware heap consumption nor provide 0-step dependent-intersection erasure or cone-framed open-recursive mixins.
- *Curry-Style Extrinsic Self Types (Cedille)* @kopylov2003dependent @fu2014self @stump2018cedille @jenkins2021large: Extrinsic dependent intersections achieve 0-step erasure and derive induction on impredicative encodings. Yet pure Cedille cannot prove constructor disjointness (`0 ≠ 1`) or direct definitional large elimination without external simulation machinery @jenkins2021large, nor does it integrate linear usage tracking or modal partial recursion.
- *Quantitative & Graded Modal Type Theories (QTT, GraD, Graded Modal TT, Zombie)* @mcbride2016rig @atkey2018qtt @choudhury2021grad @abel2023graded @abel2026recursion @casinghino2014combining: Atkey's two-mode QTT, Choudhury et al.'s usage-aware GraD heap semantics, Abel–Danielsson–Eriksson's mechanized graded modal TT, and Casinghino–Sjöberg–Weirich's Zombie establish contemplative `0`-mode typing, linear single-pointer consumption, erasure soundness, and modal separation of partiality. Our development synthesizes these advances with strictly positive `box P` (open `indBox`, linear `dupBox`, `0 ≠ 1`, `nary`), shared-`γ` dependent intersections, and cone-framed open-recursive dependent mixins.
- *Prototype/Mixin Calculi & Rafael's Intrinsic Self-Type Specifications* @bracha1990mixin @hickey1996objects @rafael2025pisigmaself @rafael2026selftypes @rafael2026graded: Hickey's very dependent types encoded objects without linear custody or proof erasure, while Rafael's notes pursue an intrinsic unification whose unguarded formulations fail subject reduction (§2.1), consistency and NbE termination on displayed `Unit` (§2.2), and type regularity (§2.3).

#figure(
  caption: [Design-space comparison across dependent type theories, self-type calculi, and $lambda_"GDS" + lambda_"GMix"$. (#yes = supported and mechanized; #part = partial or requires auxiliary encodings/axioms; #no = absent or refuted.)],
  placement: none,
)[
  #set text(size: 7.8pt)
  #table(
    columns: (1.65fr, auto, auto, auto, auto, auto),
    inset: (x: 4.5pt, y: 4pt),
    stroke: 0.45pt + luma(195),
    fill: (_, row) => if row == 0 { rgb("#edf2f7") } else if calc.odd(row) { rgb("#fcfcfd") } else { white },
    align: (left + horizon, center + horizon, center + horizon, center + horizon, center + horizon, center + horizon),
    [*Property / Capability*],
    [*Rocq / Agda /\ Lean 4*],
    [*Cedille*\ @fu2014self @stump2018cedille],
    [*QTT / GraD*\ @atkey2018qtt @choudhury2021grad],
    [*Rafael Specs*\ @rafael2025pisigmaself @rafael2026selftypes @rafael2026graded],
    [*$lambda_"GDS" + lambda_"GMix"$*\ *(This Work)*],
    [Church-style subject reduction & progress], yes, part, yes, no, yes,
    [Confluent conversion & WHNF data codes], yes, yes, yes, no, yes,
    [Logical consistency & QTT type regularity], yes, yes, yes, no, yes,
    [Direct internal large elimination (`0 ≠ 1`, `nary`)], yes, part, yes, no, yes,
    [Contraction-free data duplication (`dupBox`)], part, no, part, part, yes,
    [0-step dependent-intersection erasure], no, yes, no, part, yes,
    [Usage-aware linear custody & heap safety], no, no, yes, part, yes,
    [Cone-framed open-recursive dependent mixins], no, no, no, no, yes,
  )
]

== Scope and Boundaries

To keep the metatheoretic claims transparent, we note three explicit boundaries of the current mechanization:
+ *Confluence and closed evaluation, not open strong normalization*: For $lambda_"GDS"$, we prove Church–Rosser confluence (`conv_confluence`), progress and stuck-freedom (`progress`, `type_safety`), WHNF `box P`, constructive logical consistency (`logical_consistency`), and closed operational/definitional canonicity (`closed_box_canonicity_unique`, `pure_closed_whnf`). We do *not* prove strong normalization of open parallel reduction `ParRed`.
+ *Soundness of executable checking, not completeness*: `DisplayedSelf.Core.Checker` proves that every accepted run of `inferTypeM` / `checkTypeM` yields a valid declarative `HasQTypeM` derivation (`inferTypeM_sound`, `checkQType_sound`), but does not prove completeness of algorithmic usage synthesis relative to declarative `HasQTypeM`.
+ *Finitary `PolyDesc` in `Core.Term` vs. indexed/coinductive extensions in `Functorial`*: Inside `Core.Term`, `box P` hosts finitary non-indexed polynomial descriptions (`PolyDesc`). Indexed strictly positive families (`IDesc I`, including `Fin` and `Vec`), coinductive M-types (`Nu D`), and polynomial derivatives/zippers (`derivPoly`) are formalized in Part II (`DisplayedSelf.Functorial`) rather than internalized as additional `Core.Term` constructors.

== Mechanization Summary and Traceability

The repository compiles cleanly on Lean `v4.36.0` (`autoImplicit = false`, zero external dependencies) in 29,855 lines across 36 `.lean` modules plus 796 lines of standalone OCaml reproducers (`repros/`). `DisplayedSelf.Census` executes at compile time during `lake build`, verifying all 240 headline theorems depend solely on Lean's `propext` and `Quot.sound` (zero `sorryAx`, zero custom axioms, zero `Classical.choice`). Table 2 indexes every main result to its exact module and declaration.

#figure(
  caption: [Traceability from paper sections to compiled Lean 4 modules and headline declarations (all 240 certified constructive in `DisplayedSelf.Census`).],
  placement: none,
)[
  #set text(size: 7.45pt)
  #table(
    columns: (0.42fr, 2.15fr, 1.75fr),
    inset: (x: 4.2pt, y: 3.5pt),
    stroke: 0.45pt + luma(195),
    fill: (_, row) => if row == 0 { rgb("#edf2f7") } else if calc.odd(row) { rgb("#fcfcfd") } else { white },
    align: (center + horizon, left + horizon, left + horizon),
    [*Sec.*], [*Module & Key Declarations*], [*Mechanized Result*],
    [§2.1],
    declcell("Audit.SelfTypesAreGreat", "subject_reduction_fails_selfLet_in_context", "subject_reduction_fails_propagating_app_headStep", "skolem_self_blocks_internal_unfold"),
    [Contextual CBV `HeadStep` subject-reduction failures for `self-let` and Dec 1 `propApp` (modulo `DefEq` confluence), plus standalone unfolding gap.],
    [§2.2],
    declcell("Audit.PiSigmaSelf", "bootstrap_deadlock_checkNone_unconditional", "curry_paradox_lambda_guarded_stable", "displayed_unit_nbe_diverges_for_all_fuel", "oct12_closed_surface_accepted"),
    [Unconditional `self = None` deadlock, $lambda$-guarded Curry paradox, universal NbE divergence on displayed `Unit`, and Oct 12 pair clash (4 OCaml repros).],
    [§2.3],
    declcell("Audit.GradedMLTT", "pi_codomain_grade_leak", "formation_grade_exact", "regularity_refuted_of_grade_ne_two"),
    [Codomain multiplicity leak at grade `0` refuting type regularity against every classifier for all context grades $!= 2$.],
    [§3.1],
    declcell("Functorial.{Desc, IDesc}", "initiality_equiv_unique_displayed_sections", "indexed_initiality_equiv_unique_displayed_sections", "dupMu_diag", "dupIMu_diag"),
    [Awodey–Gambino–Sojakova initiality $tilde.equiv$ unique displayed sections for `Desc` and `IDesc I` (`Fin`, `Vec`), plus contraction-free catamorphic duplication.],
    [§3.2],
    declcell("Functorial.Dilemma", "finTrie_iso", "no_surjection_desc_adt_to_fun", "QueryTree.no_section", "no_peano_of_list_enumerable"),
    [Finite-domain tries vs. full-`Desc` countability, adaptive `QueryTree` non-duplicability, and decidability-free finite-domain Peano obstruction.],
    [§3.3],
    declcell("Functorial.{Coind, Derivative}", "nu_bisim_eq", "mu_nu_duplicability_duality", "derivPoly_focus_equiv", "zipUp_zipModify_zipDown"),
    [Constructive M-types `Nu D` with $mu$/$nu$ duplicability duality and universe-polymorphic polynomial derivatives with Huet zipper laws.],
    [§4.1–2],
    declcell("Core.{Preservation, Erasure, EvalCheck, FunctorialBox, DependentIsect}", "conv_confluence", "subject_reduction_and_linear_conservation", "internal_displayed_induction_open", "stump_isect_induction", "direct_indBox_zero_ne_one"),
    [31-constructor QTT core: confluence, linear conservation, unboxed erasure, open `indBox`, derived `foldBox`, linear `dupBox`, `0 ≠ 1`, `SelfTrueBool`, Stump `IndCNat`.],
    [§4.3–5],
    declcell("Core.{Consistency, Safety, Parametricity}", "logical_consistency", "closed_box_canonicity_unique", "progress", "comp_observer_constant", "linear_church_numeral_collapse", "naryApply"),
    [Cumulative reducibility consistency & canonicity, universal linearity, progress & `Comp` isolation, linear Church collapse, $S_2$ pairs, and `nary` large elimination.],
    [§4.6–7],
    declcell("Core.{Checker, HeapSemantics}", "checkQType_sound", "reject_linear_duplication", "heap_preservation", "zero_heap_noninterference", "single_pointer_consumption"),
    [Sound executable bidirectional QTT checker (12 positive + 5 negative `rfl` witnesses) and usage-aware graded heap machine with single-pointer consumption.],
    [§5],
    declcell("Mixin.{Telescope, OpenSuite} & Bridge", "composeMixin_assoc", "dependent_mixin_frame_layers", "wellTypedObj_reifies_to_sigma", "mutual_override_dispatch", "full_stack_open_mixin_bridge"),
    [Associative mixin monoid, multi-layer cone framing, unboxed $Sigma$-reification, 7-field linear ledger, 2-way mutual dispatch, and five cross-part bridges.],
  )
]

#v(4pt)
#bibliography("refs.bib", style: "ieee", title: "References")
