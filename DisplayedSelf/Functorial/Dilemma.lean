/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Functorial.Desc

/-!
# The Functorial Function-Space Dilemma

This module mechanizes a balanced, two-sided analysis of the conjecture that restricting a data
sub-universe to functorial types allows its entire function space to decompose into algebraic
data types (ADTs) and thereby inherit contraction-free duplicability:

1. **Where the Intuition Succeeds — Finite-Domain Tries (`finTrie_iso`)**:
   When the domain `A : BaseCode` is built from finite non-recursive types (`0`, `1`, `Bool`,
   `A × B`, `A + B`) and the codomain is `Mu D`, the unrestricted (`ω`-graded) function space
   `evalBase A → Mu D` is constructively isomorphic to `Mu (trieDesc A D)` via generalized tries
   (Hinze 2000; Connelly & Morris 1995). An *already-tabulated* trie `t : Mu (trieDesc A D)` is
   linearly duplicable via `dupMu`; tabulating an unrestricted function `f : evalBase A → Mu D`
   via `toTrie` evaluates `f` once per inhabitant of `evalBase A` (`dupFinDomFunc_diag`), whereas
   an affine black-box arrow `Bool ⊸ Bool` cannot be tabulated or duplicated in a single
   invocation (`Desc.function_space_not_linearly_duplicable`).

2. **Horn A (Infinite Domains Allowed in Function Spaces, e.g., `Nat → Bool`)**:
   - *Obstruction 1 — Cardinality / Cantor Diagonalization (`no_iso_desc_adt_to_nat_bool`,
     `no_iso_poly_adt_to_nat_bool`)*:
     Every strictly positive initial algebra `Mu D` across the full `Desc` universe (`const`,
     nested `ind`, `sigma`, finite-arity `pi`, and finitary `PolyDesc` as a special case) retracts
     constructively onto a subset of `Nat` (`decodeDescNat_encodeDescNat`) and is therefore
     countable (`descMu_enumerable`), whereas `Nat → Bool` admits no surjection from `Nat`
     (`cantor_nat_bool`). The same diagonal works for domains mapping onto `Nat` and codomains with two
     distinguishable values (`no_surjection_desc_adt_to_fun`).
   - *Obstruction 2 — Bounded-Query Non-Duplicability (`boundedQuery_collision`,
     `no_boundedQuery_dup`, `no_oneQuery_dup`)*:
     Unlike a concrete value `n : Nat` whose `n` successor constructors can be traversed by a
     catamorphism to build `(n, n)`, an adaptive `k`-query black-box consumer of `f : Nat → Bool`
     for any finite budget `k : Nat` collides on two distinct functions and can neither reconstruct
     `f` (`no_boundedQuery_id`) nor duplicate `f ↦ (f, f)` (`no_boundedQuery_dup`), specializing
     at `k = 1` to linear single-query consumers (`no_oneQuery_dup`). More generally, each execution
     of a well-founded adaptive tree depends only on its query list (`QueryTree.eval_congr`).

3. **Horn B (Restricting `Π`-Domains to Finite Base Codes `BaseCode` — `no_peano_in_finDom`)**:
   By constructive pigeonhole over `enumBase A`, no finite trie-decomposable domain `evalBase A`
   can carry a Dedekind-infinite Peano `(zero, succ)` structure (`HasPeano`), nor receive an
   injection from `Mu .natDesc` (`no_injective_muNat_to_finDom`). Hence any restriction limiting
   `Π`-domains to finite trie-decomposable types provably excludes every Peano `Nat` domain
   required to state dependent `Self`-encoded `Nat` (`K : Nat → U` and `Π(m : Nat)`).
-/

namespace DisplayedSelf.Functorial.Dilemma

open DisplayedSelf.Functorial.Desc

universe u v w

/-! ## 1. Positive Result: Generalized Tries for Finite Base Domains (`finTrie_iso`) -/

/-- Generalized trie functor description representing `evalBase A → Mu D` inside `Desc` via the
exponentiation laws `0 → X ≅ 1`, `1 → X ≅ X`, `Bool → X ≅ X × X`, `(A × B) → X ≅ A → (B → X)`,
and `(A + B) → X ≅ (A → X) × (B → X)`. -/
@[reducible] def trieDesc : BaseCode → Desc → Desc
  | .void,     _ => .unit
  | .unit,     D => D
  | .bool,     D => .prod (.ind D) (.ind D)
  | .prod A B, D => trieDesc A (trieDesc B D)
  | .sum A B,  D => .prod (.ind (trieDesc A D)) (.ind (trieDesc B D))

/-- Tabulate an unrestricted (`ω`-graded) function `f : evalBase A → Mu D` into the ADT
`Mu (trieDesc A D)` by evaluating `f` once at each inhabitant of `evalBase A`. -/
def toTrie : (A : BaseCode) → (D : Desc) → (evalBase A → Mu D) → Mu (trieDesc A D)
  | .void,     _, _ => Mu.mk ⟨⟩
  | .unit,     _, f => f ()
  | .bool,     _, f => Mu.mk (⟨f false⟩, ⟨f true⟩)
  | .prod A B, D, f =>
      toTrie A (trieDesc B D) (fun a => toTrie B D (fun b => f (a, b)))
  | .sum A B,  D, f =>
      Mu.mk (⟨toTrie A D (fun a => f (.inl a))⟩, ⟨toTrie B D (fun b => f (.inr b))⟩)

/-- Look up an argument in a trie `t : Mu (trieDesc A D)` to recover `evalBase A → Mu D`. -/
def fromTrie : (A : BaseCode) → (D : Desc) → Mu (trieDesc A D) → (evalBase A → Mu D)
  | .void,     _, _ => fun e => Empty.elim e
  | .unit,     _, t => fun () => t
  | .bool,     _, t =>
      let (⟨x₀⟩, ⟨x₁⟩) := Mu.out t
      fun (b : Bool) => if b then x₁ else x₀
  | .prod A B, D, t =>
      fun (a, b) => fromTrie B D (fromTrie A (trieDesc B D) t a) b
  | .sum A B,  D, t =>
      let (⟨tA⟩, ⟨tB⟩) := Mu.out t
      fun (s : evalBase A ⊕ evalBase B) => match s with
        | .inl a => fromTrie A D tA a
        | .inr b => fromTrie B D tB b

/-- Tabulating and looking up recovers the original function on `evalBase A`. -/
theorem fromTrie_toTrie : (A : BaseCode) → (D : Desc) → (f : evalBase A → Mu D) →
    fromTrie A D (toTrie A D f) = f
  | .void,     _, _ => funext fun (e : Empty) => Empty.elim e
  | .unit,     _, _ => funext fun (() : Unit) => rfl
  | .bool,     _, _ => funext fun (b : Bool) => by cases b <;> rfl
  | .prod A B, D, f => funext fun ((a, b) : evalBase A × evalBase B) => by
      dsimp [toTrie, fromTrie]
      rw [congrFun (fromTrie_toTrie A (trieDesc B D) (fun a' => toTrie B D (fun b' => f (a', b')))) a]
      exact congrFun (fromTrie_toTrie B D (fun b' => f (a, b'))) b
  | .sum A B,  D, f => funext fun (s : evalBase A ⊕ evalBase B) => by
      cases s with
      | inl a => exact congrFun (fromTrie_toTrie A D (fun x => f (.inl x))) a
      | inr b => exact congrFun (fromTrie_toTrie B D (fun y => f (.inr y))) b

/-- Looking up and re-tabulating recovers the exact trie `t : Mu (trieDesc A D)`. -/
theorem toTrie_fromTrie : (A : BaseCode) → (D : Desc) → (t : Mu (trieDesc A D)) →
    toTrie A D (fromTrie A D t) = t
  | .void,     _, .sup () k => by
      dsimp [toTrie, fromTrie, Mu.mk]
      exact congrArg (W.sup ()) (funext fun p => Empty.elim p)
  | .unit,     _, _ => rfl
  | .bool,     _, t => by
      dsimp [toTrie, fromTrie]
      generalize hout : Mu.out t = p
      rcases p with ⟨⟨x₀⟩, ⟨x₁⟩⟩
      dsimp
      rw [← hout]
      exact Mu.mk_out t
  | .prod A B, D, t => by
      dsimp [toTrie, fromTrie]
      have hB : (fun a => toTrie B D (fun b => fromTrie B D (fromTrie A (trieDesc B D) t a) b)) =
          fromTrie A (trieDesc B D) t :=
        funext fun a => toTrie_fromTrie B D (fromTrie A (trieDesc B D) t a)
      rw [hB]
      exact toTrie_fromTrie A (trieDesc B D) t
  | .sum A B,  D, t => by
      dsimp [toTrie, fromTrie]
      generalize hout : Mu.out t = p
      rcases p with ⟨⟨tA⟩, ⟨tB⟩⟩
      dsimp
      rw [toTrie_fromTrie A D tA, toTrie_fromTrie B D tB, ← hout]
      exact Mu.mk_out t

/-- **Positive Trie Isomorphism**: For every finite domain `A : BaseCode` and functorial
description `D : Desc`, `(evalBase A → Mu D) ≃ Mu (trieDesc A D)`. -/
def finTrie_iso (A : BaseCode) (D : Desc) :
    Equiv (evalBase A → Mu D) (Mu (trieDesc A D)) where
  toFun     := toTrie A D
  invFun    := fromTrie A D
  left_inv  := fromTrie_toTrie A D
  right_inv := toTrie_fromTrie A D

/-- Duplication of unrestricted finite-domain functions `f : evalBase A → Mu D`: first tabulates
`f` across all `|evalBase A|` inputs via `toTrie`, then duplicates the resulting trie linearly
via `dupMu (trieDesc A D)` without re-invoking `f`. -/
def dupFinDomFunc (A : BaseCode) (D : Desc) (f : evalBase A → Mu D) :
    (evalBase A → Mu D) × (evalBase A → Mu D) :=
  let (t₁, t₂) := dupMu (trieDesc A D) (toTrie A D f)
  (fromTrie A D t₁, fromTrie A D t₂)

theorem dupFinDomFunc_diag (A : BaseCode) (D : Desc) (f : evalBase A → Mu D) :
    dupFinDomFunc A D f = (f, f) := by
  unfold dupFinDomFunc
  rw [dupMu_diag (trieDesc A D) (toTrie A D f)]
  dsimp
  rw [fromTrie_toTrie A D f]

/-! ## 2. Horn A, Obstruction 1: Cantor Non-Isomorphism for Finitary Polynomial ADTs -/

/-- An anti-diagonal escapes any family indexed by a partial enumeration of its
indices. The enumeration only needs to reach each index somewhere in the domain. -/
theorem diagonal_escape {A : Type u} {X : Type v} {Y : Type w}
    (index : X → Option A) (covers : ∀ a, ∃ x, index x = some a)
    (base : Y) (alter : Y → Y) (apart : ∀ y, alter y ≠ y) (g : A → X → Y) :
    ∃ f : X → Y, ∀ a, g a ≠ f := by
  refine ⟨fun x => (index x).elim base (fun a => alter (g a x)), fun a heq => ?_⟩
  obtain ⟨x, hx⟩ := covers a
  exact apart (g a x) (by simpa only [hx, Option.elim_some] using (congrFun heq x).symm)

/-- Cantor's anti-diagonal for a sequence of Boolean streams. -/
theorem cantor_nat_bool (enum : Nat → (Nat → Bool)) :
    ∃ f : Nat → Bool, ∀ n : Nat, enum n ≠ f :=
  diagonal_escape some (fun n => ⟨n, rfl⟩) false Bool.not (by decide) enum

/-- Finitary polynomial functor descriptions (`void`, `unit`, `recVar`, `sum`, `prod`), covering
`Empty`, `Unit`, `Bool`, `Nat`, lists over finite alphabets, and finitely-branching trees. -/
inductive PolyDesc : Type where
  | void   : PolyDesc
  | unit   : PolyDesc
  | recVar : PolyDesc
  | sum    : PolyDesc → PolyDesc → PolyDesc
  | prod   : PolyDesc → PolyDesc → PolyDesc
  deriving DecidableEq, Repr

/-- Embedding of finitary polynomial descriptions into `Desc`. -/
@[reducible] def PolyDesc.toDesc : PolyDesc → Desc
  | .void     => .void
  | .unit     => .unit
  | .recVar   => .recVar
  | .sum P Q  => .sum P.toDesc Q.toDesc
  | .prod P Q => .prod P.toDesc Q.toDesc

/-- Concrete polynomial descriptions for `Unit`, `Bool`, `Nat`, `List Bool`, and binary trees. -/
def polyUnit     : PolyDesc := .unit
def polyBool     : PolyDesc := .sum .unit .unit
def polyNat      : PolyDesc := .sum .unit .recVar
def polyListBool : PolyDesc := .sum .unit (.prod (.sum .unit .unit) .recVar)
def polyBinTree  : PolyDesc := .sum .unit (.prod .recVar .recVar)

/-! ### Constructive Gödel / Polish Prefix-Free Bit Encoding of `Mu D` into `Nat` -/

/-- Bijective encoding of `List Bool` into `Nat` via dyadic digits (`1` for `false`, `2` for
`true`). -/
def bitsToNat : List Bool → Nat
  | []          => 0
  | false :: bs => 2 * bitsToNat bs + 1
  | true :: bs  => 2 * bitsToNat bs + 2

/-- Inverse decoding of `Nat` back into `List Bool`. -/
def natToBits (n : Nat) : List Bool :=
  if _ : n = 0 then
    []
  else if n % 2 = 1 then
    false :: natToBits ((n - 1) / 2)
  else
    true :: natToBits ((n - 2) / 2)
termination_by n
decreasing_by
  · omega
  · omega

theorem natToBits_bitsToNat : (bs : List Bool) → natToBits (bitsToNat bs) = bs
  | [] => by simp [bitsToNat, natToBits]
  | false :: bs => by
      have hmod : (2 * bitsToNat bs + 1) % 2 = 1 := by omega
      simp only [bitsToNat]
      rw [natToBits]
      simp [hmod, natToBits_bitsToNat bs]
  | true :: bs => by
      simp only [bitsToNat]
      rw [natToBits]
      simp [natToBits_bitsToNat bs]

/-- A partial decoder on `Nat` covers the index type of an enumeration. Any
domain mapping onto `Nat` can therefore perform the same diagonal argument. -/
theorem no_surjection_enumerable_to_fun {A : Type u} {X : Type v} {Y : Type w}
    (decode : Nat → Option A) (covers : ∀ a, ∃ n, decode n = some a)
    (index : X → Nat) (onto : Function.Surjective index)
    (base : Y) (alter : Y → Y) (apart : ∀ y, alter y ≠ y) (g : A → X → Y) :
    ¬ Function.Surjective g := by
  have hit a : ∃ x, decode (index x) = some a := by
    obtain ⟨n, hn⟩ := covers a
    obtain ⟨x, hx⟩ := onto n
    exact ⟨x, hx ▸ hn⟩
  obtain ⟨f, hf⟩ := diagonal_escape (fun x => decode (index x)) hit base alter apart g
  exact fun surj => (surj f).elim hf

/-! ### Full `Desc` Universe Countability & Cantor Non-Isomorphism -/

/-- Prefix-free bit serialization of any finite base inhabitant `evalBase A`. -/
def encodeBase : (A : BaseCode) → evalBase A → List Bool
  | .void,     e      => Empty.elim e
  | .unit,     ()     => []
  | .bool,     b      => [b]
  | .prod A B, (a, b) => encodeBase A a ++ encodeBase B b
  | .sum A _,  .inl a => false :: encodeBase A a
  | .sum _ B,  .inr b => true :: encodeBase B b

/-- Prefix-free bit parser for `evalBase A`. -/
def decodeBase : (A : BaseCode) → List Bool → Option (evalBase A × List Bool)
  | .void,     _           => none
  | .unit,     bs          => some ((), bs)
  | .bool,     []          => none
  | .bool,     b :: bs     => some (b, bs)
  | .prod A B, bs => do
      let (a, bs') ← decodeBase A bs
      let (b, rest) ← decodeBase B bs'
      return ((a, b), rest)
  | .sum _ _, [] => none
  | .sum A _, false :: bs => do
      let (a, rest) ← decodeBase A bs
      return (.inl a, rest)
  | .sum _ B, true :: bs => do
      let (b, rest) ← decodeBase B bs
      return (.inr b, rest)

theorem decodeBase_encodeBase : (A : BaseCode) → (a : evalBase A) → (rest : List Bool) →
    decodeBase A (encodeBase A a ++ rest) = some (a, rest)
  | .void,     e,      _    => Empty.elim e
  | .unit,     (),     _    => rfl
  | .bool,     _,      _    => rfl
  | .prod A B, (a, b), rest => by
      simp [encodeBase, List.append_assoc, decodeBase, decodeBase_encodeBase A a, decodeBase_encodeBase B b]
  | .sum A _,  .inl a, rest => by simp [encodeBase, decodeBase, decodeBase_encodeBase A a rest]
  | .sum _ B,  .inr b, rest => by simp [encodeBase, decodeBase, decodeBase_encodeBase B b rest]

/-- Sequential prefix-free encoding of a finite dependent product over `xs : List (evalBase A)`. -/
def encodePiList {A : BaseCode} {F : evalBase A → Type}
    (encOne : (a : evalBase A) → F a → List Bool)
    (g : (a : evalBase A) → F a) : List (evalBase A) → List Bool
  | []        => []
  | x :: rest => encOne x (g x) ++ encodePiList encOne g rest

/-- Sequential prefix-free decoding of a finite dependent product over `xs : List (evalBase A)`. -/
def decodePiList {A : BaseCode} {F : evalBase A → Type}
    (decOne : (a : evalBase A) → List Bool → Option (F a × List Bool)) :
    (xs : List (evalBase A)) → List Bool →
    Option (((a : evalBase A) → a ∈ xs → F a) × List Bool)
  | [], bs => some ((fun _ h => nomatch h), bs)
  | x :: rest, bs => do
      let (fx, bs') ← decOne x bs
      let (frest, tail) ← decodePiList decOne rest bs'
      return (fun a ha => if h : a = x then h ▸ fx
                else frest a ((List.mem_cons.mp ha).resolve_left h), tail)

/-- Parsing an encoded dependent product recovers the restriction of the original function
to the listed indices and leaves the suffix untouched. -/
theorem decodePiList_roundtrip {A : BaseCode} {F : evalBase A → Type}
    (encOne : (a : evalBase A) → F a → List Bool)
    (decOne : (a : evalBase A) → List Bool → Option (F a × List Bool))
    (g : (a : evalBase A) → F a) :
    (xs : List (evalBase A)) →
    (∀ a ∈ xs, ∀ tail : List Bool, decOne a (encOne a (g a) ++ tail) = some (g a, tail)) →
    ∀ (rest : List Bool),
      decodePiList decOne xs (encodePiList encOne g xs ++ rest) = some (fun a _ => g a, rest)
  | [], _, _ => by simp [decodePiList, encodePiList]; funext _ h; cases h
  | x :: xs, ok, rest => by
      simp only [encodePiList, List.append_assoc, decodePiList, ok x (.head _) _, bind, Option.bind_some,
        decodePiList_roundtrip encOne decOne g xs (fun a ha => ok a (.tail _ ha)) rest]
      congr 2
      funext a ha
      split <;> rename_i h
      · cases h; rfl
      · rfl

/-- Bundle of prefix-free encoders for nested `.ind E` descriptions inside `D : Desc`. -/
abbrev SubIndEnc : Desc → Type :=
  SubInd (fun E => Mu E → List Bool)

/-- Prefix-free bit serialization of one full `Desc` layer `Interp Q (List Bool)`. -/
def encodeDescLayerAux : (Q : Desc) → SubIndEnc Q → Interp Q (List Bool) → List Bool
  | .void,       _,        e      => PEmpty.elim e
  | .unit,       _,        ⟨⟩     => []
  | .const A,    _,        ⟨a⟩    => encodeBase A a
  | .ind _,      encE,     ⟨m⟩    => encE m
  | .recVar,     _,        bs     => bs
  | .prod Q₁ Q₂, (s₁, s₂), (x, y) => encodeDescLayerAux Q₁ s₁ x ++ encodeDescLayerAux Q₂ s₂ y
  | .sum Q₁ _,   (s₁, _),  .inl x => false :: encodeDescLayerAux Q₁ s₁ x
  | .sum _ Q₂,   (_, s₂),  .inr y => true :: encodeDescLayerAux Q₂ s₂ y
  | .sigma A B,  sB,       ⟨a, x⟩ => encodeBase A a ++ encodeDescLayerAux (B a) (sB a) x
  | .pi A B,     sB,       g      =>
      encodePiList (fun a v => encodeDescLayerAux (B a) (sB a) v) g (enumBase A)

/-- Structural construction of `SubIndEnc D` across `D : Desc`. -/
def buildSubIndEnc : (D : Desc) → SubIndEnc D :=
  buildSubInd (fun E sE => foldMu E (fun xs => true :: encodeDescLayerAux E sE xs))

/-- Prefix-free bit serialization of any `Mu D` in the full `Desc` universe. -/
def encodeDescBits (D : Desc) : Mu D → List Bool :=
  foldMu D (fun xs => true :: encodeDescLayerAux D (buildSubIndEnc D) xs)

/-- One layer of fuel-bounded prefix-free parsing for any `Q : Desc`, structurally recursive on `Q`. -/
def decodeDescStep
    (recMu : (E : Desc) → List Bool → Option (Mu E × List Bool))
    (D₀ : Desc) : (Q : Desc) → List Bool → Option (Interp Q (Mu D₀) × List Bool)
  | .void,       _           => none
  | .unit,       bs          => some (⟨⟩, bs)
  | .const A, bs => do
      let (a, rest) ← decodeBase A bs
      return (⟨a⟩, rest)
  | .ind E, bs => do
      let (m, rest) ← recMu E bs
      return (⟨m⟩, rest)
  | .recVar, bs => recMu D₀ bs
  | .prod P Q, bs => do
      let (x, bs') ← decodeDescStep recMu D₀ P bs
      let (y, rest) ← decodeDescStep recMu D₀ Q bs'
      return ((x, y), rest)
  | .sum _ _, [] => none
  | .sum P _, false :: bs => do
      let (x, rest) ← decodeDescStep recMu D₀ P bs
      return (.inl x, rest)
  | .sum _ Q, true :: bs => do
      let (y, rest) ← decodeDescStep recMu D₀ Q bs
      return (.inr y, rest)
  | .sigma A B, bs => do
      let (a, bs') ← decodeBase A bs
      let (x, rest) ← decodeDescStep recMu D₀ (B a) bs'
      return (⟨a, x⟩, rest)
  | .pi A B, bs => do
      let (f, rest) ← decodePiList (fun a => decodeDescStep recMu D₀ (B a)) (enumBase A) bs
      return (fun a => f a (mem_enumBase A a), rest)

/-- Fuel-indexed prefix-free parser for `Mu D` across the entire `Desc` universe. -/
def decodeDescMu : Nat → (D : Desc) → List Bool → Option (Mu D × List Bool)
  | 0,        _, _          => none
  | _ + 1,    _, []         => none
  | _ + 1,    _, false :: _ => none
  | fuel + 1, D, true :: bs =>
      match decodeDescStep (decodeDescMu fuel) D D bs with
      | some (xs, rest) => some (Mu.mk xs, rest)
      | none            => none

/-- Correctness invariant for nested `.ind E` encoders in `SubIndEnc D`. -/
abbrev SubIndEncOk : (D : Desc) → SubIndEnc D → Prop :=
  SubIndAll (fun E encE =>
    ∀ (m : Mu E) (rest : List Bool) (fuel : Nat),
      (encE m).length ≤ fuel →
      decodeDescMu fuel E (encE m ++ rest) = some (m, rest))

private theorem length_le_encodePiList_of_mem {A : BaseCode} {F : evalBase A → Type}
    (encOne : (a : evalBase A) → F a → List Bool)
    (g : (a : evalBase A) → F a) :
    {xs : List (evalBase A)} → {a : evalBase A} → a ∈ xs →
    (encOne a (g a)).length ≤ (encodePiList encOne g xs).length
  | _ :: _,    _, .head _      => by simp only [encodePiList, List.length_append]; exact Nat.le_add_right _ _
  | _ :: _,    _, .tail _ hmem => by
      simp only [encodePiList, List.length_append]
      exact Nat.le_trans (length_le_encodePiList_of_mem encOne g hmem) (Nat.le_add_left _ _)

private theorem encodePiList_comp {A : BaseCode} {F G : evalBase A → Type}
    (encG : (a : evalBase A) → G a → List Bool)
    (mapF : (a : evalBase A) → F a → G a)
    (g : (a : evalBase A) → F a) :
    (xs : List (evalBase A)) →
    encodePiList encG (fun a => mapF a (g a)) xs =
      encodePiList (fun a v => encG a (mapF a v)) g xs
  | []        => rfl
  | _ :: rest => congrArg (_ ++ ·) (encodePiList_comp encG mapF g rest)

theorem encodeDescLayerAux_min_fuel (D₀ : Desc) (enc₀ : Mu D₀ → List Bool) :
    (Q : Desc) → (sQ : SubIndEnc Q) → SubIndEncOk Q sQ →
    (xs : Interp Q (Mu D₀)) →
    AllP Q
      (fun m => PLift (∀ rest : List Bool, ∀ fuel : Nat,
        (enc₀ m).length ≤ fuel →
        decodeDescMu fuel D₀ (enc₀ m ++ rest) = some (m, rest)))
      xs →
    ∀ (rest : List Bool) (fuel : Nat),
      (encodeDescLayerAux Q sQ (fmap Q enc₀ xs)).length ≤ fuel →
      decodeDescStep (decodeDescMu fuel) D₀ Q
        (encodeDescLayerAux Q sQ (fmap Q enc₀ xs) ++ rest) = some (xs, rest)
  | .void,       _,        _,        e,      _        => PEmpty.elim e
  | .unit,       _,        _,        ⟨⟩,     _        => fun _ _ _ => rfl
  | .const A,    _,        _,        ⟨a⟩,    _        => fun rest _ _ => by
      simp [encodeDescLayerAux, fmap, decodeDescStep, decodeBase_encodeBase A a rest]
  | .ind E,      encE,     hokE,     ⟨m⟩,    _        => fun rest fuel hlen => by
      simp [encodeDescLayerAux, fmap, decodeDescStep, hokE m rest fuel hlen]
  | .recVar,     _,        _,        _,      ⟨⟨hm⟩⟩   => hm
  | .prod Q₁ Q₂, (s₁, s₂), ⟨h₁, h₂⟩, (x, y), (hx, hy) => fun rest fuel hlen => by
      simp only [encodeDescLayerAux, fmap, List.length_append] at hlen
      have ih₁ := encodeDescLayerAux_min_fuel D₀ enc₀ Q₁ s₁ h₁ x hx
        (encodeDescLayerAux Q₂ s₂ (fmap Q₂ enc₀ y) ++ rest) fuel (by omega)
      have ih₂ := encodeDescLayerAux_min_fuel D₀ enc₀ Q₂ s₂ h₂ y hy rest fuel (by omega)
      simp [encodeDescLayerAux, fmap, List.append_assoc, decodeDescStep, ih₁, ih₂]
  | .sum Q₁ Q₂,  (s₁, _),  ⟨h₁, _⟩,  .inl x, hx       => fun rest fuel hlen => by
      simp only [encodeDescLayerAux, fmap, List.length_cons] at hlen
      have ih := encodeDescLayerAux_min_fuel D₀ enc₀ Q₁ s₁ h₁ x hx rest fuel (by omega)
      simp [encodeDescLayerAux, fmap, decodeDescStep, ih]
  | .sum Q₁ Q₂,  (_, s₂),  ⟨_, h₂⟩,  .inr y, hy       => fun rest fuel hlen => by
      simp only [encodeDescLayerAux, fmap, List.length_cons] at hlen
      have ih := encodeDescLayerAux_min_fuel D₀ enc₀ Q₂ s₂ h₂ y hy rest fuel (by omega)
      simp [encodeDescLayerAux, fmap, decodeDescStep, ih]
  | .sigma A B,  sB,       hB,       ⟨a, x⟩, hx       => fun rest fuel hlen => by
      simp only [encodeDescLayerAux, fmap, List.length_append] at hlen
      have ih := encodeDescLayerAux_min_fuel D₀ enc₀ (B a) (sB a) (hB a) x hx rest fuel (by omega)
      simp [encodeDescLayerAux, fmap, List.append_assoc, decodeDescStep, decodeBase_encodeBase, ih]
  | .pi A B,     sB,       hB,       g,      hg       => fun rest fuel hlen => by
      let encOne : (a : evalBase A) → Interp (B a) (Mu D₀) → List Bool :=
        fun a v => encodeDescLayerAux (B a) (sB a) (fmap (B a) enc₀ v)
      let decOne : (a : evalBase A) → List Bool → Option (Interp (B a) (Mu D₀) × List Bool) :=
        fun a bs' => decodeDescStep (decodeDescMu fuel) D₀ (B a) bs'
      have hpi_eq :
          encodeDescLayerAux (.pi A B) sB (fmap (.pi A B) enc₀ g) =
            encodePiList encOne g (enumBase A) :=
        encodePiList_comp (fun a v => encodeDescLayerAux (B a) (sB a) v)
          (fun a v => fmap (B a) enc₀ v) g (enumBase A)
      rw [hpi_eq] at hlen ⊢
      have hok : ∀ a ∈ enumBase A, ∀ tail : List Bool,
          decOne a (encOne a (g a) ++ tail) = some (g a, tail) := fun a ha tail =>
        encodeDescLayerAux_min_fuel D₀ enc₀ (B a) (sB a) (hB a) (g a) (hg a) tail fuel
          (Nat.le_trans (length_le_encodePiList_of_mem encOne g ha) hlen)
      simp [decodeDescStep, decodePiList_roundtrip encOne decOne g (enumBase A) hok rest, decOne]

theorem decodeDescMu_at_length_aux (D : Desc) (sD : SubIndEnc D) (hsD : SubIndEncOk D sD)
    (m : Mu D) :
    let enc := foldMu D (fun xs => true :: encodeDescLayerAux D sD xs)
    ∀ (rest : List Bool) (fuel : Nat),
      (enc m).length ≤ fuel →
      decodeDescMu fuel D (enc m ++ rest) = some (m, rest) := by
  let enc := foldMu D (fun xs => true :: encodeDescLayerAux D sD xs)
  exact elimMuSort D
    (P := fun x => ∀ (rest : List Bool) (fuel : Nat),
      (enc x).length ≤ fuel →
      decodeDescMu fuel D (enc x ++ rest) = some (x, rest))
    (fun xs ih rest fuel hlen => by
      have henc : enc (Mu.mk xs) = true :: encodeDescLayerAux D sD (fmap D enc xs) :=
        foldMu_beta D _ xs
      rw [henc] at hlen ⊢
      cases fuel with
      | zero => simp at hlen
      | succ f =>
        simp only [List.length_cons] at hlen
        have hsub := encodeDescLayerAux_min_fuel D enc D sD hsD xs ih rest f (by omega)
        rw [List.cons_append, decodeDescMu, hsub])
    m

theorem buildSubIndEnc_ok : (D : Desc) → SubIndEncOk D (buildSubIndEnc D) :=
  buildSubInd_all _ decodeDescMu_at_length_aux

/-- Total computable encoder `Mu D → Nat` for ANY description `D : Desc`. -/
def encodeDescNat (D : Desc) (m : Mu D) : Nat :=
  bitsToNat (encodeDescBits D m)

/-- Total computable partial decoder `Nat → Option (Mu D)` for ANY description `D : Desc`. -/
def decodeDescNat (D : Desc) (n : Nat) : Option (Mu D) :=
  let bs := natToBits n
  match decodeDescMu bs.length D bs with
  | some (m, []) => some m
  | _            => none

/-- Constructive retraction `decodeDescNat D (encodeDescNat D m) = some m` for every `D : Desc`. -/
theorem decodeDescNat_encodeDescNat (D : Desc) (m : Mu D) :
    decodeDescNat D (encodeDescNat D m) = some m := by
  unfold decodeDescNat encodeDescNat
  rw [natToBits_bitsToNat]
  have h := decodeDescMu_at_length_aux D (buildSubIndEnc D) (buildSubIndEnc_ok D) m []
    (encodeDescBits D m).length (Nat.le_refl _)
  rw [List.append_nil] at h
  change decodeDescMu (encodeDescBits D m).length D (encodeDescBits D m) = some (m, []) at h
  simp [h]

/-- **Countability of the Entire Strictly Positive `Desc` Universe**: Every initial algebra
`Mu D` (including finite constants, nested `.ind`, dependent `.sigma`, and finite-arity `.pi`)
injects constructively into `Nat`. -/
theorem descMu_enumerable (D : Desc) :
    ∃ encode : Mu D → Nat, Function.Injective encode := by
  refine ⟨encodeDescNat D, fun x y h => ?_⟩
  exact Option.some.inj ((decodeDescNat_encodeDescNat D x).symm.trans
    ((congrArg (decodeDescNat D) h).trans (decodeDescNat_encodeDescNat D y)))

/-- No initial algebra enumerates all functions from a domain mapping onto `Nat`
to a codomain with two distinguishable values. Only equality with `y₀` is tested. -/
theorem no_surjection_desc_adt_to_fun (D : Desc) {X : Type u} {Y : Type v}
    (index : X → Nat) (onto : Function.Surjective index)
    (y₀ y₁ : Y) [DecidablePred (· = y₀)] (hne : y₀ ≠ y₁) (g : Mu D → X → Y) :
    ¬ Function.Surjective g :=
  no_surjection_enumerable_to_fun (decodeDescNat D)
    (fun m => ⟨encodeDescNat D m, decodeDescNat_encodeDescNat D m⟩) index onto y₀
    (fun y => if y = y₀ then y₁ else y₀)
    (fun y => by
      by_cases h : y = y₀
      · subst y; simpa using hne.symm
      · simpa [h] using Ne.symm h) g

/-- **Horn A, Obstruction 1 (Full `Desc` Universe)**: There is no surjection from ANY initial
algebra `Mu D` (`D : Desc`) onto `Nat → Bool`. -/
theorem no_surjection_desc_adt_to_nat_bool (D : Desc)
    (g : Mu D → (Nat → Bool)) :
    ¬ Function.Surjective g :=
  no_surjection_desc_adt_to_fun D id (fun n => ⟨n, rfl⟩) false true Bool.false_ne_true g

/-- **Horn A, Obstruction 1 (No Full-`Desc` ADT Decomposition of `Nat → Bool`)**: No initial
algebra `Mu D` in the entire strictly positive `Desc` universe is isomorphic to `Nat → Bool`. -/
theorem no_iso_desc_adt_to_nat_bool (D : Desc) :
    ¬ Nonempty (Equiv (Mu D) (Nat → Bool)) :=
  fun ⟨e⟩ => no_surjection_desc_adt_to_nat_bool D e.toFun (fun f => ⟨e.invFun f, e.right_inv f⟩)

/-- **Countability of Finitary Polynomial ADTs**: Every `Mu P.toDesc` injects constructively
into `Nat`, obtained directly by instantiating `descMu_enumerable` at `P.toDesc`. -/
theorem finitaryMu_enumerable (P : PolyDesc) :
    ∃ encode : Mu P.toDesc → Nat, Function.Injective encode :=
  descMu_enumerable P.toDesc

/-- **Horn A, Obstruction 1 (Constructive Polynomial Form)**: There is no surjection from any
finitary polynomial initial algebra `Mu P.toDesc` onto `Nat → Bool`. -/
theorem no_surjection_finitary_adt_to_nat_bool (P : PolyDesc)
    (g : Mu P.toDesc → (Nat → Bool)) :
    ¬ Function.Surjective g :=
  no_surjection_desc_adt_to_nat_bool P.toDesc g

/-- **Horn A, Obstruction 1 (No ADT Decomposition of `Nat → Bool`)**: No finitary polynomial
ADT `Mu P.toDesc` is isomorphic to `Nat → Bool`. -/
theorem no_iso_poly_adt_to_nat_bool (P : PolyDesc) :
    ¬ Nonempty (Equiv (Mu P.toDesc) (Nat → Bool)) :=
  no_iso_desc_adt_to_nat_bool P.toDesc

/-! ## 3. Horn A, Obstruction 2: Finite observations in adaptive query trees -/

/-- Removing a specified occurrence uses only its membership proof. In particular,
the finite pigeonhole contradiction does not require decidable equality on `X`. -/
private theorem pigeonhole {X : Type u} (g : Nat → X) (inj : Function.Injective g) :
    (n : Nat) → (xs : List X) → xs.length ≤ n → (∀ i ≤ n, g i ∈ xs) → False
  | 0, xs, len, mem => by
      have h := List.length_pos_of_mem (mem 0 (by decide))
      omega
  | n + 1, xs, len, mem => by
      obtain ⟨l, r, rfl⟩ := List.append_of_mem (mem (n + 1) (by omega))
      apply pigeonhole g inj n (l ++ r) (by simp only [List.length_append, List.length_cons] at len ⊢; omega)
      intro i hi
      have ne : g i ≠ g (n + 1) := fun e => (Nat.ne_of_lt (by omega : i < n + 1)) (inj e)
      simpa only [List.mem_append, List.mem_cons, ne, false_or] using mem i (by omega)

/-- No list of length at most `n` contains the first `n + 1` values of an injection. -/
theorem pigeonhole_list_bound {X : Type u}
    (n : Nat) {xs : List X} (len : xs.length ≤ n)
    {g : Nat → X} (inj : Function.Injective g) (mem : ∀ i ≤ n, g i ∈ xs) : False :=
  pigeonhole g inj n xs len mem

/-- Bounded search among the first `xs.length + 1` values of an injection
produces a coordinate outside the list. -/
theorem exists_notMem_of_injective {X : Type u} [DecidableEq X]
    (g : Nat → X) (inj : Function.Injective g) (xs : List X) : ∃ x, x ∉ xs := by
  by_cases h : ∃ i : Fin (xs.length + 1), g i ∉ xs
  · obtain ⟨i, hi⟩ := h
    exact ⟨g i, hi⟩
  · exact False.elim (pigeonhole g inj xs.length xs (Nat.le_refl _) fun i hi =>
      Decidable.byContradiction fun hn => h ⟨⟨i, by omega⟩, hn⟩)

/-- Well-founded adaptive queries. Each answer selects a continuation. Different
runs of the same tree may have arbitrarily large finite lengths. -/
inductive QueryTree (X : Type u) (Y : Type v) (R : Type w) : Type (max u v w) where
  | pure (r : R)
  | ask (x : X) (next : Y → QueryTree X Y R)

namespace QueryTree

variable {X : Type u} {Y : Type v} {R : Type w}

def eval (d : QueryTree X Y R) (f : X → Y) : R :=
  match d with
  | .pure r => r
  | .ask x next => (next (f x)).eval f

/-- The actual queries, including repeated queries, in execution order. -/
def queries (d : QueryTree X Y R) (f : X → Y) : List X :=
  match d with
  | .pure _ => []
  | .ask x next => x :: (next (f x)).queries f

/-- Agreement along one execution suffices for equality of its result. -/
theorem eval_congr (d : QueryTree X Y R) (f g : X → Y)
    (agree : ∀ x ∈ d.queries f, f x = g x) : d.eval f = d.eval g := by
  induction d with
  | pure => rfl
  | ask x next ih =>
    have hx := agree x (.head _)
    simpa only [eval, ← hx] using ih (f x) (fun q hq => agree q (.tail _ hq))

/-- On finite and infinite domains alike, any coordinate outside this particular
run can be set to an arbitrary answer without changing the result. -/
theorem eval_update_of_notMem [DecidableEq X] (d : QueryTree X Y R) (f : X → Y)
    {x : X} (hx : x ∉ d.queries f) (y : Y) :
    d.eval (fun q => if q = x then y else f q) = d.eval f :=
  (d.eval_congr f _ fun q hq => (ite_eq_right (fun eq : q = x => hx (eq ▸ hq))).symm).symm

/-- Over a domain admitting a fresh point outside every list, every execution
leaves one coordinate completely free. This holds at every input oracle. -/
theorem free_coordinate [DecidableEq X] (fresh : ∀ xs : List X, ∃ x, x ∉ xs)
    (d : QueryTree X Y R) (f : X → Y) :
    ∃ x, ∀ y : Y, d.eval (fun q => if q = x then y else f q) = d.eval f := by
  obtain ⟨x, hx⟩ := fresh (d.queries f)
  exact ⟨x, d.eval_update_of_notMem f hx⟩

/-- Two distinct answers suffice for a collision, without deciding equality of answers. -/
theorem collision [DecidableEq X] (fresh : ∀ xs : List X, ∃ x, x ∉ xs)
    (y₀ y₁ : Y) (hne : y₀ ≠ y₁) (d : QueryTree X Y R) :
    ∃ f g : X → Y, f ≠ g ∧ d.eval f = d.eval g := by
  obtain ⟨x, hx⟩ := d.free_coordinate fresh (fun _ => y₀)
  refine ⟨fun _ => y₀, _, fun eq => hne ?_, (hx y₁).symm⟩
  simpa only [ite_true] using congrFun eq x

/-- No decoder can reconstruct all inputs. Projecting either output of a proposed
duplicator is one such decoder. This form only needs an inequality in `Y`. -/
theorem no_leftInverse [DecidableEq X] (fresh : ∀ xs : List X, ∃ x, x ∉ xs)
    (y₀ y₁ : Y) (hne : y₀ ≠ y₁) (proj : R → X → Y) (d : QueryTree X Y R) :
    ¬ ∀ f, proj (d.eval f) = f := by
  obtain ⟨f, g, ne, eq⟩ := d.collision fresh y₀ y₁ hne
  exact fun inv => ne ((inv f).symm.trans ((congrArg proj eq).trans (inv g)))

/-- A fixed-point-free change of answer gives a counterexample to any proposed
reconstruction from the output, witnessed at a coordinate the execution missed. -/
theorem no_section [DecidableEq X] (fresh : ∀ xs : List X, ∃ x, x ∉ xs)
    (base : Y) (alter : Y → Y) (apart : ∀ y, alter y ≠ y)
    (proj : R → X → Y) (d : QueryTree X Y R) :
    ∃ f : X → Y, proj (d.eval f) ≠ f := by
  obtain ⟨x, hx⟩ := d.free_coordinate fresh (fun _ => base)
  let b := proj (d.eval (fun _ => base)) x
  refine ⟨fun q => if q = x then alter b else base, fun eq => apart b ?_⟩
  rw [hx (alter b)] at eq
  simpa only [ite_true] using (congrFun eq x).symm

end QueryTree

/-- Underlying inductive decision tree parameterized by output type `R : Type` and indexed
by query budget `k : Nat`, living predicatively in `Type 0`. -/
inductive BoundedQueryTree (R : Type) : Nat → Type where
  | pure {k : Nat} (r : R) : BoundedQueryTree R k
  | ask  {k : Nat} (q : Nat) (kTrue kFalse : BoundedQueryTree R k) :
      BoundedQueryTree R (k + 1)

/-- Adaptive `k`-query decision-tree model of a bounded-usage consumer of a black-box function
`f : Nat → Bool`, permitted to query `f` at **at most `k`** adaptively chosen inputs. -/
abbrev BoundedQuery (k : Nat) (R : Type) : Type :=
  BoundedQueryTree R k

abbrev BoundedQuery.pure {k : Nat} {R : Type} (r : R) : BoundedQuery k R :=
  BoundedQueryTree.pure r

abbrev BoundedQuery.ask {k : Nat} {R : Type} (q : Nat)
    (kTrue kFalse : BoundedQuery k R) : BoundedQuery (k + 1) R :=
  BoundedQueryTree.ask q kTrue kFalse

/-- Operational semantics of an adaptive `k`-query consumer against `f : Nat → Bool`. -/
def evalBQ {k : Nat} {R : Type} : BoundedQuery k R → (Nat → Bool) → R
  | .pure r,             _ => r
  | .ask q kTrue kFalse, f => if f q then evalBQ kTrue f else evalBQ kFalse f

/-- Forgetting the static budget preserves each binary decision. -/
def BoundedQuery.toQueryTree {k : Nat} {R : Type} : BoundedQuery k R → QueryTree Nat Bool R
  | .pure r => .pure r
  | .ask q t f => .ask q fun b => if b then t.toQueryTree else f.toQueryTree

theorem BoundedQuery.eval_toQueryTree {k : Nat} {R : Type} (d : BoundedQuery k R) (f : Nat → Bool) :
    d.toQueryTree.eval f = evalBQ d f := by
  induction d with
  | pure => rfl
  | ask q _ _ ht hf =>
    cases h : f q <;> simp only [toQueryTree, QueryTree.eval, evalBQ, h] <;> assumption

/-- Every finite list of natural numbers omits `max + 1`. -/
theorem exists_fresh_nat (xs : List Nat) : ∃ n, n ∉ xs :=
  ⟨xs.max?.getD 0 + 1, fun h => Nat.not_succ_le_self _ (List.le_max?_getD_of_mem h)⟩

/-- **Constructive Collision Lemma (`boundedQuery_collision`)**:
For **every** finite query budget `k : Nat`, every output type `R`, and every adaptive
`k`-query decision tree `d : BoundedQuery k R`, there exist two constructively distinct
functions `f₁ ≠ f₂ : Nat → Bool` on which `d` yields the exact same output. -/
theorem boundedQuery_collision (k : Nat) {R : Type} (d : BoundedQuery k R) :
    ∃ f₁ f₂ : Nat → Bool, f₁ ≠ f₂ ∧ evalBQ d f₁ = evalBQ d f₂ := by
  simpa only [BoundedQuery.eval_toQueryTree] using
    d.toQueryTree.collision exists_fresh_nat false true Bool.false_ne_true

/-- Constructive anti-section helper: no `k`-query consumer composed with any projection
`proj : R → (Nat → Bool)` can agree with `id` on all `f : Nat → Bool`. -/
theorem no_boundedQuery_section {k : Nat} {R : Type}
    (proj : R → (Nat → Bool)) (d : BoundedQuery k R) :
    ∃ f : Nat → Bool, proj (evalBQ d f) ≠ f := by
  simpa only [BoundedQuery.eval_toQueryTree] using
    d.toQueryTree.no_section exists_fresh_nat false Bool.not (by decide) proj

/-- **No Finite-Query Reconstruction (`no_boundedQuery_id`)**:
For every `k : Nat`, no `k`-query adaptive consumer can even reconstruct `f : Nat → Bool`
faithfully (as an injective black-box copy). -/
theorem no_boundedQuery_id (k : Nat) (d : BoundedQuery k (Nat → Bool)) :
    ∃ f : Nat → Bool, evalBQ d f ≠ f :=
  no_boundedQuery_section id d

/-- **Horn A, Obstruction 2 (Arbitrary Finite `k`, `no_boundedQuery_dup`)**:
For **every** finite query budget `k : Nat` and **every** adaptive `k`-query decision tree
`d : BoundedQuery k ((Nat → Bool) × (Nat → Bool))`, there constructively exists an explicit
`f : Nat → Bool` such that `evalBQ d f ≠ (f, f)`. -/
theorem no_boundedQuery_dup (k : Nat)
    (d : BoundedQuery k ((Nat → Bool) × (Nat → Bool))) :
    ∃ f : Nat → Bool, evalBQ d f ≠ (f, f) :=
  let ⟨f, hf⟩ := no_boundedQuery_section Prod.fst d
  ⟨f, fun h => hf (congrArg Prod.fst h)⟩

/-- Existential negation form for arbitrary finite `k : Nat`. -/
theorem no_boundedQuery_dup_nat_bool (k : Nat) :
    ¬ ∃ d : BoundedQuery k ((Nat → Bool) × (Nat → Bool)),
      ∀ f : Nat → Bool, evalBQ d f = (f, f) := by
  rintro ⟨d, hd⟩
  obtain ⟨f, hf⟩ := no_boundedQuery_dup k d
  exact hf (hd f)

/-- Single-query (`k = 1`) specialization of `BoundedQuery` modeling linear black-box access
`f :¹ Nat ⊸ Bool`. -/
abbrev OneQuery (R : Type) : Type := BoundedQuery 1 R

/-- Single-query evaluation (`evalBQ` specialized to `k = 1`). -/
abbrev eval1Q {R : Type} (d : OneQuery R) (f : Nat → Bool) : R := evalBQ d f

/-- **Horn A, Obstruction 2 (`k = 1` Linear Corollary `no_oneQuery_dup`)**:
No single-query consumer of `f : Nat → Bool` can implement duplication `f ↦ (f, f)`. -/
theorem no_oneQuery_dup (d : OneQuery ((Nat → Bool) × (Nat → Bool))) :
    ∃ f : Nat → Bool, eval1Q d f ≠ (f, f) :=
  no_boundedQuery_dup 1 d

/-- Existential negation form (`no_single_query_dup_nat_bool`). -/
theorem no_single_query_dup_nat_bool :
    ¬ ∃ d : OneQuery ((Nat → Bool) × (Nat → Bool)), ∀ f : Nat → Bool, eval1Q d f = (f, f) :=
  no_boundedQuery_dup_nat_bool 1

/-! ## 4. Horn B: Pigeonhole Obstruction to Hosting Peano `Nat` in Any `BaseCode` -/

/-- Specification of a Peano Dedekind-infinite structure on a type `X` (zero and an injective
non-zero successor). -/
structure HasPeano (X : Type u) : Type u where
  zero         : X
  succ         : X → X
  succ_inj     : Function.Injective succ
  succ_ne_zero : ∀ x : X, succ x ≠ zero

/-- `Mu .natDesc` carries a genuine `HasPeano` structure. -/
def muNat_hasPeano : HasPeano (Mu .natDesc) where
  zero := zeroMu
  succ := succMu
  succ_inj := by
    intro m n h
    have hout : Mu.out (succMu m) = Mu.out (succMu n) := congrArg Mu.out h
    change Sum.inr (α := PUnit) m = Sum.inr n at hout
    injection hout
  succ_ne_zero := fun x h => natMu_zero_ne_succ x h.symm

/-- Canonical numeral embedding `Nat → X` induced by any `HasPeano X`. -/
def peanoEmbed {X : Type u} (hp : HasPeano X) : Nat → X
  | 0     => hp.zero
  | n + 1 => hp.succ (peanoEmbed hp n)

/-- Every `HasPeano X` induces an injection `Nat → X`. -/
theorem peanoEmbed_injective {X : Type u} (hp : HasPeano X) :
    Function.Injective (peanoEmbed hp) := by
  intro m
  induction m with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ n' => exact False.elim (hp.succ_ne_zero (peanoEmbed hp n') h.symm)
  | succ m' ih =>
    intro n h
    cases n with
    | zero => exact False.elim (hp.succ_ne_zero (peanoEmbed hp m') h)
    | succ n' => exact congrArg Nat.succ (ih (hp.succ_inj h))

/-- Numerals supply a fresh point for adaptive queries on any discrete Peano domain. -/
theorem HasPeano.exists_notMem {X : Type u} [DecidableEq X] (hp : HasPeano X) :
    ∀ xs : List X, ∃ x, x ∉ xs :=
  exists_notMem_of_injective (peanoEmbed hp) (peanoEmbed_injective hp)

/-- No infinite sequence `Nat → evalBase A` can be injective. -/
theorem no_injective_nat_to_finDom (A : BaseCode) :
    ¬ ∃ f : Nat → evalBase A, Function.Injective f := by
  rintro ⟨f, hf⟩
  exact pigeonhole_list_bound (enumBase A).length (Nat.le_refl _) hf
    (fun i _ => mem_enumBase A (f i))

/-- An exhaustively listed type admits no Peano structure, even without decidable equality. -/
theorem no_peano_of_list_enumerable {X : Type u} (xs : List X) (covers : ∀ x, x ∈ xs) :
    ¬ Nonempty (HasPeano X) :=
  fun ⟨hp⟩ => pigeonhole (peanoEmbed hp) (peanoEmbed_injective hp)
    xs.length xs (Nat.le_refl _) (fun i _ => covers (peanoEmbed hp i))

/-- **Semantic Horn B (`no_peano_in_finDom`)**: No finite domain `evalBase A` (for which
generalized tries `finTrie_iso` exist) can carry a Peano `Nat` structure (`HasPeano`), independent
of syntactic presentation. -/
theorem no_peano_in_finDom (A : BaseCode) : ¬ Nonempty (HasPeano (evalBase A)) :=
  no_peano_of_list_enumerable (enumBase A) (mem_enumBase A)

/-- Corollary: `Mu .natDesc` cannot inject into any finite domain `evalBase A`. -/
theorem no_injective_muNat_to_finDom (A : BaseCode) :
    ¬ ∃ f : Mu .natDesc → evalBase A, Function.Injective f := by
  rintro ⟨f, hf⟩
  have hinj : Function.Injective (fun n => f (peanoEmbed muNat_hasPeano n)) :=
    fun _ _ h => peanoEmbed_injective muNat_hasPeano (hf h)
  exact no_injective_nat_to_finDom A ⟨_, hinj⟩

end DisplayedSelf.Functorial.Dilemma
