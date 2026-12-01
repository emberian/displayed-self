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
   When the domain `A : FinDom` is built from finite non-recursive types (`0`, `1`, `Bool`,
   `A + B`, `A × B`) and the codomain is `Mu D`, the function space `evalFinDom A → Mu D`
   is constructively isomorphic to `Mu (trieDesc A D)` via generalized tries (Hinze 2000;
   Connelly & Morris 1995) and hence inherits catamorphic duplication `dupMu`.

2. **Horn A (Infinite Domains Allowed in Function Spaces, e.g., `Nat → Bool`)**:
   - *Obstruction 1 — Cardinality / Cantor Diagonalization (`no_iso_poly_adt_to_nat_bool`)*:
     Every finitary polynomial initial algebra `Mu P.toDesc` (`Unit`, `Bool`, `Nat`, `List`,
     finitely-branching trees) retracts constructively onto a subset of `Nat` and is therefore
     countable, whereas `Nat → Bool` admits no surjection from `Nat` (`cantor_nat_bool`).
     Consequently, `Nat → Bool` cannot be decomposed into any finitary ADT `Mu P.toDesc`.
   - *Obstruction 2 — Single-Query Linear Non-Duplicability (`no_oneQuery_dup`)*:
     Unlike a concrete value `n : Nat` whose `n` successor constructors can be traversed by a
     catamorphism to build `(n, n)`, a linear/single-evaluation black-box consumer of
     `f :¹ Nat ⊸ Bool` can inspect `f` at **at most one** input `q : Nat`, which provably
     cannot reconstruct `(f, f)` across all `f : Nat → Bool`.

3. **Horn B (Restricting `Π`-Domains to Finite Types `FinDom` — `no_peano_in_finDom`)**:
   By constructive Pigeonhole over `enumFinDom A`, no finite trie-decomposable domain
   `evalFinDom A` can carry a Dedekind-infinite Peano `(zero, succ)` structure (`HasPeano`),
   nor receive an injection from `Mu .natDesc`. Hence any restriction limiting `Π`-domains to
   finite trie-decomposable types provably excludes every Peano `Nat` domain required to state
   dependent `Self`-encoded `Nat` (`K : Nat → U` and `Π(m : Nat)`).
-/

namespace DisplayedSelf.Functorial.Dilemma

open DisplayedSelf.Functorial.Desc

/-! ## 1. Positive Result: Generalized Tries for Finite Domains (`finTrie_iso`) -/

/-- Grammar of finite, non-recursive domains whose function spaces decompose into ADTs via
exponentiation laws (`0 → X ≅ 1`, `1 → X ≅ X`, `(A + B) → X ≅ (A → X) × (B → X)`,
`(A × B) → X ≅ A → (B → X)`). -/
inductive FinDom : Type where
  | void : FinDom
  | unit : FinDom
  | bool : FinDom
  | sum  : FinDom → FinDom → FinDom
  | prod : FinDom → FinDom → FinDom
  deriving DecidableEq, Repr

/-- Type interpretation of finite domains `FinDom`. -/
@[reducible] def evalFinDom : FinDom → Type
  | .void     => Empty
  | .unit     => Unit
  | .bool     => Bool
  | .sum A B  => evalFinDom A ⊕ evalFinDom B
  | .prod A B => evalFinDom A × evalFinDom B

/-- Generalized trie functor description representing `evalFinDom A → Mu D` inside `Desc`. -/
@[reducible] def trieDesc : FinDom → Desc → Desc
  | .void,     _ => .unit
  | .unit,     D => D
  | .bool,     D => .prod (.ind D) (.ind D)
  | .sum A B,  D => .prod (.ind (trieDesc A D)) (.ind (trieDesc B D))
  | .prod A B, D => trieDesc A (trieDesc B D)

/-- Tabulate a function `f : evalFinDom A → Mu D` into the ADT `Mu (trieDesc A D)`. -/
def toTrie : (A : FinDom) → (D : Desc) → (evalFinDom A → Mu D) → Mu (trieDesc A D)
  | .void,     _, _ => Mu.mk ⟨⟩
  | .unit,     _, f => f ()
  | .bool,     _, f => Mu.mk (⟨f false⟩, ⟨f true⟩)
  | .sum A B,  D, f =>
      Mu.mk (⟨toTrie A D (fun a => f (.inl a))⟩, ⟨toTrie B D (fun b => f (.inr b))⟩)
  | .prod A B, D, f =>
      toTrie A (trieDesc B D) (fun a => toTrie B D (fun b => f (a, b)))

/-- Look up an argument in a trie `t : Mu (trieDesc A D)` to recover `evalFinDom A → Mu D`. -/
def fromTrie : (A : FinDom) → (D : Desc) → Mu (trieDesc A D) → (evalFinDom A → Mu D)
  | .void,     _, _ => fun e => Empty.elim e
  | .unit,     _, t => fun () => t
  | .bool,     _, t =>
      let (⟨x₀⟩, ⟨x₁⟩) := Mu.out t
      fun (b : Bool) => if b then x₁ else x₀
  | .sum A B,  D, t =>
      let (⟨tA⟩, ⟨tB⟩) := Mu.out t
      fun s => match s with
        | .inl a => fromTrie A D tA a
        | .inr b => fromTrie B D tB b
  | .prod A B, D, t =>
      fun (a, b) => fromTrie B D (fromTrie A (trieDesc B D) t a) b

/-- Tabulating and looking up recovers the original function on `evalFinDom A`. -/
theorem fromTrie_toTrie : (A : FinDom) → (D : Desc) → (f : evalFinDom A → Mu D) →
    fromTrie A D (toTrie A D f) = f
  | .void,     _, f => funext fun e => Empty.elim e
  | .unit,     _, f => funext fun () => rfl
  | .bool,     _, f => funext fun b => by cases b <;> rfl
  | .sum A B,  D, f => funext fun s => by
      cases s with
      | inl a => exact congrFun (fromTrie_toTrie A D (fun x => f (.inl x))) a
      | inr b => exact congrFun (fromTrie_toTrie B D (fun y => f (.inr y))) b
  | .prod A B, D, f => by
      dsimp [toTrie, fromTrie]
      funext ⟨a, b⟩
      have hA := congrFun (fromTrie_toTrie A (trieDesc B D)
        (fun a' => toTrie B D (fun b' => f (a', b')))) a
      rw [hA]
      exact congrFun (fromTrie_toTrie B D (fun b' => f (a, b'))) b

/-- Looking up and re-tabulating recovers the exact trie `t : Mu (trieDesc A D)`. -/
theorem toTrie_fromTrie : (A : FinDom) → (D : Desc) → (t : Mu (trieDesc A D)) →
    toTrie A D (fromTrie A D t) = t
  | .void,     _, .sup () k => by
      dsimp [toTrie, fromTrie, Mu.mk]
      exact congrArg (W.sup ()) (funext fun p => Empty.elim p)
  | .unit,     _, _ => rfl
  | .bool,     D, t => by
      dsimp [toTrie, fromTrie]
      generalize hout : Mu.out t = p
      rcases p with ⟨⟨x₀⟩, ⟨x₁⟩⟩
      dsimp
      rw [← hout]
      exact Mu.mk_out t
  | .sum A B,  D, t => by
      dsimp [toTrie, fromTrie]
      generalize hout : Mu.out t = p
      rcases p with ⟨⟨tA⟩, ⟨tB⟩⟩
      dsimp
      rw [toTrie_fromTrie A D tA, toTrie_fromTrie B D tB, ← hout]
      exact Mu.mk_out t
  | .prod A B, D, t => by
      dsimp [toTrie, fromTrie]
      have hB : (fun a => toTrie B D (fun b => fromTrie B D (fromTrie A (trieDesc B D) t a) b)) =
          fromTrie A (trieDesc B D) t :=
        funext fun a => toTrie_fromTrie B D (fromTrie A (trieDesc B D) t a)
      rw [hB]
      exact toTrie_fromTrie A (trieDesc B D) t

/-- **Positive Trie Isomorphism**: For every finite domain `A : FinDom` and functorial
description `D : Desc`, `(evalFinDom A → Mu D) ≃ Mu (trieDesc A D)`. -/
def finTrie_iso (A : FinDom) (D : Desc) :
    Equiv (evalFinDom A → Mu D) (Mu (trieDesc A D)) where
  toFun     := toTrie A D
  invFun    := fromTrie A D
  left_inv  := fromTrie_toTrie A D
  right_inv := toTrie_fromTrie A D

/-- Duplicability of finite-domain functions into `Mu D` induced purely via `trieDesc` and
`dupMu`. -/
def dupFinDomFunc (A : FinDom) (D : Desc) (f : evalFinDom A → Mu D) :
    (evalFinDom A → Mu D) × (evalFinDom A → Mu D) :=
  let (t₁, t₂) := dupMu (trieDesc A D) (toTrie A D f)
  (fromTrie A D t₁, fromTrie A D t₂)

theorem dupFinDomFunc_diag (A : FinDom) (D : Desc) (f : evalFinDom A → Mu D) :
    dupFinDomFunc A D f = (f, f) := by
  unfold dupFinDomFunc
  rw [dupMu_diag (trieDesc A D) (toTrie A D f)]
  dsimp
  rw [fromTrie_toTrie A D f]

/-! ## 2. Horn A, Obstruction 1: Cantor Non-Isomorphism for Finitary Polynomial ADTs -/

/-- **Cantor's Diagonal Theorem on `Nat → Bool`**: For every countable sequence of boolean
streams `enum : Nat → (Nat → Bool)`, the anti-diagonal stream `fun n => !(enum n n)` differs
from `enum n` for every `n : Nat` (100% constructive, zero classical axioms). -/
theorem cantor_nat_bool (enum : Nat → (Nat → Bool)) :
    ∃ f : Nat → Bool, ∀ n : Nat, enum n ≠ f := by
  refine ⟨fun n => !(enum n n), fun n h => ?_⟩
  have hdiag : enum n n = !(enum n n) := congrFun h n
  cases hval : enum n n <;> simp [hval] at hdiag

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

/-! ### Constructive Gödel / Polish Prefix-Free Bit Encoding of `Mu P.toDesc` into `Nat` -/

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

/-- Polish prefix-free bit serialization of one polynomial layer `Interp Q.toDesc (List Bool)`. -/
def encodePolyLayer : (Q : PolyDesc) → Interp Q.toDesc (List Bool) → List Bool
  | .void,       e      => PEmpty.elim e
  | .unit,       ⟨⟩     => []
  | .recVar,     bs     => bs
  | .sum Q₁ _,   .inl x => false :: encodePolyLayer Q₁ x
  | .sum _ Q₂,   .inr y => true :: encodePolyLayer Q₂ y
  | .prod Q₁ Q₂, (x, y) => encodePolyLayer Q₁ x ++ encodePolyLayer Q₂ y

/-- Prefix-free bit serialization of `Mu P.toDesc`: every `Mu.mk` node emits a leading `true`
marker bit so recursion depth is strictly bounded by bit-list length. -/
def encodePolyBits (P : PolyDesc) : Mu P.toDesc → List Bool :=
  foldMu P.toDesc (fun xs => true :: encodePolyLayer P xs)

/-- Fuel-bounded Polish bit parser for `Interp Q.toDesc (Mu P₀.toDesc)`. -/
def decodePolyLayer (P₀ : PolyDesc) :
    Nat → (Q : PolyDesc) → List Bool → Option (Interp Q.toDesc (Mu P₀.toDesc) × List Bool)
  | _,        .void,       _           => none
  | _,        .unit,       bs          => some (⟨⟩, bs)
  | 0,        .recVar,     _           => none
  | _ + 1,    .recVar,     []          => none
  | _ + 1,    .recVar,     false :: _  => none
  | fuel + 1, .recVar,     true :: bs  =>
      match decodePolyLayer P₀ fuel P₀ bs with
      | some (xs, rest) => some (Mu.mk xs, rest)
      | none            => none
  | _,        .sum _ _,    []          => none
  | fuel,     .sum Q₁ _,   false :: bs =>
      match decodePolyLayer P₀ fuel Q₁ bs with
      | some (x, rest) => some (.inl x, rest)
      | none           => none
  | fuel,     .sum _ Q₂,   true :: bs  =>
      match decodePolyLayer P₀ fuel Q₂ bs with
      | some (y, rest) => some (.inr y, rest)
      | none           => none
  | fuel,     .prod Q₁ Q₂, bs          =>
      match decodePolyLayer P₀ fuel Q₁ bs with
      | some (x, bs') =>
          match decodePolyLayer P₀ fuel Q₂ bs' with
          | some (y, rest) => some ((x, y), rest)
          | none           => none
      | none => none
termination_by fuel Q _ => (fuel, sizeOf Q)

/-- Explicit fuel bound lemma: any fuel `≥` the serialized bit-length suffices to parse a layer
and leave any trailing suffix `rest` intact. -/
theorem encodePolyLayer_min_fuel (P₀ : PolyDesc) :
    (Q : PolyDesc) → (xs : Interp Q.toDesc (Mu P₀.toDesc)) →
    AllP Q.toDesc
      (fun m => PLift (∀ rest : List Bool, ∀ fuel : Nat,
        (encodePolyBits P₀ m).length ≤ fuel →
        decodePolyLayer P₀ fuel .recVar (encodePolyBits P₀ m ++ rest) = some (m, rest)))
      xs →
    ∀ (rest : List Bool) (fuel : Nat),
      (encodePolyLayer Q (fmap Q.toDesc (encodePolyBits P₀) xs)).length ≤ fuel →
      decodePolyLayer P₀ fuel Q
        (encodePolyLayer Q (fmap Q.toDesc (encodePolyBits P₀) xs) ++ rest) = some (xs, rest)
  | .void,       e,      _        => PEmpty.elim e
  | .unit,       ⟨⟩,     _        => fun rest fuel _ => by
      change decodePolyLayer P₀ fuel .unit ([] ++ rest) = some (⟨⟩, rest)
      simp [decodePolyLayer]
  | .recVar,     _,      ⟨⟨hm⟩⟩   => hm
  | .sum Q₁ Q₂,  .inl x, hx       => by
      intro rest fuel hlen
      have hlen' : (encodePolyLayer Q₁ (fmap Q₁.toDesc (encodePolyBits P₀) x)).length ≤ fuel := by
        have heq : (encodePolyLayer (.sum Q₁ Q₂)
            (fmap (PolyDesc.sum Q₁ Q₂).toDesc (encodePolyBits P₀) (.inl x))).length =
            (encodePolyLayer Q₁ (fmap Q₁.toDesc (encodePolyBits P₀) x)).length + 1 := rfl
        omega
      have ih := encodePolyLayer_min_fuel P₀ Q₁ x hx rest fuel hlen'
      change decodePolyLayer P₀ fuel (.sum Q₁ Q₂)
        (false :: (encodePolyLayer Q₁ (fmap Q₁.toDesc (encodePolyBits P₀) x) ++ rest)) =
        some (.inl x, rest)
      rw [decodePolyLayer, ih]
  | .sum Q₁ Q₂,  .inr y, hy       => by
      intro rest fuel hlen
      have hlen' : (encodePolyLayer Q₂ (fmap Q₂.toDesc (encodePolyBits P₀) y)).length ≤ fuel := by
        have heq : (encodePolyLayer (.sum Q₁ Q₂)
            (fmap (PolyDesc.sum Q₁ Q₂).toDesc (encodePolyBits P₀) (.inr y))).length =
            (encodePolyLayer Q₂ (fmap Q₂.toDesc (encodePolyBits P₀) y)).length + 1 := rfl
        omega
      have ih := encodePolyLayer_min_fuel P₀ Q₂ y hy rest fuel hlen'
      change decodePolyLayer P₀ fuel (.sum Q₁ Q₂)
        (true :: (encodePolyLayer Q₂ (fmap Q₂.toDesc (encodePolyBits P₀) y) ++ rest)) =
        some (.inr y, rest)
      rw [decodePolyLayer, ih]
  | .prod Q₁ Q₂, (x, y), (hx, hy) => by
      intro rest fuel hlen
      have heq : (encodePolyLayer (.prod Q₁ Q₂)
          (fmap (PolyDesc.prod Q₁ Q₂).toDesc (encodePolyBits P₀) (x, y))).length =
          (encodePolyLayer Q₁ (fmap Q₁.toDesc (encodePolyBits P₀) x) ++
           encodePolyLayer Q₂ (fmap Q₂.toDesc (encodePolyBits P₀) y)).length := rfl
      rw [heq, List.length_append] at hlen
      have hlen₁ : (encodePolyLayer Q₁ (fmap Q₁.toDesc (encodePolyBits P₀) x)).length ≤ fuel := by
        omega
      have hlen₂ : (encodePolyLayer Q₂ (fmap Q₂.toDesc (encodePolyBits P₀) y)).length ≤ fuel := by
        omega
      have ih₁ := encodePolyLayer_min_fuel P₀ Q₁ x hx
        (encodePolyLayer Q₂ (fmap Q₂.toDesc (encodePolyBits P₀) y) ++ rest) fuel hlen₁
      have ih₂ := encodePolyLayer_min_fuel P₀ Q₂ y hy rest fuel hlen₂
      change decodePolyLayer P₀ fuel (.prod Q₁ Q₂)
        ((encodePolyLayer Q₁ (fmap Q₁.toDesc (encodePolyBits P₀) x) ++
          encodePolyLayer Q₂ (fmap Q₂.toDesc (encodePolyBits P₀) y)) ++ rest) =
        some ((x, y), rest)
      rw [List.append_assoc, decodePolyLayer, ih₁]
      dsimp
      rw [ih₂]
      rfl

theorem decodePolyBits_at_length (P : PolyDesc) (m : Mu P.toDesc) :
    ∀ (rest : List Bool) (fuel : Nat),
      (encodePolyBits P m).length ≤ fuel →
      decodePolyLayer P fuel .recVar (encodePolyBits P m ++ rest) = some (m, rest) :=
  elimMuSort P.toDesc
    (P := fun x => ∀ (rest : List Bool) (fuel : Nat),
      (encodePolyBits P x).length ≤ fuel →
      decodePolyLayer P fuel .recVar (encodePolyBits P x ++ rest) = some (x, rest))
    (fun xs ih rest fuel hlen => by
      have henc : encodePolyBits P (Mu.mk xs) =
          true :: encodePolyLayer P (fmap P.toDesc (encodePolyBits P) xs) := by
        unfold encodePolyBits
        exact foldMu_beta P.toDesc _ xs
      rw [henc] at hlen ⊢
      cases fuel with
      | zero => simp at hlen
      | succ f =>
        have hlen' : (encodePolyLayer P (fmap P.toDesc (encodePolyBits P) xs)).length ≤ f := by
          simp at hlen
          omega
        have hsub := encodePolyLayer_min_fuel P P xs ih rest f hlen'
        rw [List.cons_append, decodePolyLayer, hsub]
        rfl)
    m

/-- Total computable encoder `Mu P.toDesc → Nat`. -/
def encodePolyNat (P : PolyDesc) (m : Mu P.toDesc) : Nat :=
  bitsToNat (encodePolyBits P m)

/-- Total computable partial decoder `Nat → Option (Mu P.toDesc)`. -/
def decodePolyNat (P : PolyDesc) (n : Nat) : Option (Mu P.toDesc) :=
  let bs := natToBits n
  match decodePolyLayer P bs.length .recVar bs with
  | some (m, []) => some m
  | _            => none

/-- Constructive retraction `decodePolyNat P (encodePolyNat P m) = some m`. -/
theorem decodePolyNat_encodePolyNat (P : PolyDesc) (m : Mu P.toDesc) :
    decodePolyNat P (encodePolyNat P m) = some m := by
  unfold decodePolyNat encodePolyNat
  rw [natToBits_bitsToNat]
  have h := decodePolyBits_at_length P m [] (encodePolyBits P m).length (Nat.le_refl _)
  rw [List.append_nil] at h
  simp [h]

/-- **Countability of Finitary Polynomial ADTs**: Every `Mu P.toDesc` injects constructively
into `Nat`. -/
theorem finitaryMu_enumerable (P : PolyDesc) :
    ∃ encode : Mu P.toDesc → Nat, Function.Injective encode := by
  refine ⟨encodePolyNat P, fun x y h => ?_⟩
  have hx := decodePolyNat_encodePolyNat P x
  have hy := decodePolyNat_encodePolyNat P y
  rw [h] at hx
  have hsome : some x = some y := hx.symm.trans hy
  injection hsome

/-- **Horn A, Obstruction 1 (Constructive Polynomial Form)**: There is no surjection from any
finitary polynomial initial algebra `Mu P.toDesc` onto `Nat → Bool` (zero classical axioms). -/
theorem no_surjection_finitary_adt_to_nat_bool (P : PolyDesc)
    (g : Mu P.toDesc → (Nat → Bool)) :
    ¬ Function.Surjective g := by
  intro hsurj
  let enum : Nat → (Nat → Bool) := fun n =>
    match decodePolyNat P n with
    | some m => g m
    | none   => fun _ => false
  obtain ⟨f, hf⟩ := cantor_nat_bool enum
  obtain ⟨m, hm⟩ := hsurj f
  have hcode : enum (encodePolyNat P m) = f := by
    dsimp [enum]
    rw [decodePolyNat_encodePolyNat P m]
    exact hm
  exact hf (encodePolyNat P m) hcode

/-- General Cantor corollary for *any* enumerable type `A` injecting into `Nat`. -/
theorem no_surjection_enumerable_to_nat_bool {A : Type}
    (henum : ∃ encode : A → Nat, Function.Injective encode)
    (g : A → (Nat → Bool)) :
    ¬ Function.Surjective g := by
  intro hsurj
  obtain ⟨encode, hinj⟩ := henum
  haveI : DecidablePred (fun n => ∃ a : A, encode a = n) :=
    fun n => Classical.propDecidable (∃ a : A, encode a = n)
  let diag : Nat → Bool := fun n =>
    if h : ∃ a : A, encode a = n then
      !(g (Classical.choose h) n)
    else
      true
  obtain ⟨a₀, ha₀⟩ := hsurj diag
  let n₀ := encode a₀
  have hval : g a₀ n₀ = diag n₀ := congrFun ha₀ n₀
  have hdiag : diag n₀ = !(g a₀ n₀) := by
    dsimp [diag]
    split
    · next hex =>
      have hchoose : Classical.choose hex = a₀ := hinj (Classical.choose_spec hex)
      rw [hchoose]
    · next hnex =>
      exact False.elim (hnex ⟨a₀, rfl⟩)
  rw [hdiag] at hval
  cases hb : g a₀ n₀ <;> simp [hb] at hval

/-- **Horn A, Obstruction 1 (No ADT Decomposition of `Nat → Bool`)**: No finitary polynomial
ADT `Mu P.toDesc` is isomorphic to `Nat → Bool` (proved purely constructively via
`no_surjection_finitary_adt_to_nat_bool`). -/
theorem no_iso_poly_adt_to_nat_bool (P : PolyDesc) :
    ¬ Nonempty (Equiv (Mu P.toDesc) (Nat → Bool)) := by
  rintro ⟨iso⟩
  have hsurj : Function.Surjective iso.toFun := fun f => ⟨iso.invFun f, iso.right_inv f⟩
  exact no_surjection_finitary_adt_to_nat_bool P iso.toFun hsurj

/-! ## 3. Horn A, Obstruction 2: Single-Query Non-Duplicability of `Nat ⊸ Bool` -/

/-- Decision-tree model of a linear / single-evaluation consumer of a black-box function
`f :¹ Nat ⊸ Bool`, permitted to apply `f` to **at most one** natural-number input `n : Nat`. -/
inductive OneQuery (R : Type) : Type where
  | pure (r : R) : OneQuery R
  | ask  (n : Nat) (kTrue kFalse : R) : OneQuery R

/-- Operational semantics of a single-query consumer against `f : Nat → Bool`. -/
def eval1Q {R : Type} (d : OneQuery R) (f : Nat → Bool) : R :=
  match d with
  | .pure r             => r
  | .ask n kTrue kFalse => if f n then kTrue else kFalse

/-- **Horn A, Obstruction 2 (`no_oneQuery_dup`)**: No single-query consumer of `f : Nat → Bool`
can implement duplication `f ↦ (f, f)`. Unlike `Nat`, whose values expose all `n` successor
constructors to a catamorphism, a linear function `f :¹ Nat ⊸ Bool` exposes only a single bit
under linear elimination (100% constructive, zero classical axioms). -/
theorem no_oneQuery_dup (d : OneQuery ((Nat → Bool) × (Nat → Bool))) :
    ∃ f : Nat → Bool, eval1Q d f ≠ (f, f) := by
  cases d with
  | pure pair =>
    let f : Nat → Bool := fun _ => !(pair.1 0)
    refine ⟨f, fun h => ?_⟩
    have h₁ : pair.1 0 = f 0 := congrFun (congrArg Prod.fst h) 0
    cases hval : pair.1 0 <;> simp [f, hval] at h₁
  | ask q kTrue kFalse =>
    let f₀ : Nat → Bool := fun _ => false
    let f₁ : Nat → Bool := fun m => m == q + 1
    have hf₀q : f₀ q = false := rfl
    have hf₁q : f₁ q = false := by
      simp only [f₁, beq_eq_false_iff_ne]
      omega
    cases hbit : kFalse.1 (q + 1) with
    | false =>
      refine ⟨f₁, fun h => ?_⟩
      have heval : eval1Q (.ask q kTrue kFalse) f₁ = kFalse := by
        simp [eval1Q, hf₁q]
      rw [heval] at h
      have hcmp : kFalse.1 (q + 1) = f₁ (q + 1) :=
        congrFun (congrArg Prod.fst h) (q + 1)
      have hf₁succ : f₁ (q + 1) = true := by simp [f₁]
      rw [hbit, hf₁succ] at hcmp
      cases hcmp
    | true =>
      refine ⟨f₀, fun h => ?_⟩
      have heval : eval1Q (.ask q kTrue kFalse) f₀ = kFalse := by
        simp [eval1Q, hf₀q]
      rw [heval] at h
      have hcmp : kFalse.1 (q + 1) = f₀ (q + 1) :=
        congrFun (congrArg Prod.fst h) (q + 1)
      rw [hbit] at hcmp
      cases hcmp

/-- Existential negation form (`no_single_query_dup_nat_bool`). -/
theorem no_single_query_dup_nat_bool :
    ¬ ∃ d : OneQuery ((Nat → Bool) × (Nat → Bool)), ∀ f : Nat → Bool, eval1Q d f = (f, f) := by
  rintro ⟨d, hd⟩
  obtain ⟨f, hf⟩ := no_oneQuery_dup d
  exact hf (hd f)

/-! ## 4. Horn B: Pigeonhole Obstruction to Hosting Peano `Nat` in Any `FinDom` -/

/-- Specification of a Peano Dedekind-infinite structure on a type `X` (zero and an injective
non-zero successor). -/
structure HasPeano (X : Type) : Type where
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
def peanoEmbed {X : Type} (hp : HasPeano X) : Nat → X
  | 0     => hp.zero
  | n + 1 => hp.succ (peanoEmbed hp n)

/-- Every `HasPeano X` induces an injection `Nat → X`. -/
theorem peanoEmbed_injective {X : Type} (hp : HasPeano X) :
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

/-- Exhaustive finite enumeration of `evalFinDom A`. -/
def enumFinDom : (A : FinDom) → List (evalFinDom A)
  | .void     => []
  | .unit     => [()]
  | .bool     => [false, true]
  | .sum A B  => (enumFinDom A).map Sum.inl ++ (enumFinDom B).map Sum.inr
  | .prod A B =>
      (enumFinDom A).flatMap fun a =>
        (enumFinDom B).map fun b => (a, b)

private theorem mem_flatMap_finDom {α β : Type} {xs : List α} {f : α → List β} {a : α} {b : β}
    (ha : a ∈ xs) (hb : b ∈ f a) : b ∈ xs.flatMap f := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.mem_append]
    cases ha with
    | head => exact Or.inl hb
    | tail _ hmem => exact Or.inr (ih hmem)

/-- Every inhabitant of `evalFinDom A` appears in `enumFinDom A`. -/
theorem mem_enumFinDom : (A : FinDom) → (x : evalFinDom A) → x ∈ enumFinDom A
  | .void,     x      => Empty.elim x
  | .unit,     ()     => List.Mem.head _
  | .bool,     false  => List.Mem.head _
  | .bool,     true   => List.Mem.tail _ (List.Mem.head _)
  | .sum A _,  .inl a => List.mem_append_left _ (List.mem_map_of_mem (mem_enumFinDom A a))
  | .sum _ B,  .inr b => List.mem_append_right _ (List.mem_map_of_mem (mem_enumFinDom B b))
  | .prod A B, (a, b) =>
      mem_flatMap_finDom (mem_enumFinDom A a) (List.mem_map_of_mem (mem_enumFinDom B b))

/-- Constructive decidable equality on `evalFinDom A`. -/
def decEqFinDom : (A : FinDom) → DecidableEq (evalFinDom A)
  | .void,     x, _ => Empty.elim x
  | .unit,     (), () => isTrue rfl
  | .bool,     (b₁ : Bool), (b₂ : Bool) => decEq b₁ b₂
  | .sum A _,  .inl a₁, .inl a₂ =>
      match decEqFinDom A a₁ a₂ with
      | isTrue ha => isTrue (congrArg Sum.inl ha)
      | isFalse ha => isFalse (by intro h; cases h; exact ha rfl)
  | .sum _ B,  .inr b₁, .inr b₂ =>
      match decEqFinDom B b₁ b₂ with
      | isTrue hb => isTrue (congrArg Sum.inr hb)
      | isFalse hb => isFalse (by intro h; cases h; exact hb rfl)
  | .sum _ _,  .inl _, .inr _ => isFalse (by intro h; cases h)
  | .sum _ _,  .inr _, .inl _ => isFalse (by intro h; cases h)
  | .prod A B, (a₁, b₁), (a₂, b₂) =>
      match decEqFinDom A a₁ a₂, decEqFinDom B b₁ b₂ with
      | isTrue ha, isTrue hb => isTrue (by subst ha; subst hb; rfl)
      | isFalse ha, _ => isFalse (by intro h; cases h; exact ha rfl)
      | _, isFalse hb => isFalse (by intro h; cases h; exact hb rfl)

private theorem length_filter_le {α : Type} (p : α → Bool) :
    (xs : List α) → (xs.filter p).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: rest => by
      simp only [List.filter]
      cases p x <;> simp only [List.length]
      · exact Nat.le_trans (length_filter_le p rest) (Nat.le_succ _)
      · exact Nat.succ_le_succ (length_filter_le p rest)

private theorem length_filter_lt_of_mem_false {α : Type} (p : α → Bool) :
    {xs : List α} → {a : α} → a ∈ xs → p a = false → (xs.filter p).length < xs.length
  | _ :: rest, _, .head _, hpa => by
      simp only [List.filter, hpa, List.length]
      exact Nat.lt_of_le_of_lt (length_filter_le p rest) (Nat.lt_succ_self _)
  | x :: rest, _, .tail _ hmem, hpa => by
      have ih := length_filter_lt_of_mem_false p hmem hpa
      simp only [List.filter]
      cases p x <;> simp only [List.length]
      · exact Nat.lt_trans ih (Nat.lt_succ_self _)
      · exact Nat.succ_lt_succ ih

private theorem mem_filter_of_mem {α : Type} (p : α → Bool) :
    {xs : List α} → {a : α} → a ∈ xs → p a = true → a ∈ xs.filter p
  | _ :: _,    _, .head _,      hpa => by simp [List.filter, hpa]
  | x :: rest, _, .tail _ hmem, hpa => by
      simp only [List.filter]
      cases p x
      · exact mem_filter_of_mem p hmem hpa
      · exact List.Mem.tail _ (mem_filter_of_mem p hmem hpa)

/-- Constructive list pigeonhole lemma: `n + 1` distinct values of a decidable-equality type `X`
cannot all belong to a list of length `≤ n`. -/
theorem pigeonhole_list_bound {X : Type} [DecidableEq X] :
    (n : Nat) → {xs : List X} → xs.length ≤ n →
    {g : Nat → X} → Function.Injective g → (∀ i ≤ n, g i ∈ xs) → False
  | 0, xs, hlen, g, _, hmem => by
      cases xs with
      | nil => cases hmem 0 (Nat.le_refl 0)
      | cons _ _ => simp at hlen
  | n + 1, xs, hlen, g, hinj, hmem => by
      let p : X → Bool := fun y => decide (y ≠ g (n + 1))
      have hlast : g (n + 1) ∈ xs := hmem (n + 1) (Nat.le_refl _)
      have hpfalse : p (g (n + 1)) = false := by simp [p]
      have hlt : (xs.filter p).length < xs.length :=
        length_filter_lt_of_mem_false p hlast hpfalse
      have hlen' : (xs.filter p).length ≤ n := by omega
      have hmem' : ∀ i ≤ n, g i ∈ xs.filter p := by
        intro i hi
        have hne : g i ≠ g (n + 1) := fun heq => by
          have hij := hinj heq
          omega
        exact mem_filter_of_mem p (hmem i (Nat.le_succ_of_le hi)) (by simp [p, hne])
      exact pigeonhole_list_bound n hlen' hinj hmem'

/-- No infinite sequence `Nat → evalFinDom A` can be injective. -/
theorem no_injective_nat_to_finDom (A : FinDom) :
    ¬ ∃ f : Nat → evalFinDom A, Function.Injective f := by
  rintro ⟨f, hf⟩
  letI : DecidableEq (evalFinDom A) := decEqFinDom A
  exact pigeonhole_list_bound (enumFinDom A).length (Nat.le_refl _) hf
    (fun i _ => mem_enumFinDom A (f i))

/-- Core-library proposition asserting that a type `α` has no inhabitants. -/
structure IsEmpty (α : Type) : Prop where
  elim : α → False

/-- **Semantic Horn B (`no_peano_in_finDom`)**: No finite domain `evalFinDom A` (for which
generalized tries `finTrie_iso` exist) can carry a Peano `Nat` structure (`HasPeano`), independent
of syntactic presentation (100% constructive, zero classical axioms). -/
theorem no_peano_in_finDom (A : FinDom) : IsEmpty (HasPeano (evalFinDom A)) :=
  ⟨fun hp => no_injective_nat_to_finDom A ⟨peanoEmbed hp, peanoEmbed_injective hp⟩⟩

/-- Corollary: `Mu .natDesc` cannot inject into any finite domain `evalFinDom A`. -/
theorem no_injective_muNat_to_finDom (A : FinDom) :
    ¬ ∃ f : Mu .natDesc → evalFinDom A, Function.Injective f := by
  rintro ⟨f, hf⟩
  have hinj : Function.Injective (fun n => f (peanoEmbed muNat_hasPeano n)) :=
    fun _ _ h => peanoEmbed_injective muNat_hasPeano (hf h)
  exact no_injective_nat_to_finDom A ⟨_, hinj⟩

end DisplayedSelf.Functorial.Dilemma
