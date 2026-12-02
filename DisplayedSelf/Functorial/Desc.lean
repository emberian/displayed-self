/-
Copyright (c) 2026. All rights reserved.
-/

/-!
# Strictly Positive Functorial Descriptions, Displayed Algebras, and Duplicability

This module formalizes the categorical and type-theoretic foundations for strictly positive
inductive data, displayed induction, and linear duplicability:

1. **Initiality and Displayed Algebra Sections** (Awodey, Gambino & Sojakova 2012/2017;
   Kaposi, Kovács & Altenkirch 2019):
   - **Genuine Awodey–Gambino–Sojakova Theorem (`initiality_implies_displayed_sections`,
     `initiality_iff_unique_displayed_sections`)**: For any endofunctor `F` on `Type u`,
     non-dependent initiality of an algebra `(A, α : F A → A)` in `Type u` implies (and is
     equivalent to) the existence and uniqueness of sections for every same-universe
     total-space displayed algebra over `(A, α)`, proved via the total-space algebra on
     `(x : A) × P x` and uniqueness of the projection homomorphism `A → A`.
   - **Packaging & Large Elimination (`displayed_section_equiv_induction`,
     `mu_has_displayed_sections`, `mu_initial_unique`)**: Over `D : Desc`, currying packages
     displayed-algebra section families as dependent elimination principles, while container
     recursion on `Mu D : Type 0` strengthens same-universe initiality to universe-polymorphic
     large elimination into arbitrary `Type v` and `Sort v`.

2. **A Closed Strictly Positive Sub-Universe (`Desc : Type 0`) with Intrinsic Duplicability**
   (Chapman, Dagand, McBride & Morris 2010; Abbott, Altenkirch & Ghani 2005; Girard 1987;
   Filinski 1996): Every `D : Desc` admits a canonical catamorphic diagonal
   `dupMu D : Mu D → Mu D × Mu D` satisfying `dupMu D x = (x, x)` without variable contraction:
   recursive pairs at `.recVar` split linearly into `(p.1, p.2)`, finite base values at `.const`
   and `.sigma` split structurally via `dupBase` and `splitSigma`, and finite strict products
   `.pi A B` (`∏_{a ∈ evalBase A} B a`) tabulate each index `a : evalBase A` once via `splitPi`
   rather than duplicating closures. By contrast, an affine/single-invocation black-box arrow
   `Bool ⊸ Bool` cannot be duplicated in one invocation (`function_space_not_linearly_duplicable`);
   converting an unrestricted (`ω`-graded) function `f : evalBase A → Mu D` into a duplicable
   trie (`Dilemma.finTrie_iso`) evaluates `f` once at each inhabitant of `evalBase A`.
-/

namespace DisplayedSelf.Functorial.Desc

universe u v w

/-! ## 1. Finite Index Universe `BaseCode` -/

/-- Closed universe of finite index types used for constants, dependent sums, and finite-arity
branching (`pi`) inside strictly positive functor descriptions. -/
inductive BaseCode : Type where
  | void : BaseCode
  | unit : BaseCode
  | bool : BaseCode
  | prod : BaseCode → BaseCode → BaseCode
  | sum  : BaseCode → BaseCode → BaseCode
  deriving DecidableEq, Repr

/-- Interpretation of finite index codes into `Type 0`. -/
def evalBase : BaseCode → Type
  | .void     => Empty
  | .unit     => Unit
  | .bool     => Bool
  | .prod A B => evalBase A × evalBase B
  | .sum A B  => evalBase A ⊕ evalBase B

/-- Exhaustive finite enumeration of every `evalBase A`. -/
def enumBase : (A : BaseCode) → List (evalBase A)
  | .void     => []
  | .unit     => [()]
  | .bool     => [false, true]
  | .prod A B =>
      (enumBase A).flatMap fun a =>
        (enumBase B).map fun b => (a, b)
  | .sum A B  =>
      (enumBase A).map Sum.inl ++ (enumBase B).map Sum.inr

/-- Every inhabitant of `evalBase A` appears in `enumBase A`. -/
theorem mem_enumBase : (A : BaseCode) → (x : evalBase A) → x ∈ enumBase A
  | .void,     x => Empty.elim x
  | .unit,     () => List.Mem.head _
  | .bool,     false => List.Mem.head _
  | .bool,     true  => List.Mem.tail _ (List.Mem.head _)
  | .prod A B, (a, b) =>
      List.mem_flatMap.mpr ⟨a, mem_enumBase A a, List.mem_map_of_mem (mem_enumBase B b)⟩
  | .sum A _,  .inl a =>
      List.mem_append_left _ (List.mem_map_of_mem (mem_enumBase A a))
  | .sum _ B,  .inr b =>
      List.mem_append_right _ (List.mem_map_of_mem (mem_enumBase B b))

/-- Constructive decidable equality on `evalBase A`. -/
def decEqBase : (A : BaseCode) → DecidableEq (evalBase A)
  | .void     => fun x _ => Empty.elim x
  | .unit     => inferInstanceAs (DecidableEq Unit)
  | .bool     => inferInstanceAs (DecidableEq Bool)
  | .prod A B =>
      letI := decEqBase A; letI := decEqBase B
      inferInstanceAs (DecidableEq (evalBase A × evalBase B))
  | .sum A B  =>
      letI := decEqBase A; letI := decEqBase B
      inferInstanceAs (DecidableEq (evalBase A ⊕ evalBase B))

instance instDecidableEqEvalBase (A : BaseCode) : DecidableEq (evalBase A) :=
  decEqBase A

/-- Structural contraction-free diagonal on finite base domains `evalBase A`. -/
def dupBase : (A : BaseCode) → evalBase A → evalBase A × evalBase A
  | .void,     a      => a.elim
  | .unit,     ()     => ((), ())
  | .bool,     false  => (false, false)
  | .bool,     true   => (true, true)
  | .prod A B, (a, b) =>
      let (a₁, a₂) := dupBase A a
      let (b₁, b₂) := dupBase B b
      ((a₁, b₁), (a₂, b₂))
  | .sum A _,  .inl a =>
      let (a₁, a₂) := dupBase A a
      (.inl a₁, .inl a₂)
  | .sum _ B,  .inr b =>
      let (b₁, b₂) := dupBase B b
      (.inr b₁, .inr b₂)

theorem dupBase_diag : (A : BaseCode) → (a : evalBase A) → dupBase A a = (a, a)
  | .void,     a      => a.elim
  | .unit,     ()     => rfl
  | .bool,     false  => rfl
  | .bool,     true   => rfl
  | .prod A B, (a, b) => by dsimp [dupBase]; rw [dupBase_diag A a, dupBase_diag B b]
  | .sum A _,  .inl a => by dsimp [dupBase]; rw [dupBase_diag A a]
  | .sum _ B,  .inr b => by dsimp [dupBase]; rw [dupBase_diag B b]

/-- Structural contraction-free splitting of a dependent pair over `evalBase A` without `Eq.rec`. -/
def splitSigma : (A : BaseCode) → {X : evalBase A → Type u} → {Y : evalBase A → Type v} →
    (a : evalBase A) → X a × Y a → ((a : evalBase A) × X a) × ((a : evalBase A) × Y a)
  | .void,     _, _, a,      _      => a.elim
  | .unit,     _, _, (),     (x, y) => (⟨(), x⟩, ⟨(), y⟩)
  | .bool,     _, _, false,  (x, y) => (⟨false, x⟩, ⟨false, y⟩)
  | .bool,     _, _, true,   (x, y) => (⟨true, x⟩, ⟨true, y⟩)
  | .prod A B, X, Y, (a, b), xy     =>
      let inner := splitSigma B (X := fun b' => X (a, b')) (Y := fun b' => Y (a, b')) b xy
      let (l, r) := splitSigma A
        (X := fun a' => (b' : evalBase B) × X (a', b'))
        (Y := fun a' => (b' : evalBase B) × Y (a', b')) a inner
      (⟨(l.1, l.2.1), l.2.2⟩, ⟨(r.1, r.2.1), r.2.2⟩)
  | .sum A _,  X, Y, .inl a, xy     =>
      let (l, r) := splitSigma A (X := fun a' => X (.inl a')) (Y := fun a' => Y (.inl a')) a xy
      (⟨.inl l.1, l.2⟩, ⟨.inl r.1, r.2⟩)
  | .sum _ B,  X, Y, .inr b, xy     =>
      let (l, r) := splitSigma B (X := fun b' => X (.inr b')) (Y := fun b' => Y (.inr b')) b xy
      (⟨.inr l.1, l.2⟩, ⟨.inr r.1, r.2⟩)

theorem splitSigma_eq : (A : BaseCode) → {X : evalBase A → Type u} → {Y : evalBase A → Type v} →
    (a : evalBase A) → (xy : X a × Y a) →
    splitSigma A a xy = (⟨a, xy.1⟩, ⟨a, xy.2⟩)
  | .void,     _, _, a,      _      => a.elim
  | .unit,     _, _, (),     (_, _) => rfl
  | .bool,     _, _, false,  (_, _) => rfl
  | .bool,     _, _, true,   (_, _) => rfl
  | .prod A B, X, Y, (a, b), xy     => by
      dsimp [splitSigma]
      rw [splitSigma_eq B (X := fun b' => X (a, b')) (Y := fun b' => Y (a, b')) b xy,
          splitSigma_eq A
            (X := fun a' => (b' : evalBase B) × X (a', b'))
            (Y := fun a' => (b' : evalBase B) × Y (a', b')) a]
  | .sum A _,  X, Y, .inl a, xy     => by
      dsimp [splitSigma]
      rw [splitSigma_eq A (X := fun a' => X (.inl a')) (Y := fun a' => Y (.inl a')) a xy]
  | .sum _ B,  X, Y, .inr b, xy     => by
      dsimp [splitSigma]
      rw [splitSigma_eq B (X := fun b' => X (.inr b')) (Y := fun b' => Y (.inr b')) b xy]

/-- Split a finite strict dependent product of pairs by tabulating each input in `evalBase A`
exactly once, avoiding closure contraction across projections. -/
def splitPi : (A : BaseCode) → {X : evalBase A → Type u} → {Y : evalBase A → Type v} →
    ((a : evalBase A) → X a × Y a) → ((a : evalBase A) → X a) × ((a : evalBase A) → Y a)
  | .void, _, _, _ => (fun a => a.elim, fun a => a.elim)
  | .unit, _, _, f =>
      let (x, y) := f ()
      (fun () => x, fun () => y)
  | .bool, _, _, f =>
      let (x₀, y₀) := f false
      let (x₁, y₁) := f true
      (fun | false => x₀ | true => x₁, fun | false => y₀ | true => y₁)
  | .prod A B, _, _, f =>
      let (xs, ys) := splitPi A (fun a => splitPi B (fun b => f (a, b)))
      (fun (a, b) => xs a b, fun (a, b) => ys a b)
  | .sum A B, _, _, f =>
      let (xl, yl) := splitPi A (fun a => f (.inl a))
      let (xr, yr) := splitPi B (fun b => f (.inr b))
      (fun | .inl a => xl a | .inr b => xr b, fun | .inl a => yl a | .inr b => yr b)

theorem splitPi_apply : (A : BaseCode) → {X : evalBase A → Type u} →
    {Y : evalBase A → Type v} → (f : (a : evalBase A) → X a × Y a) → (a : evalBase A) →
    ((splitPi A f).1 a, (splitPi A f).2 a) = f a
  | .void, _, _, _, a => a.elim
  | .unit, _, _, _, () | .bool, _, _, _, false | .bool, _, _, _, true => rfl
  | .prod A B, X, Y, f, (a, b) => by
      let rows := fun a' => splitPi B (fun b' => f (a', b'))
      have h := splitPi_apply A rows a
      exact (congrArg (fun (q : ((j : evalBase B) → X (a, j)) × ((j : evalBase B) → Y (a, j))) =>
        (q.1 b, q.2 b)) h).trans (splitPi_apply B (fun j => f (a, j)) b)
  | .sum A _, _, _, f, .inl a => splitPi_apply A (fun x => f (.inl x)) a
  | .sum _ B, _, _, f, .inr b => splitPi_apply B (fun y => f (.inr y)) b

/-! ## 2. Strictly Positive Functor Universe `Desc : Type 0` -/

/-- Closed universe of strictly positive functor descriptions (`FuncU`).
`Desc` lives in `Type 0` and is closed under:
- empty (`void`), unit (`unit`), finite constants (`const A`),
- nested already-constructed initial algebras (`ind E`, constant in the outer recursion variable),
- the recursive position (`recVar`),
- binary products (`prod`) and coproducts (`sum`),
- indexed dependent sums (`sigma`) and finite-arity dependent products (`pi`). -/
inductive Desc : Type where
  | void   : Desc
  | unit   : Desc
  | const  : BaseCode → Desc
  | ind    : Desc → Desc
  | recVar : Desc
  | prod   : Desc → Desc → Desc
  | sum    : Desc → Desc → Desc
  | sigma  : (A : BaseCode) → (evalBase A → Desc) → Desc
  | pi     : (A : BaseCode) → (evalBase A → Desc) → Desc

namespace Desc

/-- Empty functor description (`μ X. 0 ≅ Empty`). -/
abbrev voidDesc : Desc := .void

/-- Unit functor description (`μ X. 1 ≅ Unit`). -/
abbrev unitDesc : Desc := .unit

/-- Boolean functor description (`μ X. 1 + 1 ≅ Bool`). -/
abbrev boolDesc : Desc := .sum .unit .unit

/-- Natural number functor description (`μ X. 1 + X ≅ Nat`). -/
abbrev natDesc : Desc := .sum .unit .recVar

/-- Binary tree functor description (`μ X. 1 + (Bool → X)`), exercising `.pi`. -/
abbrev treeDesc : Desc := .sum .unit (.pi .bool (fun _ => .recVar))

end Desc

/-- Boolean equality test on `Desc` (deciding pointwise equality over finite index domains). -/
def descEq : Desc → Desc → Bool
  | .void,        .void        => true
  | .unit,        .unit        => true
  | .const A₁,    .const A₂    => decide (A₁ = A₂)
  | .ind E₁,      .ind E₂      => descEq E₁ E₂
  | .recVar,      .recVar      => true
  | .prod D₁ D₂,  .prod E₁ E₂  => descEq D₁ E₁ && descEq D₂ E₂
  | .sum D₁ D₂,   .sum E₁ E₂   => descEq D₁ E₁ && descEq D₂ E₂
  | .sigma A₁ B₁, .sigma A₂ B₂ =>
      if h : A₁ = A₂ then (enumBase A₁).all (fun a => descEq (B₁ a) (B₂ (h ▸ a))) else false
  | .pi A₁ B₁,    .pi A₂ B₂    =>
      if h : A₁ = A₂ then (enumBase A₁).all (fun a => descEq (B₁ a) (B₂ (h ▸ a))) else false
  | _,            _            => false

theorem descEq_refl : (D : Desc) → descEq D D = true
  | .void       => rfl
  | .unit       => rfl
  | .const A    => by simp [descEq]
  | .ind E      => descEq_refl E
  | .recVar     => rfl
  | .prod D₁ D₂ => by simp [descEq, descEq_refl D₁, descEq_refl D₂]
  | .sum D₁ D₂  => by simp [descEq, descEq_refl D₁, descEq_refl D₂]
  | .sigma _ B  => by simp only [descEq, dite_true, List.all_eq_true]; exact fun a _ => descEq_refl (B a)
  | .pi _ B     => by simp only [descEq, dite_true, List.all_eq_true]; exact fun a _ => descEq_refl (B a)

theorem descEq_eq : {D₁ D₂ : Desc} → descEq D₁ D₂ = true → D₁ = D₂
  | .void,        .void,        _ => rfl
  | .unit,        .unit,        _ => rfl
  | .const _,     .const _,     h => by simp only [descEq, decide_eq_true_eq] at h; exact congrArg Desc.const h
  | .ind _,       .ind _,       h => congrArg Desc.ind (descEq_eq h)
  | .recVar,      .recVar,      _ => rfl
  | .prod _ _,    .prod _ _,    h => by
      simp only [descEq, Bool.and_eq_true] at h
      rw [descEq_eq h.1, descEq_eq h.2]
  | .sum _ _,     .sum _ _,     h => by
      simp only [descEq, Bool.and_eq_true] at h
      rw [descEq_eq h.1, descEq_eq h.2]
  | .sigma A₁ B₁, .sigma A₂ B₂, h => by
      simp only [descEq] at h
      split at h
      · next hA =>
        subst hA; rw [List.all_eq_true] at h
        exact congrArg (Desc.sigma A₁) (funext fun a => descEq_eq (h a (mem_enumBase A₁ a)))
      · contradiction
  | .pi A₁ B₁,    .pi A₂ B₂,    h => by
      simp only [descEq] at h
      split at h
      · next hA =>
        subst hA; rw [List.all_eq_true] at h
        exact congrArg (Desc.pi A₁) (funext fun a => descEq_eq (h a (mem_enumBase A₁ a)))
      · contradiction

instance instDecidableEqDesc : DecidableEq Desc := fun D₁ D₂ =>
  if h : descEq D₁ D₂ = true then
    isTrue (descEq_eq h)
  else
    isFalse (fun heq => h (heq ▸ descEq_refl D₁))

/-! ## 3. W-Types, Container Translation, and Small Initial Algebras `Mu D : Type 0` -/

/-- Martin-Löf well-founded trees with independent universes for shapes and positions. -/
inductive W (S : Type u) (P : S → Type v) : Type (max u v) where
  | sup (s : S) (kids : P s → W S P) : W S P

/-- Simultaneous structural translation of any `D : Desc` into its Abbott–Altenkirch–Ghani
container `(Shape D, Pos D)` in `Type 0` via the primitive kernel recursor `Desc.rec`
(marked `noncomputable` only for bytecode IR generation since its codomain is a `Type` pair,
which is erased in all term-level computations). -/
noncomputable def containerSpec (D : Desc) : (S : Type) × (S → Type) :=
  Desc.rec
    (motive := fun _ => (S : Type) × (S → Type))
    ⟨Empty, fun s => Empty.elim s⟩
    ⟨Unit, fun _ => Empty⟩
    (fun A => ⟨evalBase A, fun _ => Empty⟩)
    (fun _ c => ⟨W c.1 c.2, fun _ => Empty⟩)
    ⟨Unit, fun _ => Unit⟩
    (fun _ _ c₁ c₂ => ⟨c₁.1 × c₂.1, fun (s₁, s₂) => c₁.2 s₁ ⊕ c₂.2 s₂⟩)
    (fun _ _ c₁ c₂ =>
      ⟨c₁.1 ⊕ c₂.1, fun s => match s with | .inl s₁ => c₁.2 s₁ | .inr s₂ => c₂.2 s₂⟩)
    (fun A _ ih => ⟨(a : evalBase A) × (ih a).1, fun ⟨a, s⟩ => (ih a).2 s⟩)
    (fun A _ ih => ⟨(a : evalBase A) → (ih a).1, fun f => (a : evalBase A) × (ih a).2 (f a)⟩)
    D

/-- Container shape (single-layer non-recursive skeleton) of a description `D : Desc`. -/
abbrev Shape (D : Desc) : Type := (containerSpec D).1

/-- Container recursive positions for a given shape `s : Shape D`. -/
abbrev Pos (D : Desc) : Shape D → Type := (containerSpec D).2

/-- The initial algebra ("box" into `Type 0`) of a strictly positive description `D : Desc`.
Because `Shape D : Type 0` and `Pos D : Shape D → Type 0`, `Mu D` lives in `Type 0` while
supporting dependent elimination into any `Sort v` (large elimination). -/
abbrev Mu (D : Desc) : Type := W (Shape D) (Pos D)

/-- Exhaustive finite list of recursive positions `Pos D s` for any shape `s : Shape D`. -/
def enumPos : (D : Desc) → (s : Shape D) → List (Pos D s)
  | .void,       s        => Empty.elim s
  | .unit,       _        => []
  | .const _,    _        => []
  | .ind _,      _        => []
  | .recVar,     _        => [()]
  | .prod D₁ D₂, (s₁, s₂) =>
      (enumPos D₁ s₁).map Sum.inl ++ (enumPos D₂ s₂).map Sum.inr
  | .sum D₁ _,   .inl s₁  => enumPos D₁ s₁
  | .sum _ D₂,   .inr s₂  => enumPos D₂ s₂
  | .sigma _ B,  ⟨a, s⟩   => enumPos (B a) s
  | .pi A B,     f        =>
      (enumBase A).flatMap fun a =>
        (enumPos (B a) (f a)).map fun p => ⟨a, p⟩

theorem mem_enumPos : (D : Desc) → (s : Shape D) → (p : Pos D s) → p ∈ enumPos D s
  | .void,       s,        _       => Empty.elim s
  | .unit,       _,        p       => Empty.elim p
  | .const _,    _,        p       => Empty.elim p
  | .ind _,      _,        p       => Empty.elim p
  | .recVar,     _,        ()      => List.Mem.head _
  | .prod D₁ _,  (s₁, _),  .inl p₁ =>
      List.mem_append_left _ (List.mem_map_of_mem (mem_enumPos D₁ s₁ p₁))
  | .prod _ D₂,  (_, s₂),  .inr p₂ =>
      List.mem_append_right _ (List.mem_map_of_mem (mem_enumPos D₂ s₂ p₂))
  | .sum D₁ _,   .inl s₁,  p₁      => mem_enumPos D₁ s₁ p₁
  | .sum _ D₂,   .inr s₂,  p₂      => mem_enumPos D₂ s₂ p₂
  | .sigma _ B,  ⟨a, s⟩,   p       => mem_enumPos (B a) s p
  | .pi A B,     f,        ⟨a, p⟩  =>
      List.mem_flatMap.mpr ⟨a, mem_enumBase A a, List.mem_map_of_mem (mem_enumPos (B a) (f a) p)⟩

/-- Constructive decidable equality on `W S P` whenever `S` has decidable equality and `P s` is
finitely enumerable. -/
def decEqW {S : Type u} {P : S → Type v} (decS : DecidableEq S)
    (enumP : (s : S) → List (P s)) (memP : (s : S) → (p : P s) → p ∈ enumP s) :
    DecidableEq (W S P)
  | .sup s₁ k₁, .sup s₂ k₂ =>
      match decS s₁ s₂ with
      | isFalse hs => isFalse (fun h => by cases h; exact hs rfl)
      | isTrue hs => by
          subst hs
          letI : (p : P s₁) → Decidable (k₁ p = k₂ p) :=
            fun p => decEqW decS enumP memP (k₁ p) (k₂ p)
          exact if hall : ∀ p ∈ enumP s₁, k₁ p = k₂ p then
            isTrue (congrArg (W.sup s₁) (funext fun p => hall p (memP s₁ p)))
          else
            isFalse (fun h => by cases h; exact hall (fun _ _ => rfl))

/-- Constructive decidable equality on `Shape D` for every `D : Desc`. -/
def decEqShape : (D : Desc) → DecidableEq (Shape D)
  | .void       => fun x _ => Empty.elim x
  | .unit       => inferInstanceAs (DecidableEq Unit)
  | .const A    => decEqBase A
  | .ind E      => decEqW (decEqShape E) (enumPos E) (mem_enumPos E)
  | .recVar     => inferInstanceAs (DecidableEq Unit)
  | .prod D₁ D₂ =>
      letI := decEqShape D₁; letI := decEqShape D₂
      inferInstanceAs (DecidableEq (Shape D₁ × Shape D₂))
  | .sum D₁ D₂  =>
      letI := decEqShape D₁; letI := decEqShape D₂
      inferInstanceAs (DecidableEq (Shape D₁ ⊕ Shape D₂))
  | .sigma A B  =>
      letI := decEqBase A; letI := fun a => decEqShape (B a)
      inferInstanceAs (DecidableEq ((a : evalBase A) × Shape (B a)))
  | .pi A B     => fun f₁ f₂ =>
      letI : (a : evalBase A) → Decidable (f₁ a = f₂ a) :=
        fun a => decEqShape (B a) (f₁ a) (f₂ a)
      if hall : ∀ a ∈ enumBase A, f₁ a = f₂ a then
        isTrue (funext fun a => hall a (mem_enumBase A a))
      else
        isFalse (fun h => hall (fun a _ => congrFun h a))

instance instDecidableEqShape (D : Desc) : DecidableEq (Shape D) :=
  decEqShape D

instance instDecidableEqMu (D : Desc) : DecidableEq (Mu D) :=
  decEqW (decEqShape D) (enumPos D) (mem_enumPos D)

/-! ## 4. Endofunctor Interpretation `Interp` and Functoriality Laws -/

/-- Interpretation of `D : Desc` as a strictly positive endofunctor `Type u → Type u`. -/
def Interp : Desc → Type u → Type u
  | .void,       _ => PEmpty.{u + 1}
  | .unit,       _ => PUnit.{u + 1}
  | .const A,    _ => ULift.{u} (evalBase A)
  | .ind E,      _ => ULift.{u} (Mu E)
  | .recVar,     X => X
  | .prod D₁ D₂, X => Interp D₁ X × Interp D₂ X
  | .sum D₁ D₂,  X => Interp D₁ X ⊕ Interp D₂ X
  | .sigma A B,  X => (a : evalBase A) × Interp (B a) X
  | .pi A B,     X => (a : evalBase A) → Interp (B a) X

/-- Action on morphisms (`fmap`) of `Interp D`. -/
def fmap {X : Type u} {Y : Type v} : (D : Desc) → (X → Y) → Interp D X → Interp D Y
  | .void,       _, e       => PEmpty.elim e
  | .unit,       _, _       => ⟨⟩
  | .const _,    _, ⟨a⟩     => ⟨a⟩
  | .ind _,      _, ⟨m⟩     => ⟨m⟩
  | .recVar,     f, x       => f x
  | .prod D₁ D₂, f, (x, y)  => (fmap D₁ f x, fmap D₂ f y)
  | .sum D₁ _,   f, .inl x  => .inl (fmap D₁ f x)
  | .sum _ D₂,   f, .inr y  => .inr (fmap D₂ f y)
  | .sigma _ B,  f, ⟨a, x⟩  => ⟨a, fmap (B a) f x⟩
  | .pi _ B,     f, g       => fun a => fmap (B a) f (g a)

/-- First functor law: `fmap D id = id`. -/
theorem fmap_id {X : Type u} : (D : Desc) → (xs : Interp D X) → fmap D id xs = xs
  | .void,       e      => PEmpty.elim e
  | .unit,       ⟨⟩     => rfl
  | .const _,    ⟨_⟩    => rfl
  | .ind _,      ⟨_⟩    => rfl
  | .recVar,     _      => rfl
  | .prod D₁ D₂, (x, y) => Prod.ext (fmap_id D₁ x) (fmap_id D₂ y)
  | .sum D₁ _,   .inl x => congrArg Sum.inl (fmap_id D₁ x)
  | .sum _ D₂,   .inr y => congrArg Sum.inr (fmap_id D₂ y)
  | .sigma _ B,  ⟨a, x⟩ => congrArg (Sigma.mk a) (fmap_id (B a) x)
  | .pi _ B,     g      => funext fun a => fmap_id (B a) (g a)

/-- Second functor law: `fmap D (g ∘ f) = fmap D g ∘ fmap D f`. -/
theorem fmap_comp {X : Type u} {Y : Type v} {Z : Type w} : (D : Desc) → (g : Y → Z) → (f : X → Y) →
    (xs : Interp D X) → fmap D (fun x => g (f x)) xs = fmap D g (fmap D f xs)
  | .void,       _, _, e      => PEmpty.elim e
  | .unit,       _, _, ⟨⟩     => rfl
  | .const _,    _, _, ⟨_⟩    => rfl
  | .ind _,      _, _, ⟨_⟩    => rfl
  | .recVar,     _, _, _      => rfl
  | .prod D₁ D₂, g, f, (x, y) => Prod.ext (fmap_comp D₁ g f x) (fmap_comp D₂ g f y)
  | .sum D₁ _,   g, f, .inl x => congrArg Sum.inl (fmap_comp D₁ g f x)
  | .sum _ D₂,   g, f, .inr y => congrArg Sum.inr (fmap_comp D₂ g f y)
  | .sigma _ B,  g, f, ⟨a, x⟩ => congrArg (Sigma.mk a) (fmap_comp (B a) g f x)
  | .pi _ B,     g, f, h      => funext fun a => fmap_comp (B a) g f (h a)

/-! ## 5. Isomorphism Between `Interp D X` and Container Extension `(s : Shape D) × (Pos D s → X)` -/

/-- Extract the container shape from `xs : Interp D X`. -/
def shapeOf {X : Type u} : (D : Desc) → Interp D X → Shape D
  | .void,       e      => PEmpty.elim e
  | .unit,       _      => ()
  | .const _,    ⟨a⟩    => a
  | .ind _,      ⟨m⟩    => m
  | .recVar,     _      => ()
  | .prod D₁ D₂, (x, y) => (shapeOf D₁ x, shapeOf D₂ y)
  | .sum D₁ _,   .inl x => .inl (shapeOf D₁ x)
  | .sum _ D₂,   .inr y => .inr (shapeOf D₂ y)
  | .sigma _ B,  ⟨a, x⟩ => ⟨a, shapeOf (B a) x⟩
  | .pi _ B,     g      => fun a => shapeOf (B a) (g a)

/-- Extract the recursive payload at each position `p : Pos D (shapeOf D xs)`. -/
def posVal {X : Type u} : (D : Desc) → (xs : Interp D X) → Pos D (shapeOf D xs) → X
  | .void,       e,      _       => PEmpty.elim e
  | .unit,       _,      p       => Empty.elim p
  | .const _,    _,      p       => Empty.elim p
  | .ind _,      _,      p       => Empty.elim p
  | .recVar,     x,      ()      => x
  | .prod D₁ _,  (x, _), .inl p₁ => posVal D₁ x p₁
  | .prod _ D₂,  (_, y), .inr p₂ => posVal D₂ y p₂
  | .sum D₁ _,   .inl x, p₁      => posVal D₁ x p₁
  | .sum _ D₂,   .inr y, p₂      => posVal D₂ y p₂
  | .sigma _ B,  ⟨a, x⟩, p       => posVal (B a) x p
  | .pi _ B,     g,      ⟨a, p⟩  => posVal (B a) (g a) p

/-- Reassemble `Interp D X` from a shape `s : Shape D` and payload `k : Pos D s → X`. -/
def fill {X : Type u} : (D : Desc) → (s : Shape D) → (Pos D s → X) → Interp D X
  | .void,       s,        _ => Empty.elim s
  | .unit,       (),       _ => ⟨⟩
  | .const _,    a,        _ => ⟨a⟩
  | .ind _,      m,        _ => ⟨m⟩
  | .recVar,     (),       k => k ()
  | .prod D₁ D₂, (s₁, s₂), k =>
      (fill D₁ s₁ (fun p₁ => k (.inl p₁)), fill D₂ s₂ (fun p₂ => k (.inr p₂)))
  | .sum D₁ _,   .inl s₁,  k => .inl (fill D₁ s₁ k)
  | .sum _ D₂,   .inr s₂,  k => .inr (fill D₂ s₂ k)
  | .sigma _ B,  ⟨a, s⟩,   k => ⟨a, fill (B a) s k⟩
  | .pi _ B,     f,        k => fun a => fill (B a) (f a) (fun p => k ⟨a, p⟩)

/-- Reassembling `(shapeOf D xs, posVal D xs)` recovers `xs` constructively. -/
theorem fill_shapeOf_posVal {X : Type u} : (D : Desc) → (xs : Interp D X) →
    fill D (shapeOf D xs) (posVal D xs) = xs
  | .void,       e      => PEmpty.elim e
  | .unit,       ⟨⟩     => rfl
  | .const _,    ⟨_⟩    => rfl
  | .ind _,      ⟨_⟩    => rfl
  | .recVar,     _      => rfl
  | .prod D₁ D₂, (x, y) => Prod.ext (fill_shapeOf_posVal D₁ x) (fill_shapeOf_posVal D₂ y)
  | .sum D₁ _,   .inl x => congrArg Sum.inl (fill_shapeOf_posVal D₁ x)
  | .sum _ D₂,   .inr y => congrArg Sum.inr (fill_shapeOf_posVal D₂ y)
  | .sigma _ B,  ⟨a, x⟩ => congrArg (Sigma.mk a) (fill_shapeOf_posVal (B a) x)
  | .pi _ B,     g      => funext fun a => fill_shapeOf_posVal (B a) (g a)

private def packContainer {X : Type u} (D : Desc) (xs : Interp D X) :
    (s : Shape D) × (Pos D s → X) :=
  ⟨shapeOf D xs, posVal D xs⟩

private def sigmaPiPack {I : Type} {S : I → Type} {P : (i : I) → S i → Type} {X : Type u}
    (g : (i : I) → (s : S i) × (P i s → X)) :
    (f : (i : I) → S i) × (((i : I) × P i (f i)) → X) :=
  ⟨fun i => (g i).1, fun ⟨i, p⟩ => (g i).2 p⟩

/-- Packing `fill D s k` back into a container recovers `⟨s, k⟩`. -/
theorem packContainer_fill {X : Type u} : (D : Desc) → (s : Shape D) → (k : Pos D s → X) →
    packContainer D (fill D s k) = ⟨s, k⟩
  | .void,       s,        _ => Empty.elim s
  | .unit,       (),       _ => congrArg (Sigma.mk ()) (funext fun p => Empty.elim p)
  | .const _,    a,        _ => congrArg (Sigma.mk a) (funext fun p => Empty.elim p)
  | .ind _,      m,        _ => congrArg (Sigma.mk m) (funext fun p => Empty.elim p)
  | .recVar,     (),       _ => congrArg (Sigma.mk ()) (funext fun () => rfl)
  | .prod D₁ D₂, (s₁, s₂), k => by
      let combine : ((a : Shape D₁) × (Pos D₁ a → X)) → ((b : Shape D₂) × (Pos D₂ b → X)) →
          (ab : Shape (.prod D₁ D₂)) × (Pos (.prod D₁ D₂) ab → X) :=
        fun ⟨a, ka⟩ ⟨b, kb⟩ => ⟨(a, b), Sum.elim ka kb⟩
      have hcomb : packContainer (.prod D₁ D₂) (fill (.prod D₁ D₂) (s₁, s₂) k) =
          combine (packContainer D₁ (fill D₁ s₁ (k ∘ .inl)))
                  (packContainer D₂ (fill D₂ s₂ (k ∘ .inr))) :=
        congrArg (Sigma.mk _) (funext fun | .inl _ => rfl | .inr _ => rfl)
      rw [hcomb, packContainer_fill D₁ s₁ (k ∘ .inl), packContainer_fill D₂ s₂ (k ∘ .inr)]
      exact congrArg (Sigma.mk (s₁, s₂)) (funext fun | .inl _ => rfl | .inr _ => rfl)
  | .sum D₁ D₂,  .inl s₁,  k =>
      congrArg (fun ⟨a, ka⟩ => (⟨.inl a, ka⟩ : (ab : Shape (.sum D₁ D₂)) × (Pos (.sum D₁ D₂) ab → X)))
        (packContainer_fill D₁ s₁ k)
  | .sum D₁ D₂,  .inr s₂,  k =>
      congrArg (fun ⟨b, kb⟩ => (⟨.inr b, kb⟩ : (ab : Shape (.sum D₁ D₂)) × (Pos (.sum D₁ D₂) ab → X)))
        (packContainer_fill D₂ s₂ k)
  | .sigma A B,  ⟨a, s⟩,   k =>
      congrArg (fun ⟨b, kb⟩ => (⟨⟨a, b⟩, kb⟩ : (ab : Shape (.sigma A B)) × (Pos (.sigma A B) ab → X)))
        (packContainer_fill (B a) s k)
  | .pi A B,     f,        k => by
      have ih : (fun a => packContainer (B a) (fill (B a) (f a) (fun p => k ⟨a, p⟩))) =
          (fun a => ⟨f a, fun p => k ⟨a, p⟩⟩) :=
        funext fun a => packContainer_fill (B a) (f a) (fun p => k ⟨a, p⟩)
      exact (congrArg sigmaPiPack ih).trans (congrArg (Sigma.mk f) (funext fun ⟨_, _⟩ => rfl))

/-- Mapping a filled container acts pointwise on its children while preserving the shape. -/
theorem fmap_fill {X : Type u} {Y : Type v} (f : X → Y) :
    (D : Desc) → (s : Shape D) → (k : Pos D s → X) →
    fmap D f (fill D s k) = fill D s (fun p => f (k p))
  | .void,       s,        _ => Empty.elim s
  | .unit,       (),       _ => rfl
  | .const _,    _,        _ => rfl
  | .ind _,      _,        _ => rfl
  | .recVar,     (),       _ => rfl
  | .prod D₁ D₂, (_, _),   _ => Prod.ext (fmap_fill f D₁ _ _) (fmap_fill f D₂ _ _)
  | .sum D₁ _,   .inl _,   _ => congrArg Sum.inl (fmap_fill f D₁ _ _)
  | .sum _ D₂,   .inr _,   _ => congrArg Sum.inr (fmap_fill f D₂ _ _)
  | .sigma _ B,  ⟨a, _⟩,   _ => congrArg (Sigma.mk a) (fmap_fill f (B a) _ _)
  | .pi _ B,     _,        _ => funext fun a => fmap_fill f (B a) _ _

/-- Constructor folding one layer `Interp D (Mu D)` into `Mu D`. -/
def Mu.mk {D : Desc} (xs : Interp D (Mu D)) : Mu D :=
  W.sup (shapeOf D xs) (posVal D xs)

/-- Unfolding destructor `Mu D → Interp D (Mu D)`. -/
def Mu.out {D : Desc} : Mu D → Interp D (Mu D)
  | .sup s k => fill D s k

theorem mk_fill (D : Desc) (s : Shape D) (k : Pos D s → Mu D) :
    Mu.mk (fill D s k) = W.sup s k := by
  have h := packContainer_fill D s k
  let toW : ((s' : Shape D) × (Pos D s' → Mu D)) → Mu D := fun ⟨s', k'⟩ => W.sup s' k'
  exact congrArg toW h

/-- Lambek's isomorphism (β): `Mu.out (Mu.mk xs) = xs`. -/
theorem Mu.out_mk {D : Desc} (xs : Interp D (Mu D)) : Mu.out (Mu.mk xs) = xs :=
  fill_shapeOf_posVal D xs

/-- Lambek's isomorphism (η): `Mu.mk (Mu.out x) = x`. -/
theorem Mu.mk_out {D : Desc} : (x : Mu D) → Mu.mk (Mu.out x) = x
  | .sup s k => mk_fill D s k

/-! ## 6. Predicate Lifting (`AllP`), Algebras, Displayed Algebras, and Sections -/

/-- Pointwise predicate/family lifting across `D : Desc` (the displayed functor `Dᴰ` of
Kaposi–Kovács–Altenkirch). For `A : Type u` and `Fiber : A → Type v`, `AllP D Fiber xs`
collects fiber witnesses at every recursive occurrence of `A` inside `xs : Interp D A`. -/
def AllP {A : Type u} : (D : Desc) → (Fiber : A → Type v) → Interp D A → Type (max u v)
  | .void,       _,     e      => PEmpty.elim e
  | .unit,       _,     _      => PUnit.{max u v + 1}
  | .const _,    _,     _      => PUnit.{max u v + 1}
  | .ind _,      _,     _      => PUnit.{max u v + 1}
  | .recVar,     Fiber, x      => ULift.{u} (Fiber x)
  | .prod D₁ D₂, Fiber, (x, y) => AllP D₁ Fiber x × AllP D₂ Fiber y
  | .sum D₁ _,   Fiber, .inl x => AllP D₁ Fiber x
  | .sum _ D₂,   Fiber, .inr y => AllP D₂ Fiber y
  | .sigma _ B,  Fiber, ⟨a, x⟩ => AllP (B a) Fiber x
  | .pi A B,     Fiber, g      => (a : evalBase A) → AllP (B a) Fiber (g a)

/-- Lift a dependent function `f : (x : A) → Fiber x` across `xs : Interp D A` into
`AllP D Fiber xs` (displayed functoriality on sections). -/
def liftAllP {A : Type u} {Fiber : A → Type v} :
    (D : Desc) → (f : (x : A) → Fiber x) → (xs : Interp D A) → AllP D Fiber xs
  | .void,       _, e      => PEmpty.elim e
  | .unit,       _, _      => ⟨⟩
  | .const _,    _, _      => ⟨⟩
  | .ind _,      _, _      => ⟨⟩
  | .recVar,     f, x      => ⟨f x⟩
  | .prod D₁ D₂, f, (x, y) => (liftAllP D₁ f x, liftAllP D₂ f y)
  | .sum D₁ _,   f, .inl x => liftAllP D₁ f x
  | .sum _ D₂,   f, .inr y => liftAllP D₂ f y
  | .sigma _ B,  f, ⟨a, x⟩ => liftAllP (B a) f x
  | .pi _ B,     f, g      => fun a => liftAllP (B a) f (g a)

/-- Assemble `AllP D Fiber (fill D s k)` from induction hypotheses along container positions. -/
def allPFill {A : Type u} : (D : Desc) → (Fiber : A → Type v) →
    (s : Shape D) → (k : Pos D s → A) → ((p : Pos D s) → Fiber (k p)) →
    AllP D Fiber (fill D s k)
  | .void,       _,     s,        _, _  => Empty.elim s
  | .unit,       _,     (),       _, _  => ⟨⟩
  | .const _,    _,     _,        _, _  => ⟨⟩
  | .ind _,      _,     _,        _, _  => ⟨⟩
  | .recVar,     _,     (),       _, ih => ⟨ih ()⟩
  | .prod D₁ D₂, Fiber, (s₁, s₂), k, ih =>
      (allPFill D₁ Fiber s₁ (fun p₁ => k (.inl p₁)) (fun p₁ => ih (.inl p₁)),
       allPFill D₂ Fiber s₂ (fun p₂ => k (.inr p₂)) (fun p₂ => ih (.inr p₂)))
  | .sum D₁ _,   Fiber, .inl s₁,  k, ih => allPFill D₁ Fiber s₁ k ih
  | .sum _ D₂,   Fiber, .inr s₂,  k, ih => allPFill D₂ Fiber s₂ k ih
  | .sigma _ B,  Fiber, ⟨a, s⟩,   k, ih => allPFill (B a) Fiber s k ih
  | .pi _ B,     Fiber, f,        k, ih =>
      fun a => allPFill (B a) Fiber (f a) (fun p => k ⟨a, p⟩) (fun p => ih ⟨a, p⟩)

theorem allPFill_eq_liftAllP {A : Type u} {Fiber : A → Type v} :
    (D : Desc) → (f : (x : A) → Fiber x) → (s : Shape D) → (k : Pos D s → A) →
    allPFill D Fiber s k (fun p => f (k p)) = liftAllP D f (fill D s k)
  | .void,       _, s,        _ => Empty.elim s
  | .unit,       _, (),       _ => rfl
  | .const _,    _, _,        _ => rfl
  | .ind _,      _, _,        _ => rfl
  | .recVar,     _, (),       _ => rfl
  | .prod D₁ D₂, f, (s₁, s₂), k =>
      Prod.ext
        (allPFill_eq_liftAllP D₁ f s₁ (fun p₁ => k (.inl p₁)))
        (allPFill_eq_liftAllP D₂ f s₂ (fun p₂ => k (.inr p₂)))
  | .sum D₁ _,   f, .inl s₁,  k => allPFill_eq_liftAllP D₁ f s₁ k
  | .sum _ D₂,   f, .inr s₂,  k => allPFill_eq_liftAllP D₂ f s₂ k
  | .sigma _ B,  f, ⟨a, s⟩,   k => allPFill_eq_liftAllP (B a) f s k
  | .pi _ B,     f, g,        k =>
      funext fun a => allPFill_eq_liftAllP (B a) f (g a) (fun p => k ⟨a, p⟩)

/-- Pointwise equality of `AllP` witnesses yields equality of `liftAllP`. -/
theorem liftAllP_congr_pos {A : Type u} {Fiber : A → Type v}
    (D : Desc) {f g : (x : A) → Fiber x} (s : Shape D) (k : Pos D s → A)
    (hfg : ∀ p : Pos D s, f (k p) = g (k p)) :
    liftAllP D f (fill D s k) = liftAllP D g (fill D s k) := by
  rw [← allPFill_eq_liftAllP D f s k, ← allPFill_eq_liftAllP D g s k]
  have hfun : (fun p => f (k p)) = (fun p => g (k p)) := funext hfg
  rw [hfun]

/-- An `Interp D`-algebra `(Carrier, car_step)`. -/
structure Algebra (D : Desc) : Type (u + 1) where
  Carrier  : Type u
  car_step : Interp D Carrier → Carrier

/-- A displayed algebra over `alg : Algebra D` at universe level `v`
(Kaposi–Kovács–Altenkirch 2019): a dependent family `Fiber : alg.Carrier → Type v` together
with a displayed structure map covering `alg.car_step`. -/
structure DisplayedAlgebra (D : Desc) (alg : Algebra.{u} D) : Type (max u (v + 1)) where
  Fiber : alg.Carrier → Type v
  dstep : (xs : Interp D alg.Carrier) → AllP D Fiber xs → Fiber (alg.car_step xs)

/-- A displayed section of `disp` over `alg`: a dependent map `(x : alg.Carrier) → disp.Fiber x`
commuting with the displayed structure map `disp.dstep`. -/
structure Section (D : Desc) (alg : Algebra.{u} D) (disp : DisplayedAlgebra.{u, v} D alg) :
    Type (max u v) where
  app  : (x : alg.Carrier) → disp.Fiber x
  comm : ∀ xs : Interp D alg.Carrier,
    app (alg.car_step xs) = disp.dstep xs (liftAllP D app xs)

@[ext]
theorem Section.ext {D : Desc} {alg : Algebra.{u} D} {disp : DisplayedAlgebra.{u, v} D alg}
    {s₁ s₂ : Section D alg disp} (h : ∀ x, s₁.app x = s₂.app x) : s₁ = s₂ := by
  cases s₁; cases s₂
  simp only [Section.mk.injEq]
  exact funext h

/-- Standard dependent induction principle (with β-computation) for an algebra `alg : Algebra D`
into universe `Type v`. -/
structure InductionPrinciple (D : Desc) (alg : Algebra.{u} D) : Type (max u (v + 1)) where
  elim : (P : alg.Carrier → Type v) →
         ((xs : Interp D alg.Carrier) → AllP D P xs → P (alg.car_step xs)) →
         (x : alg.Carrier) → P x
  beta : ∀ (P : alg.Carrier → Type v)
           (step : (xs : Interp D alg.Carrier) → AllP D P xs → P (alg.car_step xs))
           (xs : Interp D alg.Carrier),
         elim P step (alg.car_step xs) = step xs (liftAllP D (elim P step) xs)

/-! ## 7. Core Theorem 1: Initiality ⟹ Displayed Sections & Induction Packaging -/

/-- Constructive equivalence of types. -/
structure Equiv (α : Type u) (β : Type v) : Type (max u v) where
  toFun     : α → β
  invFun    : β → α
  left_inv  : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- Definitional currying/packaging correspondence: for any `D`-algebra `alg`, packaging a
dependent eliminator into `Type v` with its β-rule is definitionally isomorphic to assigning
a `Section` to every `DisplayedAlgebra` over `alg` at level `v` (inverse laws hold by `rfl`). -/
def displayed_section_equiv_induction (D : Desc) (alg : Algebra.{u} D) :
    Equiv (InductionPrinciple.{u, v} D alg)
          ((disp : DisplayedAlgebra.{u, v} D alg) → Section D alg disp) where
  toFun ind := fun disp =>
    { app  := ind.elim disp.Fiber disp.dstep
      comm := ind.beta disp.Fiber disp.dstep }
  invFun sec :=
    { elim := fun P step => (sec ⟨P, step⟩).app
      beta := fun P step => (sec ⟨P, step⟩).comm }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Logical bi-implication corollary of `displayed_section_equiv_induction`. -/
theorem displayed_sections_iff_induction (D : Desc) (alg : Algebra.{u} D) :
    Nonempty (InductionPrinciple.{u, v} D alg) ↔
      Nonempty ((disp : DisplayedAlgebra.{u, v} D alg) → Section D alg disp) := by
  let e := displayed_section_equiv_induction.{u, v} D alg
  exact ⟨fun ⟨i⟩ => ⟨e.toFun i⟩, fun ⟨s⟩ => ⟨e.invFun s⟩⟩

/-- Covariant endofunctor on `Type u` with identity and composition laws. -/
structure Endofunctor : Type (u + 1) where
  obj : Type u → Type u
  map {X Y : Type u} : (X → Y) → obj X → obj Y
  map_id {X : Type u} (xs : obj X) : map id xs = xs
  map_comp {X Y Z : Type u} (g : Y → Z) (f : X → Y) (xs : obj X) :
    map (fun x => g (f x)) xs = map g (map f xs)

/-- An `F`-algebra in `Type u`. -/
structure FAlgebra (F : Endofunctor.{u}) : Type (u + 1) where
  Carrier : Type u
  step    : F.obj Carrier → Carrier

/-- Homomorphism of `F`-algebras. -/
structure AlgebraHom {F : Endofunctor.{u}} (A B : FAlgebra F) : Type u where
  toFun    : A.Carrier → B.Carrier
  map_step : ∀ xs : F.obj A.Carrier, toFun (A.step xs) = B.step (F.map toFun xs)

@[ext]
theorem AlgebraHom.ext {F : Endofunctor.{u}} {A B : FAlgebra F}
    {h₁ h₂ : AlgebraHom A B} (h : ∀ x, h₁.toFun x = h₂.toFun x) : h₁ = h₂ := by
  cases h₁; cases h₂; simp only [AlgebraHom.mk.injEq]; exact funext h

/-- Non-dependent initiality of `alg` in the category of `F`-algebras on `Type u`. -/
structure IsInitial {F : Endofunctor.{u}} (alg : FAlgebra F) : Type (u + 1) where
  fold   (B : FAlgebra F) : AlgebraHom alg B
  unique (B : FAlgebra F) (h : AlgebraHom alg B) : h = fold B

/-- Categorical displayed algebra over `alg : FAlgebra F` using the total-space predicate lifting
`{ ys : F.obj ((x : alg.Carrier) × Fiber x) // F.map Sigma.fst ys = xs }`
(Awodey, Gambino & Sojakova 2012/2017). -/
structure TotalSpaceDisplayedAlgebra {F : Endofunctor.{u}} (alg : FAlgebra F) : Type (u + 1) where
  Fiber : alg.Carrier → Type u
  dstep : (xs : F.obj alg.Carrier) →
    { ys : F.obj ((x : alg.Carrier) × Fiber x) // F.map Sigma.fst ys = xs } →
    Fiber (alg.step xs)

/-- Section of a total-space displayed algebra over `alg : FAlgebra F`. -/
structure TotalSpaceSection {F : Endofunctor.{u}} {alg : FAlgebra F}
    (disp : TotalSpaceDisplayedAlgebra alg) : Type u where
  app  : (x : alg.Carrier) → disp.Fiber x
  comm : ∀ xs : F.obj alg.Carrier,
    app (alg.step xs) = disp.dstep xs
      ⟨F.map (fun x => ⟨x, app x⟩) xs,
       (F.map_comp Sigma.fst (fun x => ⟨x, app x⟩) xs).symm.trans (F.map_id xs)⟩

@[ext]
theorem TotalSpaceSection.ext {F : Endofunctor.{u}} {alg : FAlgebra F}
    {disp : TotalSpaceDisplayedAlgebra alg} {s₁ s₂ : TotalSpaceSection disp}
    (h : ∀ x, s₁.app x = s₂.app x) : s₁ = s₂ := by
  cases s₁; cases s₂; simp only [TotalSpaceSection.mk.injEq]; exact funext h

private theorem sigma_transport_eta {A : Type u} {P : A → Type v}
    (p : (x : A) × P x) {a : A} (e : p.1 = a) :
    (⟨a, e ▸ p.2⟩ : (x : A) × P x) = p := by
  cases p; dsimp at e; cases e; rfl

private theorem totalSpace_step_eq {F : Endofunctor.{u}} {alg : FAlgebra F}
    (disp : TotalSpaceDisplayedAlgebra alg)
    (ys : F.obj ((x : alg.Carrier) × disp.Fiber x))
    {xs : F.obj alg.Carrier} (hxs : F.map Sigma.fst ys = xs) :
    (⟨alg.step (F.map Sigma.fst ys), disp.dstep (F.map Sigma.fst ys) ⟨ys, rfl⟩⟩ :
      (x : alg.Carrier) × disp.Fiber x) =
    ⟨alg.step xs, disp.dstep xs ⟨ys, hxs⟩⟩ := by
  cases hxs; rfl

/-- **Awodey–Gambino–Sojakova Theorem (`initiality_implies_displayed_sections`)**:
If an `F`-algebra `alg` is initial in `Type u`, then *every* same-universe displayed algebra
`disp` over `alg` admits a **unique** displayed section.
The proof constructs the total-space `F`-algebra on `(x : alg.Carrier) × disp.Fiber x`, takes
the unique algebra homomorphism `h : alg → totalAlg`, proves `Sigma.fst ∘ h = id` by initiality
of `alg → alg`, and transports `h` along that identity. -/
def initiality_implies_displayed_sections {F : Endofunctor.{u}} {alg : FAlgebra F}
    (init : IsInitial alg) (disp : TotalSpaceDisplayedAlgebra alg) :
    { s : TotalSpaceSection disp // ∀ t : TotalSpaceSection disp, t = s } :=
  let Total := (x : alg.Carrier) × disp.Fiber x
  let totalAlg : FAlgebra F :=
    { Carrier := Total
      step := fun ys =>
        let xs := F.map Sigma.fst ys
        ⟨alg.step xs, disp.dstep xs ⟨ys, rfl⟩⟩ }
  let h : AlgebraHom alg totalAlg := init.fold totalAlg
  let projHom : AlgebraHom alg alg :=
    { toFun := fun x => (h.toFun x).1
      map_step := fun xs =>
        (congrArg Sigma.fst (h.map_step xs)).trans
          (congrArg alg.step (F.map_comp Sigma.fst h.toFun xs).symm) }
  let idHom : AlgebraHom alg alg :=
    { toFun := id
      map_step := fun xs => (congrArg alg.step (F.map_id xs)).symm }
  let hProjId : projHom = idHom := (init.unique alg projHom).trans (init.unique alg idHom).symm
  let baseEq : ∀ x : alg.Carrier, (h.toFun x).1 = x :=
    fun x => congrFun (congrArg AlgebraHom.toFun hProjId) x
  let app : (x : alg.Carrier) → disp.Fiber x := fun x => baseEq x ▸ (h.toFun x).2
  let hPair : (fun x => (⟨x, app x⟩ : Total)) = h.toFun :=
    funext fun x => sigma_transport_eta (h.toFun x) (baseEq x)
  let sec : TotalSpaceSection disp :=
    { app := app
      comm := fun xs => by
        have hstep := h.map_step xs
        rw [← hPair] at hstep
        have heq := hstep.trans (totalSpace_step_eq disp
          (F.map (fun x => ⟨x, app x⟩) xs)
          ((F.map_comp Sigma.fst (fun x => ⟨x, app x⟩) xs).symm.trans (F.map_id xs)))
        exact eq_of_heq (Sigma.mk.inj heq).2 }
  ⟨sec, fun t => by
    apply TotalSpaceSection.ext
    intro x
    let tHom : AlgebraHom alg totalAlg :=
      { toFun := fun y => ⟨y, t.app y⟩
        map_step := fun xs =>
          (congrArg (Sigma.mk (alg.step xs)) (t.comm xs)).trans
            (totalSpace_step_eq disp (F.map (fun y => ⟨y, t.app y⟩) xs)
              ((F.map_comp Sigma.fst (fun y => ⟨y, t.app y⟩) xs).symm.trans (F.map_id xs))).symm }
    have htEq : tHom = h := init.unique totalAlg tHom
    have hx : (⟨x, t.app x⟩ : Total) = ⟨x, app x⟩ :=
      (congrFun (congrArg AlgebraHom.toFun htEq) x).trans (congrFun hPair.symm x)
    exact eq_of_heq (Sigma.mk.inj hx).2⟩

/-- **Converse of Awodey–Gambino–Sojakova (`displayed_sections_imply_initiality`)**:
If every same-universe displayed algebra over `alg` admits a unique displayed section, then
`alg` is an initial `F`-algebra in `Type u` (proved via constant-fiber displayed algebras). -/
def displayed_sections_imply_initiality {F : Endofunctor.{u}} {alg : FAlgebra F}
    (hasUniqueSec : (disp : TotalSpaceDisplayedAlgebra alg) →
      { s : TotalSpaceSection disp // ∀ t : TotalSpaceSection disp, t = s }) :
    IsInitial alg where
  fold B :=
    let constDisp : TotalSpaceDisplayedAlgebra alg :=
      { Fiber := fun _ => B.Carrier
        dstep := fun _ ys => B.step (F.map Sigma.snd ys.1) }
    let s := (hasUniqueSec constDisp).1
    { toFun := s.app
      map_step := fun xs =>
        (s.comm xs).trans
          (congrArg B.step (F.map_comp Sigma.snd (fun x => (⟨x, s.app x⟩ : (_ : alg.Carrier) × B.Carrier)) xs).symm) }
  unique B h := by
    let constDisp : TotalSpaceDisplayedAlgebra alg :=
      { Fiber := fun _ => B.Carrier
        dstep := fun _ ys => B.step (F.map Sigma.snd ys.1) }
    let hSec : TotalSpaceSection constDisp :=
      { app := h.toFun
        comm := fun xs =>
          (h.map_step xs).trans
            (congrArg B.step (F.map_comp Sigma.snd (fun x => (⟨x, h.toFun x⟩ : (_ : alg.Carrier) × B.Carrier)) xs)) }
    have hEq := (hasUniqueSec constDisp).2 hSec
    exact AlgebraHom.ext fun x => congrFun (congrArg TotalSpaceSection.app hEq) x

@[ext]
theorem IsInitial.ext {F : Endofunctor.{u}} {alg : FAlgebra F}
    {i₁ i₂ : IsInitial alg} (h : ∀ B, i₁.fold B = i₂.fold B) : i₁ = i₂ := by
  cases i₁ with
  | mk f₁ u₁ =>
    cases i₂ with
    | mk f₂ u₂ =>
      have hf : f₁ = f₂ := funext h
      subst hf
      rfl

/-- **Full Constructive Awodey–Gambino–Sojakova Equivalence (`initiality_equiv_unique_displayed_sections`)**:
Non-dependent initiality of `alg` in `Type u` is constructively equivalent to unique displayed
sections for every same-universe total-space displayed algebra over `alg`. Neither inverse law
is definitional: `left_inv` uses initiality uniqueness on `AlgebraHom alg B`, and `right_inv`
uses uniqueness of displayed sections. -/
def initiality_equiv_unique_displayed_sections {F : Endofunctor.{u}} (alg : FAlgebra F) :
    Equiv (IsInitial alg)
      ((disp : TotalSpaceDisplayedAlgebra alg) →
        { s : TotalSpaceSection disp // ∀ t : TotalSpaceSection disp, t = s }) where
  toFun := initiality_implies_displayed_sections
  invFun := displayed_sections_imply_initiality
  left_inv init := IsInitial.ext fun B =>
    init.unique B ((displayed_sections_imply_initiality (initiality_implies_displayed_sections init)).fold B)
  right_inv f := funext fun disp => Subtype.ext <|
    (f disp).2 (initiality_implies_displayed_sections (displayed_sections_imply_initiality f) disp).1

/-- Propositional bi-implication corollary of `initiality_equiv_unique_displayed_sections`. -/
theorem initiality_iff_unique_displayed_sections {F : Endofunctor.{u}} (alg : FAlgebra F) :
    Nonempty (IsInitial alg) ↔
      Nonempty ((disp : TotalSpaceDisplayedAlgebra alg) →
        { s : TotalSpaceSection disp // ∀ t : TotalSpaceSection disp, t = s }) := by
  let e := initiality_equiv_unique_displayed_sections alg
  exact ⟨fun ⟨i⟩ => ⟨e.toFun i⟩, fun ⟨s⟩ => ⟨e.invFun s⟩⟩

/-- Canonical `Endofunctor.{u}` induced by any strictly positive description `D : Desc`. -/
def descEndofunctor (D : Desc) : Endofunctor.{u} where
  obj X := Interp D X
  map f := fmap D f
  map_id := fmap_id D
  map_comp g f := fmap_comp D g f

/-! ## 8. Core Theorem 2: Initiality, Large Elimination, and Unique Sections on `Mu D` -/

/-- The canonical initial `D`-algebra `(Mu D, Mu.mk)` in `Type 0`. -/
def muAlg (D : Desc) : Algebra.{0} D where
  Carrier  := Mu D
  car_step := Mu.mk

/-- Dependent eliminator on `Mu D` into **any** `Type v` (large elimination from `Type 0` into
arbitrary `Type v`). -/
def elimMu (D : Desc) {P : Mu D → Type v}
    (step : (xs : Interp D (Mu D)) → AllP D P xs → P (Mu.mk xs)) :
    (x : Mu D) → P x
  | .sup s k =>
      Eq.rec (motive := fun w _ => P w)
        (step (fill D s k) (allPFill D P s k (fun p => elimMu D step (k p))))
        (mk_fill D s k)

/-- β-computation law for `elimMu` on `Mu.mk xs`. Proof irrelevance identifies the
transport along the constructor equality once its endpoints coincide. -/
theorem elimMu_beta (D : Desc) {P : Mu D → Type v}
    (step : (xs : Interp D (Mu D)) → AllP D P xs → P (Mu.mk xs))
    (xs : Interp D (Mu D)) :
    elimMu D step (Mu.mk xs) = step xs (liftAllP D (elimMu D step) xs) := by
  change Eq.rec (motive := fun w _ => P w)
    (step (fill D (shapeOf D xs) (posVal D xs))
      (allPFill D P (shapeOf D xs) (posVal D xs) (fun p => elimMu D step (posVal D xs p))))
    (mk_fill D (shapeOf D xs) (posVal D xs)) = _
  rw [allPFill_eq_liftAllP]
  generalize mk_fill D (shapeOf D xs) (posVal D xs) = hmk
  revert hmk
  rw [fill_shapeOf_posVal D xs]
  exact fun _ => rfl

/-- Dependent eliminator on `Mu D` into **any** `Sort v` (covering both `Prop` and `Type u`). -/
def elimMuSort (D : Desc) {P : Mu D → Sort v}
    (step : (xs : Interp D (Mu D)) → AllP D (fun x => PLift (P x)) xs → P (Mu.mk xs))
    (x : Mu D) : P x :=
  (elimMu D (P := fun y => PLift (P y)) (fun xs ih => ⟨step xs ih⟩) x).down

/-- Every displayed algebra over `muAlg D` (at any universe level `v`) admits a canonical
computation-preserving section. -/
def mu_has_displayed_sections (D : Desc) (disp : DisplayedAlgebra.{0, v} D (muAlg D)) :
    Section D (muAlg D) disp where
  app  := elimMu D disp.dstep
  comm := elimMu_beta D disp.dstep

/-- `muAlg D` satisfies `InductionPrinciple` at every universe level `v`. -/
def muInduction (D : Desc) : InductionPrinciple.{0, v} D (muAlg D) :=
  (displayed_section_equiv_induction.{0, v} D (muAlg D)).invFun (mu_has_displayed_sections D)

/-- **Uniqueness of Displayed Sections**: Any two sections of a displayed algebra over `muAlg D`
are pointwise (and hence extensionally) equal. -/
theorem mu_initial_unique (D : Desc) (disp : DisplayedAlgebra.{0, v} D (muAlg D))
    (s₁ s₂ : Section D (muAlg D) disp) :
    ∀ x : Mu D, s₁.app x = s₂.app x := by
  intro x
  induction x with
  | sup s k ih =>
    have hmk : W.sup s k = (muAlg D).car_step (fill D s k) := (mk_fill D s k).symm
    rw [hmk, s₁.comm, s₂.comm]
    congr 1
    exact liftAllP_congr_pos D s k ih

/-! ## 9. Core Theorem 3: Intrinsic Catamorphic Duplicability of `Mu D` (Filinski / Girard) -/

/-- Extract `Interp D C` from a constant-fiber `AllP D (fun _ => C) xs`. -/
def allPToInterp {A : Type u} {C : Type v} :
    (D : Desc) → (xs : Interp D A) → AllP D (fun _ => C) xs → Interp D C
  | .void,       e,      _        => PEmpty.elim e
  | .unit,       ⟨⟩,     _        => ⟨⟩
  | .const _,    ⟨a⟩,    _        => ⟨a⟩
  | .ind _,      ⟨m⟩,    _        => ⟨m⟩
  | .recVar,     _,      ⟨c⟩      => c
  | .prod D₁ D₂, (x, y), (c₁, c₂) => (allPToInterp D₁ x c₁, allPToInterp D₂ y c₂)
  | .sum D₁ _,   .inl x, c₁       => .inl (allPToInterp D₁ x c₁)
  | .sum _ D₂,   .inr y, c₂       => .inr (allPToInterp D₂ y c₂)
  | .sigma _ B,  ⟨a, x⟩, c        => ⟨a, allPToInterp (B a) x c⟩
  | .pi _ B,     g,      c        => fun a => allPToInterp (B a) (g a) (c a)

theorem allPToInterp_liftAllP {A : Type u} {C : Type v} :
    (D : Desc) → (f : A → C) → (xs : Interp D A) →
    allPToInterp D xs (liftAllP D (Fiber := fun _ => C) f xs) = fmap D f xs
  | .void,       _, e      => PEmpty.elim e
  | .unit,       _, ⟨⟩     => rfl
  | .const _,    _, ⟨_⟩    => rfl
  | .ind _,      _, ⟨_⟩    => rfl
  | .recVar,     _, _      => rfl
  | .prod D₁ D₂, f, (x, y) =>
      Prod.ext (allPToInterp_liftAllP D₁ f x) (allPToInterp_liftAllP D₂ f y)
  | .sum D₁ _,   f, .inl x => congrArg Sum.inl (allPToInterp_liftAllP D₁ f x)
  | .sum _ D₂,   f, .inr y => congrArg Sum.inr (allPToInterp_liftAllP D₂ f y)
  | .sigma _ B,  f, ⟨a, x⟩ => congrArg (Sigma.mk a) (allPToInterp_liftAllP (B a) f x)
  | .pi _ B,     f, g      => funext fun a => allPToInterp_liftAllP (B a) f (g a)

/-- Non-dependent catamorphism (`foldMu`) on `Mu D` into any carrier `C : Type v`. -/
def foldMu (D : Desc) {C : Type v} (alg : Interp D C → C) : Mu D → C :=
  elimMu D (P := fun _ => C) (fun xs ih => alg (allPToInterp D xs ih))

/-- β-computation law for the non-dependent catamorphism `foldMu`. -/
theorem foldMu_beta (D : Desc) {C : Type v} (alg : Interp D C → C) (xs : Interp D (Mu D)) :
    foldMu D alg (Mu.mk xs) = alg (fmap D (foldMu D alg) xs) := by
  unfold foldMu
  rw [elimMu_beta, allPToInterp_liftAllP]

/-- Bundle of auxiliary data `F E` attached to every nested `.ind E` sub-description inside
`D : Desc`, enabling purely structural (non-mutual, definitionally computing) recursion. -/
def SubInd (F : Desc → Type) : Desc → Type
  | .void       => Unit
  | .unit       => Unit
  | .const _    => Unit
  | .ind E      => F E
  | .recVar     => Unit
  | .prod D₁ D₂ => SubInd F D₁ × SubInd F D₂
  | .sum D₁ D₂  => SubInd F D₁ × SubInd F D₂
  | .sigma A B  => (a : evalBase A) → SubInd F (B a)
  | .pi A B     => (a : evalBase A) → SubInd F (B a)

/-- Structural construction of `SubInd F D` from a step function at nested `.ind E` nodes. -/
def buildSubInd {F : Desc → Type} (step : (E : Desc) → SubInd F E → F E) :
    (D : Desc) → SubInd F D
  | .void       => ()
  | .unit       => ()
  | .const _    => ()
  | .ind E      => step E (buildSubInd step E)
  | .recVar     => ()
  | .prod D₁ D₂ => (buildSubInd step D₁, buildSubInd step D₂)
  | .sum D₁ D₂  => (buildSubInd step D₁, buildSubInd step D₂)
  | .sigma _ B  => fun a => buildSubInd step (B a)
  | .pi _ B     => fun a => buildSubInd step (B a)

/-- Lifting an invariant `P` across every nested `.ind E` payload in `SubInd F D`. -/
def SubIndAll {F : Desc → Type} (P : (E : Desc) → F E → Prop) :
    (D : Desc) → SubInd F D → Prop
  | .void,       _        => True
  | .unit,       _        => True
  | .const _,    _        => True
  | .ind E,      x        => P E x
  | .recVar,     _        => True
  | .prod D₁ D₂, (s₁, s₂) => SubIndAll P D₁ s₁ ∧ SubIndAll P D₂ s₂
  | .sum D₁ D₂,  (s₁, s₂) => SubIndAll P D₁ s₁ ∧ SubIndAll P D₂ s₂
  | .sigma A B,  sB       => ∀ a : evalBase A, SubIndAll P (B a) (sB a)
  | .pi A B,     sB       => ∀ a : evalBase A, SubIndAll P (B a) (sB a)

/-- Every `buildSubInd step D` satisfies `SubIndAll P D` whenever `step` preserves `P`. -/
theorem buildSubInd_all {F : Desc → Type} {P : (E : Desc) → F E → Prop}
    (step : (E : Desc) → SubInd F E → F E)
    (hstep : ∀ (E : Desc) (s : SubInd F E), SubIndAll P E s → P E (step E s)) :
    (D : Desc) → SubIndAll P D (buildSubInd step D)
  | .void       => trivial
  | .unit       => trivial
  | .const _    => trivial
  | .ind E      => hstep E (buildSubInd step E) (buildSubInd_all step hstep E)
  | .recVar     => trivial
  | .prod D₁ D₂ => ⟨buildSubInd_all step hstep D₁, buildSubInd_all step hstep D₂⟩
  | .sum D₁ D₂  => ⟨buildSubInd_all step hstep D₁, buildSubInd_all step hstep D₂⟩
  | .sigma _ B  => fun a => buildSubInd_all step hstep (B a)
  | .pi _ B     => fun a => buildSubInd_all step hstep (B a)

/-- Bundle of catamorphic duplicators for nested `.ind E` sub-descriptions inside `D : Desc`. -/
abbrev SubIndDup : Desc → Type :=
  SubInd (fun E => Mu E → Mu E × Mu E)

/-- Pointwise unzipping of `Interp D (X × Y)` into `Interp D X × Interp D Y` with zero variable
contraction:
- at `.recVar`, the recursive pair `p : X × Y` splits linearly into `(p.1, p.2)`;
- at `.const A` and `.sigma A B`, finite base values split structurally via `dupBase` and `splitSigma`;
- at `.ind E`, nested closed ADTs use their catamorphic duplicator from `SubIndDup`;
- at `.pi A B` (finite strict product `∏_{a ∈ evalBase A} B a`), `splitPi` tabulates each index
  `a : evalBase A` once without duplicating recursive closures. -/
def unzipInterpAux {X : Type u} {Y : Type v} :
    (D : Desc) → SubIndDup D → Interp D (X × Y) → Interp D X × Interp D Y
  | .void,       _,         e      => PEmpty.elim e
  | .unit,       _,         ⟨⟩     => (⟨⟩, ⟨⟩)
  | .const A,    _,         ⟨a⟩    =>
      let (a₁, a₂) := dupBase A a
      (⟨a₁⟩, ⟨a₂⟩)
  | .ind _,      dupE,      ⟨m⟩    =>
      let (m₁, m₂) := dupE m
      (⟨m₁⟩, ⟨m₂⟩)
  | .recVar,     _,         p      => (p.1, p.2)
  | .prod D₁ D₂, (s₁, s₂),  (x, y) =>
      let (x₁, x₂) := unzipInterpAux D₁ s₁ x
      let (y₁, y₂) := unzipInterpAux D₂ s₂ y
      ((x₁, y₁), (x₂, y₂))
  | .sum D₁ _,   (s₁, _),   .inl x =>
      let (x₁, x₂) := unzipInterpAux D₁ s₁ x
      (.inl x₁, .inl x₂)
  | .sum _ D₂,   (_, s₂),   .inr y =>
      let (y₁, y₂) := unzipInterpAux D₂ s₂ y
      (.inr y₁, .inr y₂)
  | .sigma A B,  sB,        ⟨a, x⟩ =>
      splitSigma A a (unzipInterpAux (B a) (sB a) x)
  | .pi A B,     sB,        g      =>
      splitPi A (fun a => unzipInterpAux (B a) (sB a) (g a))

/-- Structural construction of `SubIndDup D` across `D : Desc`. -/
def buildSubIndDup : (D : Desc) → SubIndDup D :=
  buildSubInd (fun E sE => foldMu E (fun xs =>
    let (l, r) := unzipInterpAux E sE xs
    (Mu.mk l, Mu.mk r)))

/-- Unzipping specialized to `buildSubIndDup D`. -/
def unzipInterp {X : Type u} {Y : Type v} (D : Desc) (xs : Interp D (X × Y)) : Interp D X × Interp D Y :=
  unzipInterpAux D (buildSubIndDup D) xs

/-- Canonical contraction-free catamorphic duplication `Mu D → Mu D × Mu D`, defined via `foldMu`
with structural base splitting (`dupBase`, `splitSigma`) and finite-product tabulation (`splitPi`). -/
def dupMu (D : Desc) : Mu D → Mu D × Mu D :=
  foldMu D (fun xs =>
    let (l, r) := unzipInterp D xs
    (Mu.mk l, Mu.mk r))

/-- Pointwise congruence of `fmap D` when two functions agree at every recursive child of `xs`. -/
theorem fmap_congr_allP {A : Type u} {B : Type v} {f g : A → B} :
    (D : Desc) → (xs : Interp D A) →
    AllP D (fun x => PLift (f x = g x)) xs →
    fmap D f xs = fmap D g xs
  | .void,       e,      _        => PEmpty.elim e
  | .unit,       ⟨⟩,     _        => rfl
  | .const _,    ⟨_⟩,    _        => rfl
  | .ind _,      ⟨_⟩,    _        => rfl
  | .recVar,     _,      ⟨⟨h⟩⟩    => h
  | .prod D₁ D₂, (x, y), (hx, hy) =>
      Prod.ext (fmap_congr_allP D₁ x hx) (fmap_congr_allP D₂ y hy)
  | .sum D₁ _,   .inl x, hx       => congrArg Sum.inl (fmap_congr_allP D₁ x hx)
  | .sum _ D₂,   .inr y, hy       => congrArg Sum.inr (fmap_congr_allP D₂ y hy)
  | .sigma _ B,  ⟨a, x⟩, hx       => congrArg (Sigma.mk a) (fmap_congr_allP (B a) x hx)
  | .pi _ B,     h,      ih       => funext fun a => fmap_congr_allP (B a) (h a) (ih a)

/-- Every algebra morphism out of the initial algebra agrees pointwise with its fold. -/
theorem foldMu_unique (D : Desc) {C : Type v} (alg : Interp D C → C) (h : Mu D → C)
    (comm : ∀ xs, h (Mu.mk xs) = alg (fmap D h xs)) (x : Mu D) :
    foldMu D alg x = h x :=
  elimMuSort D (P := fun m => foldMu D alg m = h m) (fun xs ih => by
    rw [foldMu_beta, comm, fmap_congr_allP D xs ih]) x

/-- Non-dependent `Type 0`-initiality of `(Mu D, Mu.mk)` as a `descEndofunctor D`-algebra,
instantiating `initiality_implies_displayed_sections` on every `D : Desc`. -/
def mu_isInitial (D : Desc) : IsInitial (F := descEndofunctor.{0} D) ⟨Mu D, Mu.mk⟩ where
  fold B := ⟨foldMu D B.step, foldMu_beta D B.step⟩
  unique B h := AlgebraHom.ext fun x => (foldMu_unique D B.step h.toFun h.map_step x).symm

/-- Predicate stating that every nested duplicator in `SubIndDup D` computes the diagonal. -/
abbrev SubIndDupDiag : (D : Desc) → SubIndDup D → Prop :=
  SubIndAll (fun E dupE => ∀ m : Mu E, dupE m = (m, m))

/-- Unzipping a diagonally mapped layer recovers `(xs, xs)` whenever nested `.ind` duplicators
satisfy `SubIndDupDiag`. -/
theorem unzipInterpAux_diag {X : Type u} :
    (D : Desc) → (s : SubIndDup D) → SubIndDupDiag D s → (xs : Interp D X) →
    unzipInterpAux D s (fmap D (fun x => (x, x)) xs) = (xs, xs)
  | .void,       _,        _,         e      => PEmpty.elim e
  | .unit,       _,        _,         ⟨⟩     => rfl
  | .const A,    _,        _,         ⟨a⟩    => by dsimp [fmap, unzipInterpAux]; rw [dupBase_diag A a]
  | .ind _,      dupE,     hE,        ⟨m⟩    => by dsimp [fmap, unzipInterpAux]; rw [hE m]
  | .recVar,     _,        _,         _      => rfl
  | .prod D₁ D₂, (s₁, s₂), ⟨h₁, h₂⟩, (x, y) => by
      dsimp [fmap, unzipInterpAux]
      rw [unzipInterpAux_diag D₁ s₁ h₁ x, unzipInterpAux_diag D₂ s₂ h₂ y]
  | .sum D₁ _,   (s₁, _),  ⟨h₁, _⟩,  .inl x => by
      dsimp [fmap, unzipInterpAux]; rw [unzipInterpAux_diag D₁ s₁ h₁ x]
  | .sum _ D₂,   (_, s₂),  ⟨_, h₂⟩,  .inr y => by
      dsimp [fmap, unzipInterpAux]; rw [unzipInterpAux_diag D₂ s₂ h₂ y]
  | .sigma A B,  sB,       hB,        ⟨a, x⟩ => by
      dsimp [fmap, unzipInterpAux]
      rw [unzipInterpAux_diag (B a) (sB a) (hB a) x, splitSigma_eq A a]; rfl
  | .pi A B,     sB,       hB,        g      => by
      let pairs := fun a => unzipInterpAux (B a) (sB a) (fmap (B a) (fun x => (x, x)) (g a))
      have h a := (splitPi_apply A pairs a).trans (unzipInterpAux_diag (B a) (sB a) (hB a) (g a))
      exact Prod.ext
        (funext fun a => congrArg Prod.fst (h a))
        (funext fun a => congrArg Prod.snd (h a))

/-- General fold-diagonal lemma for any `D : Desc` whose `SubIndDup` satisfies `SubIndDupDiag`. -/
theorem foldDup_diag (D : Desc) (s : SubIndDup D) (hs : SubIndDupDiag D s) (x : Mu D) :
    foldMu D (fun xs => let (l, r) := unzipInterpAux D s xs; (Mu.mk l, Mu.mk r)) x = (x, x) := by
  apply foldMu_unique
  intro xs
  rw [unzipInterpAux_diag D s hs xs]

/-- Every `buildSubIndDup D` satisfies `SubIndDupDiag D`. -/
theorem buildSubIndDup_diag : (D : Desc) → SubIndDupDiag D (buildSubIndDup D) :=
  buildSubInd_all _ foldDup_diag

/-- **Filinski / Girard Duplicability Theorem**: For every `D : Desc` in the strictly positive
functorial universe, the catamorphic duplication `dupMu D` equals the exact diagonal
`fun x => (x, x)`. -/
theorem dupMu_diag (D : Desc) (x : Mu D) : dupMu D x = (x, x) :=
  foldDup_diag D (buildSubIndDup D) (buildSubIndDup_diag D) x

/-- Bundled statement of functorial duplicability: every `Mu D` carries a contraction-free
catamorphic diagonal coalgebra structure. -/
theorem functorial_duplicable (D : Desc) :
    ∃ dup : Mu D → Mu D × Mu D,
      (dup = foldMu D (fun xs => let (l, r) := unzipInterp D xs; (Mu.mk l, Mu.mk r))) ∧
      ∀ x : Mu D, dup x = (x, x) :=
  ⟨dupMu D, rfl, dupMu_diag D⟩

/-- Model of an affine / single-invocation consumer of a black-box function `f : A → B`
(representing contraction-free elimination of a linear arrow `f :¹ A ⊸ B`). -/
inductive AffineArrowConsumer (A B R : Type) : Type where
  | pure  (r : R) : AffineArrowConsumer A B R
  | query (a : A) (cont : B → R) : AffineArrowConsumer A B R

/-- Evaluate an `AffineArrowConsumer` by invoking `f` at most once. -/
def runAffineConsumer {A B R : Type} : AffineArrowConsumer A B R → (A → B) → R
  | .pure r,       _ => r
  | .query a cont, f => cont (f a)

/-- **Companion Obstruction**: Unlike `.pi A B` inside `Mu D`—which stores a pre-tabulated strict
product over `evalBase A` whose components `splitPi` inspects once—an affine/linear black-box arrow
`f :¹ Bool ⊸ Bool` cannot be duplicated in a single invocation. (Tabulating an unrestricted
function `f : Bool → Mu D` via `Dilemma.toTrie` evaluates `f` twice, on `false` and `true`.) -/
theorem function_space_not_linearly_duplicable
    (prog : AffineArrowConsumer Bool Bool ((Bool → Bool) × (Bool → Bool))) :
    ∃ f : Bool → Bool, runAffineConsumer prog f ≠ (f, f) := by
  let missed := match prog with | .pure _ => false | .query q _ => !q
  let out := runAffineConsumer prog (fun _ => false)
  let f (b : Bool) := if b = missed then !out.1 missed else false
  have same : runAffineConsumer prog f = out := by
    cases prog with
    | pure => rfl
    | query q _ => cases q <;> rfl
  refine ⟨f, fun h => ?_⟩
  rw [same] at h
  have diag := congrFun (congrArg Prod.fst h) missed
  simp [f] at diag

/-! ## 10. Concrete Inhabited Encodings & Large-Elimination Discrimination (`0 ≠ 1`) -/

/-- Empty initial algebra `Mu .voidDesc` is uninhabited. -/
theorem muVoid_empty (x : Mu .voidDesc) : False := by
  cases x with
  | sup s _ => exact Empty.elim s

/-- Canonical inhabitant of `Mu .unitDesc`. -/
def ttMu : Mu .unitDesc :=
  Mu.mk ⟨⟩

/-- Canonical booleans in `Mu .boolDesc`. -/
def falseMu : Mu .boolDesc :=
  Mu.mk (.inl ⟨⟩)

def trueMu : Mu .boolDesc :=
  Mu.mk (.inr ⟨⟩)

/-- Canonical natural numbers in `Mu .natDesc`. -/
def zeroMu : Mu .natDesc :=
  Mu.mk (.inl ⟨⟩)

def succMu (n : Mu .natDesc) : Mu .natDesc :=
  Mu.mk (.inr n)

def oneMu : Mu .natDesc :=
  succMu zeroMu

/-- Canonical binary trees in `Mu .treeDesc` (exercising finite-arity `.pi .bool`). -/
def leafMu : Mu .treeDesc :=
  Mu.mk (.inl ⟨⟩)

def branchMu (l r : Mu .treeDesc) : Mu .treeDesc :=
  Mu.mk (.inr fun (b : Bool) => if b then r else l)

/-- Constructive decidable equality (`instDecidableEqMu`) separates leaves and branches in `Mu .treeDesc`. -/
theorem leafMu_ne_branchMu (l r : Mu .treeDesc) : leafMu ≠ branchMu l r := by
  intro h
  have hout := congrArg Mu.out h
  change Sum.inl PUnit.unit = Sum.inr _ at hout
  cases hout

/-- Tabulated `.pi .bool` duplication on `Mu .treeDesc` duplicates `branchMu` cleanly. -/
theorem dupMu_branchMu (l r : Mu .treeDesc) :
    dupMu .treeDesc (branchMu l r) = (branchMu l r, branchMu l r) :=
  dupMu_diag .treeDesc (branchMu l r)

/-- Step function for `IsZeroMu`. -/
def isZeroStep (xs : Interp .natDesc (Mu .natDesc))
    (_ : AllP .natDesc (fun _ => Type) xs) : Type :=
  match xs with
  | .inl _ => PUnit
  | .inr _ => PEmpty

/-- Large-elimination discrimination motive `IsZeroMu : Mu .natDesc → Type 0`, defined via
`elimMu` into `Type 0` (whose motive family `Mu .natDesc → Type 0` inhabits `Type 1`). -/
def IsZeroMu : Mu .natDesc → Type :=
  elimMu .natDesc (P := fun _ => Type) isZeroStep

theorem isZeroMu_zero : IsZeroMu zeroMu = PUnit :=
  elimMu_beta .natDesc (P := fun _ => Type) isZeroStep (.inl ⟨⟩)

theorem isZeroMu_succ (n : Mu .natDesc) : IsZeroMu (succMu n) = PEmpty :=
  elimMu_beta .natDesc (P := fun _ => Type) isZeroStep (.inr n)

/-- **Peano Discrimination via Large Elimination**: `0 ≠ S n` in `Mu .natDesc`. -/
theorem natMu_zero_ne_succ (n : Mu .natDesc) : zeroMu ≠ succMu n := by
  intro h
  have hTy : PUnit = PEmpty :=
    isZeroMu_zero.symm.trans ((congrArg IsZeroMu h).trans (isZeroMu_succ n))
  exact PEmpty.elim (hTy ▸ PUnit.unit)

/-- Corollary: `0 ≠ 1` in `Mu .natDesc`. -/
theorem natMu_zero_ne_one : zeroMu ≠ oneMu :=
  natMu_zero_ne_succ zeroMu

/-- Boolean discrimination `trueMu ≠ falseMu` via large elimination into `Type 0`. -/
theorem trueMu_ne_falseMu : trueMu ≠ falseMu := by
  let isTrueStep : (xs : Interp .boolDesc (Mu .boolDesc)) →
      AllP .boolDesc (fun _ => Type) xs → Type := fun xs _ =>
    match xs with
    | .inl _ => PEmpty
    | .inr _ => PUnit
  let IsTrue : Mu .boolDesc → Type := elimMu .boolDesc (P := fun _ => Type) isTrueStep
  intro h
  have hT : IsTrue trueMu = PUnit :=
    elimMu_beta .boolDesc (P := fun _ => Type) isTrueStep (.inr ⟨⟩)
  have hF : IsTrue falseMu = PEmpty :=
    elimMu_beta .boolDesc (P := fun _ => Type) isTrueStep (.inl ⟨⟩)
  have hEq : PUnit = PEmpty := hT.symm.trans ((congrArg IsTrue h).trans hF)
  exact PEmpty.elim (hEq ▸ PUnit.unit)

end DisplayedSelf.Functorial.Desc
