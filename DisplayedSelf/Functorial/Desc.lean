/-
Copyright (c) 2026. All rights reserved.
-/

/-!
# Strictly Positive Functorial Descriptions, Displayed Algebras, and Duplicability

This module formalizes the categorical and type-theoretic foundations required to substantiate
two central ideas from discussions of Self types and inductive data:

1. **Induction as Displayed Algebra Sections** (Awodey, Gambino & Sojakova 2012/2017;
   Kaposi, Kovács & Altenkirch 2019): Over any endofunctor algebra `(A, α : F A → A)`, a
   dependent elimination principle into `Type v` (or `Sort v`) with β-computation is
   constructively equivalent to the existence of sections for every *displayed algebra* over
   `(A, α)`. Initiality of `μ F` implies both existence and uniqueness of displayed sections.

2. **A Closed Strictly Positive Sub-Universe (`Desc : Type 0`) with Large Elimination and
   Intrinsic Duplicability** (Chapman, Dagand, McBride & Morris 2010; Abbott, Altenkirch &
   Ghani 2005; Girard 1987; Filinski 1996): By restricting a first-order code universe `Desc`
   to strictly positive polynomial/container descriptions indexed over finite base codes, its
   initial algebras `Mu D : Type 0` simultaneously enjoy:
   - **Predicative smallness with large elimination**: `Mu D` inhabits `Type 0`, yet eliminates
     dependently into arbitrary `Type v` and `Sort v` without `Type : Type`.
   - **Linear/catamorphic duplicability**: Every `D : Desc` admits a canonical diagonal
     map `dupMu D : Mu D → Mu D × Mu D` defined purely via the non-dependent catamorphism of
     `Mu D`—projecting recursive pairs `(p.1, p.2)` linearly without contraction on `Mu D`
     variables—satisfying `dupMu D x = (x, x)`. By contrast, general function spaces fail to
     admit single-evaluation duplication without contraction.
-/

namespace DisplayedSelf.Functorial.Desc

universe u v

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

private theorem mem_flatMap_of_mem {α β : Type} {xs : List α} {f : α → List β} {a : α} {b : β}
    (ha : a ∈ xs) (hb : b ∈ f a) : b ∈ xs.flatMap f := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.mem_append]
    cases ha with
    | head => exact Or.inl hb
    | tail _ hmem => exact Or.inr (ih hmem)

/-- Every inhabitant of `evalBase A` appears in `enumBase A`. -/
theorem mem_enumBase : (A : BaseCode) → (x : evalBase A) → x ∈ enumBase A
  | .void,     x => Empty.elim x
  | .unit,     () => List.Mem.head _
  | .bool,     false => List.Mem.head _
  | .bool,     true  => List.Mem.tail _ (List.Mem.head _)
  | .prod A B, (a, b) =>
      mem_flatMap_of_mem (mem_enumBase A a) (List.mem_map_of_mem (mem_enumBase B b))
  | .sum A _,  .inl a =>
      List.mem_append_left _ (List.mem_map_of_mem (mem_enumBase A a))
  | .sum _ B,  .inr b =>
      List.mem_append_right _ (List.mem_map_of_mem (mem_enumBase B b))

/-- Constructive decidable equality on `evalBase A`. -/
def decEqBase : (A : BaseCode) → DecidableEq (evalBase A)
  | .void,     x, _ => Empty.elim x
  | .unit,     (), () => isTrue rfl
  | .bool,     (b₁ : Bool), (b₂ : Bool) => decEq b₁ b₂
  | .prod A B, (a₁, b₁), (a₂, b₂) =>
      match decEqBase A a₁ a₂, decEqBase B b₁ b₂ with
      | isTrue ha, isTrue hb => isTrue (by subst ha; subst hb; rfl)
      | isFalse ha, _ => isFalse (by intro h; cases h; exact ha rfl)
      | _, isFalse hb => isFalse (by intro h; cases h; exact hb rfl)
  | .sum A _,  .inl a₁, .inl a₂ =>
      match decEqBase A a₁ a₂ with
      | isTrue ha => isTrue (congrArg Sum.inl ha)
      | isFalse ha => isFalse (by intro h; cases h; exact ha rfl)
  | .sum _ B,  .inr b₁, .inr b₂ =>
      match decEqBase B b₁ b₂ with
      | isTrue hb => isTrue (congrArg Sum.inr hb)
      | isFalse hb => isFalse (by intro h; cases h; exact hb rfl)
  | .sum _ _,  .inl _, .inr _ => isFalse (by intro h; cases h)
  | .sum _ _,  .inr _, .inl _ => isFalse (by intro h; cases h)

instance instDecidableEqEvalBase (A : BaseCode) : DecidableEq (evalBase A) :=
  decEqBase A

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

/-- Helper checking decidable predicate across all elements of a list. -/
def allList {α : Type} (xs : List α) (p : α → Bool) : Bool :=
  match xs with
  | [] => true
  | x :: rest => p x && allList rest p

theorem allList_iff {α : Type} {xs : List α} {p : α → Bool} :
    allList xs p = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil =>
    simp [allList]
  | cons x rest ih =>
    simp only [allList, Bool.and_eq_true, List.mem_cons]
    constructor
    · rintro ⟨hx, hrest⟩ y (rfl | hy)
      · exact hx
      · exact ih.mp hrest y hy
    · intro h
      exact ⟨h x (Or.inl rfl), ih.mpr (fun y hy => h y (Or.inr hy))⟩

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
      if h : A₁ = A₂ then
        allList (enumBase A₁) (fun a => descEq (B₁ a) (B₂ (h ▸ a)))
      else
        false
  | .pi A₁ B₁,    .pi A₂ B₂    =>
      if h : A₁ = A₂ then
        allList (enumBase A₁) (fun a => descEq (B₁ a) (B₂ (h ▸ a)))
      else
        false
  | _,            _            => false

theorem descEq_refl : (D : Desc) → descEq D D = true
  | .void       => rfl
  | .unit       => rfl
  | .const A    => by simp [descEq]
  | .ind E      => descEq_refl E
  | .recVar     => rfl
  | .prod D₁ D₂ => by simp [descEq, descEq_refl D₁, descEq_refl D₂]
  | .sum D₁ D₂  => by simp [descEq, descEq_refl D₁, descEq_refl D₂]
  | .sigma A B  => by
      simp only [descEq, dite_true, allList_iff]
      intro a _
      exact descEq_refl (B a)
  | .pi A B     => by
      simp only [descEq, dite_true, allList_iff]
      intro a _
      exact descEq_refl (B a)

theorem descEq_eq : {D₁ D₂ : Desc} → descEq D₁ D₂ = true → D₁ = D₂
  | .void,        .void,        _ => rfl
  | .unit,        .unit,        _ => rfl
  | .const A₁,    .const A₂,    h => by
      simp only [descEq, decide_eq_true_eq] at h
      exact congrArg Desc.const h
  | .ind E₁,      .ind E₂,      h => congrArg Desc.ind (descEq_eq h)
  | .recVar,      .recVar,      _ => rfl
  | .prod D₁ D₂,  .prod E₁ E₂,  h => by
      simp only [descEq, Bool.and_eq_true] at h
      rw [descEq_eq h.1, descEq_eq h.2]
  | .sum D₁ D₂,   .sum E₁ E₂,   h => by
      simp only [descEq, Bool.and_eq_true] at h
      rw [descEq_eq h.1, descEq_eq h.2]
  | .sigma A₁ B₁, .sigma A₂ B₂, h => by
      simp only [descEq] at h
      split at h
      · next hA =>
        subst hA
        rw [allList_iff] at h
        have hB : B₁ = B₂ := funext fun a => descEq_eq (h a (mem_enumBase A₁ a))
        exact congrArg (Desc.sigma A₁) hB
      · contradiction
  | .pi A₁ B₁,    .pi A₂ B₂,    h => by
      simp only [descEq] at h
      split at h
      · next hA =>
        subst hA
        rw [allList_iff] at h
        have hB : B₁ = B₂ := funext fun a => descEq_eq (h a (mem_enumBase A₁ a))
        exact congrArg (Desc.pi A₁) hB
      · contradiction

instance instDecidableEqDesc : DecidableEq Desc := fun D₁ D₂ =>
  if h : descEq D₁ D₂ = true then
    isTrue (descEq_eq h)
  else
    isFalse (fun heq => h (heq ▸ descEq_refl D₁))

/-! ## 3. W-Types, Container Translation, and Small Initial Algebras `Mu D : Type 0` -/

/-- Martin-Löf well-founded tree type in `Type 0`, enjoying kernel large elimination into
arbitrary `Sort v`. -/
inductive W (S : Type) (P : S → Type) : Type where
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
      mem_flatMap_of_mem (mem_enumBase A a) (List.mem_map_of_mem (mem_enumPos (B a) (f a) p))

/-- Generic decidability of bounded universal quantification over a list. -/
def decForallList {α : Type} {P : α → Prop} :
    (xs : List α) → ((x : α) → Decidable (P x)) → Decidable (∀ x ∈ xs, P x)
  | [], _ => isTrue (fun _ hx => nomatch hx)
  | x :: rest, decP =>
      match decP x, decForallList rest decP with
      | isTrue hx, isTrue hrest =>
          isTrue (by
            intro y hy
            cases hy with
            | head => exact hx
            | tail _ hmem => exact hrest y hmem)
      | isFalse hx, _ =>
          isFalse (fun hall => hx (hall x (List.Mem.head _)))
      | _, isFalse hrest =>
          isFalse (fun hall => hrest (fun y hy => hall y (List.Mem.tail _ hy)))

/-- Constructive decidable equality on `W S P` whenever `S` has decidable equality and `P s` is
finitely enumerable. -/
def decEqW {S : Type} {P : S → Type} (decS : DecidableEq S)
    (enumP : (s : S) → List (P s)) (memP : (s : S) → (p : P s) → p ∈ enumP s) :
    DecidableEq (W S P)
  | .sup s₁ k₁, .sup s₂ k₂ =>
      match decS s₁ s₂ with
      | isFalse hs => isFalse (by intro h; cases h; exact hs rfl)
      | isTrue hs => by
          subst hs
          exact match decForallList (enumP s₁)
              (fun p => decEqW decS enumP memP (k₁ p) (k₂ p)) with
            | isTrue hall =>
                isTrue (congrArg (W.sup s₁) (funext fun p => hall p (memP s₁ p)))
            | isFalse hnall =>
                isFalse (by
                  intro h
                  cases h
                  exact hnall (fun _ _ => rfl))

/-- Constructive decidable equality on `Shape D` for every `D : Desc`. -/
def decEqShape : (D : Desc) → DecidableEq (Shape D)
  | .void       => fun x _ => Empty.elim x
  | .unit       => fun () () => isTrue rfl
  | .const A    => decEqBase A
  | .ind E      => decEqW (decEqShape E) (enumPos E) (mem_enumPos E)
  | .recVar     => fun () () => isTrue rfl
  | .prod D₁ D₂ => fun (a₁, b₁) (a₂, b₂) =>
      match decEqShape D₁ a₁ a₂, decEqShape D₂ b₁ b₂ with
      | isTrue ha, isTrue hb => isTrue (by subst ha; subst hb; rfl)
      | isFalse ha, _ => isFalse (by intro h; cases h; exact ha rfl)
      | _, isFalse hb => isFalse (by intro h; cases h; exact hb rfl)
  | .sum D₁ D₂  => fun x y =>
      match x, y with
      | .inl a₁, .inl a₂ =>
          match decEqShape D₁ a₁ a₂ with
          | isTrue ha => isTrue (congrArg Sum.inl ha)
          | isFalse ha => isFalse (by intro h; cases h; exact ha rfl)
      | .inr b₁, .inr b₂ =>
          match decEqShape D₂ b₁ b₂ with
          | isTrue hb => isTrue (congrArg Sum.inr hb)
          | isFalse hb => isFalse (by intro h; cases h; exact hb rfl)
      | .inl _, .inr _ => isFalse (by intro h; cases h)
      | .inr _, .inl _ => isFalse (by intro h; cases h)
  | .sigma A B  => fun ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ =>
      match decEqBase A a₁ a₂ with
      | isFalse ha => isFalse (by intro h; cases h; exact ha rfl)
      | isTrue ha => by
          subst ha
          exact match decEqShape (B a₁) s₁ s₂ with
            | isTrue hs => isTrue (congrArg (Sigma.mk a₁) hs)
            | isFalse hs => isFalse (by intro h; cases h; exact hs rfl)
  | .pi A B     => fun f₁ f₂ =>
      match decForallList (enumBase A) (fun a => decEqShape (B a) (f₁ a) (f₂ a)) with
      | isTrue hall => isTrue (funext fun a => hall a (mem_enumBase A a))
      | isFalse hnall => isFalse (fun h => hnall (fun a _ => congrFun h a))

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
theorem fmap_comp {X Y Z : Type u} : (D : Desc) → (g : Y → Z) → (f : X → Y) →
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
  | .unit,       (),       k => congrArg (Sigma.mk ()) (funext fun p => Empty.elim p)
  | .const _,    a,        k => congrArg (Sigma.mk a) (funext fun p => Empty.elim p)
  | .ind _,      m,        k => congrArg (Sigma.mk m) (funext fun p => Empty.elim p)
  | .recVar,     (),       k => congrArg (Sigma.mk ()) (funext fun () => rfl)
  | .prod D₁ D₂, (s₁, s₂), k => by
      have ih₁ := packContainer_fill D₁ s₁ (fun p₁ => k (.inl p₁))
      have ih₂ := packContainer_fill D₂ s₂ (fun p₂ => k (.inr p₂))
      let combine : ((a : Shape D₁) × (Pos D₁ a → X)) →
          ((b : Shape D₂) × (Pos D₂ b → X)) →
          (ab : Shape D₁ × Shape D₂) × ((Pos D₁ ab.1 ⊕ Pos D₂ ab.2) → X) :=
        fun ⟨a, ka⟩ ⟨b, kb⟩ => ⟨(a, b), fun p => match p with | .inl p₁ => ka p₁ | .inr p₂ => kb p₂⟩
      have hcomb : packContainer (.prod D₁ D₂) (fill (.prod D₁ D₂) (s₁, s₂) k) =
          combine (packContainer D₁ (fill D₁ s₁ (fun p₁ => k (.inl p₁))))
                  (packContainer D₂ (fill D₂ s₂ (fun p₂ => k (.inr p₂)))) := by
        apply congrArg (Sigma.mk _)
        funext p
        cases p <;> rfl
      rw [hcomb, ih₁, ih₂]
      apply congrArg (Sigma.mk (s₁, s₂))
      funext p
      cases p <;> rfl
  | .sum D₁ D₂,  .inl s₁,  k => by
      have ih₁ := packContainer_fill D₁ s₁ k
      let liftL : ((a : Shape D₁) × (Pos D₁ a → X)) →
          (ab : Shape D₁ ⊕ Shape D₂) × (Pos (.sum D₁ D₂) ab → X) :=
        fun ⟨a, ka⟩ => ⟨.inl a, ka⟩
      exact congrArg liftL ih₁
  | .sum D₁ D₂,  .inr s₂,  k => by
      have ih₂ := packContainer_fill D₂ s₂ k
      let liftR : ((b : Shape D₂) × (Pos D₂ b → X)) →
          (ab : Shape D₁ ⊕ Shape D₂) × (Pos (.sum D₁ D₂) ab → X) :=
        fun ⟨b, kb⟩ => ⟨.inr b, kb⟩
      exact congrArg liftR ih₂
  | .sigma A B,  ⟨a, s⟩,   k => by
      have ih := packContainer_fill (B a) s k
      let liftSig : ((b : Shape (B a)) × (Pos (B a) b → X)) →
          (ab : (x : evalBase A) × Shape (B x)) × (Pos (.sigma A B) ab → X) :=
        fun ⟨b, kb⟩ => ⟨⟨a, b⟩, kb⟩
      exact congrArg liftSig ih
  | .pi A B,     f,        k => by
      have ih : (fun a => packContainer (B a) (fill (B a) (f a) (fun p => k ⟨a, p⟩))) =
          (fun a => ⟨f a, fun p => k ⟨a, p⟩⟩) :=
        funext fun a => packContainer_fill (B a) (f a) (fun p => k ⟨a, p⟩)
      have hpack : packContainer (.pi A B) (fill (.pi A B) f k) =
          sigmaPiPack (fun a => packContainer (B a) (fill (B a) (f a) (fun p => k ⟨a, p⟩))) :=
        rfl
      rw [hpack, ih]
      apply congrArg (Sigma.mk f)
      funext ⟨a, p⟩
      rfl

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

/-! ## 7. Core Theorem 1: Displayed Algebra Sections ≃ Dependent Induction -/

/-- Constructive equivalence of types. -/
structure Equiv (α : Type u) (β : Type v) : Type (max u v) where
  toFun     : α → β
  invFun    : β → α
  left_inv  : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- Awodey–Gambino–Sojakova / Kaposi–Kovács–Altenkirch equivalence: for *any* `D`-algebra `alg`,
possessing a computation-preserving dependent eliminator into `Type v` is constructively
isomorphic to possessing a `Section` for every `DisplayedAlgebra` over `alg` at level `v`. -/
def displayed_section_equiv_induction (D : Desc) (alg : Algebra.{u} D) :
    Equiv (InductionPrinciple.{u, v} D alg)
          ((disp : DisplayedAlgebra.{u, v} D alg) → Section D alg disp) where
  toFun ind := fun disp =>
    { app  := ind.elim disp.Fiber disp.dstep
      comm := ind.beta disp.Fiber disp.dstep }
  invFun sec :=
    { elim := fun P step => (sec ⟨P, step⟩).app
      beta := fun P step => (sec ⟨P, step⟩).comm }
  left_inv ind := by
    cases ind
    rfl
  right_inv sec := by
    funext disp
    cases disp
    rfl

/-- Logical bi-implication corollary of `displayed_section_equiv_induction`. -/
theorem displayed_sections_iff_induction (D : Desc) (alg : Algebra.{u} D) :
    Nonempty (InductionPrinciple.{u, v} D alg) ↔
      Nonempty ((disp : DisplayedAlgebra.{u, v} D alg) → Section D alg disp) := by
  let e := displayed_section_equiv_induction.{u, v} D alg
  exact ⟨fun ⟨i⟩ => ⟨e.toFun i⟩, fun ⟨s⟩ => ⟨e.invFun s⟩⟩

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

/-- β-computation law for `elimMu` on `Mu.mk xs` (using Hedberg UIP from the constructive
`DecidableEq (Mu D)` instance, hence zero classical axioms). -/
theorem elimMu_beta (D : Desc) {P : Mu D → Type v}
    (step : (xs : Interp D (Mu D)) → AllP D P xs → P (Mu.mk xs))
    (xs : Interp D (Mu D)) :
    elimMu D step (Mu.mk xs) = step xs (liftAllP D (elimMu D step) xs) := by
  have hdef : elimMu D step (Mu.mk xs) =
      Eq.rec (motive := fun w _ => P w)
        (step (fill D (shapeOf D xs) (posVal D xs))
          (allPFill D P (shapeOf D xs) (posVal D xs)
            (fun p => elimMu D step (posVal D xs p))))
        (mk_fill D (shapeOf D xs) (posVal D xs)) := rfl
  rw [hdef, allPFill_eq_liftAllP D (elimMu D step) (shapeOf D xs) (posVal D xs)]
  have hfill : fill D (shapeOf D xs) (posVal D xs) = xs := fill_shapeOf_posVal D xs
  have generalize_proof :
      ∀ (ys : Interp D (Mu D)) (h : Mu.mk ys = Mu.mk xs) (hys : ys = xs),
        Eq.rec (motive := fun w _ => P w)
          (step ys (liftAllP D (elimMu D step) ys)) h =
          step xs (liftAllP D (elimMu D step) xs) := by
    intro ys h hys
    subst hys
    have hrfl : h = rfl := Subsingleton.elim h rfl
    rw [hrfl]
  exact generalize_proof _ (mk_fill D (shapeOf D xs) (posVal D xs)) hfill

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

/-- Auxiliary bundle of catamorphic duplicators for any nested `.ind E` sub-descriptions inside
`D : Desc`, enabling purely structural (non-mutual, definitionally computing) recursion. -/
def SubIndDup : Desc → Type
  | .void       => Unit
  | .unit       => Unit
  | .const _    => Unit
  | .ind E      => Mu E → Mu E × Mu E
  | .recVar     => Unit
  | .prod D₁ D₂ => SubIndDup D₁ × SubIndDup D₂
  | .sum D₁ D₂  => SubIndDup D₁ × SubIndDup D₂
  | .sigma A B  => (a : evalBase A) → SubIndDup (B a)
  | .pi A B     => (a : evalBase A) → SubIndDup (B a)

/-- Pointwise unzipping of `Interp D (X × Y)` into `Interp D X × Interp D Y`.
Crucially, at `.recVar`, the recursive pair `p : X × Y` is split **linearly** into `(p.1, p.2)`
with zero contraction on `X` or `Y`; nested closed ADTs `.ind E` use their catamorphic
duplicator from `SubIndDup`. -/
def unzipInterpAux {X Y : Type} :
    (D : Desc) → SubIndDup D → Interp D (X × Y) → Interp D X × Interp D Y
  | .void,       _,         e      => PEmpty.elim e
  | .unit,       _,         ⟨⟩     => (⟨⟩, ⟨⟩)
  | .const _,    _,         ⟨a⟩    => (⟨a⟩, ⟨a⟩)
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
  | .sigma _ B,  sB,        ⟨a, x⟩ =>
      let (x₁, x₂) := unzipInterpAux (B a) (sB a) x
      (⟨a, x₁⟩, ⟨a, x₂⟩)
  | .pi _ B,     sB,        g      =>
      let h := fun a => unzipInterpAux (B a) (sB a) (g a)
      (fun a => (h a).1, fun a => (h a).2)

/-- Structural construction of `SubIndDup D` across `D : Desc`. -/
def buildSubIndDup : (D : Desc) → SubIndDup D
  | .void       => ()
  | .unit       => ()
  | .const _    => ()
  | .ind E      =>
      let sE := buildSubIndDup E
      foldMu E (fun xs =>
        let (l, r) := unzipInterpAux E sE xs
        (Mu.mk l, Mu.mk r))
  | .recVar     => ()
  | .prod D₁ D₂ => (buildSubIndDup D₁, buildSubIndDup D₂)
  | .sum D₁ D₂  => (buildSubIndDup D₁, buildSubIndDup D₂)
  | .sigma _ B  => fun a => buildSubIndDup (B a)
  | .pi _ B     => fun a => buildSubIndDup (B a)

/-- Unzipping specialized to `buildSubIndDup D`. -/
def unzipInterp {X Y : Type} (D : Desc) (xs : Interp D (X × Y)) : Interp D X × Interp D Y :=
  unzipInterpAux D (buildSubIndDup D) xs

/-- Canonical catamorphic duplication `Mu D → Mu D × Mu D`, defined purely via `foldMu`
without contracting `Mu D` variables. -/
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

/-- Predicate stating that every nested duplicator in `SubIndDup D` computes the diagonal. -/
def SubIndDupDiag : (D : Desc) → SubIndDup D → Prop
  | .void,       _        => True
  | .unit,       _        => True
  | .const _,    _        => True
  | .ind E,      dupE     => ∀ m : Mu E, dupE m = (m, m)
  | .recVar,     _        => True
  | .prod D₁ D₂, (s₁, s₂) => SubIndDupDiag D₁ s₁ ∧ SubIndDupDiag D₂ s₂
  | .sum D₁ D₂,  (s₁, s₂) => SubIndDupDiag D₁ s₁ ∧ SubIndDupDiag D₂ s₂
  | .sigma A B,  sB       => ∀ a : evalBase A, SubIndDupDiag (B a) (sB a)
  | .pi A B,     sB       => ∀ a : evalBase A, SubIndDupDiag (B a) (sB a)

/-- Unzipping a diagonally mapped layer recovers `(xs, xs)` whenever nested `.ind` duplicators
satisfy `SubIndDupDiag`. -/
theorem unzipInterpAux_diag {X : Type} :
    (D : Desc) → (s : SubIndDup D) → SubIndDupDiag D s → (xs : Interp D X) →
    unzipInterpAux D s (fmap D (fun x => (x, x)) xs) = (xs, xs)
  | .void,       _,        _,         e      => PEmpty.elim e
  | .unit,       _,        _,         ⟨⟩     => rfl
  | .const _,    _,        _,         ⟨_⟩    => rfl
  | .ind _,      dupE,     hE,        ⟨m⟩    => by
      dsimp [fmap, unzipInterpAux]
      rw [hE m]
  | .recVar,     _,        _,         _      => rfl
  | .prod D₁ D₂, (s₁, s₂), ⟨h₁, h₂⟩, (x, y) => by
      dsimp [fmap, unzipInterpAux]
      rw [unzipInterpAux_diag D₁ s₁ h₁ x, unzipInterpAux_diag D₂ s₂ h₂ y]
  | .sum D₁ _,   (s₁, _),  ⟨h₁, _⟩,  .inl x => by
      dsimp [fmap, unzipInterpAux]
      rw [unzipInterpAux_diag D₁ s₁ h₁ x]
  | .sum _ D₂,   (_, s₂),  ⟨_, h₂⟩,  .inr y => by
      dsimp [fmap, unzipInterpAux]
      rw [unzipInterpAux_diag D₂ s₂ h₂ y]
  | .sigma _ B,  sB,       hB,        ⟨a, x⟩ => by
      dsimp [fmap, unzipInterpAux]
      rw [unzipInterpAux_diag (B a) (sB a) (hB a) x]
  | .pi _ B,     sB,       hB,        g      =>
      Prod.ext
        (funext fun a => congrArg Prod.fst (unzipInterpAux_diag (B a) (sB a) (hB a) (g a)))
        (funext fun a => congrArg Prod.snd (unzipInterpAux_diag (B a) (sB a) (hB a) (g a)))

/-- General fold-diagonal lemma for any `D : Desc` whose `SubIndDup` satisfies `SubIndDupDiag`. -/
theorem foldDup_diag (D : Desc) (s : SubIndDup D) (hs : SubIndDupDiag D s) (x : Mu D) :
    foldMu D (fun xs => let (l, r) := unzipInterpAux D s xs; (Mu.mk l, Mu.mk r)) x = (x, x) := by
  let fn := foldMu D (fun xs => let (l, r) := unzipInterpAux D s xs; (Mu.mk l, Mu.mk r))
  exact elimMuSort D (P := fun y => fn y = (y, y))
    (fun xs ih => by
      dsimp [fn]
      rw [foldMu_beta]
      have hfmap : fmap D fn xs = fmap D (fun y => (y, y)) xs :=
        fmap_congr_allP D xs ih
      change (let (l, r) := unzipInterpAux D s (fmap D fn xs); (Mu.mk l, Mu.mk r)) =
        (Mu.mk xs, Mu.mk xs)
      rw [hfmap, unzipInterpAux_diag D s hs xs])
    x

/-- Every `buildSubIndDup D` satisfies `SubIndDupDiag D`. -/
theorem buildSubIndDup_diag : (D : Desc) → SubIndDupDiag D (buildSubIndDup D)
  | .void       => trivial
  | .unit       => trivial
  | .const _    => trivial
  | .ind E      => foldDup_diag E (buildSubIndDup E) (buildSubIndDup_diag E)
  | .recVar     => trivial
  | .prod D₁ D₂ => ⟨buildSubIndDup_diag D₁, buildSubIndDup_diag D₂⟩
  | .sum D₁ D₂  => ⟨buildSubIndDup_diag D₁, buildSubIndDup_diag D₂⟩
  | .sigma _ B  => fun a => buildSubIndDup_diag (B a)
  | .pi _ B     => fun a => buildSubIndDup_diag (B a)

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

/-- **Companion Obstruction**: General function spaces do *not* preserve contraction-free
diagonal coalgebra structure. Even on `Bool → Bool`, no single-invocation consumer can
duplicate an arbitrary function `f : Bool → Bool` into `(f, f)`. -/
theorem function_space_not_linearly_duplicable
    (prog : AffineArrowConsumer Bool Bool ((Bool → Bool) × (Bool → Bool))) :
    ∃ f : Bool → Bool, runAffineConsumer prog f ≠ (f, f) := by
  cases prog with
  | pure pair =>
    let f : Bool → Bool := fun b => !(pair.1 b)
    refine ⟨f, fun h => ?_⟩
    have h₁ : pair.1 = f := congrArg Prod.fst h
    have hfalse : pair.1 false = !(pair.1 false) := congrFun h₁ false
    cases hval : pair.1 false <;> simp [hval] at hfalse
  | query q cont =>
    let out := cont false
    let f₀ : Bool → Bool := fun _ => false
    let f₁ : Bool → Bool := fun b => b != q
    have hf₀q : f₀ q = false := rfl
    have hf₁q : f₁ q = false := by simp [f₁]
    cases hcheck : out.1 (!q) with
    | false =>
      refine ⟨f₁, fun h => ?_⟩
      have heval : runAffineConsumer (.query q cont) f₁ = out := by
        simp [runAffineConsumer, hf₁q, out]
      rw [heval] at h
      have h₁ : out.1 (!q) = f₁ (!q) := congrFun (congrArg Prod.fst h) (!q)
      have hf₁not : f₁ (!q) = true := by cases q <;> rfl
      rw [hcheck, hf₁not] at h₁
      cases h₁
    | true =>
      refine ⟨f₀, fun h => ?_⟩
      have heval : runAffineConsumer (.query q cont) f₀ = out := by
        simp [runAffineConsumer, hf₀q, out]
      rw [heval] at h
      have h₁ : out.1 (!q) = f₀ (!q) := congrFun (congrArg Prod.fst h) (!q)
      rw [hcheck] at h₁
      cases h₁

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
