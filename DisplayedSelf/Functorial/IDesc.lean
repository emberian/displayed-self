/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Functorial.Desc

/-!
# Indexed strictly positive descriptions

A family of codes chooses the shape of a node at its output index. Each recursive position
specifies its own input index. Erasing those indices gives exactly the shapes and positions
of the ordinary description. The resulting indexed W-type is small and supports induction
into arbitrary sorts.
-/

namespace DisplayedSelf.Functorial.IDesc

open DisplayedSelf.Functorial.Desc (BaseCode evalBase Desc Equiv)

universe u v w

/-- A strictly positive layer with recursive children in the fibers named by `recVar`.
As in `Desc`, a nested closed inductive type may occur as a constant. -/
inductive IDesc (I : Type) : Type where
  | void
  | unit
  | const (A : BaseCode)
  | ind (E : Desc)
  | recVar (i : I)
  | prod (D E : IDesc I)
  | sum (D E : IDesc I)
  | sigma (A : BaseCode) (B : evalBase A → IDesc I)
  | pi (A : BaseCode) (B : evalBase A → IDesc I)

abbrev IFam (I : Type) := I → IDesc I

variable {I : Type}

/-- Forget only the indices of recursive positions. -/
def erase : IDesc I → Desc
  | .void => .void
  | .unit => .unit
  | .const A => .const A
  | .ind E => .ind E
  | .recVar _ => .recVar
  | .prod D E => .prod (erase D) (erase E)
  | .sum D E => .sum (erase D) (erase E)
  | .sigma A B => .sigma A fun a => erase (B a)
  | .pi A B => .pi A fun a => erase (B a)

/-- Translation of an ordinary description over the singleton index type. -/
def ofDesc : Desc → IDesc Unit
  | .void => .void
  | .unit => .unit
  | .const A => .const A
  | .ind E => .ind E
  | .recVar => .recVar ()
  | .prod D E => .prod (ofDesc D) (ofDesc E)
  | .sum D E => .sum (ofDesc D) (ofDesc E)
  | .sigma A B => .sigma A fun a => ofDesc (B a)
  | .pi A B => .pi A fun a => ofDesc (B a)

theorem erase_ofDesc (D : Desc) : erase (ofDesc D) = D := by
  induction D with
  | void | unit | const | ind | recVar => rfl
  | prod _ _ h k => exact congr (congrArg Desc.prod h) k
  | sum _ _ h k => exact congr (congrArg Desc.sum h) k
  | sigma A _ ih => exact congrArg (Desc.sigma A) (funext ih)
  | pi A _ ih => exact congrArg (Desc.pi A) (funext ih)

theorem ofDesc_erase (D : IDesc Unit) : ofDesc (erase D) = D := by
  induction D with
  | void | unit | const | ind | recVar => rfl
  | prod _ _ h k => exact congr (congrArg IDesc.prod h) k
  | sum _ _ h k => exact congr (congrArg IDesc.sum h) k
  | sigma A _ ih => exact congrArg (IDesc.sigma A) (funext ih)
  | pi A _ ih => exact congrArg (IDesc.pi A) (funext ih)

def descEquiv : Equiv Desc (IDesc Unit) :=
  ⟨ofDesc, erase, erase_ofDesc, ofDesc_erase⟩

/-! ## Indexed containers and their polynomial interpretation -/

abbrev IShape (F : IFam I) (i : I) := Desc.Shape (erase (F i))
abbrev IPos (F : IFam I) (i : I) := Desc.Pos (erase (F i))

/-- The index expected at each child position of a shape. -/
def nextIndex : (D : IDesc I) → (s : Desc.Shape (erase D)) → Desc.Pos (erase D) s → I
  | .void, s, _ => s.elim
  | .unit, _, p => p.elim
  | .const _, _, p => p.elim
  | .ind _, _, p => p.elim
  | .recVar i, _, _ => i
  | .prod D _, (s, _), .inl p => nextIndex D s p
  | .prod _ E, (_, t), .inr p => nextIndex E t p
  | .sum D _, .inl s, p => nextIndex D s p
  | .sum _ E, .inr t, p => nextIndex E t p
  | .sigma _ B, ⟨a, s⟩, p => nextIndex (B a) s p
  | .pi _ B, f, ⟨a, p⟩ => nextIndex (B a) (f a) p

abbrev INext (F : IFam I) (i : I) := nextIndex (F i)

/-- A dependent W-type with child indices determined by the node shape and position. -/
inductive IW (I : Type) (S : I → Type) (P : (i : I) → S i → Type)
    (next : (i : I) → (s : S i) → P i s → I) : I → Type where
  | sup {i} (s : S i) (kids : (p : P i s) → IW I S P next (next i s p)) : IW I S P next i

abbrev IMu (F : IFam I) := IW I (IShape F) (IPos F) (INext F)

/-- The action of a single layer on a family in any universe. -/
def IInterp : IDesc I → (I → Type u) → Type u
  | .void, _ => PEmpty
  | .unit, _ => PUnit
  | .const A, _ => ULift.{u} (evalBase A)
  | .ind E, _ => ULift.{u} (Desc.Mu E)
  | .recVar i, X => X i
  | .prod D E, X => IInterp D X × IInterp E X
  | .sum D E, X => IInterp D X ⊕ IInterp E X
  | .sigma A B, X => (a : evalBase A) × IInterp (B a) X
  | .pi A B, X => (a : evalBase A) → IInterp (B a) X

abbrev Hom (X : I → Type u) (Y : I → Type v) := (i : I) → X i → Y i

def ifmap {X : I → Type u} {Y : I → Type v} :
    (D : IDesc I) → Hom X Y → IInterp D X → IInterp D Y
  | .void, _, e => PEmpty.elim e
  | .unit, _, _ => ⟨⟩
  | .const _, _, ⟨a⟩ => ⟨a⟩
  | .ind _, _, ⟨m⟩ => ⟨m⟩
  | .recVar i, f, x => f i x
  | .prod D E, f, (x, y) => (ifmap D f x, ifmap E f y)
  | .sum D _, f, .inl x => .inl (ifmap D f x)
  | .sum _ E, f, .inr y => .inr (ifmap E f y)
  | .sigma _ B, f, ⟨a, x⟩ => ⟨a, ifmap (B a) f x⟩
  | .pi _ B, f, g => fun a => ifmap (B a) f (g a)

/-- A shape filled with children of the appropriate indices. -/
abbrev Extension (D : IDesc I) (X : I → Type u) :=
  (s : Desc.Shape (erase D)) × ((p : Desc.Pos (erase D) s) → X (nextIndex D s p))

private def packProd {D E : IDesc I} {X : I → Type u}
    (l : Extension D X) (r : Extension E X) : Extension (.prod D E) X :=
  ⟨(l.1, r.1), fun | .inl p => l.2 p | .inr p => r.2 p⟩

private def packPi {A : BaseCode} {B : evalBase A → IDesc I} {X : I → Type u}
    (f : (a : evalBase A) → Extension (B a) X) : Extension (.pi A B) X :=
  ⟨fun a => (f a).1, fun ⟨a, p⟩ => (f a).2 p⟩

def pack {X : I → Type u} : (D : IDesc I) → IInterp D X → Extension D X
  | .void, e => PEmpty.elim e
  | .unit, _ => ⟨(), fun p => Empty.elim p⟩
  | .const _, ⟨a⟩ => ⟨a, fun p => Empty.elim p⟩
  | .ind _, ⟨m⟩ => ⟨m, fun p => Empty.elim p⟩
  | .recVar _, x => ⟨(), fun _ => x⟩
  | .prod D E, (x, y) => packProd (pack D x) (pack E y)
  | .sum D _, .inl x => let c := pack D x; ⟨.inl c.1, c.2⟩
  | .sum _ E, .inr y => let c := pack E y; ⟨.inr c.1, c.2⟩
  | .sigma _ B, ⟨a, x⟩ => let c := pack (B a) x; ⟨⟨a, c.1⟩, c.2⟩
  | .pi _ B, g => packPi fun a => pack (B a) (g a)

def fill {X : I → Type u} : (D : IDesc I) → Extension D X → IInterp D X
  | .void, ⟨s, _⟩ => s.elim
  | .unit, _ => ⟨⟩
  | .const _, ⟨a, _⟩ => ⟨a⟩
  | .ind _, ⟨m, _⟩ => ⟨m⟩
  | .recVar _, ⟨_, k⟩ => k ()
  | .prod D E, ⟨(s, t), k⟩ =>
      (fill D ⟨s, fun p => k (.inl p)⟩, fill E ⟨t, fun p => k (.inr p)⟩)
  | .sum D _, ⟨.inl s, k⟩ => .inl (fill D ⟨s, k⟩)
  | .sum _ E, ⟨.inr t, k⟩ => .inr (fill E ⟨t, k⟩)
  | .sigma _ B, ⟨⟨a, s⟩, k⟩ => ⟨a, fill (B a) ⟨s, k⟩⟩
  | .pi _ B, ⟨f, k⟩ => fun a => fill (B a) ⟨f a, fun p => k ⟨a, p⟩⟩

theorem fill_pack {X : I → Type u} : (D : IDesc I) → (xs : IInterp D X) →
    fill D (pack D xs) = xs
  | .void, e => PEmpty.elim e
  | .unit, _ | .const _, _ | .ind _, _ | .recVar _, _ => rfl
  | .prod D E, (x, y) => Prod.ext (fill_pack D x) (fill_pack E y)
  | .sum D _, .inl x => congrArg Sum.inl (fill_pack D x)
  | .sum _ E, .inr y => congrArg Sum.inr (fill_pack E y)
  | .sigma _ B, ⟨a, x⟩ => congrArg (Sigma.mk a) (fill_pack (B a) x)
  | .pi _ B, g => funext fun a => fill_pack (B a) (g a)

theorem pack_fill {X : I → Type u} : (D : IDesc I) → (c : Extension D X) →
    pack D (fill D c) = c
  | .void, ⟨s, _⟩ => s.elim
  | .unit, ⟨(), _⟩ | .const _, ⟨_, _⟩ | .ind _, ⟨_, _⟩ =>
      congrArg (Sigma.mk _) (funext fun p => Empty.elim p)
  | .recVar _, ⟨(), _⟩ => congrArg (Sigma.mk ()) (funext fun () => rfl)
  | .prod D E, ⟨(s, t), k⟩ => by
      change packProd (pack D (fill D _)) (pack E (fill E _)) = _
      rw [pack_fill D, pack_fill E]
      exact congrArg (Sigma.mk (s, t)) (funext fun | .inl _ => rfl | .inr _ => rfl)
  | .sum D E, ⟨.inl s, k⟩ =>
      congrArg (fun (c : Extension D X) => (⟨.inl c.1, c.2⟩ : Extension (.sum D E) X)) (pack_fill D ⟨s, k⟩)
  | .sum D E, ⟨.inr t, k⟩ =>
      congrArg (fun (c : Extension E X) => (⟨.inr c.1, c.2⟩ : Extension (.sum D E) X)) (pack_fill E ⟨t, k⟩)
  | .sigma A B, ⟨⟨a, s⟩, k⟩ =>
      congrArg (fun (c : Extension (B a) X) => (⟨⟨a, c.1⟩, c.2⟩ : Extension (.sigma A B) X)) (pack_fill (B a) ⟨s, k⟩)
  | .pi A B, ⟨f, k⟩ =>
      congrArg (packPi (B := B)) (funext fun a => pack_fill (B a) ⟨f a, fun p => k ⟨a, p⟩⟩)

def containerEquiv (D : IDesc I) (X : I → Type u) : Equiv (IInterp D X) (Extension D X) :=
  ⟨pack D, fill D, fill_pack D, pack_fill D⟩

theorem ifmap_fill {X : I → Type u} {Y : I → Type v} (f : Hom X Y) :
    (D : IDesc I) → (c : Extension D X) →
    ifmap D f (fill D c) = fill D ⟨c.1, fun p => f _ (c.2 p)⟩
  | .void, ⟨s, _⟩ => s.elim
  | .unit, _ | .const _, _ | .ind _, _ | .recVar _, _ => rfl
  | .prod D E, ⟨(s, t), k⟩ =>
      Prod.ext (ifmap_fill f D ⟨s, fun p => k (.inl p)⟩)
               (ifmap_fill f E ⟨t, fun p => k (.inr p)⟩)
  | .sum D _, ⟨.inl s, k⟩ => congrArg Sum.inl (ifmap_fill f D ⟨s, k⟩)
  | .sum _ E, ⟨.inr t, k⟩ => congrArg Sum.inr (ifmap_fill f E ⟨t, k⟩)
  | .sigma _ B, ⟨⟨a, s⟩, k⟩ => congrArg (Sigma.mk a) (ifmap_fill f (B a) ⟨s, k⟩)
  | .pi _ B, ⟨g, k⟩ => funext fun a => ifmap_fill f (B a) ⟨g a, fun p => k ⟨a, p⟩⟩

theorem ifmap_id {X : I → Type u} (D : IDesc I) (xs : IInterp D X) :
    ifmap D (fun _ => id) xs = xs := by
  rw [← fill_pack D xs, ifmap_fill]
  rfl

theorem ifmap_comp {X : I → Type u} {Y : I → Type v} {Z : I → Type w}
    (D : IDesc I) (g : Hom Y Z) (f : Hom X Y) (xs : IInterp D X) :
    ifmap D (fun i x => g i (f i x)) xs = ifmap D g (ifmap D f xs) := by
  rw [← fill_pack D xs, ifmap_fill, ifmap_fill, ifmap_fill]

/-! ## Initiality and induction -/

private def roll (F : IFam I) (i : I) (c : Extension (F i) (IMu F)) : IMu F i :=
  .sup c.1 c.2

def IMu.mk {F : IFam I} {i : I} (xs : IInterp (F i) (IMu F)) : IMu F i :=
  roll F i (pack (F i) xs)

def IMu.out {F : IFam I} {i : I} : IMu F i → IInterp (F i) (IMu F)
  | .sup s k => fill (F i) ⟨s, k⟩

theorem IMu.mk_fill (F : IFam I) (i : I) (c : Extension (F i) (IMu F)) :
    IMu.mk (fill (F i) c) = (IW.sup c.1 c.2 : IMu F i) :=
  congrArg (roll F i) (pack_fill (F i) c)

theorem IMu.out_mk {F : IFam I} {i : I} (xs : IInterp (F i) (IMu F)) :
    IMu.out (IMu.mk xs) = xs :=
  fill_pack (F i) xs

theorem IMu.mk_out {F : IFam I} {i : I} : (x : IMu F i) → IMu.mk (IMu.out x) = x
  | .sup s k => IMu.mk_fill F i ⟨s, k⟩

/-- The indexed catamorphism visits a child in its own fiber. -/
def foldIMu (F : IFam I) {C : I → Type v} (alg : (i : I) → IInterp (F i) C → C i) :
    {i : I} → IMu F i → C i
  | i, .sup s k => alg i (fill (F i) ⟨s, fun p => foldIMu F alg (k p)⟩)

theorem foldIMu_beta (F : IFam I) {C : I → Type v} (alg : (i : I) → IInterp (F i) C → C i)
    {i : I} (xs : IInterp (F i) (IMu F)) :
    foldIMu F alg (IMu.mk xs) = alg i (ifmap (F i) (fun _ => foldIMu F alg) xs) := by
  conv => rhs; rw [← fill_pack (F i) xs, ifmap_fill]
  rfl

theorem foldIMu_unique (F : IFam I) {C : I → Type v} (alg : (i : I) → IInterp (F i) C → C i)
    (h : Hom (IMu F) C) (comm : ∀ i xs, h i (IMu.mk xs) = alg i (ifmap (F i) h xs))
    {i : I} (x : IMu F i) : foldIMu F alg x = h i x := by
  induction x with
  | @sup i s k ih =>
    have eq := comm i (fill (F i) ⟨s, k⟩)
    rw [IMu.mk_fill, ifmap_fill] at eq
    exact (congrArg (fun kids => alg i (fill (F i) ⟨s, kids⟩)) (funext ih)).trans eq.symm

/-- One induction hypothesis at each recursive position, with its actual index and child. -/
def IAllP {X : I → Type u} (D : IDesc I) (P : (i : I) → X i → Sort v) (xs : IInterp D X) :=
  (p : Desc.Pos (erase D) (pack D xs).1) → P _ ((pack D xs).2 p)

def liftIAllP {X : I → Type u} (D : IDesc I) {P : (i : I) → X i → Sort v}
    (f : (i : I) → (x : X i) → P i x) (xs : IInterp D X) : IAllP D P xs :=
  fun p => f _ ((pack D xs).2 p)

/-- Transport a dependent operation across the layer/container isomorphism. -/
private def extend {A : Type u} {B : Type w} (e : Equiv A B) (P : B → Sort v)
    (f : (a : A) → P (e.toFun a)) (b : B) : P b :=
  e.right_inv b ▸ f (e.invFun b)

private theorem extend_beta {A : Type u} {B : Type w} (e : Equiv A B) (P : B → Sort v)
    (f : (a : A) → P (e.toFun a)) (a : A) : extend e P f (e.toFun a) = f a := by
  unfold extend
  generalize e.right_inv (e.toFun a) = h
  revert h
  rw [e.left_inv a]
  exact fun _ => rfl

abbrev InductionStep (F : IFam I) (P : (i : I) → IMu F i → Sort v) :=
  (i : I) → (xs : IInterp (F i) (IMu F)) → IAllP (F i) P xs → P i (IMu.mk xs)

private abbrev ContainerStep (F : IFam I) (P : (i : I) → IMu F i → Sort v)
    (i : I) (c : Extension (F i) (IMu F)) :=
  ((p : IPos F i c.1) → P _ (c.2 p)) → P i (roll F i c)

/-- Large dependent elimination, including propositional motives without a universe lift. -/
def elimIMu (F : IFam I) {P : (i : I) → IMu F i → Sort v} (step : InductionStep F P) :
    {i : I} → (x : IMu F i) → P i x
  | i, .sup s k =>
      extend (containerEquiv (F i) (IMu F)) (ContainerStep F P i) (step i) ⟨s, k⟩
        (fun p => elimIMu F step (k p))

theorem elimIMu_beta (F : IFam I) {P : (i : I) → IMu F i → Sort v} (step : InductionStep F P)
    {i : I} (xs : IInterp (F i) (IMu F)) :
    elimIMu F step (IMu.mk xs) = step i xs (liftIAllP (F i) (fun _ => elimIMu F step) xs) :=
  congrFun (extend_beta (containerEquiv (F i) (IMu F)) (ContainerStep F P i) (step i) xs) _

/-! ## Displayed sections for indexed endofunctors -/

/-- An endofunctor of indexed families with its action on fiberwise maps. -/
structure IndexedFunctor (I : Type) where
  obj : (I → Type u) → I → Type u
  map {X Y : I → Type u} : Hom X Y → Hom (obj X) (obj Y)
  map_id {X : I → Type u} (i : I) (xs : obj X i) : map (fun _ => id) i xs = xs
  map_comp {X Y Z : I → Type u} (g : Hom Y Z) (f : Hom X Y) (i : I) (xs : obj X i) :
    map (fun j x => g j (f j x)) i xs = map g i (map f i xs)

structure Algebra (H : IndexedFunctor.{u} I) where
  Carrier : I → Type u
  step : Hom (H.obj Carrier) Carrier

/-- A displayed action over the carrier. It specifies the hypotheses available at a layer
and how a dependent map supplies them. Its universe may exceed the carrier universe. -/
structure PredicateLifting {H : IndexedFunctor.{u} I} (alg : Algebra H) where
  All (P : (i : I) → alg.Carrier i → Sort v) (i : I) : H.obj alg.Carrier i → Sort w
  lift {P : (i : I) → alg.Carrier i → Sort v} (f : (i : I) → (x : alg.Carrier i) → P i x)
    (i : I) (xs : H.obj alg.Carrier i) : All P i xs

/-- Every indexed endofunctor lifts same-universe families by taking the fiber of its action
on the first projection from the total space. -/
def totalSpaceLifting {H : IndexedFunctor.{u} I} (alg : Algebra H) :
    PredicateLifting.{u, u+1, u+1} alg where
  All P i xs := { ys : H.obj (fun j => (x : alg.Carrier j) × P j x) i //
                    H.map (fun _ => Sigma.fst) i ys = xs }
  lift f i xs :=
    ⟨H.map (fun j x => ⟨x, f j x⟩) i xs,
      (H.map_comp (fun _ => Sigma.fst) (fun j x => ⟨x, f j x⟩) i xs).symm.trans (H.map_id i xs)⟩

structure DisplayedAlgebra {H : IndexedFunctor.{u} I} {alg : Algebra H}
    (L : PredicateLifting.{u,v,w} alg) : Type (max u v w) where
  Fiber : (i : I) → alg.Carrier i → Sort v
  dstep (i : I) (xs : H.obj alg.Carrier i) : L.All Fiber i xs → Fiber i (alg.step i xs)

structure DisplayedSection {H : IndexedFunctor.{u} I} {alg : Algebra H} {L : PredicateLifting.{u,v,w} alg}
    (disp : DisplayedAlgebra L) : Type (max u v) where
  app (i : I) (x : alg.Carrier i) : disp.Fiber i x
  comm (i : I) (xs : H.obj alg.Carrier i) :
    app i (alg.step i xs) = disp.dstep i xs (L.lift app i xs)

@[ext] theorem DisplayedSection.ext {H : IndexedFunctor I} {alg : Algebra H}
    {L : PredicateLifting alg} {disp : DisplayedAlgebra L} {s t : DisplayedSection disp}
    (h : ∀ i x, s.app i x = t.app i x) : s = t := by
  cases s with
  | mk f _ =>
    cases t with
    | mk g _ =>
      have eq : f = g := funext fun i => funext (h i)
      cases eq
      rfl

structure InductionPrinciple {H : IndexedFunctor.{u} I} {alg : Algebra H}
    (L : PredicateLifting.{u,v,w} alg) : Type (max u v w) where
  elim (P : (i : I) → alg.Carrier i → Sort v)
    (step : ∀ i xs, L.All P i xs → P i (alg.step i xs)) (i : I) (x : alg.Carrier i) : P i x
  beta (P : (i : I) → alg.Carrier i → Sort v)
    (step : ∀ i xs, L.All P i xs → P i (alg.step i xs)) (i : I) (xs : H.obj alg.Carrier i) :
    elim P step i (alg.step i xs) = step i xs (L.lift (elim P step) i xs)

/-- Indexed induction with its computation rule is definitionally equivalent by currying to a
choice of section for each displayed algebra (both inverse laws hold by `rfl`). -/
def indexed_displayed_section_equiv_induction {H : IndexedFunctor I} {alg : Algebra H}
    (L : PredicateLifting alg) :
    Equiv (InductionPrinciple L) ((disp : DisplayedAlgebra L) → DisplayedSection disp) where
  toFun ind disp := ⟨ind.elim disp.Fiber disp.dstep, ind.beta disp.Fiber disp.dstep⟩
  invFun sec := ⟨fun P step => (sec ⟨P, step⟩).app, fun P step => (sec ⟨P, step⟩).comm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Fiberwise homomorphism between indexed `H`-algebras. -/
structure AlgebraHom {H : IndexedFunctor.{u} I} (A B : Algebra H) : Type (max 1 u) where
  toFun : Hom A.Carrier B.Carrier
  map_step (i : I) (xs : H.obj A.Carrier i) :
    toFun i (A.step i xs) = B.step i (H.map toFun i xs)

@[ext] theorem AlgebraHom.ext {H : IndexedFunctor.{u} I} {A B : Algebra H}
    {f g : AlgebraHom A B} (h : ∀ i x, f.toFun i x = g.toFun i x) : f = g := by
  cases f with
  | mk tf _ =>
    cases g with
    | mk tg _ =>
      have eq : tf = tg := funext fun i => funext (h i)
      cases eq
      rfl

/-- Non-dependent initiality of an indexed `H`-algebra in `I → Type u`. -/
structure IsInitial {H : IndexedFunctor.{u} I} (alg : Algebra H) : Type (u + 1) where
  fold (B : Algebra H) : AlgebraHom alg B
  unique (B : Algebra H) (h : AlgebraHom alg B) : h = fold B

@[ext] theorem IsInitial.ext {H : IndexedFunctor.{u} I} {alg : Algebra H}
    {i₁ i₂ : IsInitial alg} (h : ∀ B, i₁.fold B = i₂.fold B) : i₁ = i₂ := by
  cases i₁ with
  | mk f₁ _ =>
    cases i₂ with
    | mk f₂ _ =>
      have eq : f₁ = f₂ := funext h
      cases eq
      rfl

private theorem sigma_transport_eta {A : Type u} {P : A → Type v}
    (p : (x : A) × P x) {a : A} (e : p.1 = a) :
    (⟨a, e ▸ p.2⟩ : (x : A) × P x) = p := by
  cases p; dsimp at e; cases e; rfl

private theorem indexed_totalSpace_step_eq {H : IndexedFunctor.{u} I} {alg : Algebra H}
    (disp : DisplayedAlgebra (totalSpaceLifting alg)) (i : I)
    (ys : H.obj (fun j => (x : alg.Carrier j) × disp.Fiber j x) i)
    {xs : H.obj alg.Carrier i} (hxs : H.map (fun _ => Sigma.fst) i ys = xs) :
    (⟨alg.step i (H.map (fun _ => Sigma.fst) i ys),
      disp.dstep i (H.map (fun _ => Sigma.fst) i ys) ⟨ys, rfl⟩⟩ :
        (x : alg.Carrier i) × disp.Fiber i x) =
    ⟨alg.step i xs, disp.dstep i xs ⟨ys, hxs⟩⟩ := by
  cases hxs; rfl

/-- **Indexed Awodey–Gambino–Sojakova Theorem (`indexed_initiality_implies_displayed_sections`)**:
If an indexed `H`-algebra `alg` is initial in `I → Type u`, then *every* same-universe displayed
algebra over `totalSpaceLifting alg` admits a **unique** `DisplayedSection`, constructed via the
indexed total-space algebra `fun j => (x : alg.Carrier j) × disp.Fiber j x`. -/
def indexed_initiality_implies_displayed_sections {H : IndexedFunctor.{u} I} {alg : Algebra H}
    (init : IsInitial alg) (disp : DisplayedAlgebra (totalSpaceLifting alg)) :
    { s : DisplayedSection disp // ∀ t : DisplayedSection disp, t = s } :=
  let Total (j : I) := (x : alg.Carrier j) × disp.Fiber j x
  let totalAlg : Algebra H :=
    { Carrier := Total
      step := fun i ys =>
        let xs := H.map (fun _ => Sigma.fst) i ys
        ⟨alg.step i xs, disp.dstep i xs ⟨ys, rfl⟩⟩ }
  let h : AlgebraHom alg totalAlg := init.fold totalAlg
  let projHom : AlgebraHom alg alg :=
    { toFun := fun i x => (h.toFun i x).1
      map_step := fun i xs =>
        (congrArg Sigma.fst (h.map_step i xs)).trans
          (congrArg (alg.step i) (H.map_comp (fun _ => Sigma.fst) h.toFun i xs).symm) }
  let idHom : AlgebraHom alg alg :=
    { toFun := fun _ => id
      map_step := fun i xs => (congrArg (alg.step i) (H.map_id i xs)).symm }
  let hProjId : projHom = idHom := (init.unique alg projHom).trans (init.unique alg idHom).symm
  let baseEq : ∀ i x, (h.toFun i x).1 = x :=
    fun i x => congrFun (congrFun (congrArg AlgebraHom.toFun hProjId) i) x
  let app : (i : I) → (x : alg.Carrier i) → disp.Fiber i x :=
    fun i x => baseEq i x ▸ (h.toFun i x).2
  let hPair : (fun j x => (⟨x, app j x⟩ : Total j)) = h.toFun :=
    funext fun j => funext fun x => sigma_transport_eta (h.toFun j x) (baseEq j x)
  let sec : DisplayedSection disp :=
    { app := app
      comm := fun i xs => by
        have hstep := h.map_step i xs
        rw [← hPair] at hstep
        have heq := hstep.trans (indexed_totalSpace_step_eq disp i
          (H.map (fun j x => ⟨x, app j x⟩) i xs)
          ((H.map_comp (fun _ => Sigma.fst) (fun j x => ⟨x, app j x⟩) i xs).symm.trans (H.map_id i xs)))
        exact eq_of_heq (Sigma.mk.inj heq).2 }
  ⟨sec, fun t => by
    apply DisplayedSection.ext
    intro i x
    let tHom : AlgebraHom alg totalAlg :=
      { toFun := fun j y => ⟨y, t.app j y⟩
        map_step := fun j xs =>
          (congrArg (Sigma.mk (alg.step j xs)) (t.comm j xs)).trans
            (indexed_totalSpace_step_eq disp j
              (H.map (fun k y => ⟨y, t.app k y⟩) j xs)
              ((H.map_comp (fun _ => Sigma.fst) (fun k y => ⟨y, t.app k y⟩) j xs).symm.trans (H.map_id j xs))).symm }
    have htEq : tHom = h := init.unique totalAlg tHom
    have hx : (⟨x, t.app i x⟩ : Total i) = ⟨x, app i x⟩ :=
      (congrFun (congrFun (congrArg AlgebraHom.toFun htEq) i) x).trans
        (congrFun (congrFun hPair.symm i) x)
    exact eq_of_heq (Sigma.mk.inj hx).2⟩

/-- Converse via constant-fiber displayed algebras over `totalSpaceLifting alg`. -/
def indexed_displayed_sections_imply_initiality {H : IndexedFunctor.{u} I} {alg : Algebra H}
    (hasUniqueSec : (disp : DisplayedAlgebra (totalSpaceLifting alg)) →
      { s : DisplayedSection disp // ∀ t : DisplayedSection disp, t = s }) :
    IsInitial alg where
  fold B :=
    let constDisp : DisplayedAlgebra (totalSpaceLifting alg) :=
      { Fiber := fun i _ => B.Carrier i
        dstep := fun i _ ys => B.step i (H.map (fun _ => Sigma.snd) i ys.1) }
    let s := (hasUniqueSec constDisp).1
    { toFun := s.app
      map_step := fun i xs =>
        (s.comm i xs).trans
          (congrArg (B.step i)
            (H.map_comp (fun _ => Sigma.snd)
              (fun j x => (⟨x, s.app j x⟩ : (_ : alg.Carrier j) × B.Carrier j)) i xs).symm) }
  unique B h := by
    let constDisp : DisplayedAlgebra (totalSpaceLifting alg) :=
      { Fiber := fun i _ => B.Carrier i
        dstep := fun i _ ys => B.step i (H.map (fun _ => Sigma.snd) i ys.1) }
    let hSec : DisplayedSection constDisp :=
      { app := h.toFun
        comm := fun i xs =>
          (h.map_step i xs).trans
            (congrArg (B.step i)
              (H.map_comp (fun _ => Sigma.snd)
                (fun j x => (⟨x, h.toFun j x⟩ : (_ : alg.Carrier j) × B.Carrier j)) i xs)) }
    have hEq := (hasUniqueSec constDisp).2 hSec
    exact AlgebraHom.ext fun i x =>
      congrFun (congrFun (congrArg DisplayedSection.app hEq) i) x

/-- Full constructive equivalence between indexed initiality in `I → Type u` and unique displayed
sections over `totalSpaceLifting alg`. -/
def indexed_initiality_equiv_unique_displayed_sections {H : IndexedFunctor.{u} I}
    (alg : Algebra H) :
    Equiv (IsInitial alg)
      ((disp : DisplayedAlgebra (totalSpaceLifting alg)) →
        { s : DisplayedSection disp // ∀ t : DisplayedSection disp, t = s }) where
  toFun := indexed_initiality_implies_displayed_sections
  invFun := indexed_displayed_sections_imply_initiality
  left_inv init := IsInitial.ext fun B =>
    init.unique B ((indexed_displayed_sections_imply_initiality
      (indexed_initiality_implies_displayed_sections init)).fold B)
  right_inv f := funext fun disp => Subtype.ext <|
    (f disp).2 (indexed_initiality_implies_displayed_sections
      (indexed_displayed_sections_imply_initiality f) disp).1

def indexedFunctor (F : IFam I) : IndexedFunctor.{u} I where
  obj X i := IInterp (F i) X
  map f i := ifmap (F i) f
  map_id i := ifmap_id (F i)
  map_comp g f i := ifmap_comp (F i) g f

def imuAlg (F : IFam I) : Algebra (indexedFunctor F) :=
  ⟨IMu F, fun _ => IMu.mk⟩

def imuLifting (F : IFam I) : PredicateLifting.{0,v,imax 1 v} (imuAlg F) where
  All P i := IAllP (F i) P
  lift f i := liftIAllP (F i) f

/-- The canonical section computes by indexed induction, in every sort. -/
def imu_has_displayed_sections (F : IFam I) (disp : DisplayedAlgebra (imuLifting F)) :
    DisplayedSection disp where
  app _ := elimIMu F disp.dstep
  comm _ := elimIMu_beta F disp.dstep

/-- The general section equivalence specializes to induction for the indexed W-type. -/
def imuInduction (F : IFam I) : InductionPrinciple (imuLifting F) :=
  (indexed_displayed_section_equiv_induction (imuLifting F)).invFun (imu_has_displayed_sections F)

/-- `imuAlg F` is initial in `I → Type 0` (instantiating `indexed_initiality_implies_displayed_sections`
for `Type 0` motives, while `imu_has_displayed_sections` + `imu_section_unique` below lift this
further via container recursion to arbitrary `Sort v`). -/
def imu_isInitial (F : IFam I) : IsInitial (imuAlg F) where
  fold B := ⟨fun _ => foldIMu F B.step, fun _ => foldIMu_beta F B.step⟩
  unique B h := AlgebraHom.ext fun _ x => (foldIMu_unique F B.step h.toFun h.map_step x).symm

/-- Each displayed algebra over the indexed initial algebra has exactly one section. -/
theorem imu_section_unique (F : IFam I) (disp : DisplayedAlgebra (imuLifting F))
    (s t : DisplayedSection disp) : s = t := by
  apply DisplayedSection.ext
  intro i x
  refine elimIMu F (P := fun j y => s.app j y = t.app j y) (fun j xs ih => ?_) x
  exact (s.comm j xs).trans ((congrArg (disp.dstep j xs) (funext ih)).trans (t.comm j xs).symm)

/-! ## Catamorphic duplication -/

/-- Split one indexed layer without variable contraction:
- recursive positions `.recVar` supply pairs directly;
- finite base constants and dependent sums split structurally via `Desc.dupBase` and `Desc.splitSigma`;
- closed inductive constants `.ind E` use `Desc.dupMu E`;
- finite strict products `.pi A B` (`∏_{a ∈ evalBase A} B a`) tabulate each index `a : evalBase A`
  once via `Desc.splitPi`. -/
def unzipIInterp {X : I → Type u} {Y : I → Type v} :
    (D : IDesc I) → IInterp D (fun i => X i × Y i) → IInterp D X × IInterp D Y
  | .void, e => PEmpty.elim e
  | .unit, _ => (⟨⟩, ⟨⟩)
  | .const A, ⟨a⟩ =>
      let (a₁, a₂) := Desc.dupBase A a
      (⟨a₁⟩, ⟨a₂⟩)
  | .ind E, ⟨m⟩ =>
      let (l, r) := Desc.dupMu E m
      (⟨l⟩, ⟨r⟩)
  | .recVar _, pair => pair
  | .prod D E, (x, y) =>
      let (xl, xr) := unzipIInterp D x
      let (yl, yr) := unzipIInterp E y
      ((xl, yl), (xr, yr))
  | .sum D _, .inl x =>
      let (l, r) := unzipIInterp D x
      (.inl l, .inl r)
  | .sum _ E, .inr y =>
      let (l, r) := unzipIInterp E y
      (.inr l, .inr r)
  | .sigma A B, ⟨a, x⟩ =>
      Desc.splitSigma A a (unzipIInterp (B a) x)
  | .pi A B, g => Desc.splitPi A (fun a => unzipIInterp (B a) (g a))

theorem unzipIInterp_diag {X : I → Type u} : (D : IDesc I) → (xs : IInterp D X) →
    unzipIInterp D (ifmap D (fun _ x => (x, x)) xs) = (xs, xs)
  | .void, e => PEmpty.elim e
  | .unit, _ | .recVar _, _ => rfl
  | .const A, ⟨a⟩ => by dsimp [ifmap, unzipIInterp]; rw [Desc.dupBase_diag A a]
  | .ind E, ⟨m⟩ => by dsimp [ifmap, unzipIInterp]; rw [Desc.dupMu_diag E m]
  | .prod D E, (x, y) => by
      dsimp [ifmap, unzipIInterp]
      rw [unzipIInterp_diag D x, unzipIInterp_diag E y]
  | .sum D _, .inl x => by dsimp [ifmap, unzipIInterp]; rw [unzipIInterp_diag D x]
  | .sum _ E, .inr y => by dsimp [ifmap, unzipIInterp]; rw [unzipIInterp_diag E y]
  | .sigma A B, ⟨a, x⟩ => by
      dsimp [ifmap, unzipIInterp]
      rw [unzipIInterp_diag (B a) x, Desc.splitSigma_eq A a]; rfl
  | .pi A B, g => by
      let pairs := fun a => unzipIInterp (B a) (ifmap (B a) (fun _ x => (x, x)) (g a))
      have h a := (Desc.splitPi_apply A pairs a).trans (unzipIInterp_diag (B a) (g a))
      exact Prod.ext (funext fun a => congrArg Prod.fst (h a))
                     (funext fun a => congrArg Prod.snd (h a))

def dupIMu (F : IFam I) {i : I} : IMu F i → IMu F i × IMu F i :=
  foldIMu F (fun j xs =>
    let (l, r) := unzipIInterp (F j) xs
    (IMu.mk l, IMu.mk r))

theorem dupIMu_diag (F : IFam I) {i : I} (x : IMu F i) : dupIMu F x = (x, x) := by
  apply foldIMu_unique F _ (fun _ y => (y, y))
  intro j xs
  rw [unzipIInterp_diag (F j) xs]

/-! ## Singleton indices recover the ordinary interpretation and initial algebra -/

theorem interp_ofDesc (D : Desc) (X : Unit → Type u) :
    IInterp (ofDesc D) X = Desc.Interp D (X ()) := by
  induction D with
  | void | unit | const | ind | recVar => rfl
  | prod _ _ h k => exact congr (congrArg Prod h) k
  | sum _ _ h k => exact congr (congrArg Sum h) k
  | sigma _ _ ih => exact congrArg Sigma (funext ih)
  | pi A _ ih =>
    exact congrArg (fun T : evalBase A → Type u => (a : evalBase A) → T a) (funext ih)

private def forgetUnit (D : IDesc Unit) : {i : Unit} → IMu (fun _ => D) i → Desc.Mu (erase D)
  | _, .sup s k => .sup s fun p => forgetUnit D (k p)

private def indexUnit (D : IDesc Unit) : Desc.Mu (erase D) → IMu (fun _ => D) ()
  | .sup s k => .sup s fun p => indexUnit D (k p)

private def unitMuEquiv (D : IDesc Unit) : Equiv (Desc.Mu (erase D)) (IMu (fun _ => D) ()) where
  toFun := indexUnit D
  invFun := forgetUnit D
  left_inv x := by
    induction x with
    | sup s k ih => exact congrArg (Desc.W.sup s) (funext ih)
  right_inv x := by
    generalize () = i at x
    induction x with
    | sup s k ih => exact congrArg (IW.sup s) (funext ih)

/-- The two initial algebras have mutually inverse shape- and child-preserving maps. -/
def ofDescMuEquiv (D : Desc) : Equiv (Desc.Mu D) (IMu (fun _ => ofDesc D) ()) :=
  Eq.ndrec (motive := fun E => Equiv (Desc.Mu E) (IMu (fun _ => ofDesc D) ()))
    (unitMuEquiv (ofDesc D)) (erase_ofDesc D)

/-! ## Finite ordinals and length-indexed vectors -/

def finFam : IFam Nat
  | 0 => .void
  | n+1 => .sum .unit (.recVar n)

def finIMu_zero_empty (x : IMu finFam 0) : Empty :=
  PEmpty.elim (IMu.out x)

def fzero {n : Nat} : IMu finFam (n+1) :=
  IMu.mk (.inl ⟨⟩)

def fsucc {n : Nat} (x : IMu finFam n) : IMu finFam (n+1) :=
  IMu.mk (.inr x)

theorem dupFin_diag {n : Nat} (x : IMu finFam n) : dupIMu finFam x = (x, x) :=
  dupIMu_diag finFam x

def vecFam (A : BaseCode) : IFam Nat
  | 0 => .unit
  | n+1 => .prod (.const A) (.recVar n)

def vnil (A : BaseCode) : IMu (vecFam A) 0 :=
  IMu.mk ⟨⟩

def vcons {A : BaseCode} {n : Nat} (a : evalBase A) (v : IMu (vecFam A) n) :
    IMu (vecFam A) (n+1) :=
  IMu.mk (⟨a⟩, v)

def vhead {A : BaseCode} {n : Nat} (v : IMu (vecFam A) (n+1)) : evalBase A :=
  (IMu.out v).1.down

def vtail {A : BaseCode} {n : Nat} (v : IMu (vecFam A) (n+1)) : IMu (vecFam A) n :=
  (IMu.out v).2

theorem vhead_vcons {A : BaseCode} {n : Nat} (a : evalBase A) (v : IMu (vecFam A) n) :
    vhead (vcons a v) = a := rfl

theorem vtail_vcons {A : BaseCode} {n : Nat} (a : evalBase A) (v : IMu (vecFam A) n) :
    vtail (vcons a v) = v := rfl

/-- Indexed induction distinguishes the empty and successor fibers and gives eta for both. -/
private def VecEta (A : BaseCode) : (n : Nat) → IMu (vecFam A) n → Prop
  | 0, v => vnil A = v
  | _+1, v => vcons (vhead v) (vtail v) = v

private theorem vecEta (A : BaseCode) {n : Nat} (v : IMu (vecFam A) n) : VecEta A n v :=
  elimIMu (vecFam A) (P := VecEta A) (fun j xs _ => by
    cases j with
    | zero => cases xs; rfl
    | succ n => rfl) v

theorem vcons_vhead_vtail {A : BaseCode} {n : Nat} (v : IMu (vecFam A) (n+1)) :
    vcons (vhead v) (vtail v) = v :=
  vecEta A v

theorem dupVec_diag {A : BaseCode} {n : Nat} (v : IMu (vecFam A) n) :
    dupIMu (vecFam A) v = (v, v) :=
  dupIMu_diag (vecFam A) v

end DisplayedSelf.Functorial.IDesc
