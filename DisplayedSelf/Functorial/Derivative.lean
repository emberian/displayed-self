/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Functorial.Dilemma

/-!
# Polynomial derivatives and Huet zippers

Following McBride and Abbott–Altenkirch–Ghani–McBride (*∂ for Data*),
a polynomial’s one-hole contexts are given by its formal derivative. The
product rule records which side contains the hole and keeps the other side
intact. Iterating these contexts along a path gives Huet's zipper.
-/

namespace DisplayedSelf.Functorial.Derivative

open DisplayedSelf.Functorial.Desc
open DisplayedSelf.Functorial.Dilemma

universe u

def derivPoly : PolyDesc → PolyDesc
  | .void | .unit => .void
  | .recVar => .unit
  | .sum P Q => .sum (derivPoly P) (derivPoly Q)
  | .prod P Q => .sum (.prod (derivPoly P) Q) (.prod P (derivPoly Q))

/-- A filled polynomial layer with a distinguished recursive occurrence, polymorphic in `Type u`. -/
abbrev FocusedLayer (P : PolyDesc) (X : Type u) : Type u :=
  (l : Interp P.toDesc X) × Pos P.toDesc (shapeOf P.toDesc l)

private abbrev Context (P : PolyDesc) (X : Type u) : Type u := Interp (derivPoly P).toDesc X

variable {P Q : PolyDesc} {X : Type u}

private def inlFocus (l : FocusedLayer P X) : FocusedLayer (.sum P Q) X :=
  ⟨.inl l.1, l.2⟩

private def inrFocus (r : FocusedLayer Q X) : FocusedLayer (.sum P Q) X :=
  ⟨.inr r.1, r.2⟩

private def fstFocus (l : FocusedLayer P X) (r : Interp Q.toDesc X) : FocusedLayer (.prod P Q) X :=
  ⟨(l.1, r), .inl l.2⟩

private def sndFocus (l : Interp P.toDesc X) (r : FocusedLayer Q X) : FocusedLayer (.prod P Q) X :=
  ⟨(l, r.1), .inr r.2⟩

/-- Fill the hole and mark the occurrence that received the supplied value. -/
private def markPoly : (P : PolyDesc) → Context P X → X → FocusedLayer P X
  | .void, c, _ => PEmpty.elim c
  | .unit, c, _ => PEmpty.elim c
  | .recVar, _, x => ⟨x, ()⟩
  | .sum P _, .inl c, x => inlFocus (markPoly P c x)
  | .sum _ Q, .inr c, x => inrFocus (markPoly Q c x)
  | .prod P _, .inl (c, r), x => fstFocus (markPoly P c x) r
  | .prod _ Q, .inr (l, c), x => sndFocus l (markPoly Q c x)

def plugPoly (P : PolyDesc) {X : Type u} (ctx : Interp (derivPoly P).toDesc X) (x : X) :
    Interp P.toDesc X :=
  (markPoly P ctx x).1

/-- Remove the selected occurrence, returning its context and its value together. -/
private def splitPoly : (P : PolyDesc) → (l : Interp P.toDesc X) →
    Pos P.toDesc (shapeOf P.toDesc l) → Context P X × X
  | .void, l, _ => PEmpty.elim l
  | .unit, _, p => Empty.elim p
  | .recVar, x, () => (⟨⟩, x)
  | .sum P _, .inl l, p => (splitPoly P l p).map Sum.inl id
  | .sum _ Q, .inr r, p => (splitPoly Q r p).map Sum.inr id
  | .prod P _, (l, r), .inl p => (splitPoly P l p).map (fun c => Sum.inl (c, r)) id
  | .prod _ Q, (l, r), .inr p => (splitPoly Q r p).map (fun c => Sum.inr (l, c)) id

private theorem split_mark : (P : PolyDesc) → (c : Context P X) → (x : X) →
    splitPoly P (markPoly P c x).1 (markPoly P c x).2 = (c, x)
  | .void, c, _ => PEmpty.elim c
  | .unit, c, _ => PEmpty.elim c
  | .recVar, _, _ => rfl
  | .sum P _, .inl c, x => congrArg (Prod.map Sum.inl id) (split_mark P c x)
  | .sum _ Q, .inr c, x => congrArg (Prod.map Sum.inr id) (split_mark Q c x)
  | .prod P _, .inl (c, r), x =>
    congrArg (Prod.map (fun a => Sum.inl (a, r)) id) (split_mark P c x)
  | .prod _ Q, .inr (l, c), x =>
    congrArg (Prod.map (fun a => Sum.inr (l, a)) id) (split_mark Q c x)

private theorem mark_split : (P : PolyDesc) → (l : Interp P.toDesc X) →
    (p : Pos P.toDesc (shapeOf P.toDesc l)) →
    markPoly P (splitPoly P l p).1 (splitPoly P l p).2 = ⟨l, p⟩
  | .void, l, _ => PEmpty.elim l
  | .unit, _, p => Empty.elim p
  | .recVar, _, () => rfl
  | .sum P _, .inl l, p => congrArg inlFocus (mark_split P l p)
  | .sum _ Q, .inr r, p => congrArg inrFocus (mark_split Q r p)
  | .prod P _, (l, r), .inl p => congrArg (fun a => fstFocus a r) (mark_split P l p)
  | .prod _ Q, (l, r), .inr p => congrArg (sndFocus l) (mark_split Q r p)

def derivPoly_focus_equiv (P : PolyDesc) (X : Type u) :
    Equiv (Interp (derivPoly P).toDesc X × X) (FocusedLayer P X) where
  toFun := fun (c, x) => markPoly P c x
  invFun := fun ⟨l, p⟩ => splitPoly P l p
  left_inv := fun (c, x) => split_mark P c x
  right_inv := fun ⟨l, p⟩ => mark_split P l p

theorem derivPoly_focus_plug (P : PolyDesc) (ctx : Interp (derivPoly P).toDesc X) (x : X) :
    ((derivPoly_focus_equiv P X).toFun (ctx, x)).1 = plugPoly P ctx x := rfl

/-- Replacing the value in a polynomial one-hole context preserves the container shape. -/
theorem shapeOf_plugPoly : (P : PolyDesc) → (ctx : Interp (derivPoly P).toDesc X) → (x y : X) →
    shapeOf P.toDesc (plugPoly P ctx x) = shapeOf P.toDesc (plugPoly P ctx y)
  | .void, c, _, _ => PEmpty.elim c
  | .unit, c, _, _ => PEmpty.elim c
  | .recVar, _, _, _ => rfl
  | .sum P _, .inl c, x, y => congrArg Sum.inl (shapeOf_plugPoly P c x y)
  | .sum _ Q, .inr c, x, y => congrArg Sum.inr (shapeOf_plugPoly Q c x y)
  | .prod P Q, .inl (c, r), x, y =>
      congrArg (·, shapeOf Q.toDesc r) (shapeOf_plugPoly P c x y)
  | .prod P Q, .inr (l, c), x, y =>
      congrArg (shapeOf P.toDesc l, ·) (shapeOf_plugPoly Q c x y)

private theorem split_value : (P : PolyDesc) → (l : Interp P.toDesc X) →
    (p : Pos P.toDesc (shapeOf P.toDesc l)) → (splitPoly P l p).2 = posVal P.toDesc l p
  | .void, l, _ => PEmpty.elim l
  | .unit, _, p => Empty.elim p
  | .recVar, _, () => rfl
  | .sum P _, .inl l, p => split_value P l p
  | .sum _ Q, .inr r, p => split_value Q r p
  | .prod P _, (l, _), .inl p => split_value P l p
  | .prod _ Q, (_, r), .inr p => split_value Q r p

/-- Reading the marked occurrence of the filled layer recovers the inserted value. -/
theorem derivPoly_focus_value (P : PolyDesc) (ctx : Interp (derivPoly P).toDesc X) (x : X) :
    let l := (derivPoly_focus_equiv P X).toFun (ctx, x)
    posVal P.toDesc l.1 l.2 = x :=
  (split_value P _ _).symm.trans (congrArg Prod.snd (split_mark P ctx x))

/-- The first frame is the immediate parent of the focus. -/
abbrev Path (P : PolyDesc) := List (Interp (derivPoly P).toDesc (Mu P.toDesc))

structure Zipper (P : PolyDesc) where
  focus : Mu P.toDesc
  ctx : Path P

def zipRoot {P : PolyDesc} (t : Mu P.toDesc) : Zipper P := ⟨t, []⟩

def zipUp {P : PolyDesc} : Zipper P → Option (Zipper P)
  | ⟨_, []⟩ => none
  | ⟨t, c :: cs⟩ => some ⟨Mu.mk (plugPoly P c t), cs⟩

def zipRebuild {P : PolyDesc} (z : Zipper P) : Mu P.toDesc :=
  z.ctx.foldl (fun t c => Mu.mk (plugPoly P c t)) z.focus

def zipModify {P : PolyDesc} (f : Mu P.toDesc → Mu P.toDesc) (z : Zipper P) : Zipper P :=
  ⟨f z.focus, z.ctx⟩

private def descendLayer (cs : Path P) (l : Interp P.toDesc (Mu P.toDesc))
    (p : Pos P.toDesc (shapeOf P.toDesc l)) : Zipper P :=
  let (c, t) := splitPoly P l p
  ⟨t, c :: cs⟩

/-- Descend at a position of the current layer. An empty layer has no such position. -/
def zipDown {P : PolyDesc} (z : Zipper P)
    (p : Pos P.toDesc (shapeOf P.toDesc (Mu.out z.focus))) : Zipper P :=
  descendLayer z.ctx (Mu.out z.focus) p

theorem zipDown_focus (z : Zipper P) (p) :
    (zipDown z p).focus = posVal P.toDesc (Mu.out z.focus) p :=
  split_value P _ p

theorem zipUp_zipDown (z : Zipper P) (p) : zipUp (zipDown z p) = some z := by
  have layer := congrArg Sigma.fst (mark_split P (Mu.out z.focus) p)
  exact congrArg (fun t => some (Zipper.mk t z.ctx)) ((congrArg Mu.mk layer).trans (Mu.mk_out z.focus))

theorem zipRebuild_zipUp {z parent : Zipper P} (h : zipUp z = some parent) :
    zipRebuild z = zipRebuild parent := by
  obtain ⟨t, cs⟩ := z
  cases cs with
  | nil => contradiction
  | cons c cs => cases h; rfl

theorem zipRebuild_zipDown (z : Zipper P) (p) : zipRebuild (zipDown z p) = zipRebuild z :=
  zipRebuild_zipUp (zipUp_zipDown z p)

/-- Identity focal edit leaves the rebuilt tree unchanged. -/
theorem zipRebuild_zipModify_id (z : Zipper P) :
    zipRebuild (zipModify id z) = zipRebuild z := by
  cases z; rfl

/-- Sequential focal edits compose on the focus and on the rebuilt tree. -/
theorem zipRebuild_zipModify_comp (g f : Mu P.toDesc → Mu P.toDesc) (z : Zipper P) :
    zipModify g (zipModify f z) = zipModify (g ∘ f) z ∧
    zipRebuild (zipModify g (zipModify f z)) = zipRebuild (zipModify (g ∘ f) z) := by
  cases z; exact ⟨rfl, rfl⟩

/-- Descending to position `p`, editing that child by `f`, and climbing one step replaces
precisely the selected child in `z.focus` while preserving the outer zipper path `z.ctx`. -/
theorem zipUp_zipModify_zipDown (f : Mu P.toDesc → Mu P.toDesc) (z : Zipper P)
    (p : Pos P.toDesc (shapeOf P.toDesc (Mu.out z.focus))) :
    ∃ c : Interp (derivPoly P).toDesc (Mu P.toDesc),
      plugPoly P c (posVal P.toDesc (Mu.out z.focus) p) = Mu.out z.focus ∧
      zipUp (zipModify f (zipDown z p)) =
        some ⟨Mu.mk (plugPoly P c (f (posVal P.toDesc (Mu.out z.focus) p))), z.ctx⟩ := by
  refine ⟨(splitPoly P (Mu.out z.focus) p).1, ?_, ?_⟩
  · rw [← split_value P (Mu.out z.focus) p]
    exact congrArg Sigma.fst (mark_split P (Mu.out z.focus) p)
  · dsimp [zipDown, descendLayer, zipModify, zipUp]
    rw [split_value P (Mu.out z.focus) p]

abbrev BinTree := Mu polyBinTree.toDesc

def binLeaf : BinTree := Mu.mk (.inl ⟨⟩)

def binBranch (left right : BinTree) : BinTree := Mu.mk (.inr (left, right))

private def zipDownBranch (right : Bool) (z : Zipper polyBinTree) : Option (Zipper polyBinTree) :=
  match Mu.out z.focus with
  | .inl _ => none
  | .inr lr => some (descendLayer z.ctx (.inr lr) (if right then .inr () else .inl ()))

def zipDownLeft : Zipper polyBinTree → Option (Zipper polyBinTree) := zipDownBranch false

def zipDownRight : Zipper polyBinTree → Option (Zipper polyBinTree) := zipDownBranch true

theorem zipDown_leaf (cs : Path polyBinTree) :
    zipDownLeft ⟨binLeaf, cs⟩ = none ∧ zipDownRight ⟨binLeaf, cs⟩ = none := ⟨rfl, rfl⟩

/-- Edit the leaf reached by going left and then right. Each frame carries one
untouched sibling, so rebuilding visits only the two ancestors of the edit. -/
theorem zipModify_leaf (left right : BinTree) (edit : BinTree → BinTree) :
    ((zipDownLeft (zipRoot (binBranch (binBranch left binLeaf) right))).bind zipDownRight).map
      (fun z => zipRebuild (zipModify edit z)) =
    some (binBranch (binBranch left (edit binLeaf)) right) := rfl

end DisplayedSelf.Functorial.Derivative
