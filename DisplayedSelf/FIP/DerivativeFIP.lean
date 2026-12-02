/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.FIP.GIDesc
import DisplayedSelf.Functorial.Desc

/-!
# Derivatives of Graded Indexed Descriptions (`DisplayedSelf.FIP.DerivativeFIP`)

The derivative of a constructor telescope at a recursive position is the telescope with
that child removed: a one-hole context. Every other field stays where it was, including
every erased index and proof, and including fields bound *after* the hole.

Two things are proved about it.

**It is the derivative.** `plugEquiv` is an equivalence between layers of `b` and pairs of a
`derivGIBranch b p` context with a child at the hole's index. The hole's index is computed
from the context (`holeIdx`), because in an indexed family it may depend on earlier fields.

**It has the same physical width, less one word.** `derivGIBranch_arity` says
`runtimeArity (derivGIBranch b p) + 1 = runtimeArity b`. A zipper frame stores a context
together with one pointer to the parent frame, so `frame b p` is exactly as wide as the
constructor `b` it was derived from (`frame_arity`). That is the fact pointer reversal rests
on: descending overwrites a constructor cell with its own frame, and ascending overwrites
it back, with no allocation in either direction. It holds for every description, at every
constructor, at every recursive position, across arbitrary erased indices and proofs.
-/

namespace DisplayedSelf.FIP.DerivativeFIP

open DisplayedSelf.FIP.SkewRig
open DisplayedSelf.FIP.GIDesc
open DisplayedSelf.FIP.GIDesc.GIBranch
open DisplayedSelf.Functorial.Desc (Equiv)

universe u

variable {I : Type u}

/-- The recursive positions of a telescope. -/
inductive RecPos : {Γ : Type u} → GIBranch I Γ → Type (u + 1) where
  /-- The child bound here. -/
  | here {Γ : Type u} {idx : Γ → I} {rest : GIBranch I Γ} : RecPos (.recur idx rest)
  /-- A later child, past this one. -/
  | skip {Γ : Type u} {idx : Γ → I} {rest : GIBranch I Γ} (p : RecPos rest) :
      RecPos (.recur idx rest)
  /-- A child bound after this field. -/
  | under {Γ : Type u} {q : FIPGrade} {A : Γ → Type u} {rest : GIBranch I ((γ : Γ) × A γ)}
      (p : RecPos rest) : RecPos (.field q A rest)

/-- All recursive positions, first child first. -/
def RecPos.all : {Γ : Type u} → (b : GIBranch I Γ) → List (RecPos b)
  | _, .done _ => []
  | _, .field _ _ rest => (RecPos.all rest).map .under
  | _, .recur _ rest => .here :: (RecPos.all rest).map .skip

theorem RecPos.all_length {Γ : Type u} (b : GIBranch I Γ) :
    (RecPos.all b).length = recArity b := by
  induction b with
  | done => rfl
  | field q A rest ih => simp [RecPos.all, recArity, ih]
  | recur idx rest ih => simp [RecPos.all, recArity, ih]

theorem RecPos.mem_all {Γ : Type u} {b : GIBranch I Γ} (p : RecPos b) : p ∈ RecPos.all b := by
  induction p with
  | here => exact List.mem_cons_self
  | skip p ih => exact List.mem_cons_of_mem _ (List.mem_map_of_mem ih)
  | under p ih => exact List.mem_map_of_mem ih

/-- The one-hole context of `b` at recursive position `p`: the same telescope with that
child removed. -/
def derivGIBranch : {Γ : Type u} → (b : GIBranch I Γ) → RecPos b → GIBranch I Γ
  | _, .field q A rest, .under p => .field q A (derivGIBranch rest p)
  | _, .recur _ rest, .here => rest
  | _, .recur idx rest, .skip p => .recur idx (derivGIBranch rest p)

/-- Removing a child removes exactly one word. -/
theorem derivGIBranch_arity : {Γ : Type u} → (b : GIBranch I Γ) → (p : RecPos b) →
    runtimeArity (derivGIBranch b p) + 1 = runtimeArity b
  | _, .field q _ rest, .under p => by
      have ih := derivGIBranch_arity rest p
      simp only [derivGIBranch, runtimeArity]; omega
  | _, .recur _ _, .here => rfl
  | _, .recur _ rest, .skip p => by
      have ih := derivGIBranch_arity rest p
      simp only [derivGIBranch, runtimeArity]; omega

/-- Differentiation keeps every erased index and proof. -/
theorem derivGIBranch_ghostArity : {Γ : Type u} → (b : GIBranch I Γ) → (p : RecPos b) →
    ghostArity (derivGIBranch b p) = ghostArity b
  | _, .field q _ rest, .under p => by
      simp only [derivGIBranch, ghostArity, derivGIBranch_ghostArity rest p]
  | _, .recur _ _, .here => rfl
  | _, .recur _ rest, .skip p => by
      simp only [derivGIBranch, ghostArity, derivGIBranch_ghostArity rest p]

/-- It removes exactly one recursive child. -/
theorem derivGIBranch_recArity : {Γ : Type u} → (b : GIBranch I Γ) → (p : RecPos b) →
    recArity (derivGIBranch b p) + 1 = recArity b
  | _, .field q _ rest, .under p => derivGIBranch_recArity rest p
  | _, .recur _ _, .here => rfl
  | _, .recur _ rest, .skip p => by
      have ih := derivGIBranch_recArity rest p
      simp only [derivGIBranch, recArity]; omega

/-! ## The derivative is the type of one-hole contexts -/

section Plug

variable {X : I → Type u}

/-- The index expected at the hole, read off the fields of the context. -/
def holeIdx : {Γ : Type u} → (b : GIBranch I Γ) → (p : RecPos b) → (γ : Γ) →
    Interp X (derivGIBranch b p) γ → I
  | _, .field _ _ rest, .under p, γ, c => holeIdx rest p ⟨γ, c.1⟩ c.2
  | _, .recur idx _, .here, γ, _ => idx γ
  | _, .recur _ rest, .skip p, γ, c => holeIdx rest p γ c.2

/-- Fill the hole. -/
def plug : {Γ : Type u} → (b : GIBranch I Γ) → (p : RecPos b) → (γ : Γ) →
    (c : Interp X (derivGIBranch b p) γ) → X (holeIdx b p γ c) → Interp X b γ
  | _, .field _ _ rest, .under p, γ, c, x => ⟨c.1, plug rest p ⟨γ, c.1⟩ c.2 x⟩
  | _, .recur _ _, .here, _, c, x => ⟨x, c⟩
  | _, .recur _ rest, .skip p, γ, c, x => ⟨c.1, plug rest p γ c.2 x⟩

/-- A context together with the child that fills it. -/
abbrev Focused {Γ : Type u} (b : GIBranch I Γ) (p : RecPos b) (γ : Γ) : Type u :=
  (c : Interp X (derivGIBranch b p) γ) × X (holeIdx b p γ c)

/-- Take the child at `p` out of a layer. -/
def unplug : {Γ : Type u} → (b : GIBranch I Γ) → (p : RecPos b) → (γ : Γ) →
    Interp X b γ → Focused (X := X) b p γ
  | _, .field _ _ rest, .under p, γ, l =>
      ⟨⟨l.1, (unplug rest p ⟨γ, l.1⟩ l.2).1⟩, (unplug rest p ⟨γ, l.1⟩ l.2).2⟩
  | _, .recur _ _, .here, _, l => ⟨l.2, l.1⟩
  | _, .recur _ rest, .skip p, γ, l =>
      ⟨⟨l.1, (unplug rest p γ l.2).1⟩, (unplug rest p γ l.2).2⟩

theorem unplug_plug : {Γ : Type u} → (b : GIBranch I Γ) → (p : RecPos b) → (γ : Γ) →
    (f : Focused (X := X) b p γ) → unplug b p γ (plug b p γ f.1 f.2) = f
  | _, .field q A rest, .under p, γ, f =>
      congrArg
        (fun s : Focused (X := X) rest p ⟨γ, f.1.1⟩ =>
          (⟨⟨f.1.1, s.1⟩, s.2⟩ : Focused (X := X) (.field q A rest) (.under p) γ))
        (unplug_plug rest p ⟨γ, f.1.1⟩ ⟨f.1.2, f.2⟩)
  | _, .recur _ _, .here, _, _ => rfl
  | _, .recur idx rest, .skip p, γ, f =>
      congrArg
        (fun s : Focused (X := X) rest p γ =>
          (⟨⟨f.1.1, s.1⟩, s.2⟩ : Focused (X := X) (.recur idx rest) (.skip p) γ))
        (unplug_plug rest p γ ⟨f.1.2, f.2⟩)

theorem plug_unplug : {Γ : Type u} → (b : GIBranch I Γ) → (p : RecPos b) → (γ : Γ) →
    (l : Interp X b γ) → plug b p γ (unplug b p γ l).1 (unplug b p γ l).2 = l
  | _, .field q A rest, .under p, γ, l =>
      congrArg (fun r => (⟨l.1, r⟩ : Interp X (.field q A rest) γ))
        (plug_unplug rest p ⟨γ, l.1⟩ l.2)
  | _, .recur _ _, .here, _, _ => rfl
  | _, .recur idx rest, .skip p, γ, l =>
      congrArg (fun r => (⟨l.1, r⟩ : Interp X (.recur idx rest) γ)) (plug_unplug rest p γ l.2)

/-- **The derivative classifies one-hole contexts.** A layer of `b` is the same thing as a
`derivGIBranch b p` context together with a child at the index the context dictates. -/
def plugEquiv {Γ : Type u} (b : GIBranch I Γ) (p : RecPos b) (γ : Γ) :
    Equiv (Focused (X := X) b p γ) (Interp X b γ) where
  toFun f := plug b p γ f.1 f.2
  invFun := unplug b p γ
  left_inv := unplug_plug b p γ
  right_inv := plug_unplug b p γ

/-- Filling the hole does not move the layer's own index: the context alone fixes it. -/
theorem outIdx_plug : {Γ : Type u} → (b : GIBranch I Γ) → (p : RecPos b) → (γ : Γ) →
    (c : Interp X (derivGIBranch b p) γ) → (x : X (holeIdx b p γ c)) →
    outIdx b γ (plug b p γ c x) = outIdx (derivGIBranch b p) γ c
  | _, .field _ _ rest, .under p, γ, c, x => outIdx_plug rest p ⟨γ, c.1⟩ c.2 x
  | _, .recur _ _, .here, _, _, _ => rfl
  | _, .recur _ rest, .skip p, γ, c, x => outIdx_plug rest p γ c.2 x

end Plug

/-! ## Zipper frames -/

/-- Finish a frame once the hole has been passed: later children stay subtrees (sort
`inl`), then one pointer to the parent zipper at the constructor's own index, and the frame
lands at the hole's index (sort `inr`). -/
def closeFrame : {Γ : Type u} → GIBranch I Γ → (Γ → I) → GIBranch (I ⊕ I) Γ
  | _, .done out, hole => .recur (fun γ => .inr (out γ)) (.done fun γ => .inr (hole γ))
  | _, .field q A rest, hole => .field q A (closeFrame rest fun γ => hole γ.1)
  | _, .recur idx rest, hole => .recur (fun γ => .inl (idx γ)) (closeFrame rest hole)

/-- The zipper frame of constructor `b` focused at child `p`: the one-hole context of `b`,
followed by one pointer to the parent frame. Sort `inl i` is a subtree at index `i`; sort
`inr h` is a zipper whose hole expects a tree at index `h`. -/
def frame : {Γ : Type u} → (b : GIBranch I Γ) → RecPos b → GIBranch (I ⊕ I) Γ
  | _, .field q A rest, .under p => .field q A (frame rest p)
  | _, .recur idx rest, .here => closeFrame rest idx
  | _, .recur idx rest, .skip p => .recur (fun γ => .inl (idx γ)) (frame rest p)

theorem closeFrame_arity {Γ : Type u} (b : GIBranch I Γ) (hole : Γ → I) :
    runtimeArity (closeFrame b hole) = runtimeArity b + 1 := by
  induction b with
  | done => rfl
  | field q A rest ih => simp only [closeFrame, runtimeArity, ih]; omega
  | recur idx rest ih => simp only [closeFrame, runtimeArity, ih]

theorem closeFrame_ghostArity {Γ : Type u} (b : GIBranch I Γ) (hole : Γ → I) :
    ghostArity (closeFrame b hole) = ghostArity b := by
  induction b with
  | done => rfl
  | field q A rest ih => simp only [closeFrame, ghostArity, ih]
  | recur idx rest ih => simp only [closeFrame, ghostArity, ih]

/-- **A zipper frame is exactly as wide as the constructor it came from.** One child
pointer is exchanged for one parent pointer. -/
theorem frame_arity : {Γ : Type u} → (b : GIBranch I Γ) → (p : RecPos b) →
    runtimeArity (frame b p) = runtimeArity b
  | _, .field q _ rest, .under p => by simp only [frame, runtimeArity, frame_arity rest p]
  | _, .recur idx rest, .here => closeFrame_arity rest idx
  | _, .recur _ rest, .skip p => by simp only [frame, runtimeArity, frame_arity rest p]

/-- A frame is its one-hole context plus one word. -/
theorem frame_arity_eq_deriv_succ {Γ : Type u} (b : GIBranch I Γ) (p : RecPos b) :
    runtimeArity (frame b p) = runtimeArity (derivGIBranch b p) + 1 :=
  (frame_arity b p).trans (derivGIBranch_arity b p).symm

/-- A frame keeps every erased index and proof of its constructor. -/
theorem frame_ghostArity : {Γ : Type u} → (b : GIBranch I Γ) → (p : RecPos b) →
    ghostArity (frame b p) = ghostArity b
  | _, .field q _ rest, .under p => by simp only [frame, ghostArity, frame_ghostArity rest p]
  | _, .recur idx rest, .here => closeFrame_ghostArity rest idx
  | _, .recur _ rest, .skip p => by simp only [frame, ghostArity, frame_ghostArity rest p]

section FrameSemantics

variable {X Z : I → Type u}

/-- Split a closed frame into the remaining fields of the constructor and the parent. -/
def closeFrame.split : {Γ : Type u} → (b : GIBranch I Γ) → (hole : Γ → I) → (γ : Γ) →
    Interp (Sum.elim X Z) (closeFrame b hole) γ → (c : Interp X b γ) × Z (outIdx b γ c)
  | _, .done _, _, _, f => ⟨⟨⟩, f.1⟩
  | _, .field _ _ rest, hole, γ, f =>
      ⟨⟨f.1, (closeFrame.split rest (fun γ => hole γ.1) ⟨γ, f.1⟩ f.2).1⟩,
        (closeFrame.split rest (fun γ => hole γ.1) ⟨γ, f.1⟩ f.2).2⟩
  | _, .recur _ rest, hole, γ, f =>
      ⟨⟨f.1, (closeFrame.split rest hole γ f.2).1⟩, (closeFrame.split rest hole γ f.2).2⟩

/-- Rebuild a closed frame from the remaining fields and the parent. -/
def closeFrame.join : {Γ : Type u} → (b : GIBranch I Γ) → (hole : Γ → I) → (γ : Γ) →
    (c : Interp X b γ) → Z (outIdx b γ c) → Interp (Sum.elim X Z) (closeFrame b hole) γ
  | _, .done _, _, _, _, z => ⟨z, ⟨⟩⟩
  | _, .field _ _ rest, hole, γ, c, z =>
      ⟨c.1, closeFrame.join rest (fun γ => hole γ.1) ⟨γ, c.1⟩ c.2 z⟩
  | _, .recur _ rest, hole, γ, c, z => ⟨c.1, closeFrame.join rest hole γ c.2 z⟩

/-- A frame, read as data: a one-hole context of the constructor and a parent zipper at the
constructor's own index. -/
def frame.split : {Γ : Type u} → (b : GIBranch I Γ) → (p : RecPos b) → (γ : Γ) →
    Interp (Sum.elim X Z) (frame b p) γ →
    (c : Interp X (derivGIBranch b p) γ) × Z (outIdx (derivGIBranch b p) γ c)
  | _, .field _ _ rest, .under p, γ, f =>
      ⟨⟨f.1, (frame.split rest p ⟨γ, f.1⟩ f.2).1⟩, (frame.split rest p ⟨γ, f.1⟩ f.2).2⟩
  | _, .recur idx rest, .here, γ, f => closeFrame.split rest idx γ f
  | _, .recur _ rest, .skip p, γ, f =>
      ⟨⟨f.1, (frame.split rest p γ f.2).1⟩, (frame.split rest p γ f.2).2⟩

/-- Build a frame from a one-hole context and a parent zipper. -/
def frame.join : {Γ : Type u} → (b : GIBranch I Γ) → (p : RecPos b) → (γ : Γ) →
    (c : Interp X (derivGIBranch b p) γ) → Z (outIdx (derivGIBranch b p) γ c) →
    Interp (Sum.elim X Z) (frame b p) γ
  | _, .field _ _ rest, .under p, γ, c, z => ⟨c.1, frame.join rest p ⟨γ, c.1⟩ c.2 z⟩
  | _, .recur idx rest, .here, γ, c, z => closeFrame.join rest idx γ c z
  | _, .recur _ rest, .skip p, γ, c, z => ⟨c.1, frame.join rest p γ c.2 z⟩

theorem closeFrame.split_join : {Γ : Type u} → (b : GIBranch I Γ) → (hole : Γ → I) →
    (γ : Γ) → (s : (c : Interp X b γ) × Z (outIdx b γ c)) →
    closeFrame.split (X := X) (Z := Z) b hole γ (closeFrame.join b hole γ s.1 s.2) = s
  | _, .done _, _, _, _ => rfl
  | _, .field q A rest, hole, γ, t =>
      congrArg
        (fun s : (c : Interp X rest ⟨γ, t.1.1⟩) × Z (outIdx rest ⟨γ, t.1.1⟩ c) =>
          (⟨⟨t.1.1, s.1⟩, s.2⟩ :
            (c : Interp X (.field q A rest) γ) × Z (outIdx (.field q A rest) γ c)))
        (closeFrame.split_join rest (fun γ => hole γ.1) ⟨γ, t.1.1⟩ ⟨t.1.2, t.2⟩)
  | _, .recur idx rest, hole, γ, t =>
      congrArg
        (fun s : (c : Interp X rest γ) × Z (outIdx rest γ c) =>
          (⟨⟨t.1.1, s.1⟩, s.2⟩ :
            (c : Interp X (.recur idx rest) γ) × Z (outIdx (.recur idx rest) γ c)))
        (closeFrame.split_join rest hole γ ⟨t.1.2, t.2⟩)

theorem closeFrame.join_split : {Γ : Type u} → (b : GIBranch I Γ) → (hole : Γ → I) →
    (γ : Γ) → (f : Interp (Sum.elim X Z) (closeFrame b hole) γ) →
    closeFrame.join b hole γ (closeFrame.split b hole γ f).1 (closeFrame.split b hole γ f).2 = f
  | _, .done _, _, _, _ => rfl
  | _, .field q A rest, hole, γ, f =>
      congrArg
        (fun r => (⟨f.1, r⟩ : Interp (Sum.elim X Z) (closeFrame (.field q A rest) hole) γ))
        (closeFrame.join_split rest (fun γ => hole γ.1) ⟨γ, f.1⟩ f.2)
  | _, .recur idx rest, hole, γ, f =>
      congrArg
        (fun r => (⟨f.1, r⟩ : Interp (Sum.elim X Z) (closeFrame (.recur idx rest) hole) γ))
        (closeFrame.join_split rest hole γ f.2)

theorem frame.split_join : {Γ : Type u} → (b : GIBranch I Γ) → (p : RecPos b) → (γ : Γ) →
    (s : (c : Interp X (derivGIBranch b p) γ) × Z (outIdx (derivGIBranch b p) γ c)) →
    frame.split (X := X) (Z := Z) b p γ (frame.join b p γ s.1 s.2) = s
  | _, .field q A rest, .under p, γ, t =>
      congrArg
        (fun s : (c : Interp X (derivGIBranch rest p) ⟨γ, t.1.1⟩) ×
            Z (outIdx (derivGIBranch rest p) ⟨γ, t.1.1⟩ c) =>
          (⟨⟨t.1.1, s.1⟩, s.2⟩ :
            (c : Interp X (derivGIBranch (.field q A rest) (.under p)) γ) ×
              Z (outIdx (derivGIBranch (.field q A rest) (.under p)) γ c)))
        (frame.split_join rest p ⟨γ, t.1.1⟩ ⟨t.1.2, t.2⟩)
  | _, .recur idx rest, .here, γ, s => closeFrame.split_join rest idx γ s
  | _, .recur idx rest, .skip p, γ, t =>
      congrArg
        (fun s : (c : Interp X (derivGIBranch rest p) γ) ×
            Z (outIdx (derivGIBranch rest p) γ c) =>
          (⟨⟨t.1.1, s.1⟩, s.2⟩ :
            (c : Interp X (derivGIBranch (.recur idx rest) (.skip p)) γ) ×
              Z (outIdx (derivGIBranch (.recur idx rest) (.skip p)) γ c)))
        (frame.split_join rest p γ ⟨t.1.2, t.2⟩)

theorem frame.join_split : {Γ : Type u} → (b : GIBranch I Γ) → (p : RecPos b) → (γ : Γ) →
    (f : Interp (Sum.elim X Z) (frame b p) γ) →
    frame.join b p γ (frame.split b p γ f).1 (frame.split b p γ f).2 = f
  | _, .field q A rest, .under p, γ, f =>
      congrArg
        (fun r => (⟨f.1, r⟩ : Interp (Sum.elim X Z) (frame (.field q A rest) (.under p)) γ))
        (frame.join_split rest p ⟨γ, f.1⟩ f.2)
  | _, .recur idx rest, .here, γ, f => closeFrame.join_split rest idx γ f
  | _, .recur idx rest, .skip p, γ, f =>
      congrArg
        (fun r => (⟨f.1, r⟩ : Interp (Sum.elim X Z) (frame (.recur idx rest) (.skip p)) γ))
        (frame.join_split rest p γ f.2)

/-- **A frame is a one-hole context paired with a parent pointer**, and nothing else. -/
def frameEquiv {Γ : Type u} (b : GIBranch I Γ) (p : RecPos b) (γ : Γ) :
    Equiv (Interp (Sum.elim X Z) (frame b p) γ)
      ((c : Interp X (derivGIBranch b p) γ) × Z (outIdx (derivGIBranch b p) γ c)) where
  toFun := frame.split b p γ
  invFun s := frame.join b p γ s.1 s.2
  left_inv := frame.join_split b p γ
  right_inv := frame.split_join b p γ

end FrameSemantics

/-! ## Derivative and zipper descriptions -/

/-- The derivative of a description: one constructor per (constructor, recursive position)
of the original. -/
def derivGIDesc (D : GIDesc I) : GIDesc I where
  branches := D.branches.flatMap fun b => (RecPos.all b).map (derivGIBranch b)

/-- The frames of the zipper over `D`. -/
def zipFrames (D : GIDesc I) : List (GIBranch (I ⊕ I) PUnit.{u + 1}) :=
  D.branches.flatMap fun b => (RecPos.all b).map (frame b)

/-- The zipper over `D` with the root at index `root`: the empty stack `Top`, whose hole
is the root itself, and one frame constructor per (constructor, recursive position) of
`D`. Each frame links to its parent, so a zipper value is a stack of frames. -/
def ZipGIDesc (D : GIDesc I) (root : I) : GIDesc (I ⊕ I) where
  branches := .done (fun _ => .inr root) :: zipFrames D

/-- **Universal derivative arity preservation.** For every description, every constructor
and every recursive position, the one-hole context is one word narrower than the
constructor: exchanging the focused child pointer for a parent pointer preserves the exact
width of the cell, whatever erased indices and proofs the constructor carries. -/
theorem derivGIDesc_arity_preservation (D : GIDesc I) (b : GIBranch I PUnit.{u + 1})
    (_hb : b ∈ D.branches) (p : RecPos b) :
    runtimeArity (derivGIBranch b p) + 1 = runtimeArity b :=
  derivGIBranch_arity b p

/-- Every constructor of the derivative description is a one-hole context of some
constructor of `D`, one word narrower. -/
theorem derivGIDesc_branches (D : GIDesc I) (d : GIBranch I PUnit.{u + 1})
    (hd : d ∈ (derivGIDesc D).branches) :
    ∃ b ∈ D.branches, ∃ p : RecPos b, d = derivGIBranch b p ∧
      runtimeArity d + 1 = runtimeArity b := by
  obtain ⟨b, hb, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hd
  exact ⟨b, hb, p, rfl, derivGIBranch_arity b p⟩

/-- Every (constructor, position) pair contributes a frame to the zipper. -/
theorem frame_mem_zipFrames (D : GIDesc I) (b : GIBranch I PUnit.{u + 1}) (hb : b ∈ D.branches)
    (p : RecPos b) : frame b p ∈ zipFrames D :=
  List.mem_flatMap.mpr ⟨b, hb, List.mem_map_of_mem (RecPos.mem_all p)⟩

/-- **Every zipper frame fits the cell of the constructor it suspends.** Each constructor
of `ZipGIDesc D root` is either the 0-word `Top` or a frame of some constructor `b` of `D`
at some position, with exactly `b`'s width and exactly `b`'s erased fields. -/
theorem zipGIDesc_frame_arity (D : GIDesc I) (root : I) (f : GIBranch (I ⊕ I) PUnit.{u + 1})
    (hf : f ∈ (ZipGIDesc D root).branches) :
    runtimeArity f = 0 ∨
    ∃ b ∈ D.branches, ∃ p : RecPos b, f = frame b p ∧
      runtimeArity f = runtimeArity b ∧ ghostArity f = ghostArity b := by
  rcases List.mem_cons.mp hf with rfl | hf
  · exact Or.inl rfl
  · obtain ⟨b, hb, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf
    exact Or.inr ⟨b, hb, p, rfl, frame_arity b p, frame_ghostArity b p⟩

/-- The zipper has one frame constructor per recursive position of `D`. -/
theorem zipFrames_length (D : GIDesc I) :
    (zipFrames D).length = (D.branches.map recArity).sum := by
  unfold zipFrames
  induction D.branches with
  | nil => rfl
  | cons b bs ih => simp [List.flatMap_cons, RecPos.all_length, ih]

/-! ## Instances -/

/-- The list zipper has one 2-word frame, for `Cons` focused on its tail. -/
theorem listG_zip_arities (A : Type) : (ZipGIDesc (ListG A) ()).arities = [0, 2] := rfl

/-- The vector zipper is no wider: the length index and its equation ride along erased. -/
theorem vecG_zip_arities (A : Type) (n : Nat) : (ZipGIDesc (VecG A) n).arities = [0, 2] := rfl

/-- The tree zipper has two 3-word frames, `NodeL` and `NodeR`, each exactly a `Node`. -/
theorem treeG_zip_arities (A : Type) : (ZipGIDesc (TreeG A) ()).arities = [0, 3, 3] := rfl

/-- So does the zipper of bounded search trees, bounds and ordering proofs included. -/
theorem boundedTreeG_zip_arities (lo hi : Nat) :
    (ZipGIDesc BoundedTreeG (lo, hi)).arities = [0, 3, 3] := rfl

/-- The frames of the bounded-tree zipper keep all four erased fields of `BSTNode`. -/
theorem boundedTreeG_zip_ghostArities (lo hi : Nat) :
    (ZipGIDesc BoundedTreeG (lo, hi)).branches.map ghostArity = [0, 4, 4] := rfl

end DisplayedSelf.FIP.DerivativeFIP
