/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.FIP.Examples

/-!
# Forgetting an Ornament is the Identity on the Heap (`DisplayedSelf.FIP.OrnamentHeap`)

`GIDesc.Orn₀.words_forget` is a statement about one layer. This module states it for whole
structures, on the machine's own representation relation: if a word represents a vector
`Vec n l` in a store, the *same word in the same store*, owning the *same addresses*,
represents the list `l`. Nothing is rebuilt, copied or retagged; the coercion `Vec ⇒ List` is
the identity on the heap, to any depth.

The proof is an induction on `ReprL`. Each cell of a vector is a `VCons` cell, and the
`ListCons` cell with the same tag and the same stored words is its image: the erased
length, the erased index and the erased equation are the three ghosts that are dropped.
-/

namespace DisplayedSelf.FIP.OrnamentHeap

open DisplayedSelf.FIP.CreditStore
open DisplayedSelf.FIP.Examples

/-- `Nil`: an immediate. -/
def listNil : CtorSig where
  ghosts := 0
  guard := fun _ => True
  fields := []
  out := fun _ => [encL []]

/-- `Cons head tail`: two words. Erased: the logical head and tail. -/
def listCons : CtorSig where
  ghosts := 2
  guard := fun gw => ∃ a t, gw = [a, t]
  fields :=
    [ fun gw => .own (.scalar fun v => LVal.nat v = g gw 0)
    , fun gw => .own (.data 1 [g gw 1]) ]
  out := fun gw => [.con 1 [g gw 0, g gw 1]]

/-- Vectors (type `0`) beside the lists they refine (type `1`). -/
def vlSig : Sig := [[vecNil, vecCons], [listNil, listCons]]

/-- Forget the length index. -/
def forgetTy : Ty → Ty
  | .data 0 [_, l] => .data 1 [l]
  | T => T

def forgetEntry : Entry → Entry
  | .own T => .own (forgetTy T)
  | .shr T => .shr (forgetTy T)
  | .bor T => .bor (forgetTy T)
  | .dead => .dead

/-- **Whole-structure zero-cost forgetting.** A heap representation of vectors is, unchanged,
a heap representation of the lists they refine: the same store, the same words, the same
footprint. -/
theorem vec_repr_forget_list {S : PhysStore} {F : List Nat} {ws : List PhysWord}
    {es : List Entry} {L : List Nat} (h : ReprL vlSig S F ws es L) :
    ReprL vlSig S F ws (es.map forgetEntry) L := by
  induction h with
  | nil => exact .nil
  | scalar hP _ ih => exact .scalar hP ih
  | @atom tn tag c gw idx ws es L hc hf hg hgu ho _ ih =>
    match tn, hc with
    | 0, hc =>
      match tag, hc with
      | 0, hc =>
        obtain rfl : vecNil = c := by simpa [vlSig, Sig.ctor] using hc
        subst ho
        exact .atom (tn := 1) (tag := 0) (c := listNil) (gw := []) rfl rfl rfl trivial rfl ih
      | 1, hc =>
        obtain rfl : vecCons = c := by simpa [vlSig, Sig.ctor] using hc
        simp [vecCons] at hf
      | tag + 2, hc => simp [vlSig, Sig.ctor] at hc
    | 1, hc => exact .atom hc hf hg hgu ho ih
    | tn + 2, hc => simp [vlSig, Sig.ctor] at hc
  | @cell ℓ tn tag fw c gw idx ws es L₁ L₂ hr hc hf hg hgu ho _ _ ihf ih =>
    match tn, hc with
    | 0, hc =>
      match tag, hc with
      | 0, hc =>
        obtain rfl : vecNil = c := by simpa [vlSig, Sig.ctor] using hc
        exact absurd rfl hf
      | 1, hc =>
        obtain rfl : vecCons = c := by simpa [vlSig, Sig.ctor] using hc
        obtain ⟨n, a, t, rfl⟩ := hgu
        subst ho
        exact .cell (tn := 1) (tag := 1) (c := listCons) (gw := [a, t]) hr rfl
          (by simp [listCons]) rfl ⟨a, t, rfl⟩ rfl ihf ih
      | tag + 2, hc => simp [vlSig, Sig.ctor] at hc
    | 1, hc =>
      match tag, hc with
      | 0, hc =>
        obtain rfl : listNil = c := by simpa [vlSig, Sig.ctor] using hc
        exact absurd rfl hf
      | 1, hc =>
        obtain rfl : listCons = c := by simpa [vlSig, Sig.ctor] using hc
        exact .cell hr hc hf hg hgu ho ihf ih
      | tag + 2, hc => simp [vlSig, Sig.ctor] at hc
    | tn + 2, hc => simp [vlSig, Sig.ctor] at hc
  | credit0 _ ih => exact .credit0 ih
  | credit hr _ ih => exact .credit hr ih
  | shared _ hsub _ ih1 ih => exact .shared ih1 hsub ih
  | borrowed _ _ ih1 ih => exact .borrowed ih1 ih
  | dead _ ih => exact .dead ih

/-- In particular: a vector `Vec n l` in a store is a list `l` in the same store. -/
theorem vec_is_list {S : PhysStore} {F : List Nat} {w : PhysWord} {n : Nat} {l : List Nat}
    {L : List Nat} (h : ReprL vlSig S F [w] [.own (.data 0 [.nat n, encL l])] L) :
    ReprL vlSig S F [w] [.own (.data 1 [encL l])] L :=
  vec_repr_forget_list h

end DisplayedSelf.FIP.OrnamentHeap
