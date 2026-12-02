/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.FIP.CreditStore
import DisplayedSelf.FIP.DerivativeFIP
import DisplayedSelf.FIP.Compile
import DisplayedSelf.FIP.Conversion
import DisplayedSelf.FIP.Closure

/-!
# Verified Zero-Allocation Programs (`DisplayedSelf.FIP.Examples`)

One signature, three data types, each indexed both by a size and by its logical contents:

* vectors `Vec n xs`, with `VCons` carrying the erased Fordism equation `idx = n + 1`;
* binary trees `Tree n t`, whose `Node` carries the erased equation `idx = a + b + 1` and
  the fact that the child indices are the sizes of the children;
* tree zippers `Zip h root z`, whose frames `NodeL`/`NodeR` are the derivative of `Node`.

Every erased field costs nothing: the constructor cells have the widths computed from the
graded descriptions of `GIDesc` and from their derivative (`sig_arities`).

The typing here is semantic: the indices of a type are logical values, and the guard, the
output index and the field types of each constructor are written by hand and checked by the
proofs below, not computed from the descriptions. What is derived from the descriptions is
the *width* of every cell (see `DisplayedSelf.FIP.Compile`).

**Witness 1, `vrev`.** Tail-recursive reversal `Vec m xs → Vec k acc → Vec (m + k)
(reverse xs ++ acc)`, with measure `m`. Each `VCons` cell of the input is freed by a
destructive match and overwritten, at the same address, by the `VCons` cell of the
accumulator. `vrev_fip_total`: it terminates, allocates nothing, and is correct.

**Witness 2, `descend` and `ascend`.** Two mutually independent tail-recursive loops over
trees and zipper spines of arbitrary depth. `descend` walks the left spine, overwriting each
`Node` cell in place by its frame `NodeL` (a value of a different type); `ascend` pops the
spine, overwriting each frame in place by the `Node` it suspended and applying `f` to the key
on the way. `tree_zipper_fip_total`: from any typed store, both runs terminate, the store
keeps its cells and words, and the result reads back as the tree with `f` mapped over the
keys of its left spine.

A concrete run of each shows the addresses. A third program reads through a borrow, and a
fourth shows what aliasing does on the machine.
-/

namespace DisplayedSelf.FIP.Examples

open DisplayedSelf.FIP.SkewRig
open DisplayedSelf.FIP.CreditStore
open DisplayedSelf.FIP.CreditStore.PhysStore
open DisplayedSelf.FIP.GIDesc
open DisplayedSelf.FIP.DerivativeFIP
open DisplayedSelf.FIP.Compile
open DisplayedSelf.FIP.Conversion
open DisplayedSelf.FIP.Closure

/-! ## Logical contents -/

/-- A list, as a logical value. -/
def encL : List Nat → LVal
  | [] => .con 0 []
  | a :: l => .con 1 [.nat a, encL l]

theorem encL_injective : ∀ {l₁ l₂ : List Nat}, encL l₁ = encL l₂ → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encL] at h
  | _ :: _, [], h => by simp [encL] at h
  | a :: l₁, b :: l₂, h => by
    simp only [encL, LVal.con.injEq, List.cons.injEq, LVal.nat.injEq, true_and, and_true] at h
    rw [h.1, encL_injective h.2]

/-- Binary trees with keys at the nodes. -/
inductive BTree where
  | leaf
  | node (key : Nat) (l r : BTree)
  deriving DecidableEq, Repr

/-- A tree, as a logical value. -/
def encT : BTree → LVal
  | .leaf => .con 0 []
  | .node k l r => .con 1 [.nat k, encT l, encT r]

theorem encT_injective : ∀ {t₁ t₂ : BTree}, encT t₁ = encT t₂ → t₁ = t₂
  | .leaf, .leaf, _ => rfl
  | .leaf, .node _ _ _, h => by simp [encT] at h
  | .node _ _ _, .leaf, h => by simp [encT] at h
  | .node k₁ l₁ r₁, .node k₂ l₂ r₂, h => by
    simp only [encT, LVal.con.injEq, List.cons.injEq, LVal.nat.injEq, true_and, and_true] at h
    rw [h.1, encT_injective h.2.1, encT_injective h.2.2]

/-- Size of a tree: the value of its index. -/
def BTree.size : BTree → Nat
  | .leaf => 0
  | .node _ l r => l.size + r.size + 1

/-- The logical content of a zipper: a stack of frames, each recording the key and the
sibling subtree of the node it suspends. -/
inductive BCtx where
  | top
  | nodeL (key : Nat) (right : BTree) (up : BCtx)
  | nodeR (key : Nat) (left : BTree) (up : BCtx)

/-- Number of frames. -/
def BCtx.depth : BCtx → Nat
  | .top => 0
  | .nodeL _ _ up => up.depth + 1
  | .nodeR _ _ up => up.depth + 1

/-- A zipper context, as a logical value. A frame also records the size of its sibling,
which is the erased index its constructor carries. -/
def encZ : BCtx → LVal
  | .top => .con 0 []
  | .nodeL k r up => .con 1 [.nat k, encT r, encZ up, .nat r.size]
  | .nodeR k l up => .con 2 [.nat k, encT l, encZ up, .nat l.size]

theorem encZ_injective : ∀ {C₁ C₂ : BCtx}, encZ C₁ = encZ C₂ → C₁ = C₂
  | .top, .top, _ => rfl
  | .top, .nodeL _ _ _, h => by simp [encZ] at h
  | .top, .nodeR _ _ _, h => by simp [encZ] at h
  | .nodeL _ _ _, .top, h => by simp [encZ] at h
  | .nodeR _ _ _, .top, h => by simp [encZ] at h
  | .nodeL _ _ _, .nodeR _ _ _, h => by simp [encZ] at h
  | .nodeR _ _ _, .nodeL _ _ _, h => by simp [encZ] at h
  | .nodeL k₁ r₁ u₁, .nodeL k₂ r₂ u₂, h => by
    simp only [encZ, LVal.con.injEq, List.cons.injEq, LVal.nat.injEq, true_and, and_true] at h
    rw [h.1, encT_injective h.2.1, encZ_injective h.2.2.1]
  | .nodeR k₁ r₁ u₁, .nodeR k₂ r₂ u₂, h => by
    simp only [encZ, LVal.con.injEq, List.cons.injEq, LVal.nat.injEq, true_and, and_true] at h
    rw [h.1, encT_injective h.2.1, encZ_injective h.2.2.1]

/-- Plug a focus into a context, applying `f` to the key of every left frame crossed. -/
def BCtx.plug (f : Nat → Nat) : BCtx → BTree → BTree
  | .top, t => t
  | .nodeL k r up, t => up.plug f (.node (f k) t r)
  | .nodeR k l up, t => up.plug f (.node k l t)

/-- The context left behind by descending the left spine of `t` from `C`. -/
def descC : BTree → BCtx → BCtx
  | .leaf, C => C
  | .node k l r, C => descC l (.nodeL k r C)

/-- The `i`-th erased field of a constructor instance. -/
def g (gw : List LVal) (i : Nat) : LVal := gw.getD i .unit

def natOf : LVal → Nat
  | .nat n => n
  | _ => 0

/-! ## The signature -/

/-- `VNil : Vec 0 []`. No fields: an immediate. -/
def vecNil : CtorSig where
  ghosts := 0
  guard := fun _ => True
  fields := []
  out := fun _ => [.nat 0, encL []]

/-- `VCons`. Erased: the index `idx`, the tail length `n`, the equation `idx = n + 1`, and
the logical head and tail. Stored: the head and the tail pointer. Two words. -/
def vecCons : CtorSig where
  ghosts := 4
  guard := fun gw => ∃ n a t, gw = [.nat (n + 1), .nat n, a, t]
  fields :=
    [ fun gw => .own (.scalar fun v => LVal.nat v = g gw 2)
    , fun gw => .own (.data 0 [g gw 1, g gw 3]) ]
  out := fun gw => [g gw 0, .con 1 [g gw 2, g gw 3]]

/-- `Leaf : Tree 0 leaf`. An immediate. -/
def treeLeaf : CtorSig where
  ghosts := 0
  guard := fun _ => True
  fields := []
  out := fun _ => [.nat 0, encT .leaf]

/-- `Node`. Erased: the size `idx`, the subtree sizes `a` and `b`, the equation
`idx = a + b + 1`, the logical key and subtrees, and the facts that the size indices of the
children are the sizes of their contents (so a tree typed at an index has that index as its
size). Stored: key, left, right. Three words. -/
def treeNode : CtorSig where
  ghosts := 6
  guard := fun gw => ∃ (a b : Nat) (k : LVal) (lt rt : BTree),
    gw = [.nat (a + b + 1), .nat a, .nat b, k, encT lt, encT rt] ∧ a = lt.size ∧ b = rt.size
  fields :=
    [ fun gw => .own (.scalar fun v => LVal.nat v = g gw 3)
    , fun gw => .own (.data 1 [g gw 1, g gw 4])
    , fun gw => .own (.data 1 [g gw 2, g gw 5]) ]
  out := fun gw => [g gw 0, .con 1 [g gw 3, g gw 4, g gw 5]]

/-- `Top : Zip r r`: the empty stack, whose hole is the root. An immediate. -/
def zipTop : CtorSig where
  ghosts := 1
  guard := fun gw => ∃ r, gw = [.nat r]
  fields := []
  out := fun gw => [g gw 0, g gw 0, .con 0 []]

/-- `NodeL`: a `Node` suspended at its left child. Stored: the key, the right sibling, and
the parent frame, whose hole has the size of the whole node. Three words, as `Node`. -/
def zipNodeL : CtorSig where
  ghosts := 6
  guard := fun gw => ∃ a b root k r up, gw = [.nat a, .nat b, root, k, r, up]
  fields :=
    [ fun gw => .own (.scalar fun v => LVal.nat v = g gw 3)
    , fun gw => .own (.data 1 [g gw 1, g gw 4])
    , fun gw => .own (.data 2 [.nat (natOf (g gw 0) + natOf (g gw 1) + 1), g gw 2, g gw 5]) ]
  out := fun gw => [g gw 0, g gw 2, .con 1 [g gw 3, g gw 4, g gw 5, g gw 1]]

/-- `NodeR`: a `Node` suspended at its right child. Three words. -/
def zipNodeR : CtorSig where
  ghosts := 6
  guard := fun gw => ∃ a b root k l up, gw = [.nat a, .nat b, root, k, l, up]
  fields :=
    [ fun gw => .own (.scalar fun v => LVal.nat v = g gw 3)
    , fun gw => .own (.data 1 [g gw 0, g gw 4])
    , fun gw => .own (.data 2 [.nat (natOf (g gw 0) + natOf (g gw 1) + 1), g gw 2, g gw 5]) ]
  out := fun gw => [g gw 1, g gw 2, .con 2 [g gw 3, g gw 4, g gw 5, g gw 0]]

/-- Type `0` is `Vec`, type `1` is `Tree`, type `2` is `Zip`. -/
def exSig : Sig := [[vecNil, vecCons], [treeLeaf, treeNode], [zipTop, zipNodeL, zipNodeR]]

/-- Vectors of length `n` with contents `l`. -/
abbrev vecT (n : Nat) (l : List Nat) : Ty := .data 0 [.nat n, encL l]

/-- Trees of size index `n` with contents `t`. -/
abbrev treeT (n : Nat) (t : BTree) : Ty := .data 1 [.nat n, encT t]

/-- Zippers with a hole of size `h`, below a root of size `root`, with contents `z`. -/
abbrev zipT (h : Nat) (root z : LVal) : Ty := .data 2 [.nat h, root, z]

/-- **The cells of the calculus are the cells of the descriptions.** The widths of the
constructors of `exSig` are the runtime arities of `VecG`, of `TreeG`, and of the zipper
description obtained by differentiating `TreeG`. -/
theorem sig_arities :
    [vecNil.arity, vecCons.arity] = (VecG Nat).arities ∧
    [treeLeaf.arity, treeNode.arity] = (TreeG Nat).arities ∧
    [zipTop.arity, zipNodeL.arity, zipNodeR.arity] = (ZipGIDesc (TreeG Nat) ()).arities :=
  ⟨rfl, rfl, rfl⟩

/-- The `Node` branch of the tree description `TreeG`. -/
def nodeBranch : GIBranch Unit PUnit.{1} :=
  .field .uniq (fun _ => Nat) <|
    .recur (fun _ => ()) <| .recur (fun _ => ()) <| .done fun _ => ()

theorem nodeBranch_mem : nodeBranch ∈ (TreeG Nat).branches :=
  List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)

/-- The recursive positions of `Node`: its left and right child. -/
def nodeLPos : RecPos nodeBranch := .under .here

def nodeRPos : RecPos nodeBranch := .under (.skip .here)

/-- `treeNode`, as a realization of the `Node` branch: three stored fields. -/
def RNode : Realization nodeBranch where
  ghosts := treeNode.ghosts
  guard := treeNode.guard
  slots := treeNode.fields
  out := treeNode.out
  slots_len := rfl

/-- `zipNodeL`, as a realization of the frame of `Node` at its left child. The proof that
it has the right number of words is `frame_arity`. -/
def RNodeL : Realization (frame nodeBranch nodeLPos) :=
  RNode.frame nodeLPos zipNodeL.ghosts zipNodeL.guard zipNodeL.fields zipNodeL.out rfl

def RNodeR : Realization (frame nodeBranch nodeRPos) :=
  RNode.frame nodeRPos zipNodeR.ghosts zipNodeR.guard zipNodeR.fields zipNodeR.out rfl

theorem RNode_compile : RNode.compile = treeNode := rfl
theorem RNodeL_compile : RNodeL.compile = zipNodeL := rfl
theorem RNodeR_compile : RNodeR.compile = zipNodeR := rfl

/-- **The frames of `Node` are as wide as `Node`, by the general theorem.** Not a numeral
coincidence: `zipNodeL` and `zipNodeR` are realizations of `frame nodeBranch` at the two
positions, and `frame_arity` is what makes their field lists the right length. -/
theorem zipNodeL_arity_eq_node : zipNodeL.arity = treeNode.arity ∧ zipNodeR.arity = treeNode.arity :=
  ⟨compile_frame_arity nodeBranch nodeLPos RNode RNodeL,
   compile_frame_arity nodeBranch nodeRPos RNode RNodeR⟩

/-- The frames are constructors of the zipper description of trees. -/
theorem frames_in_zipper_desc :
    frame nodeBranch nodeLPos ∈ zipFrames (TreeG Nat) ∧
    frame nodeBranch nodeRPos ∈ zipFrames (TreeG Nat) :=
  ⟨frame_mem_zipFrames _ _ nodeBranch_mem _, frame_mem_zipFrames _ _ nodeBranch_mem _⟩

/-! ## Witness 1: in-place reversal of a length-indexed vector -/

/-- Successor on logical naturals. -/
def succOp : List LVal → LVal
  | [.nat n] => .nat (n + 1)
  | _ => .unit

/-- `vrev xs acc`. Registers: `0 = xs`, `1 = acc`; in the `VCons` branch `2` is the credit
for the cell just consumed, `3` the head, `4` the tail; `5` is the new accumulator cell,
written into the slot of credit `2`.

Ghost context in that branch: `0..3` are the function's `m, k, xs, acc`; `4..7` are the
`idx, n, head, tail` of the matched `VCons`. The last ghost argument of the recursive call
is a mode-`0` constructor term naming the credit register it was built from. -/
def vrevBody : Expr :=
  .dmatch 0 fun
    | 0 => .ret [1]
    | _ =>
      .reuse 2 0 1 [.op succOp (.var 1), .var 1, .var 6, .var 3] [3, 1] <|
        .call 0
          [.var 5, .op succOp (.var 1), .var 7, .roll 1 (.cvar 2) (.tcons (.var 6) (.var 3))]
          [4, 5]

/-- `vrev : Vec m xs → Vec k acc → Vec (m + k) (reverse xs ++ acc)`. -/
def vrevSig : FunSig where
  ghosts := 4
  pre := fun gw => ∃ m k xs acc, gw = [.nat m, .nat k, encL xs, encL acc]
  params := fun gw => [.own (.data 0 [g gw 0, g gw 2]), .own (.data 0 [g gw 1, g gw 3])]
  post := fun gw ss => ∃ m k xs acc, gw = [.nat m, .nat k, encL xs, encL acc] ∧
    ss = [.own (vecT (m + k) (xs.reverse ++ acc))]
  measure := fun gw => natOf (g gw 0)

/-- `vrev` is well-typed. The length index is transported by erased arithmetic
(`n + (k + 1) = (n + 1) + k`), and the contents index by `reverse`. -/
theorem vrev_typed : ProgTyped exSig [vrevSig] [vrevBody] := by
  intro f sig hf
  cases f with
  | succ f => simp at hf
  | zero =>
    obtain rfl : vrevSig = sig := by simpa using hf
    refine ⟨vrevBody, rfl, ?_⟩
    rintro gw - ⟨m, k, xs, acc, rfl⟩
    refine HasTy.dmatch (e := .own (vecT m xs)) (tn := 0) (idx := [.nat m, encL xs])
      (noBor_of_all rfl) rfl rfl rfl ?_
    intro tag c gw' hc hlen hgu hout
    match tag, hc with
    | 0, hc =>
      obtain rfl : vecNil = c := by simpa [Sig.ctor, exSig] using hc
      obtain ⟨rfl, hx⟩ : 0 = m ∧ encL [] = encL xs := by simpa [vecNil] using hout
      obtain rfl := encL_injective hx
      exact HasTy.ret (ss := [.own (vecT k acc)]) (.move rfl .nil) ⟨0, k, [], acc, rfl, by simp⟩
    | 1, hc =>
      obtain rfl : vecCons = c := by simpa [Sig.ctor, exSig] using hc
      obtain ⟨n, a, t, rfl⟩ := hgu
      obtain ⟨rfl, hx⟩ : n + 1 = m ∧ LVal.con 1 [a, t] = encL xs := by
        simpa [vecCons, g] using hout
      cases xs with
      | nil => simp [encL] at hx
      | cons h tl =>
        obtain ⟨rfl, rfl⟩ : a = .nat h ∧ t = encL tl := by simpa [encL] using hx
        refine HasTy.reuse (c := vecCons) (m := 1) (noBor_of_all rfl) rfl rfl rfl rfl
          ⟨k, .nat h, encL acc, rfl⟩ (.scalar rfl (fun _ h => h) (.move rfl .nil)) ?_
        refine HasTy.call (sig := vrevSig) rfl rfl ⟨n, k + 1, tl, h :: acc, rfl⟩
          (by show n < n + 1; omega) (.move rfl (.move rfl .nil)) ?_
        rintro ss ⟨m', k', xs', acc', heq, rfl⟩
        have heq' : [LVal.nat n, .nat (k + 1), encL tl, encL (h :: acc)] =
            [.nat m', .nat k', encL xs', encL acc'] := heq
        simp only [List.cons.injEq, LVal.nat.injEq, and_true] at heq'
        obtain ⟨rfl, rfl, h3, h4⟩ := heq'
        obtain rfl := encL_injective h3
        obtain rfl := encL_injective h4
        refine ⟨n + 1, k, h :: tl, acc, rfl, ?_⟩
        rw [show n + (k + 1) = n + 1 + k by omega]
        simp
    | tag + 2, hc => simp [Sig.ctor, exSig] at hc

/-- Read a vector back out of the store. -/
def readList (S : PhysStore) : Nat → PhysWord → Option (List Nat)
  | _, .imm _ => some []
  | 0, .ptr _ => none
  | fuel + 1, .ptr ℓ =>
    match S.read ℓ with
    | some (.ctor _ [.imm a, tl]) => (readList S fuel tl).map (a :: ·)
    | _ => none

/-- A word typed at `Vec n l` reads back as `l`. -/
theorem readList_of_repr {S : PhysStore} {F : List Nat} : ∀ (l : List Nat) {w : PhysWord}
    {n : Nat} {L : List Nat}, ReprL exSig S F [w] [.own (vecT n l)] L →
    readList S l.length w = some l
  | [], w, n, L, h => by
    rcases repr_data_inv h with ⟨tag, c, gw, rfl, _⟩ |
      ⟨ℓ, tag, fw, c, gw, L₁, rfl, hr, hc, hf, hg, hgu, ho, hfw, rfl⟩
    · rfl
    · match tag, hc with
      | 0, hc =>
        obtain rfl : vecNil = c := by simpa [Sig.ctor, exSig] using hc
        exact absurd rfl hf
      | 1, hc =>
        obtain rfl : vecCons = c := by simpa [Sig.ctor, exSig] using hc
        obtain ⟨n', a, t, rfl⟩ := hgu
        simp [vecCons, g, encL] at ho
      | tag + 2, hc => simp [Sig.ctor, exSig] at hc
  | h :: tl, w, n, L, hrep => by
    rcases repr_data_inv hrep with ⟨tag, c, gw, rfl, hc, hf, hg, hgu, ho, rfl⟩ |
      ⟨ℓ, tag, fw, c, gw, L₁, rfl, hr, hc, hf, hg, hgu, ho, hfw, rfl⟩
    · match tag, hc with
      | 0, hc =>
        obtain rfl : vecNil = c := by simpa [Sig.ctor, exSig] using hc
        simp [vecNil, encL] at ho
      | 1, hc =>
        obtain rfl : vecCons = c := by simpa [Sig.ctor, exSig] using hc
        simp [vecCons] at hf
      | tag + 2, hc => simp [Sig.ctor, exSig] at hc
    · match tag, hc with
      | 0, hc =>
        obtain rfl : vecNil = c := by simpa [Sig.ctor, exSig] using hc
        exact absurd rfl hf
      | 1, hc =>
        obtain rfl : vecCons = c := by simpa [Sig.ctor, exSig] using hc
        obtain ⟨n', a, t, rfl⟩ := hgu
        obtain ⟨-, rfl, rfl⟩ : n' + 1 = n ∧ a = .nat h ∧ t = encL tl := by
          simpa [vecCons, g, encL] using ho
        have hfw' : ReprL exSig S F fw
            [.own (.scalar fun v => LVal.nat v = .nat h), .own (vecT n' tl)] L₁ := hfw
        obtain ⟨w₁, fw₁, La, Lb, rfl, rfl, h1, h2⟩ := hfw'.cons_inv
        obtain ⟨w₂, fw₂, Lc, Ld, rfl, rfl, h3, h4⟩ := h2.cons_inv
        cases h4
        obtain ⟨v, rfl, hv, -⟩ := repr_scalar_inv h1
        obtain rfl : v = h := LVal.nat.inj hv
        simp [readList, hr, readList_of_repr tl h3]
      | tag + 2, hc => simp [Sig.ctor, exSig] at hc

/-- **Witness 1.** Take any store, any two registers typed as vectors `Vec m xs` and
`Vec k acc`, and any execution of `vrev` from there. The store keeps exactly its cells and
exactly its words; the machine is never stuck; and if it has returned, the returned
register reads back as `reverse xs ++ acc`. -/
theorem vrev_fip {S : PhysStore} {F : List Nat} {wx wa : PhysWord} {m k : Nat}
    {xs acc : List Nat}
    (h₀ : StoreTyped exSig S F [wx, wa] [.own (vecT m xs), .own (vecT k acc)])
    {c_f : Config} (hrun : FIPSteps [vrevBody] ⟨S, [wx, wa], vrevBody⟩ c_f) :
    storeCells c_f.store = storeCells S ∧ storeWords c_f.store = storeWords S ∧
    ((∃ rs, c_f.code = .ret rs) ∨ ∃ c', Step [vrevBody] c_f c') ∧
    ∀ rs, c_f.code = .ret rs → ∃ w, lookupAll c_f.env rs = some [w] ∧
      readList c_f.store (xs.length + acc.length) w = some (xs.reverse ++ acc) := by
  obtain ⟨body, hb, hbody⟩ := vrev_typed 0 vrevSig rfl
  obtain rfl : vrevBody = body := by simpa using hb
  have hc₀ : CfgTyped exSig [vrevSig]
      (vrevSig.post [.nat m, .nat k, encL xs, encL acc]) ⟨S, [wx, wa], vrevBody⟩ :=
    ⟨_, _, F, _, _, h₀, hbody _ rfl ⟨m, k, xs, acc, rfl⟩, fun _ h => h⟩
  obtain ⟨h1, h2, hcf, h4⟩ := fip_store_conservation vrev_typed hc₀ hrun
  refine ⟨h1, h2, h4, ?_⟩
  intro rs hrs
  obtain ⟨ws, ss, F', L, hl, ⟨m', k', xs', acc', heq, rfl⟩, hrep, -⟩ := fip_result hcf hrs
  simp only [List.cons.injEq, LVal.nat.injEq, and_true] at heq
  obtain ⟨rfl, rfl, h3, h5⟩ := heq
  obtain rfl := encL_injective h3
  obtain rfl := encL_injective h5
  have hrep' : ReprL exSig c_f.store F' ws [.own (vecT (m + k) (xs.reverse ++ acc))] L := hrep
  obtain ⟨w, ws', La, Lb, rfl, rfl, hw, hnil⟩ := hrep'.cons_inv
  cases hnil
  refine ⟨w, hl, ?_⟩
  have := readList_of_repr (xs.reverse ++ acc) hw
  simpa using this

/-- **Witness 1, total correctness.** From any store holding vectors `Vec m xs` and
`Vec k acc`, `vrev` terminates (its measure is the length index `m`), allocates and frees
nothing, and returns `reverse xs ++ acc`. -/
theorem vrev_fip_total {S : PhysStore} {F : List Nat} {wx wa : PhysWord} {m k : Nat}
    {xs acc : List Nat}
    (h₀ : StoreTyped exSig S F [wx, wa] [.own (vecT m xs), .own (vecT k acc)]) :
    ∃ (c_f : Config) (rs : List Nat) (w : PhysWord),
      FIPSteps [vrevBody] ⟨S, [wx, wa], vrevBody⟩ c_f ∧ c_f.code = .ret rs ∧
      lookupAll c_f.env rs = some [w] ∧
      readList c_f.store (xs.length + acc.length) w = some (xs.reverse ++ acc) ∧
      storeCells c_f.store = storeCells S ∧ storeWords c_f.store = storeWords S := by
  obtain ⟨body, hb, hbody⟩ := vrev_typed 0 vrevSig rfl
  obtain rfl : vrevBody = body := by simpa using hb
  have hc₀ : CfgTyped exSig [vrevSig]
      (vrevSig.post [.nat m, .nat k, encL xs, encL acc]) ⟨S, [wx, wa], vrevBody⟩ :=
    ⟨_, _, F, _, _, h₀, hbody _ rfl ⟨m, k, xs, acc, rfl⟩, fun _ h => h⟩
  obtain ⟨c_f, rs, hrun, hret, -, h1, h2⟩ := fip_total vrev_typed hc₀
  obtain ⟨-, -, -, hread⟩ := vrev_fip h₀ hrun
  obtain ⟨w, hl, hr⟩ := hread rs hret
  exact ⟨c_f, rs, w, hrun, hret, hl, hr, h1, h2⟩

/-- A concrete store: the vector `[10, 20, 30]` in three 2-word cells at addresses 0, 1, 2. -/
def vrevStore₀ : PhysStore :=
  ⟨[.ctor 1 [.imm 10, .ptr 1], .ctor 1 [.imm 20, .ptr 2], .ctor 1 [.imm 30, .imm 0]]⟩

/-- Registers: the vector at address 0, and the empty accumulator. -/
def vrevCfg₀ : Config := ⟨vrevStore₀, [.ptr 0, .imm 0], vrevBody⟩

/-- The concrete store is well-typed: three cells, owned at three distinct addresses. -/
theorem vrevStore₀_typed :
    StoreTyped exSig vrevStore₀ [] [.ptr 0, .imm 0]
      [.own (vecT 3 [10, 20, 30]), .own (vecT 0 [])] := by
  have hnil : ∀ ws es L, ReprL exSig vrevStore₀ [] ws es L →
      ReprL exSig vrevStore₀ [] (.imm 0 :: ws) (.own (vecT 0 []) :: es) L :=
    fun ws es L h => .atom (c := vecNil) (gw := []) rfl rfl rfl trivial rfl h
  have h2 : ReprL exSig vrevStore₀ [] [.ptr 2] [.own (vecT 1 [30])] (2 :: ([] ++ [])) :=
    .cell (c := vecCons) (gw := [.nat 1, .nat 0, .nat 30, encL []]) rfl rfl
      (by simp [vecCons]) rfl ⟨0, _, _, rfl⟩ rfl (.scalar rfl (hnil _ _ _ .nil)) .nil
  have h1 : ReprL exSig vrevStore₀ [] [.ptr 1] [.own (vecT 2 [20, 30])] (1 :: ([2] ++ [])) :=
    .cell (c := vecCons) (gw := [.nat 2, .nat 1, .nat 20, encL [30]]) rfl rfl
      (by simp [vecCons]) rfl ⟨1, _, _, rfl⟩ rfl (.scalar rfl h2) .nil
  have h0 : ReprL exSig vrevStore₀ [] [.ptr 0, .imm 0]
      [.own (vecT 3 [10, 20, 30]), .own (vecT 0 [])] (0 :: ([1, 2] ++ [])) :=
    .cell (c := vecCons) (gw := [.nat 3, .nat 2, .nat 10, encL [20, 30]]) rfl rfl
      (by simp [vecCons]) rfl ⟨2, _, _, rfl⟩ rfl (.scalar rfl h1) (hnil _ _ _ .nil)
  exact ⟨_, h0, by decide, by simp⟩

/-- **Witness 1, on the concrete store.** The run returns in ten steps. The three cells are
the same three cells, at the same addresses, each overwritten once: the cell at address 0
held `10 :: @1` and now holds `10 :: nil`; address 1 now links back to 0, and address 2 to
1. The result is the pointer to address 2, which reads back `[30, 20, 10]`. Three cells and
six words before, three cells and six words after. -/
theorem vrev_concrete :
    FIPSteps [vrevBody] vrevCfg₀ (runFuel [vrevBody] 10 vrevCfg₀) ∧
    (runFuel [vrevBody] 10 vrevCfg₀).code = .ret [1] ∧
    (runFuel [vrevBody] 10 vrevCfg₀).store =
      ⟨[.ctor 1 [.imm 10, .imm 0], .ctor 1 [.imm 20, .ptr 0], .ctor 1 [.imm 30, .ptr 1]]⟩ ∧
    lookupAll (runFuel [vrevBody] 10 vrevCfg₀).env [1] = some [.ptr 2] ∧
    readList (runFuel [vrevBody] 10 vrevCfg₀).store 3 (.ptr 2) = some [30, 20, 10] ∧
    storeCells (runFuel [vrevBody] 10 vrevCfg₀).store = storeCells vrevStore₀ ∧
    storeWords (runFuel [vrevBody] 10 vrevCfg₀).store = storeWords vrevStore₀ :=
  ⟨runFuel_steps _ _ _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After the first two steps of that run, the cell at address 0 has been freed by the
destructive match and refilled by `reuse`: one slot, the same slot. -/
theorem vrev_concrete_slot_reuse :
    (runFuel [vrevBody] 1 vrevCfg₀).store.read 0 = some (.free 2) ∧
    (runFuel [vrevBody] 2 vrevCfg₀).store.read 0 = some (.ctor 1 [.imm 10, .imm 0]) :=
  ⟨rfl, rfl⟩

/-- The same program with every erased annotation removed runs through the same stores. -/
theorem vrev_erased_same_run :
    ∃ d, FIPSteps [eraseGhost vrevBody] ⟨vrevStore₀, [.ptr 0, .imm 0], eraseGhost vrevBody⟩ d ∧
      d.store = (runFuel [vrevBody] 10 vrevCfg₀).store ∧
      d.env = (runFuel [vrevBody] 10 vrevCfg₀).env :=
  erased_program_same_store (runFuel_steps [vrevBody] 10 vrevCfg₀)

/-- `vrev` with the credit register in the recursive call's erased index replaced by the
canonical credit `★ 2`. -/
def vrevBodyStar : Expr :=
  .dmatch 0 fun
    | 0 => .ret [1]
    | _ =>
      .reuse 2 0 1 [.op succOp (.var 1), .var 1, .var 6, .var 3] [3, 1] <|
        .call 0
          [.var 5, .op succOp (.var 1), .var 7, .roll 1 (.star 2) (.tcons (.var 6) (.var 3))]
          [4, 5]

/-- **Credits are irrelevant to typing, as a rule.** The two programs are convertible at
mode `0` (`Conv₀`: a credit register of size 2 is `★ 2`), so by `hasTy_conv` the program
with the canonical credit is typed whenever `vrev` is. -/
theorem vrev_star_typed : ProgTyped exSig [vrevSig] [vrevBodyStar] := by
  refine progTyped_conv (Γc := [.dead, .dead, .own (.credit 2)]) vrev_typed ?_
  intro f body hb
  cases f with
  | succ f => simp at hb
  | zero =>
    obtain rfl : vrevBody = body := by simpa using hb
    refine ⟨vrevBodyStar, rfl, .dmatch 0 fun t => ?_⟩
    match t with
    | 0 => exact .ret _
    | t + 1 =>
      exact .reuse 2 0 1 [3, 1] (ConvArgs.refl _ _)
        (.call 0 [4, 5]
          (.cons (.refl _) (.cons (.refl _) (.cons (.refl _)
            (.cons (roll_credit_register_conv_star rfl 1 _) .nil)))))

/-! ## Many-shot closures and the closure lock -/

/-- A closure over one shared scalar `n`. -/
def adderSig : CtorSig where
  ghosts := 1
  guard := fun gw => ∃ n, gw = [.nat n]
  fields := [fun gw => .shr (.scalar fun v => LVal.nat v = g gw 0)]
  out := fun gw => gw

/-- A closure over one owned vector. -/
def ownedCapSig : CtorSig where
  ghosts := 1
  guard := fun gw => ∃ n, gw = [.nat n]
  fields := [fun _ => .own (vecT 0 [])]
  out := fun gw => gw

def closSig : Sig := [[adderSig]]

def ownedClosSig : Sig := [[ownedCapSig]]

/-- The shared-capture closure type is many-shot. -/
theorem adder_many : ManyClosure closSig 0 := by
  intro tag c hc gw
  match tag, hc with
  | 0, hc =>
    obtain rfl : adderSig = c := by simpa [closSig, Sig.ctor] using hc
    refine (capture_many_iff _).mpr ?_
    intro s hs
    simp only [CtorSig.slots, adderSig, List.map_cons, List.map_nil, List.mem_singleton] at hs
    subst hs
    exact ⟨_, rfl⟩
  | tag + 1, hc => simp [closSig, Sig.ctor] at hc

/-- The owned-capture closure type is not: the lock rejects it. -/
theorem owned_not_many : ¬ ManyClosure ownedClosSig 0 :=
  fun h => capture_many_rejects_owned (T := vecT 0 []) (ss := ownedCapSig.slots [])
    (by simp [CtorSig.slots, ownedCapSig]) (h 0 ownedCapSig rfl [])

/-- Call a many-shot closure: read the captured scalar. -/
def getBody : Expr := .bmatch 0 fun _ => .ret [1]

def getSig : FunSig where
  ghosts := 1
  pre := fun gw => ∃ n, gw = [.nat n]
  params := fun gw => [.shr (.data 0 [g gw 0])]
  post := fun gw ss => ∃ n, gw = [.nat n] ∧ ss = [.shr (.scalar fun v => LVal.nat v = .nat n)]

/-- `get` is typed by `hasTy_callMany`, against the declared captured entry: the shared
scalar. -/
theorem get_typed : ProgTyped closSig [getSig] [getBody] := by
  intro fn sig hf
  match fn with
  | fn + 1 => simp at hf
  | 0 =>
    obtain rfl : getSig = sig := by simpa using hf
    refine ⟨getBody, rfl, ?_⟩
    rintro gw - ⟨n, rfl⟩
    refine hasTy_callMany (idx := [.nat n]) rfl adder_many ?_
    intro tag c gw' hc _ hg ho
    match tag, hc with
    | 0, hc =>
      obtain rfl : adderSig = c := by simpa [closSig, Sig.ctor] using hc
      obtain ⟨m, rfl⟩ := hg
      obtain rfl : m = n := by simpa [adderSig] using ho
      exact HasTy.ret (ss := [.shr (.scalar fun v => LVal.nat v = .nat m)])
        (.share rfl .nil) ⟨m, rfl, rfl⟩
    | tag + 1, hc => simp [closSig, Sig.ctor] at hc

/-! ## Witness 2: pointer reversal through the derivative zipper, to any depth -/

def fOp (f : Nat → Nat) : List LVal → LVal
  | [.nat n] => .nat (f n)
  | _ => .unit

def addSucc : List LVal → LVal
  | [.nat x, .nat y] => .nat (x + y + 1)
  | _ => .unit

def predOp : List LVal → LVal
  | [.nat n] => .nat (n - 1)
  | _ => .unit

theorem encZ_eq_con0 {C : BCtx} (h : encZ C = .con 0 []) : C = .top := by
  cases C <;> simp [encZ] at h ⊢

theorem encZ_eq_con1 {C : BCtx} {k r up b : LVal} (h : encZ C = .con 1 [k, r, up, b]) :
    ∃ k' r' C', C = .nodeL k' r' C' ∧ k = .nat k' ∧ r = encT r' ∧ up = encZ C' ∧
      b = .nat r'.size := by
  cases C with
  | top => simp [encZ] at h
  | nodeR _ _ _ => simp [encZ] at h
  | nodeL k' r' C' =>
    simp only [encZ, LVal.con.injEq, List.cons.injEq, true_and, and_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨k', r', C', rfl, h1.symm, h2.symm, h3.symm, h4.symm⟩

theorem encZ_eq_con2 {C : BCtx} {k l up a : LVal} (h : encZ C = .con 2 [k, l, up, a]) :
    ∃ k' l' C', C = .nodeR k' l' C' ∧ k = .nat k' ∧ l = encT l' ∧ up = encZ C' ∧
      a = .nat l'.size := by
  cases C with
  | top => simp [encZ] at h
  | nodeL _ _ _ => simp [encZ] at h
  | nodeR k' l' C' =>
    simp only [encZ, LVal.con.injEq, List.cons.injEq, true_and, and_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨k', l', C', rfl, h1.symm, h2.symm, h3.symm, h4.symm⟩

/-- `descend t z`: walk down the left spine of `t`, overwriting each `Node` cell, in place,
by its zipper frame `NodeL key right parent`. Registers: `0 = t`, `1 = z`. In the `Node`
branch `2` is the credit for the cell just consumed, `3` the key, `4` the left child and `5`
the right child; `6` is the new frame, written into that very slot. The ghost context
there is the function's `n, root, ctx, t` (indices `0..3`) followed by the matched node's
`idx, a, b, key, l, r` (`4..9`). -/
def descendBody : Expr :=
  .dmatch 0 fun
    | 0 => .atom 1 0 [] (.ret [3, 1])
    | 1 =>
      .reuse 2 2 1 [.var 5, .var 6, .var 1, .var 7, .var 9, .var 2] [3, 5, 1] <|
        .call 0
          [ .var 5, .var 1
          , .roll 1 (.cvar 2) (.tcons (.var 7) (.tcons (.var 9) (.tcons (.var 2) (.var 6))))
          , .var 8 ]
          [4, 6]
    | _ => .ret []

/-- `descend : Tree n t → Zip n root C → Tree 0 leaf × Zip 0 root (descC t C)`. The measure
is the size index `n`. -/
def descendSig : FunSig where
  ghosts := 4
  pre := fun gw => ∃ n root C t, gw = [.nat n, root, encZ C, encT t]
  params := fun gw => [.own (.data 1 [g gw 0, g gw 3]), .own (.data 2 [g gw 0, g gw 1, g gw 2])]
  post := fun gw ss => ∃ n root C t, gw = [.nat n, root, encZ C, encT t] ∧
    ss = [.own (treeT 0 .leaf), .own (zipT 0 root (encZ (descC t C)))]
  measure := fun gw => natOf (g gw 0)

/-- `ascend f focus z`: pop the zipper, overwriting each frame, in place, by the `Node` it
suspended; on the way up a left frame applies `f` to its key. In the `NodeL` branch the
registers are `2` credit, `3` key, `4` right sibling, `5` parent; `6` is `f key` and `7` the
rebuilt node. The ghost context is the function's `h, root, ctx, t, depth` (`0..4`) followed
by the matched frame's `a, b, root, key, sibling, up` (`5..10`). The measure is the depth of
the zipper, carried as a ghost. -/
def ascendBody (f : Nat → Nat) : Expr :=
  .dmatch 1 fun
    | 0 => .ret [0]
    | 1 =>
      .prim f 3 <|
      .reuse 2 1 1
        [ .op addSucc (.tcons (.var 5) (.var 6)), .var 5, .var 6, .op (fOp f) (.var 8)
        , .var 3, .var 9 ]
        [6, 0, 4] <|
      .call 1
        [ .op addSucc (.tcons (.var 5) (.var 6)), .var 1, .var 10
        , .roll 1 (.cvar 2) (.tcons (.op (fOp f) (.var 8)) (.tcons (.var 3) (.var 9)))
        , .op predOp (.var 4) ]
        [7, 5]
    | 2 =>
      .reuse 2 1 1
        [ .op addSucc (.tcons (.var 5) (.var 6)), .var 5, .var 6, .var 8, .var 9, .var 3 ]
        [3, 4, 0] <|
      .call 1
        [ .op addSucc (.tcons (.var 5) (.var 6)), .var 1, .var 10
        , .roll 1 (.cvar 2) (.tcons (.var 8) (.tcons (.var 9) (.var 3)))
        , .op predOp (.var 4) ]
        [6, 5]
    | _ => .ret []

/-- `ascend f : Tree h t → Zip h root C → Tree root (C.plug f t)`, for a focus whose index
is its size. The measure is the depth of `C`. -/
def ascendSig (_f : Nat → Nat) : FunSig where
  ghosts := 5
  pre := fun gw => ∃ h root C t,
    gw = [.nat h, root, encZ C, encT t, .nat C.depth] ∧ h = t.size
  params := fun gw => [.own (.data 1 [g gw 0, g gw 3]), .own (.data 2 [g gw 0, g gw 1, g gw 2])]
  post := fun gw ss => ∃ h root C t,
    gw = [.nat h, root, encZ C, encT t, .nat C.depth] ∧ ss = [.own (.data 1 [root, encT (C.plug _f t)])]
  measure := fun gw => natOf (g gw 4)

/-- The two functions: index `0` is `descend`, index `1` is `ascend`. -/
def zipFns (f : Nat → Nat) : List FunSig := [descendSig, ascendSig f]

def zipProg (f : Nat → Nat) : List Expr := [descendBody, ascendBody f]

/-- Both walkers are well-typed, at every depth. Each `Node` cell is retyped in place as a
`NodeL` frame on the way down and back as a `Node` on the way up; the size equations are
carried by erased arithmetic, and the branches that cannot occur are refuted by the
indices. -/
theorem zipper_typed (f : Nat → Nat) : ProgTyped exSig (zipFns f) (zipProg f) := by
  intro fn sig hf
  match fn with
  | fn + 2 => simp [zipFns] at hf
  | 0 =>
    obtain rfl : descendSig = sig := by simpa [zipFns] using hf
    refine ⟨descendBody, rfl, ?_⟩
    rintro gw - ⟨n, root, C, t, rfl⟩
    refine HasTy.dmatch (e := .own (.data 1 [.nat n, encT t])) (tn := 1)
      (idx := [.nat n, encT t]) (noBor_of_all rfl) rfl rfl rfl ?_
    intro tag c gw' hc _ hgu hout
    match tag, hc with
    | tag + 2, hc => simp [Sig.ctor, exSig] at hc
    | 0, hc =>
      obtain rfl : treeLeaf = c := by simpa [Sig.ctor, exSig] using hc
      obtain ⟨hn, ht⟩ : 0 = n ∧ encT .leaf = encT t := by simpa [treeLeaf] using hout
      subst hn
      obtain rfl := encT_injective ht
      refine HasTy.atom (c := treeLeaf) rfl rfl rfl trivial ?_
      exact HasTy.ret (ss := [.own (treeT 0 .leaf), .own (zipT 0 root (encZ C))])
        (.move rfl (.move rfl .nil)) ⟨0, root, C, .leaf, rfl, rfl⟩
    | 1, hc =>
      obtain rfl : treeNode = c := by simpa [Sig.ctor, exSig] using hc
      obtain ⟨a, b, k, lt, rt, rfl, rfl, rfl⟩ := hgu
      cases t with
      | leaf => simp [treeNode, encT] at hout
      | node key lt' rt' =>
        obtain ⟨hn, hk, h1, h2⟩ :
            lt.size + rt.size + 1 = n ∧ k = .nat key ∧ encT lt = encT lt' ∧
              encT rt = encT rt' := by
          simpa [treeNode, g, encT] using hout
        subst hn hk
        obtain rfl := encT_injective h1
        obtain rfl := encT_injective h2
        refine hasTy_reuse_of_frame (R := RNode) (R' := RNodeL) (m := 2)
          (noBor_of_all rfl) rfl rfl rfl rfl
          ⟨lt.size, rt.size, root, .nat key, encT rt, encZ C, rfl⟩
          (.scalar rfl (fun _ h => h) (.move rfl (.move rfl .nil))) ?_
        refine HasTy.call (sig := descendSig) rfl rfl
          ⟨lt.size, root, .nodeL key rt C, lt, rfl⟩
          (by show lt.size < lt.size + rt.size + 1; omega)
          (.move rfl (.move rfl .nil)) ?_
        rintro ss ⟨n', root', C', t', heq, rfl⟩
        have heq' : [LVal.nat lt.size, root, encZ (.nodeL key rt C), encT lt] =
            [.nat n', root', encZ C', encT t'] := heq
        simp only [List.cons.injEq, LVal.nat.injEq, and_true] at heq'
        obtain ⟨rfl, rfl, h3, h4⟩ := heq'
        obtain rfl := encZ_injective h3
        obtain rfl := encT_injective h4
        exact ⟨lt.size + rt.size + 1, root, C, .node key lt rt, rfl, rfl⟩
  | 1 =>
    obtain rfl : ascendSig f = sig := by simpa [zipFns] using hf
    refine ⟨ascendBody f, rfl, ?_⟩
    rintro gw - ⟨h, root, C, t, rfl, rfl⟩
    refine HasTy.dmatch (e := .own (.data 2 [.nat t.size, root, encZ C])) (tn := 2)
      (idx := [.nat t.size, root, encZ C]) (noBor_of_all rfl) rfl rfl rfl ?_
    intro tag c gw' hc _ hgu hout
    match tag, hc with
    | tag + 3, hc => simp [Sig.ctor, exSig] at hc
    | 0, hc =>
      obtain rfl : zipTop = c := by simpa [Sig.ctor, exSig] using hc
      obtain ⟨r, rfl⟩ := hgu
      obtain ⟨hr, hroot, hz⟩ : r = t.size ∧ LVal.nat r = root ∧ LVal.con 0 [] = encZ C := by
        simpa [zipTop, g] using hout
      subst hr hroot
      obtain rfl := encZ_eq_con0 hz.symm
      exact HasTy.ret (ss := [.own (.data 1 [.nat t.size, encT (BCtx.plug f .top t)])])
        (.move rfl .nil) ⟨t.size, .nat t.size, .top, t, rfl, rfl⟩
    | 1, hc =>
      obtain rfl : zipNodeL = c := by simpa [Sig.ctor, exSig] using hc
      obtain ⟨a, b, root', k, r, up, rfl⟩ := hgu
      obtain ⟨ha, hr', hz⟩ : a = t.size ∧ root' = root ∧
          LVal.con 1 [k, r, up, .nat b] = encZ C := by
        simpa [zipNodeL, g] using hout
      subst ha hr'
      obtain ⟨k₂, r₂, C₂, rfl, rfl, rfl, rfl, hb⟩ := encZ_eq_con1 hz.symm
      obtain rfl : b = r₂.size := LVal.nat.inj hb
      refine HasTy.prim (P := fun v => LVal.nat v = .nat k₂)
        (P' := fun v => LVal.nat v = .nat (f k₂)) rfl
        (fun v hv => by obtain rfl : v = k₂ := LVal.nat.inj hv; rfl) ?_
      refine hasTy_reuse_from_frame (R := RNode) (R' := RNodeL) (m := 2)
        (noBor_of_all rfl) rfl rfl rfl rfl
        ⟨t.size, r₂.size, .nat (f k₂), t, r₂, rfl, rfl, rfl⟩
        (.scalar rfl (fun _ h => h) (.move rfl (.move rfl .nil))) ?_
      refine HasTy.call (sig := ascendSig f) rfl rfl
        ⟨t.size + r₂.size + 1, root', C₂, .node (f k₂) t r₂, rfl, rfl⟩
        (by show C₂.depth + 1 - 1 < C₂.depth + 1; omega)
        (.move rfl (.move rfl .nil)) ?_
      rintro ss ⟨h', root'', C', t', heq, rfl⟩
      have heq' : [LVal.nat (t.size + r₂.size + 1), root', encZ C₂,
          encT (BTree.node (f k₂) t r₂), LVal.nat (C₂.depth + 1 - 1)] =
          [.nat h', root'', encZ C', encT t', .nat C'.depth] := heq
      simp only [List.cons.injEq, LVal.nat.injEq, and_true] at heq'
      obtain ⟨rfl, rfl, h3, h4, -⟩ := heq'
      obtain rfl := encZ_injective h3
      obtain rfl := encT_injective h4
      exact ⟨t.size, root', .nodeL k₂ r₂ C₂, t, rfl, rfl⟩
    | 2, hc =>
      obtain rfl : zipNodeR = c := by simpa [Sig.ctor, exSig] using hc
      obtain ⟨a, b, root', k, l, up, rfl⟩ := hgu
      obtain ⟨hb, hr', hz⟩ : b = t.size ∧ root' = root ∧
          LVal.con 2 [k, l, up, .nat a] = encZ C := by
        simpa [zipNodeR, g] using hout
      subst hb hr'
      obtain ⟨k₂, l₂, C₂, rfl, rfl, rfl, rfl, ha⟩ := encZ_eq_con2 hz.symm
      obtain rfl : a = l₂.size := LVal.nat.inj ha
      refine hasTy_reuse_from_frame (R := RNode) (R' := RNodeR) (m := 2)
        (noBor_of_all rfl) rfl rfl rfl rfl
        ⟨l₂.size, t.size, .nat k₂, l₂, t, rfl, rfl, rfl⟩
        (.scalar rfl (fun _ h => h) (.move rfl (.move rfl .nil))) ?_
      refine HasTy.call (sig := ascendSig f) rfl rfl
        ⟨l₂.size + t.size + 1, root', C₂, .node k₂ l₂ t, rfl, rfl⟩
        (by show C₂.depth + 1 - 1 < C₂.depth + 1; omega)
        (.move rfl (.move rfl .nil)) ?_
      rintro ss ⟨h', root'', C', t', heq, rfl⟩
      have heq' : [LVal.nat (l₂.size + t.size + 1), root', encZ C₂,
          encT (BTree.node k₂ l₂ t), LVal.nat (C₂.depth + 1 - 1)] =
          [.nat h', root'', encZ C', encT t', .nat C'.depth] := heq
      simp only [List.cons.injEq, LVal.nat.injEq, and_true] at heq'
      obtain ⟨rfl, rfl, h3, h4, -⟩ := heq'
      obtain rfl := encZ_injective h3
      obtain rfl := encT_injective h4
      exact ⟨t.size, root', .nodeR k₂ l₂ C₂, t, rfl, rfl⟩

/-- Read a tree back out of the store. -/
def readTree (S : PhysStore) : Nat → PhysWord → Option BTree
  | _, .imm _ => some .leaf
  | 0, .ptr _ => none
  | fuel + 1, .ptr ℓ =>
    match S.read ℓ with
    | some (.ctor _ [.imm k, l, r]) =>
      match readTree S fuel l, readTree S fuel r with
      | some tl, some tr => some (.node k tl tr)
      | _, _ => none
    | _ => none

/-- A word typed at a tree, at any index, reads back as that tree. -/
theorem readTree_of_repr {S : PhysStore} {F : List Nat} : ∀ (t : BTree) {fuel : Nat}
    {w : PhysWord} {i : LVal} {L : List Nat}, t.size ≤ fuel →
    ReprL exSig S F [w] [.own (.data 1 [i, encT t])] L → readTree S fuel w = some t := by
  intro t
  induction t with
  | leaf =>
    intro fuel w i L _ h
    rcases repr_data_inv h with ⟨tag, c, gw, rfl, _⟩ |
      ⟨ℓ, tag, fw, c, gw, L₁, rfl, hrd, hc, hf, hg, hgu, ho, hfw, rfl⟩
    · cases fuel <;> rfl
    · match tag, hc with
      | 0, hc =>
        obtain rfl : treeLeaf = c := by simpa [Sig.ctor, exSig] using hc
        exact absurd rfl hf
      | 1, hc =>
        obtain rfl : treeNode = c := by simpa [Sig.ctor, exSig] using hc
        obtain ⟨a, b, k, lt, rt, rfl, rfl, rfl⟩ := hgu
        have h1 := (List.cons.inj (List.cons.inj ho).2).1
        exact absurd (LVal.con.inj h1).1 (by decide)
      | tag + 2, hc => simp [Sig.ctor, exSig] at hc
  | node key l r ihl ihr =>
    intro fuel w i L hfuel hrep
    rcases repr_data_inv hrep with ⟨tag, c, gw, rfl, hc, hf, hg, hgu, ho, rfl⟩ |
      ⟨ℓ, tag, fw, c, gw, L₁, rfl, hrd, hc, hf, hg, hgu, ho, hfw, rfl⟩
    · match tag, hc with
      | 0, hc =>
        obtain rfl : treeLeaf = c := by simpa [Sig.ctor, exSig] using hc
        simp [treeLeaf, encT] at ho
      | 1, hc =>
        obtain rfl : treeNode = c := by simpa [Sig.ctor, exSig] using hc
        simp [treeNode] at hf
      | tag + 2, hc => simp [Sig.ctor, exSig] at hc
    · match tag, hc with
      | 0, hc =>
        obtain rfl : treeLeaf = c := by simpa [Sig.ctor, exSig] using hc
        exact absurd rfl hf
      | 1, hc =>
        obtain rfl : treeNode = c := by simpa [Sig.ctor, exSig] using hc
        obtain ⟨a, b, k, lt, rt, rfl, rfl, rfl⟩ := hgu
        obtain ⟨-, hk, h1, h2⟩ :
            LVal.nat (lt.size + rt.size + 1) = i ∧ k = .nat key ∧
              encT lt = encT l ∧ encT rt = encT r := by
          obtain ⟨e1, e2⟩ := List.cons.inj ho
          obtain ⟨e3, -⟩ := List.cons.inj e2
          obtain ⟨e5, e6⟩ := List.cons.inj (LVal.con.inj e3).2
          obtain ⟨e7, e8⟩ := List.cons.inj e6
          obtain ⟨e9, -⟩ := List.cons.inj e8
          exact ⟨e1, e5, e7, e9⟩
        subst hk
        have hlt : lt = l := encT_injective h1
        have hrt : rt = r := encT_injective h2
        subst hlt hrt
        have hfw' : ReprL exSig S F fw
            [ .own (.scalar fun v => LVal.nat v = .nat key)
            , .own (.data 1 [.nat lt.size, encT lt]), .own (.data 1 [.nat rt.size, encT rt]) ]
            L₁ := hfw
        obtain ⟨w₁, fw₁, La, Lb, rfl, rfl, h1, h2⟩ := hfw'.cons_inv
        obtain ⟨w₂, fw₂, Lc, Ld, rfl, rfl, h3, h4⟩ := h2.cons_inv
        obtain ⟨w₃, fw₃, Le, Lf, rfl, rfl, h5, h6⟩ := h4.cons_inv
        cases h6
        obtain ⟨v, rfl, hv, -⟩ := repr_scalar_inv h1
        obtain rfl : v = key := LVal.nat.inj hv
        cases fuel with
        | zero => simp [BTree.size] at hfuel
        | succ fuel =>
          simp only [BTree.size] at hfuel
          have hl := ihl (fuel := fuel) (by omega) h3
          have hr := ihr (fuel := fuel) (by omega) h5
          simp [readTree, hrd, hl, hr]
      | tag + 2, hc => simp [Sig.ctor, exSig] at hc

/-- The functional specification: apply `f` to every key on the left spine. -/
def spineMap (f : Nat → Nat) : BTree → BTree
  | .leaf => .leaf
  | .node k l r => .node (f k) (spineMap f l) r

/-- Descending the left spine and then ascending is `spineMap`, in any context. -/
theorem plug_descC (f : Nat → Nat) :
    ∀ (t : BTree) (C : BCtx), (descC t C).plug f .leaf = C.plug f (spineMap f t)
  | .leaf, _ => rfl
  | .node k l r, C => plug_descC f l (.nodeL k r C)

/-- **Witness 2, total correctness.** Start from any store holding a tree `t` (index `n`)
and a zipper `C` above it. Then `descend` followed by `ascend f` terminates; the first
run turns every `Node` cell of the left spine, in place, into a `NodeL` frame; the second
turns every frame back into a `Node`; the final store has exactly the cells and exactly the
words it started with; and the result reads back as `C` plugged with `t` whose left-spine
keys have been mapped by `f`. -/
theorem tree_zipper_fip_total (f : Nat → Nat) {S : PhysStore} {F : List Nat}
    {wt wz : PhysWord} {n : Nat} {root : LVal} {C : BCtx} {t : BTree}
    (h₀ : StoreTyped exSig S F [wt, wz] [.own (treeT n t), .own (zipT n root (encZ C))]) :
    ∃ (c₁ c₂ : Config) (ws : List PhysWord) (rs : List Nat) (w : PhysWord),
      FIPSteps (zipProg f) ⟨S, [wt, wz], descendBody⟩ c₁ ∧
      (∃ rs₁, c₁.code = .ret rs₁ ∧ lookupAll c₁.env rs₁ = some ws) ∧
      storeCells c₁.store = storeCells S ∧ storeWords c₁.store = storeWords S ∧
      FIPSteps (zipProg f) ⟨c₁.store, ws, ascendBody f⟩ c₂ ∧
      c₂.code = .ret rs ∧ lookupAll c₂.env rs = some [w] ∧
      readTree c₂.store (C.plug f (spineMap f t)).size w = some (C.plug f (spineMap f t)) ∧
      storeCells c₂.store = storeCells S ∧ storeWords c₂.store = storeWords S := by
  obtain ⟨body₀, hb₀, hbody₀⟩ := zipper_typed f 0 descendSig rfl
  obtain ⟨body₁, hb₁, hbody₁⟩ := zipper_typed f 1 (ascendSig f) rfl
  obtain rfl : descendBody = body₀ := by simpa [zipProg] using hb₀
  obtain rfl : ascendBody f = body₁ := by simpa [zipProg] using hb₁
  have hc₀ : CfgTyped exSig (zipFns f) (descendSig.post [.nat n, root, encZ C, encT t])
      ⟨S, [wt, wz], descendBody⟩ :=
    ⟨_, _, F, _, _, h₀, hbody₀ _ rfl ⟨n, root, C, t, rfl⟩, fun _ h => h⟩
  obtain ⟨c₁, rs₁, hrun₁, hret₁, hc₁, hcells₁, hwords₁⟩ :=
    fip_total (zipper_typed f) hc₀
  obtain ⟨ws, ss, F₁, hl₁, ⟨n', root', C', t', heq, rfl⟩, hst₁⟩ :=
    fip_result_typed hc₁ hret₁
  have heq' : [LVal.nat n, root, encZ C, encT t] =
      [.nat n', root', encZ C', encT t'] := heq
  simp only [List.cons.injEq, LVal.nat.injEq, and_true] at heq'
  obtain ⟨rfl, rfl, h3, h4⟩ := heq'
  obtain rfl := encZ_injective h3
  obtain rfl := encT_injective h4
  have hc₂ : CfgTyped exSig (zipFns f)
      ((ascendSig f).post [.nat 0, root, encZ (descC t C), encT .leaf,
        .nat (descC t C).depth])
      ⟨c₁.store, ws, ascendBody f⟩ :=
    ⟨_, _, F₁, _, _, hst₁,
      hbody₁ [.nat 0, root, encZ (descC t C), encT .leaf, .nat (descC t C).depth] rfl
        ⟨0, root, descC t C, .leaf, rfl, rfl⟩, fun _ h => h⟩
  obtain ⟨c₂, rs₂, hrun₂, hret₂, hc₂', hcells₂, hwords₂⟩ := fip_total (zipper_typed f) hc₂
  obtain ⟨ws₂, ss₂, F₂, hl₂, ⟨h'', root'', C'', t'', heq₂, rfl⟩, hst₂⟩ :=
    fip_result_typed hc₂' hret₂
  have heq₂' : [LVal.nat 0, root, encZ (descC t C), encT BTree.leaf,
      LVal.nat (descC t C).depth] =
      [.nat h'', root'', encZ C'', encT t'', .nat C''.depth] := heq₂
  simp only [List.cons.injEq, LVal.nat.injEq, and_true] at heq₂'
  obtain ⟨rfl, rfl, h5, h6, -⟩ := heq₂'
  obtain rfl := encZ_injective h5
  obtain rfl := encT_injective h6
  obtain ⟨L, hrep, -, -⟩ := hst₂
  obtain ⟨w, ws₃, La, Lb, rfl, rfl, hw, hnil⟩ :=
    ReprL.cons_inv (sg := exSig) hrep
  cases hnil
  have hread := readTree_of_repr (C.plug f (spineMap f t)) (fuel :=
    (C.plug f (spineMap f t)).size) (Nat.le_refl _) (by
      rw [← plug_descC f t C]; exact hw)
  refine ⟨c₁, c₂, ws, rs₂, w, hrun₁, ⟨rs₁, hret₁, hl₁⟩, hcells₁, hwords₁, hrun₂, hret₂, hl₂,
    hread, hcells₂.trans hcells₁, hwords₂.trans hwords₁⟩

/-- A concrete store: the tree `node 5 (node 3 (node 1 leaf leaf) leaf) leaf`, a left spine
of three 3-word cells at addresses 0, 1, 2. -/
def zipStore₀ : PhysStore :=
  ⟨[ .ctor 1 [.imm 5, .ptr 1, .imm 0], .ctor 1 [.imm 3, .ptr 2, .imm 0]
   , .ctor 1 [.imm 1, .imm 0, .imm 0] ]⟩

/-- Registers: the tree at address 0 and the empty zipper `Top`. -/
def zipCfg₀ : Config := ⟨zipStore₀, [.ptr 0, .imm 0], descendBody⟩

/-- **Witness 2, on a concrete store.** `descend` walks the three cells of the spine and
leaves, at the same three addresses, three `NodeL` frames chained by parent pointers:
address 0 holds `5, leaf, Top`, address 1 holds `3, leaf, @0`, address 2 holds `1, leaf, @1`.
`ascend (· + 100)` then rebuilds them, each in its own slot, as `Node 101 leaf leaf`,
`Node 103 @2 leaf`, `Node 105 @1 leaf`. Three cells and nine words throughout. -/
theorem zipper_concrete :
    (runFuel (zipProg (· + 100)) 100 zipCfg₀).code = .ret [3, 1] ∧
    (runFuel (zipProg (· + 100)) 100 zipCfg₀).store =
      ⟨[ .ctor 1 [.imm 5, .imm 0, .imm 0], .ctor 1 [.imm 3, .imm 0, .ptr 0]
       , .ctor 1 [.imm 1, .imm 0, .ptr 1] ]⟩ ∧
    lookupAll (runFuel (zipProg (· + 100)) 100 zipCfg₀).env [3, 1] = some [.imm 0, .ptr 2] ∧
    (runFuel (zipProg (· + 100)) 100
      ⟨(runFuel (zipProg (· + 100)) 100 zipCfg₀).store, [.imm 0, .ptr 2],
        ascendBody (· + 100)⟩).store =
      ⟨[ .ctor 1 [.imm 105, .ptr 1, .imm 0], .ctor 1 [.imm 103, .ptr 2, .imm 0]
       , .ctor 1 [.imm 101, .imm 0, .imm 0] ]⟩ ∧
    readTree (runFuel (zipProg (· + 100)) 100
      ⟨(runFuel (zipProg (· + 100)) 100 zipCfg₀).store, [.imm 0, .ptr 2],
        ascendBody (· + 100)⟩).store 4 (.ptr 0) =
      some (.node 105 (.node 103 (.node 101 .leaf .leaf) .leaf) .leaf) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Borrowing: reading a unique value without consuming it -/

/-- `peek xs`: read the head of a non-empty vector through a read-only match, end the
borrow, and return the vector itself, still uniquely owned, together with the head. -/
def peekBody : Expr :=
  .bmatch 0 fun
    | 1 => .unborrow (.ret [0, 1])
    | _ => .ret []

/-- `peek : Vec n (h :: tl) → Vec n (h :: tl) × {v // v = h}`. -/
def peekSig : FunSig where
  ghosts := 3
  pre := fun gw => ∃ n h tl, gw = [.nat n, .nat h, encL tl]
  params := fun gw => [.own (.data 0 [g gw 0, .con 1 [g gw 1, g gw 2]])]
  post := fun gw ss => ∃ n h tl, gw = [.nat n, .nat h, encL tl] ∧
    ss = [.own (vecT n (h :: tl)), .own (.scalar fun v => LVal.nat v = .nat h)]

theorem peek_typed : ProgTyped exSig [peekSig] [peekBody] := by
  intro fn sig hf
  cases fn with
  | succ fn => simp at hf
  | zero =>
    obtain rfl : peekSig = sig := by simpa using hf
    refine ⟨peekBody, rfl, ?_⟩
    rintro gw - ⟨n, h, tl, rfl⟩
    refine HasTy.bmatch (e := .own (vecT n (h :: tl))) (tn := 0)
      (idx := [.nat n, encL (h :: tl)]) rfl rfl rfl ?_
    intro tag c gw' hc _ hgu hout
    match tag, hc with
    | 0, hc =>
      obtain rfl : vecNil = c := by simpa [Sig.ctor, exSig] using hc
      simp [vecNil, encL] at hout
    | tag + 2, hc => simp [Sig.ctor, exSig] at hc
    | 1, hc =>
      obtain rfl : vecCons = c := by simpa [Sig.ctor, exSig] using hc
      obtain ⟨n', a, t, rfl⟩ := hgu
      obtain ⟨rfl, rfl, rfl⟩ : n' + 1 = n ∧ a = .nat h ∧ t = encL tl := by
        simpa [vecCons, g, encL] using hout
      refine HasTy.unborrow ?_
      exact HasTy.ret
        (ss := [ .own (vecT (n' + 1) (h :: tl)), .own (.scalar fun v => LVal.nat v = .nat h) ])
        (.move rfl (.scalar rfl (fun _ h => h) .nil)) ⟨_, h, tl, rfl, rfl⟩

theorem peek_callFree : CallFree peekBody := by
  refine .bmatch fun t => ?_
  match t with
  | 0 => exact .ret []
  | t + 2 => exact .ret []
  | 1 => exact .unborrow (.ret _)

/-- **Borrowing.** From any store holding a non-empty unique vector, `peek` terminates and
returns the head as an immediate and the vector itself, which still reads back in full: it
was inspected, not consumed. -/
theorem borrow_peek_fip {S : PhysStore} {F : List Nat} {wx : PhysWord} {n h : Nat}
    {tl : List Nat} (h₀ : StoreTyped exSig S F [wx] [.own (vecT n (h :: tl))]) :
    ∃ (c_f : Config) (rs : List Nat) (w : PhysWord),
      FIPSteps [peekBody] ⟨S, [wx], peekBody⟩ c_f ∧ c_f.code = .ret rs ∧
      lookupAll c_f.env rs = some [w, .imm h] ∧
      readList c_f.store (tl.length + 1) w = some (h :: tl) ∧
      storeCells c_f.store = storeCells S ∧ storeWords c_f.store = storeWords S := by
  obtain ⟨body, hb, hbody⟩ := peek_typed 0 peekSig rfl
  obtain rfl : peekBody = body := by simpa using hb
  have hc₀ : CfgTyped exSig [peekSig] (peekSig.post [.nat n, .nat h, encL tl])
      ⟨S, [wx], peekBody⟩ :=
    ⟨_, _, F, _, _, h₀, hbody _ rfl ⟨n, h, tl, rfl⟩, fun _ h => h⟩
  obtain ⟨c_f, rs, hrun, hrs⟩ := fip_terminates_callFree peek_typed _ peek_callFree S _ hc₀
  obtain ⟨h1, h2, hcf, -⟩ := fip_store_conservation peek_typed hc₀ hrun
  obtain ⟨ws, ss, F', L, hl, ⟨n', h', tl', heq, rfl⟩, hrep, -⟩ := fip_result hcf hrs
  simp only [List.cons.injEq, LVal.nat.injEq, and_true] at heq
  obtain ⟨rfl, rfl, h3⟩ := heq
  obtain rfl := encL_injective h3
  have hrep' : ReprL exSig c_f.store F' ws
      [.own (vecT n (h :: tl)), .own (.scalar fun v => LVal.nat v = .nat h)] L := hrep
  obtain ⟨w, ws₁, La, Lb, rfl, rfl, hw, hrest⟩ := hrep'.cons_inv
  obtain ⟨w₂, ws₂, Lc, Ld, rfl, rfl, hs, hnil⟩ := hrest.cons_inv
  cases hnil
  obtain ⟨v, rfl, hv, -⟩ := repr_scalar_inv hs
  obtain rfl : h = v := (LVal.nat.inj hv).symm
  exact ⟨c_f, rs, w, hrun, hrs, hl, readList_of_repr (h :: tl) hw, h1, h2⟩

/-! ## What the typing rules out -/

/-- Overwrite the head of the one-element vector in register `0`. -/
def aliasProg : Expr :=
  .dmatch 0 fun
    | 1 => .lit 99 (.reuse 2 0 1 [] [5, 4] (.ret [6]))
    | _ => .ret []

/-- One cell, and two registers that both point to it. -/
def aliasCfg : Config := ⟨⟨[.ctor 1 [.imm 7, .imm 0]]⟩, [.ptr 0, .ptr 0], aliasProg⟩

/-- **Aliasing breaks in-place reuse, on the real machine.** Run the overwrite through
register `0`. Register `1` is never mentioned by the program and still holds the same
pointer, yet the vector it reads has changed from `[7]` to `[99]`. No typing of this
configuration with both registers owned exists: `StoreTyped` demands distinct addresses. -/
theorem aliased_reuse_corrupts_machine :
    readList aliasCfg.store 1 (.ptr 0) = some [7] ∧
    (runFuel [] 3 aliasCfg).env[1]? = some (.ptr 0) ∧
    readList (runFuel [] 3 aliasCfg).store 1 (.ptr 0) = some [99] ∧
    ∀ (F : List Nat) (T₁ T₂ : Ty),
      ¬ StoreTyped exSig aliasCfg.store F aliasCfg.env [.own T₁, .own T₂] :=
  ⟨rfl, rfl, rfl, fun _ _ _ h =>
    storeTyped_disjoint (i := 0) (j := 1) h (by decide) rfl rfl rfl rfl rfl⟩

end DisplayedSelf.FIP.Examples
