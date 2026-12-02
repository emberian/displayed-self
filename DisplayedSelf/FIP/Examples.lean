/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.FIP.CreditStore
import DisplayedSelf.FIP.DerivativeFIP

/-!
# Two Verified Zero-Allocation Programs (`DisplayedSelf.FIP.Examples`)

One signature, three data types, each indexed both by a size and by its logical contents:

* vectors `Vec n xs`, with `VCons` carrying the erased Fordism equation `idx = n + 1`;
* binary trees `Tree n t`, with `Node` carrying the erased equation `idx = a + b + 1`;
* tree zippers `Zip h root z`, whose frames `NodeL`/`NodeR` are the derivative of `Node`.

Every erased field costs nothing: the constructor cells have the widths computed from the
graded descriptions of `GIDesc` and from their derivative (`sig_arities`).

**Witness 1, `vrev`.** Tail-recursive reversal `Vec m xs → Vec k acc → Vec (m + k)
(reverse xs ++ acc)`. Each `VCons` cell of the input is freed by a destructive match and
overwritten, at the same address, by the `VCons` cell of the accumulator.

**Witness 2, `zipEdit`.** Descend into the left child of a `Node`, update the key at the
focus, and ascend. The `Node` cell is overwritten in place by its zipper frame `NodeL`, a
value of a different type; on the way up the frame is overwritten in place by `Node`.

For each program: it is well-typed in the calculus of `CreditStore`; hence every execution
from a well-typed store conserves cells and words and never gets stuck; and any result
decodes, by reading the final store, to the value the specification names. A concrete run
of each shows the addresses.
-/

namespace DisplayedSelf.FIP.Examples

open DisplayedSelf.FIP.SkewRig
open DisplayedSelf.FIP.CreditStore
open DisplayedSelf.FIP.CreditStore.PhysStore
open DisplayedSelf.FIP.GIDesc
open DisplayedSelf.FIP.DerivativeFIP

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
`idx = a + b + 1`, and the logical key and subtrees. Stored: key, left, right. Three words. -/
def treeNode : CtorSig where
  ghosts := 6
  guard := fun gw => ∃ a b k l r, gw = [.nat (a + b + 1), .nat a, .nat b, k, l, r]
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

/-- A frame of the tree zipper is exactly as wide as a `Node`: an instance of the general
frame theorem. -/
theorem zipNodeL_arity_eq_node : zipNodeL.arity = treeNode.arity ∧ zipNodeR.arity = treeNode.arity :=
  ⟨rfl, rfl⟩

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
          (.move rfl (.move rfl .nil)) ?_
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
    ⟨_, F, _, _, h₀, hbody _ rfl ⟨m, k, xs, acc, rfl⟩, fun _ h => h⟩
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

/-! ## Witness 2: descend, edit at the focus, ascend, through the derivative zipper -/

def fOp (f : Nat → Nat) : List LVal → LVal
  | [.nat n] => .nat (f n)
  | _ => .unit

def addSucc : List LVal → LVal
  | [.nat x, .nat y] => .nat (x + y + 1)
  | _ => .unit

/-- `zipEdit f t z`: `t` is a `Node` whose left child is a `Node`, and `z` is the zipper
above `t`. Registers: `0 = t`, `1 = z`.

* `dmatch 0` frees the root cell: `2` its credit, `3` key, `4` left, `5` right.
* `reuse 2` writes the frame `NodeL key right z` into that slot (register `6`): the cell
  that was a `Tree` is now a `Zip`. The focus is register `4`.
* `dmatch 4` frees the focus cell (`7` credit, `8` key, `9`, `10` children); `prim` computes
  the new key (`11`); `reuse 7` rebuilds the focus in its own slot (`12`).
* `dmatch 6` frees the frame (`13` credit, `14` key, `15` right, `16` parent zipper);
  `reuse 13` writes `Node key focus right` back into the root's slot (`17`).

The branches for `Leaf`, `Top` and `NodeR` are unreachable, and the typing derivation
discharges them from the indices alone. -/
def zipEditBody (f : Nat → Nat) : Expr :=
  .dmatch 0 fun
    | 1 =>
      .reuse 2 2 1 [.var 7, .var 8, .var 1, .var 9, .var 11, .var 2] [3, 5, 1] <|
      .dmatch 4 fun
        | 1 =>
          .prim f 8 <|
          .reuse 7 1 1
            [.var 12, .var 13, .var 14, .op (fOp f) (.var 15), .var 16, .var 17] [11, 9, 10] <|
          .dmatch 6 fun
            | 1 =>
              .reuse 13 1 1
                [ .op addSucc (.tcons (.var 18) (.var 19)), .var 18, .var 19, .var 21
                , .roll 1 (.cvar 7)
                    (.tcons (.op (fOp f) (.var 15)) (.tcons (.var 16) (.var 17)))
                , .var 22 ]
                [14, 12, 15] <|
              .ret [17, 16]
            | _ => .ret []
        | _ => .ret []
    | _ => .ret []

/-- `zipEdit f : Tree n (node key (node k' ll lr) r) → Zip n root Z →
Tree n (node key (node (f k') ll lr) r) × Zip n root Z`. -/
def zipEditSig (f : Nat → Nat) : FunSig where
  ghosts := 6
  pre := fun gw => ∃ n root Z key k' ll lr r,
    gw = [.nat n, root, Z, .nat key, encT (.node k' ll lr), encT r]
  params := fun gw =>
    [ .own (.data 1 [g gw 0, .con 1 [g gw 3, g gw 4, g gw 5]])
    , .own (.data 2 [g gw 0, g gw 1, g gw 2]) ]
  post := fun gw ss => ∃ n root Z key k' ll lr r,
    gw = [.nat n, root, Z, .nat key, encT (.node k' ll lr), encT r] ∧
    ss = [.own (treeT n (.node key (.node (f k') ll lr) r)), .own (zipT n root Z)]

/-- `zipEdit` is well-typed: a `Node` cell is retyped in place as a `NodeL` frame and back,
the size equations are carried by erased arithmetic, and the three impossible branches are
refuted by the indices. -/
theorem zipEdit_typed (f : Nat → Nat) : ProgTyped exSig [zipEditSig f] [zipEditBody f] := by
  intro fn sig hf
  cases fn with
  | succ fn => simp at hf
  | zero =>
    obtain rfl : zipEditSig f = sig := by simpa using hf
    refine ⟨zipEditBody f, rfl, ?_⟩
    rintro gw - ⟨n, root, Z, key, k', ll, lr, r, rfl⟩
    refine HasTy.dmatch
      (e := .own (.data 1 [.nat n, .con 1 [.nat key, encT (.node k' ll lr), encT r]]))
      (tn := 1) (idx := [.nat n, .con 1 [.nat key, encT (.node k' ll lr), encT r]])
      (noBor_of_all rfl) rfl rfl rfl ?_
    intro tag c gw₁ hc _ hgu hout
    match tag, hc with
    | 0, hc =>
      obtain rfl : treeLeaf = c := by simpa [Sig.ctor, exSig] using hc
      simp [treeLeaf, encT] at hout
    | tag + 2, hc => simp [Sig.ctor, exSig] at hc
    | 1, hc =>
      obtain rfl : treeNode = c := by simpa [Sig.ctor, exSig] using hc
      obtain ⟨a, b, k, l, r₁, rfl⟩ := hgu
      obtain ⟨rfl, rfl, rfl, rfl⟩ :
          a + b + 1 = n ∧ k = .nat key ∧ l = encT (.node k' ll lr) ∧ r₁ = encT r := by
        simpa [treeNode, g] using hout
      refine HasTy.reuse (c := zipNodeL) (m := 2) (noBor_of_all rfl) rfl rfl rfl rfl
        ⟨a, b, root, .nat key, encT r, Z, rfl⟩
        (.scalar rfl (fun _ h => h) (.move rfl (.move rfl .nil))) ?_
      refine HasTy.dmatch (e := .own (.data 1 [.nat a, encT (.node k' ll lr)])) (tn := 1)
        (idx := [.nat a, encT (.node k' ll lr)]) (noBor_of_all rfl) rfl rfl rfl ?_
      intro tag c gw₂ hc _ hgu hout
      match tag, hc with
      | 0, hc =>
        obtain rfl : treeLeaf = c := by simpa [Sig.ctor, exSig] using hc
        simp [treeLeaf, encT] at hout
      | tag + 2, hc => simp [Sig.ctor, exSig] at hc
      | 1, hc =>
        obtain rfl : treeNode = c := by simpa [Sig.ctor, exSig] using hc
        obtain ⟨a₂, b₂, k₂, l₂, r₂, rfl⟩ := hgu
        obtain ⟨rfl, rfl, rfl, rfl⟩ :
            a₂ + b₂ + 1 = a ∧ k₂ = .nat k' ∧ l₂ = encT ll ∧ r₂ = encT lr := by
          simpa [treeNode, g, encT] using hout
        show HasTy exSig [zipEditSig f] _
          [ .dead, .dead, .dead, .own (.scalar fun v => LVal.nat v = .nat key), .dead, .dead
          , .own (.data 2 [.nat (a₂ + b₂ + 1), root, .con 1 [.nat key, encT r, Z, .nat b]])
          , .own (.credit 3), .own (.scalar fun v => LVal.nat v = .nat k')
          , .own (.data 1 [.nat a₂, encT ll]), .own (.data 1 [.nat b₂, encT lr]) ] _ _
        refine HasTy.prim (P := fun v => LVal.nat v = .nat k')
          (P' := fun v => LVal.nat v = .nat (f k')) rfl
          (fun v hv => by obtain rfl : v = k' := LVal.nat.inj hv; rfl) ?_
        refine HasTy.reuse (c := treeNode) (m := 2) (noBor_of_all rfl) rfl rfl rfl rfl
          ⟨a₂, b₂, .nat (f k'), encT ll, encT lr, rfl⟩
          (.scalar rfl (fun _ h => h) (.move rfl (.move rfl .nil))) ?_
        refine HasTy.dmatch
          (e := .own (.data 2
            [.nat (a₂ + b₂ + 1), root, .con 1 [.nat key, encT r, Z, .nat b]]))
          (tn := 2)
          (idx := [.nat (a₂ + b₂ + 1), root, .con 1 [.nat key, encT r, Z, .nat b]])
          (noBor_of_all rfl) rfl rfl rfl ?_
        intro tag c gw₃ hc _ hgu hout
        match tag, hc with
        | 0, hc =>
          obtain rfl : zipTop = c := by simpa [Sig.ctor, exSig] using hc
          simp [zipTop] at hout
        | 2, hc =>
          obtain rfl : zipNodeR = c := by simpa [Sig.ctor, exSig] using hc
          simp [zipNodeR] at hout
        | tag + 3, hc => simp [Sig.ctor, exSig] at hc
        | 1, hc =>
          obtain rfl : zipNodeL = c := by simpa [Sig.ctor, exSig] using hc
          obtain ⟨a₃, b₃, root₃, k₃, r₃, up, rfl⟩ := hgu
          obtain ⟨rfl, h2, rfl, rfl, h5, h6⟩ :
              a₃ = a₂ + b₂ + 1 ∧ root₃ = root ∧ k₃ = .nat key ∧ r₃ = encT r ∧ up = Z ∧
                b₃ = b := by
            simpa [zipNodeL, g] using hout
          obtain rfl := h2.symm
          obtain rfl := h5.symm
          obtain rfl := h6.symm
          show HasTy exSig [zipEditSig f] _
            [ .dead, .dead, .dead, .own (.scalar fun v => LVal.nat v = .nat key), .dead, .dead
            , .dead, .dead, .own (.scalar fun v => LVal.nat v = .nat k'), .dead, .dead
            , .own (.scalar fun v => LVal.nat v = .nat (f k'))
            , .own (.data 1 [.nat (a₂ + b₂ + 1), .con 1 [.nat (f k'), encT ll, encT lr]])
            , .own (.credit 3), .own (.scalar fun v => LVal.nat v = .nat key)
            , .own (.data 1 [.nat b, encT r])
            , .own (.data 2 [.nat (a₂ + b₂ + 1 + b + 1), root, Z]) ] _ _
          refine HasTy.reuse (c := treeNode) (m := 2) (noBor_of_all rfl) rfl rfl rfl rfl
            ⟨a₂ + b₂ + 1, b, .nat key, .con 1 [.nat (f k'), encT ll, encT lr], encT r, rfl⟩
            (.scalar rfl (fun _ h => h) (.move rfl (.move rfl .nil))) ?_
          exact HasTy.ret
            (ss := [ .own (treeT (a₂ + b₂ + 1 + b + 1) (.node key (.node (f k') ll lr) r))
                   , .own (zipT (a₂ + b₂ + 1 + b + 1) root Z) ])
            (.move rfl (.move rfl .nil)) ⟨_, root, Z, key, k', ll, lr, r, rfl, rfl⟩

def BTree.size : BTree → Nat
  | .leaf => 0
  | .node _ l r => l.size + r.size + 1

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

/-- A word typed at `Tree n t` reads back as `t`. -/
theorem readTree_of_repr {S : PhysStore} {F : List Nat} : ∀ (t : BTree) {fuel : Nat}
    {w : PhysWord} {n : Nat} {L : List Nat}, t.size ≤ fuel →
    ReprL exSig S F [w] [.own (treeT n t)] L → readTree S fuel w = some t
  | .leaf, fuel, w, n, L, _, h => by
    rcases repr_data_inv h with ⟨tag, c, gw, rfl, _⟩ |
      ⟨ℓ, tag, fw, c, gw, L₁, rfl, hrd, hc, hf, hg, hgu, ho, hfw, rfl⟩
    · cases fuel <;> rfl
    · match tag, hc with
      | 0, hc =>
        obtain rfl : treeLeaf = c := by simpa [Sig.ctor, exSig] using hc
        exact absurd rfl hf
      | 1, hc =>
        obtain rfl : treeNode = c := by simpa [Sig.ctor, exSig] using hc
        obtain ⟨a, b, k, l, r, rfl⟩ := hgu
        simp [treeNode, g, encT] at ho
      | tag + 2, hc => simp [Sig.ctor, exSig] at hc
  | .node key l r, fuel, w, n, L, hfuel, hrep => by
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
        obtain ⟨a, b, k, l', r', rfl⟩ := hgu
        obtain ⟨-, rfl, rfl, rfl⟩ :
            a + b + 1 = n ∧ k = .nat key ∧ l' = encT l ∧ r' = encT r := by
          simpa [treeNode, g, encT] using ho
        have hfw' : ReprL exSig S F fw
            [.own (.scalar fun v => LVal.nat v = .nat key), .own (treeT a l), .own (treeT b r)]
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
          have hl := readTree_of_repr l (fuel := fuel) (by omega) h3
          have hr := readTree_of_repr r (fuel := fuel) (by omega) h5
          simp [readTree, hrd, hl, hr]
      | tag + 2, hc => simp [Sig.ctor, exSig] at hc

theorem zipEdit_callFree (f : Nat → Nat) : CallFree (zipEditBody f) := by
  refine .dmatch fun t => ?_
  match t with
  | 0 => exact .ret []
  | t + 2 => exact .ret []
  | 1 =>
    refine .reuse (.dmatch fun t => ?_)
    match t with
    | 0 => exact .ret []
    | t + 2 => exact .ret []
    | 1 =>
      refine .prim (.reuse (.dmatch fun t => ?_))
      match t with
      | 0 => exact .ret []
      | t + 2 => exact .ret []
      | 1 => exact .reuse (.ret _)

/-- **Witness 2.** Take any store and any two registers typed as a tree
`node key (node k' ll lr) r` of size index `n` and a zipper above it. Then `zipEdit f`
runs to completion. The first returned register reads back as
`node key (node (f k') ll lr) r`; the second is the parent zipper, at its original type; and
the store has exactly the cells and exactly the words it started with. On the way, the
root's cell was a `Tree`, then a `Zip` frame, then a `Tree` again. -/
theorem tree_zipper_fip (f : Nat → Nat) {S : PhysStore} {F : List Nat} {wt wz : PhysWord}
    {n : Nat} {root Z : LVal} {key k' : Nat} {ll lr r : BTree}
    (h₀ : StoreTyped exSig S F [wt, wz]
      [.own (treeT n (.node key (.node k' ll lr) r)), .own (zipT n root Z)]) :
    ∃ (c_f : Config) (rs : List Nat) (w wz' : PhysWord) (F' Lz : List Nat),
      FIPSteps [zipEditBody f] ⟨S, [wt, wz], zipEditBody f⟩ c_f ∧
      c_f.code = .ret rs ∧
      lookupAll c_f.env rs = some [w, wz'] ∧
      readTree c_f.store (BTree.node key (.node (f k') ll lr) r).size w =
        some (.node key (.node (f k') ll lr) r) ∧
      ReprL exSig c_f.store F' [wz'] [.own (zipT n root Z)] Lz ∧
      storeCells c_f.store = storeCells S ∧ storeWords c_f.store = storeWords S := by
  obtain ⟨body, hb, hbody⟩ := zipEdit_typed f 0 (zipEditSig f) rfl
  obtain rfl : zipEditBody f = body := by simpa using hb
  have hc₀ : CfgTyped exSig [zipEditSig f]
      ((zipEditSig f).post [.nat n, root, Z, .nat key, encT (.node k' ll lr), encT r])
      ⟨S, [wt, wz], zipEditBody f⟩ :=
    ⟨_, F, _, _, h₀, hbody _ rfl ⟨n, root, Z, key, k', ll, lr, r, rfl⟩, fun _ h => h⟩
  obtain ⟨c_f, rs, hrun, hrs⟩ :=
    fip_terminates_callFree (zipEdit_typed f) _ (zipEdit_callFree f) S _ hc₀
  obtain ⟨h1, h2, hcf, -⟩ := fip_store_conservation (zipEdit_typed f) hc₀ hrun
  obtain ⟨ws, ss, F', L, hl, ⟨n', root', Z', key', k'', ll', lr', r', heq, rfl⟩, hrep, -⟩ :=
    fip_result hcf hrs
  simp only [List.cons.injEq, LVal.nat.injEq, and_true] at heq
  obtain ⟨rfl, rfl, rfl, rfl, h5, h6⟩ := heq
  obtain ⟨rfl, rfl, rfl⟩ : k' = k'' ∧ ll = ll' ∧ lr = lr' := by
    simpa using encT_injective h5
  obtain rfl := encT_injective h6
  have hrep' : ReprL exSig c_f.store F' ws
      [.own (treeT n (.node key (.node (f k') ll lr) r)), .own (zipT n root Z)] L := hrep
  obtain ⟨w, ws₁, La, Lb, rfl, rfl, hw, hrest⟩ := hrep'.cons_inv
  obtain ⟨wz', ws₂, Lc, Ld, rfl, rfl, hz, hnil⟩ := hrest.cons_inv
  cases hnil
  exact ⟨c_f, rs, w, wz', F', Lc, hrun, hrs, hl,
    readTree_of_repr _ (Nat.le_refl _) hw, hz, h1, h2⟩

/-- Roundtrip: descending and ascending with no edit returns the tree that went in, in the
cells it went in with. -/
theorem tree_zipper_roundtrip {S : PhysStore} {F : List Nat} {wt wz : PhysWord}
    {n : Nat} {root Z : LVal} {key k' : Nat} {ll lr r : BTree}
    (h₀ : StoreTyped exSig S F [wt, wz]
      [.own (treeT n (.node key (.node k' ll lr) r)), .own (zipT n root Z)]) :
    ∃ (c_f : Config) (rs : List Nat) (w wz' : PhysWord),
      FIPSteps [zipEditBody id] ⟨S, [wt, wz], zipEditBody id⟩ c_f ∧ c_f.code = .ret rs ∧
      lookupAll c_f.env rs = some [w, wz'] ∧
      readTree c_f.store (BTree.node key (.node k' ll lr) r).size w =
        some (.node key (.node k' ll lr) r) ∧
      storeCells c_f.store = storeCells S ∧ storeWords c_f.store = storeWords S := by
  obtain ⟨c_f, rs, w, wz', _, _, hrun, hrs, hl, hread, _, h1, h2⟩ := tree_zipper_fip id h₀
  exact ⟨c_f, rs, w, wz', hrun, hrs, hl, hread, h1, h2⟩

/-- A concrete store: the tree `node 5 (node 3 leaf leaf) leaf` at addresses 0 and 1, and
at address 2 a frame of the zipper above it. -/
def zipStore₀ : PhysStore :=
  ⟨[ .ctor 1 [.imm 5, .ptr 1, .imm 0], .ctor 1 [.imm 3, .imm 0, .imm 0]
   , .ctor 1 [.imm 9, .imm 0, .imm 0] ]⟩

def zipProg : List Expr := [zipEditBody (· + 100)]

def zipCfg₀ : Config := ⟨zipStore₀, [.ptr 0, .ptr 2], zipEditBody (· + 100)⟩

/-- **Witness 2, on the concrete store.**

* After two steps the root's cell, address 0, holds the frame `NodeL 5 leaf @2`: the left
  child pointer `@1` is gone and the parent pointer `@2` is in its place. Three words
  before, three words now.
* After five steps the focus, address 1, holds key `103`.
* After seven steps the machine has returned. Address 0 is `Node 5 @1 leaf` again; the
  result is `(@0, @2)`; the tree reads back as `node 5 (node 103 leaf leaf) leaf`; and the
  store has its original three cells and nine words. -/
theorem tree_zipper_concrete :
    (runFuel zipProg 2 zipCfg₀).store.read 0 = some (.ctor 1 [.imm 5, .imm 0, .ptr 2]) ∧
    (runFuel zipProg 5 zipCfg₀).store.read 1 = some (.ctor 1 [.imm 103, .imm 0, .imm 0]) ∧
    FIPSteps zipProg zipCfg₀ (runFuel zipProg 7 zipCfg₀) ∧
    (runFuel zipProg 7 zipCfg₀).code = .ret [17, 16] ∧
    (runFuel zipProg 7 zipCfg₀).store =
      ⟨[ .ctor 1 [.imm 5, .ptr 1, .imm 0], .ctor 1 [.imm 103, .imm 0, .imm 0]
       , .ctor 1 [.imm 9, .imm 0, .imm 0] ]⟩ ∧
    lookupAll (runFuel zipProg 7 zipCfg₀).env [17, 16] = some [.ptr 0, .ptr 2] ∧
    readTree (runFuel zipProg 7 zipCfg₀).store 2 (.ptr 0) =
      some (.node 5 (.node 103 .leaf .leaf) .leaf) ∧
    storeCells (runFuel zipProg 7 zipCfg₀).store = storeCells zipStore₀ ∧
    storeWords (runFuel zipProg 7 zipCfg₀).store = storeWords zipStore₀ :=
  ⟨rfl, rfl, runFuel_steps _ _ _, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
    ⟨_, F, _, _, h₀, hbody _ rfl ⟨n, h, tl, rfl⟩, fun _ h => h⟩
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
