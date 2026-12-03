/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.FIP.SkewRig

/-!
# Graded Indexed Descriptions (`DisplayedSelf.FIP.GIDesc`)

A constructor of an indexed inductive family is a telescope of fields. Each field carries a
grade. A field at grade `zero` is compile-time only: a type-level index, a Fordism equation
`idx = n + 1`, an ordering invariant `lo < key`. A field at any other grade is a runtime
payload and occupies one physical word, as does each recursive child.

`GIBranch I Γ` is such a telescope over index type `I`, in a context of previously bound
fields `Γ`. Later field types, recursive indices and the output index may depend on every
earlier field, runtime or erased. The *shape* cannot: there is no way to branch on a value,
so the number of physical words is a function of the code alone (`runtimeArity`).

An ornament `Orn₀` inserts `zero`-graded fields and refines indices, and nothing else. The
theorems of this module say that such an ornament is free at runtime:

* `Orn₀.runtimeArity_eq`: the physical width of every constructor is unchanged;
* `Orn₀.words_forget`: forgetting the ornament maps each value to one with the *same list of
  runtime words*, so the forgetful function is the identity on representations.

`ListG`/`VecG` and `TreeG`/`BoundedTreeG` are the two worked instances.
-/

namespace DisplayedSelf.FIP.GIDesc

open DisplayedSelf.FIP.SkewRig

universe u

/-- One constructor of a graded indexed family, as a telescope in context `Γ`. -/
inductive GIBranch (I : Type u) : Type u → Type (u + 1) where
  /-- End of the telescope: the index at which the constructor lands. -/
  | done {Γ : Type u} (out : Γ → I) : GIBranch I Γ
  /-- A field of type `A` at grade `q`, bound for the rest of the telescope. -/
  | field {Γ : Type u} (q : FIPGrade) (A : Γ → Type u)
      (rest : GIBranch I ((γ : Γ) × A γ)) : GIBranch I Γ
  /-- A recursive child at index `idx`. -/
  | recur {Γ : Type u} (idx : Γ → I) (rest : GIBranch I Γ) : GIBranch I Γ

/-- A graded indexed description: one closed telescope per constructor tag. -/
structure GIDesc (I : Type u) where
  branches : List (GIBranch I PUnit.{u + 1})

/-- Physical words occupied by a field at grade `q`. -/
def fieldWords (q : FIPGrade) : Nat := if q = .zero then 0 else 1

@[simp] theorem fieldWords_zero : fieldWords .zero = 0 := rfl

theorem fieldWords_of_ne_zero {q : FIPGrade} (h : q ≠ .zero) : fieldWords q = 1 := by
  simp [fieldWords, h]

namespace GIBranch

variable {I J : Type u}

/-- Physical width of the constructor cell: runtime payloads plus recursive children. -/
def runtimeArity : {Γ : Type u} → GIBranch I Γ → Nat
  | _, .done _ => 0
  | _, .field q _ rest => runtimeArity rest + fieldWords q
  | _, .recur _ rest => runtimeArity rest + 1

/-- Number of erased fields. -/
def ghostArity : {Γ : Type u} → GIBranch I Γ → Nat
  | _, .done _ => 0
  | _, .field q _ rest => ghostArity rest + (1 - fieldWords q)
  | _, .recur _ rest => ghostArity rest

/-- Number of recursive children. -/
def recArity : {Γ : Type u} → GIBranch I Γ → Nat
  | _, .done _ => 0
  | _, .field _ _ rest => recArity rest
  | _, .recur _ rest => recArity rest + 1

/-- A layer of the family: one value per field, one `X`-child per recursive position. -/
def Interp (X : I → Type u) : {Γ : Type u} → GIBranch I Γ → Γ → Type u
  | _, .done _, _ => PUnit
  | _, .field _ A rest, γ => (a : A γ) × Interp X rest ⟨γ, a⟩
  | _, .recur idx rest, γ => X (idx γ) × Interp X rest γ

/-- The index at which a layer lands. -/
def outIdx {X : I → Type u} : {Γ : Type u} → (b : GIBranch I Γ) → (γ : Γ) → Interp X b γ → I
  | _, .done out, γ, _ => out γ
  | _, .field _ _ rest, γ, l => outIdx rest ⟨γ, l.1⟩ l.2
  | _, .recur _ rest, γ, l => outIdx rest γ l.2

/-- Relabel indices along `f`. -/
def mapIdx (f : I → J) : {Γ : Type u} → GIBranch I Γ → GIBranch J Γ
  | _, .done out => .done fun γ => f (out γ)
  | _, .field q A rest => .field q A (mapIdx f rest)
  | _, .recur idx rest => .recur (fun γ => f (idx γ)) (mapIdx f rest)

@[simp] theorem runtimeArity_mapIdx (f : I → J) {Γ : Type u} (b : GIBranch I Γ) :
    runtimeArity (mapIdx f b) = runtimeArity b := by
  induction b with
  | done => rfl
  | field q A rest ih => simp [mapIdx, runtimeArity, ih]
  | recur idx rest ih => simp [mapIdx, runtimeArity, ih]

/-- The runtime words of a layer, with their static types forgotten. -/
inductive RWord (X : I → Type u) : Type (u + 1) where
  | payload (q : FIPGrade) (A : Type u) (a : A)
  | child (i : I) (x : X i)

/-- Relabel the index recorded with each child word. -/
def RWord.reindex {I' : Type u} (e : I' → I) {X : I → Type u} :
    RWord (fun i' => X (e i')) → RWord X
  | .payload q A a => .payload q A a
  | .child i' x => .child (e i') x

/-- The physical contents of a layer: erased fields contribute nothing. -/
def words {X : I → Type u} :
    {Γ : Type u} → (b : GIBranch I Γ) → (γ : Γ) → Interp X b γ → List (RWord X)
  | _, .done _, _, _ => []
  | _, .field q A rest, γ, l =>
      if q = .zero then words rest ⟨γ, l.1⟩ l.2
      else .payload q (A γ) l.1 :: words rest ⟨γ, l.1⟩ l.2
  | _, .recur idx rest, γ, l => .child (idx γ) l.1 :: words rest γ l.2

/-- Every value of a constructor occupies exactly `runtimeArity` words, whatever its erased
fields are. -/
theorem words_length {X : I → Type u} {Γ : Type u} (b : GIBranch I Γ) (γ : Γ)
    (l : Interp X b γ) : (words b γ l).length = runtimeArity b := by
  induction b with
  | done => rfl
  | field q A rest ih =>
    by_cases hq : q = .zero
    · simp [words, runtimeArity, hq, ih]
    · simp [words, runtimeArity, hq, fieldWords, ih]
  | recur idx rest ih => simp [words, runtimeArity, ih]

end GIBranch

open GIBranch

/-! ## Zero-graded ornaments -/

/-- `Orn₀ e π b' b`: the telescope `b'` is `b` with extra `zero`-graded fields inserted and
its indices refined along `e`. The context projection `π` forgets the inserted fields. -/
inductive Orn₀ {I' I : Type u} (e : I' → I) :
    {Γ' Γ : Type u} → (Γ' → Γ) → GIBranch I' Γ' → GIBranch I Γ → Type (u + 1) where
  | done {Γ' Γ : Type u} {π : Γ' → Γ} {out' : Γ' → I'} {out : Γ → I}
      (h : ∀ γ', e (out' γ') = out (π γ')) : Orn₀ e π (.done out') (.done out)
  /-- Keep a field of the base telescope, at the same grade and type. -/
  | keep {Γ' Γ : Type u} {π : Γ' → Γ} (q : FIPGrade) (A : Γ → Type u)
      {rest' : GIBranch I' ((γ' : Γ') × A (π γ'))} {rest : GIBranch I ((γ : Γ) × A γ)}
      (t : Orn₀ e (fun p : (γ' : Γ') × A (π γ') => (⟨π p.1, p.2⟩ : (γ : Γ) × A γ)) rest' rest) :
      Orn₀ e π (.field q (fun γ' => A (π γ')) rest') (.field q A rest)
  /-- Keep a recursive child, at a refined index. -/
  | recur {Γ' Γ : Type u} {π : Γ' → Γ} {idx' : Γ' → I'} {idx : Γ → I}
      {rest' : GIBranch I' Γ'} {rest : GIBranch I Γ}
      (h : ∀ γ', e (idx' γ') = idx (π γ')) (t : Orn₀ e π rest' rest) :
      Orn₀ e π (.recur idx' rest') (.recur idx rest)
  /-- Insert a new erased field: an index, an equation, a refinement proof. -/
  | insert {Γ' Γ : Type u} {π : Γ' → Γ} (A' : Γ' → Type u)
      {rest' : GIBranch I' ((γ' : Γ') × A' γ')} {b : GIBranch I Γ}
      (t : Orn₀ e (fun p : (γ' : Γ') × A' γ' => π p.1) rest' b) :
      Orn₀ e π (.field .zero A' rest') b

namespace Orn₀

variable {I' I : Type u} {e : I' → I}

/-- An ornament by erased fields does not change the width of the constructor cell. -/
theorem runtimeArity_eq {Γ' Γ : Type u} {π : Γ' → Γ} {b' : GIBranch I' Γ'} {b : GIBranch I Γ}
    (t : Orn₀ e π b' b) : runtimeArity b' = runtimeArity b := by
  induction t with
  | done => rfl
  | keep q A t ih => simp [runtimeArity, ih]
  | recur h t ih => simp [runtimeArity, ih]
  | insert A' t ih => simp [runtimeArity, ih]

/-- Nor the number of recursive children. -/
theorem recArity_eq {Γ' Γ : Type u} {π : Γ' → Γ} {b' : GIBranch I' Γ'} {b : GIBranch I Γ}
    (t : Orn₀ e π b' b) : recArity b' = recArity b := by
  induction t with
  | done => rfl
  | keep q A t ih => simp [recArity, ih]
  | recur h t ih => simp [recArity, ih]
  | insert A' t ih => simp [recArity, ih]

/-- Only erased fields are added. -/
theorem ghostArity_le {Γ' Γ : Type u} {π : Γ' → Γ} {b' : GIBranch I' Γ'} {b : GIBranch I Γ}
    (t : Orn₀ e π b' b) : ghostArity b ≤ ghostArity b' := by
  induction t with
  | done => exact Nat.le_refl _
  | keep q A t ih => simp only [ghostArity]; omega
  | recur h t ih => simpa [ghostArity] using ih
  | insert A' t ih => simp only [ghostArity]; omega

/-- Forget the ornament: drop the inserted fields and coarsen the indices. -/
def forget (X : I → Type u) : {Γ' Γ : Type u} → {π : Γ' → Γ} → {b' : GIBranch I' Γ'} →
    {b : GIBranch I Γ} → Orn₀ e π b' b → (γ' : Γ') →
    Interp (fun i' => X (e i')) b' γ' → Interp X b (π γ')
  | _, _, _, _, _, .done _, _, _ => ⟨⟩
  | _, _, _, _, _, .keep _ _ t, γ', l => ⟨l.1, forget X t ⟨γ', l.1⟩ l.2⟩
  | _, _, _, _, _, .recur h t, γ', l => ⟨h γ' ▸ l.1, forget X t γ' l.2⟩
  | _, _, _, _, _, .insert _ t, γ', l => forget X t ⟨γ', l.1⟩ l.2

/-- Forgetting commutes with the output index. -/
theorem outIdx_forget (X : I → Type u) {Γ' Γ : Type u} {π : Γ' → Γ} {b' : GIBranch I' Γ'}
    {b : GIBranch I Γ} (t : Orn₀ e π b' b) (γ' : Γ') (l : Interp (fun i' => X (e i')) b' γ') :
    outIdx b (π γ') (forget X t γ' l) = e (outIdx b' γ' l) := by
  induction t with
  | done h => exact (h γ').symm
  | keep q A t ih => exact ih ⟨γ', l.1⟩ l.2
  | recur h t ih => exact ih γ' l.2
  | insert A' t ih => exact ih ⟨γ', l.1⟩ l.2

private theorem child_cast {X : I → Type u} {i j : I} (h : i = j) (x : X i) :
    RWord.child j (h ▸ x) = RWord.child i x := by
  subst h; rfl

/-- Zero-cost erasure. The runtime words of a forgotten value are the runtime words of the
original, with only the (erased) index labels on children coarsened: no word is added,
dropped, moved or rewritten. -/
theorem words_forget (X : I → Type u) {Γ' Γ : Type u} {π : Γ' → Γ} {b' : GIBranch I' Γ'}
    {b : GIBranch I Γ} (t : Orn₀ e π b' b) (γ' : Γ') (l : Interp (fun i' => X (e i')) b' γ') :
    words b (π γ') (forget X t γ' l) = (words b' γ' l).map (RWord.reindex e) := by
  induction t with
  | done h => rfl
  | keep q A t ih =>
    by_cases hq : q = .zero
    · simp only [words, forget, hq, ite_true]
      exact ih ⟨γ', l.1⟩ l.2
    · simp only [words, forget, hq, ite_false, List.map_cons, RWord.reindex]
      exact congrArg _ (ih ⟨γ', l.1⟩ l.2)
  | recur h t ih =>
    simp only [words, forget, List.map_cons, RWord.reindex]
    rw [child_cast (X := X) (h γ') l.1]
    exact congrArg _ (ih γ' l.2)
  | insert A' t ih =>
    simp only [words, forget, ite_true]
    exact ih ⟨γ', l.1⟩ l.2

end Orn₀

/-- An ornament of descriptions: constructor by constructor, in the same tag order. -/
inductive DescOrn₀ {I' I : Type u} (e : I' → I) :
    List (GIBranch I' PUnit.{u + 1}) → List (GIBranch I PUnit.{u + 1}) → Type (u + 1) where
  | nil : DescOrn₀ e [] []
  | cons {b' : GIBranch I' PUnit.{u + 1}} {b : GIBranch I PUnit.{u + 1}}
      {bs' : List (GIBranch I' PUnit.{u + 1})} {bs : List (GIBranch I PUnit.{u + 1})}
      (t : Orn₀ e (fun γ => γ) b' b) (ts : DescOrn₀ e bs' bs) : DescOrn₀ e (b' :: bs') (b :: bs)

/-- The per-constructor physical widths of a description, in tag order. -/
def GIDesc.arities {I : Type u} (D : GIDesc I) : List Nat := D.branches.map runtimeArity

theorem DescOrn₀.map_runtimeArity {I' I : Type u} {e : I' → I}
    {bs' : List (GIBranch I' PUnit.{u + 1})} {bs : List (GIBranch I PUnit.{u + 1})}
    (t : DescOrn₀ e bs' bs) : bs'.map runtimeArity = bs.map runtimeArity := by
  induction t with
  | nil => rfl
  | cons t ts ih => simp [List.map_cons, t.runtimeArity_eq, ih]

/-- **Zero-cost index width invariance.** A description and any ornament of it by erased
indices, equations and refinement proofs have the same physical width at every tag. -/
theorem orn₀_arity_invariance {I' I : Type u} {e : I' → I} {D' : GIDesc I'} {D : GIDesc I}
    (t : DescOrn₀ e D'.branches D.branches) : D'.arities = D.arities :=
  t.map_runtimeArity

/-! ## Lists and length-indexed vectors -/

/-- Lists: `Nil` and `Cons (head : A) (tail)`. -/
def ListG (A : Type) : GIDesc Unit where
  branches :=
    [ .done fun _ => ()
    , .field .uniq (fun _ => A) (.recur (fun _ => ()) (.done fun _ => ())) ]

/-- Vectors indexed by length, in Fordism form. `VNil` carries an erased index `idx` and an
erased proof `idx = 0`. `VCons` carries erased `idx`, erased `n`, an erased proof
`idx = n + 1`, then the head and the tail at index `n`. -/
def VecG (A : Type) : GIDesc Nat where
  branches :=
    [ .field .zero (fun _ => Nat) <|
        .field .zero (fun γ => PLift (γ.2 = 0)) <|
          .done fun γ => γ.1.2
    , .field .zero (fun _ => Nat) <|
        .field .zero (fun _ => Nat) <|
          .field .zero (fun γ => PLift (γ.1.2 = γ.2 + 1)) <|
            .field .uniq (fun _ => A) <|
              .recur (fun γ => γ.1.1.2) <|
                .done fun γ => γ.1.1.1.2 ]

/-- `VecG A` is `ListG A` ornamented by a length index and its defining equations. -/
def vecOrn (A : Type) : DescOrn₀ (fun _ : Nat => ()) (VecG A).branches (ListG A).branches :=
  .cons (.insert _ (.insert _ (.done fun _ => rfl))) <|
  .cons (.insert _ (.insert _ (.insert _ (.keep .uniq (fun _ => A)
      (.recur (fun _ => rfl) (.done fun _ => rfl)))))) <|
  .nil

/-- `Nil` is an immediate (0 words) and `Cons` a 2-word cell. -/
theorem listG_arities (A : Type) : (ListG A).arities = [0, 2] := rfl

/-- `VNil` and `VCons` have exactly the widths of `Nil` and `Cons`: the length index and
its two equations occupy no words. -/
theorem vecG_arities (A : Type) : (VecG A).arities = [0, 2] := rfl

theorem vecG_arities_eq_listG (A : Type) : (VecG A).arities = (ListG A).arities :=
  orn₀_arity_invariance (vecOrn A)

/-- `VCons` binds three erased fields; `Cons` binds none. -/
theorem vecG_ghostArities (A : Type) :
    (VecG A).branches.map ghostArity = [2, 3] ∧ (ListG A).branches.map ghostArity = [0, 0] :=
  ⟨rfl, rfl⟩

/-! ## Binary trees and bounded search trees -/

/-- Binary trees: `Leaf` and `Node (key : A) (left) (right)`. -/
def TreeG (A : Type) : GIDesc Unit where
  branches :=
    [ .done fun _ => ()
    , .field .uniq (fun _ => A) <|
        .recur (fun _ => ()) <| .recur (fun _ => ()) <| .done fun _ => () ]

/-- Search trees over `Nat` keys, indexed by an open interval `(lo, hi)`. `BSTNode` carries
the erased bounds, the runtime key, erased proofs `lo < key` and `key < hi` that mention the
runtime key, and children at the two sub-intervals. -/
def BoundedTreeG : GIDesc (Nat × Nat) where
  branches :=
    [ .field .zero (fun _ => Nat × Nat) <| .done fun γ => γ.2
    , .field .zero (fun _ => Nat) <|
        .field .zero (fun _ => Nat) <|
          .field .uniq (fun _ => Nat) <|
            .field .zero (fun γ => PLift (γ.1.1.2 < γ.2)) <|
              .field .zero (fun γ => PLift (γ.1.2 < γ.1.1.2)) <|
                .recur (fun γ => (γ.1.1.1.1.2, γ.1.1.2)) <|
                  .recur (fun γ => (γ.1.1.2, γ.1.1.1.2)) <|
                    .done fun γ => (γ.1.1.1.1.2, γ.1.1.1.2) ]

/-- `BoundedTreeG` is `TreeG Nat` ornamented by bounds and ordering proofs. -/
def boundedTreeOrn :
    DescOrn₀ (fun _ : Nat × Nat => ()) BoundedTreeG.branches (TreeG Nat).branches :=
  .cons (.insert _ (.done fun _ => rfl)) <|
  .cons (.insert _ (.insert _ (.keep .uniq (fun _ => Nat) (.insert _ (.insert _
      (.recur (fun _ => rfl) (.recur (fun _ => rfl) (.done fun _ => rfl)))))))) <|
  .nil

/-- `Leaf` is an immediate and `Node` a 3-word cell. -/
theorem treeG_arities (A : Type) : (TreeG A).arities = [0, 3] := rfl

/-- `BSTNode` is a 3-word cell: two bounds and two ordering proofs cost nothing. -/
theorem boundedTreeG_arities : BoundedTreeG.arities = [0, 3] := rfl

theorem boundedTreeG_arities_eq_treeG : BoundedTreeG.arities = (TreeG Nat).arities :=
  orn₀_arity_invariance boundedTreeOrn

end DisplayedSelf.FIP.GIDesc
