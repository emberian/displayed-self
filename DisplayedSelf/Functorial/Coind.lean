/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Functorial.Dilemma

/-!
# M-types from coherent approximations

Following the internal limit described in §4.1 of Abbott, Altenkirch and Ghani,
*Containers: Constructing Strictly Positive Types*, a possibly infinite tree is determined by
its truncations at every finite depth. Its root is visible at depth one. Coherence
identifies this root at every greater depth, so each position determines a subtree.
-/

namespace DisplayedSelf.Functorial.Coind

open DisplayedSelf.Functorial.Desc
open DisplayedSelf.Functorial.Dilemma

universe u v

/-- A tree observed to a given depth. Depth zero records no observations. -/
def MApprox (S : Type) (P : S → Type) : Nat → Type
  | 0 => PUnit
  | n + 1 => (s : S) × (P s → MApprox S P n)

variable {S : Type} {P : S → Type}

def mTrunc : (n : Nat) → MApprox S P (n + 1) → MApprox S P n
  | 0, _ => ⟨⟩
  | n + 1, ⟨s, k⟩ => ⟨s, fun p => mTrunc n (k p)⟩

/-- The limit of the sequence of depth truncations. -/
def M (S : Type) (P : S → Type) : Type :=
  { a : (n : Nat) → MApprox S P n // ∀ n, mTrunc n (a (n + 1)) = a n }

abbrev Nu (D : Desc) : Type := M (Shape D) (Pos D)

namespace M

def root (t : M S P) : S := (t.val 1).1

private theorem root_eq (t : M S P) : ∀ n, (t.val (n + 1)).1 = root t
  | 0 => rfl
  | n + 1 => (congrArg Sigma.fst (t.property (n + 1))).trans (root_eq t n)

/-- Read the children of a layer after identifying its shape with the root. -/
private def childrenAt {A : Type} (l : (s : S) × (P s → A)) {s : S}
    (h : l.1 = s) (p : P s) : A :=
  l.2 (h.symm ▸ p)

private theorem childrenAt_congr {A : Type} {l r : (s : S) × (P s → A)}
    (e : l = r) {s : S} (h : l.1 = s) (p : P s) :
    childrenAt l h p = childrenAt r ((congrArg Sigma.fst e).symm.trans h) p := by
  cases e
  rfl

def child (t : M S P) (p : P (root t)) : M S P :=
  ⟨fun n => childrenAt (t.val (n + 1)) (root_eq t n) p,
   fun n => childrenAt_congr (t.property (n + 1)) (root_eq t (n + 1)) p⟩

def node (s : S) (k : P s → M S P) : M S P :=
  ⟨fun | 0 => ⟨⟩ | n + 1 => ⟨s, fun p => (k p).val n⟩,
   fun | 0 => rfl | n + 1 => congrArg (Sigma.mk s) (funext fun p => (k p).property n)⟩

theorem child_node (s : S) (k : P s → M S P) (p : P s) :
    child (node s k) p = k p := rfl

private theorem layer_eta {A : Type} (l : (s : S) × (P s → A)) {s : S} (h : l.1 = s) :
    Sigma.mk s (childrenAt l h) = l := by cases h; rfl

theorem node_root_child (t : M S P) : node (root t) (child t) = t := by
  apply Subtype.ext
  funext n
  cases n with
  | zero => rfl
  | succ n => exact layer_eta (t.val (n + 1)) (root_eq t n)

end M

def Nu.out (D : Desc) (t : Nu D) : Interp D (Nu D) :=
  fill D (M.root t) (M.child t)

def Nu.mk (D : Desc) (l : Interp D (Nu D)) : Nu D :=
  M.node (shapeOf D l) (posVal D l)

theorem Nu.out_mk (D : Desc) (l : Interp D (Nu D)) : Nu.out D (Nu.mk D l) = l :=
  fill_shapeOf_posVal D l

private theorem mk_fill_node (D : Desc) (s : Shape D) (k : Pos D s → Nu D) :
    Nu.mk D (fill D s k) = M.node s k :=
  congrArg (fun (l : (s : Shape D) × (Pos D s → Nu D)) => M.node l.1 l.2)
    (packContainer_fill D s k)

theorem Nu.mk_out (D : Desc) (t : Nu D) : Nu.mk D (Nu.out D t) = t :=
  (mk_fill_node D _ _).trans (M.node_root_child t)

def nu_lambek_iso (D : Desc) : Equiv (Nu D) (Interp D (Nu D)) :=
  ⟨Nu.out D, Nu.mk D, Nu.mk_out D, Nu.out_mk D⟩

section Coiteration

variable (D : Desc) {X : Type u} (coalg : X → Interp D X)

private def observe : (n : Nat) → X → MApprox (Shape D) (Pos D) n
  | 0, _ => ⟨⟩
  | n + 1, x => ⟨shapeOf D (coalg x), fun p => observe n (posVal D (coalg x) p)⟩

private theorem observe_coherent : ∀ n x,
    mTrunc n (observe D coalg (n + 1) x) = observe D coalg n x
  | 0, _ => rfl
  | n + 1, x => congrArg (Sigma.mk _) (funext fun p => observe_coherent n (posVal D (coalg x) p))

def unfoldNu (x : X) : Nu D :=
  ⟨fun n => observe D coalg n x, fun n => observe_coherent D coalg n x⟩

theorem out_unfoldNu (x : X) :
    Nu.out D (unfoldNu D coalg x) = fmap D (unfoldNu D coalg) (coalg x) := by
  conv => rhs; rw [← fill_shapeOf_posVal D (coalg x), fmap_fill]
  rfl

end Coiteration

/-- Related trees admit a common root and pointwise related families of children. -/
def Bisim (D : Desc) (R : Nu D → Nu D → Prop) : Prop :=
  ∀ x y, R x y → ∃ (s : Shape D) (k l : Pos D s → Nu D),
    x = M.node s k ∧ y = M.node s l ∧ ∀ p, R (k p) (l p)

theorem nu_bisim_eq (D : Desc) {R : Nu D → Nu D → Prop} (bisim : Bisim D R)
    (x y : Nu D) (h : R x y) : x = y := by
  apply Subtype.ext
  funext n
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    obtain ⟨s, k, l, rfl, rfl, children⟩ := bisim x y h
    exact congrArg (Sigma.mk s) (funext fun p => ih _ _ (children p))

/-- Any coalgebra morphism into the M-type agrees with coiteration on every seed. -/
theorem unfoldNu_unique (D : Desc) {X : Type u} (coalg : X → Interp D X)
    (f : X → Nu D) (comm : ∀ x, Nu.out D (f x) = fmap D f (coalg x)) (x : X) :
    unfoldNu D coalg x = f x := by
  let R (t v : Nu D) := ∃ a, t = unfoldNu D coalg a ∧ v = f a
  refine nu_bisim_eq D (R := R) ?_ (unfoldNu D coalg x) (f x) ⟨x, rfl, rfl⟩
  intro t v related
  obtain ⟨a, rfl, rfl⟩ := related
  let l := coalg a
  refine ⟨shapeOf D l, fun p => unfoldNu D coalg (posVal D l p), fun p => f (posVal D l p),
    ?_, ?_, fun p => ⟨posVal D l p, rfl, rfl⟩⟩
  · apply Subtype.ext
    funext n
    cases n <;> rfl
  calc
    f a = Nu.mk D (Nu.out D (f a)) := (Nu.mk_out D _).symm
    _ = Nu.mk D (fmap D f l) := congrArg (Nu.mk D) (comm a)
    _ = _ := by
      conv => lhs; rw [← fill_shapeOf_posVal D l, fmap_fill, mk_fill_node]

def streamBoolDesc : Desc := .prod (.const .bool) .recVar

def streamToFn (t : Nu streamBoolDesc) : Nat → Bool
  | 0 => (Nu.out streamBoolDesc t).1.down
  | n + 1 => streamToFn (Nu.out streamBoolDesc t).2 n

private def uncons (f : Nat → Bool) : Interp streamBoolDesc (Nat → Bool) :=
  (⟨f 0⟩, fun n => f (n + 1))

def fnToStream : (Nat → Bool) → Nu streamBoolDesc := unfoldNu streamBoolDesc uncons

private theorem out_fnToStream (f : Nat → Bool) :
    Nu.out streamBoolDesc (fnToStream f) = (⟨f 0⟩, fnToStream (fun n => f (n + 1))) :=
  out_unfoldNu streamBoolDesc uncons f

theorem streamToFn_fnToStream (f : Nat → Bool) : streamToFn (fnToStream f) = f := by
  funext n
  induction n generalizing f with
  | zero =>
    exact congrArg (fun l : Interp streamBoolDesc (Nu streamBoolDesc) => l.1.down)
      (out_fnToStream f)
  | succ n ih =>
    rw [streamToFn, out_fnToStream]
    exact ih (fun n => f (n + 1))

theorem fnToStream_streamToFn (t : Nu streamBoolDesc) : fnToStream (streamToFn t) = t := by
  let D := streamBoolDesc
  have comm (x : Nu D) : Nu.out D (fnToStream (streamToFn x)) =
      fmap D (fun y => fnToStream (streamToFn y)) (Nu.out D x) := out_fnToStream _
  exact (unfoldNu_unique D (Nu.out D) _ comm t).symm.trans
    (unfoldNu_unique D (Nu.out D) id (fun x => (fmap_id D (Nu.out D x)).symm) t)

def streamBoolNu_equiv_nat_bool : Equiv (Nu streamBoolDesc) (Nat → Bool) :=
  ⟨streamToFn, fnToStream, fnToStream_streamToFn, streamToFn_fnToStream⟩

theorem no_surjection_mu_to_streamNu (D : Desc) (g : Mu D → Nu streamBoolDesc) :
    ¬ Function.Surjective g := by
  intro onto
  apply no_surjection_desc_adt_to_nat_bool D (fun m => streamToFn (g m))
  intro f
  obtain ⟨m, hm⟩ := onto (fnToStream f)
  exact ⟨m, (congrArg streamToFn hm).trans (streamToFn_fnToStream f)⟩

/-- Each query asks for a stream coordinate. Even an adaptive, well-founded tree
with two streams at every leaf fails to return the diagonal on some input. -/
theorem no_queryTree_dup_streamNu
    (d : QueryTree Nat Bool (Nu streamBoolDesc × Nu streamBoolDesc)) :
    ∃ t, d.eval (streamToFn t) ≠ (t, t) := by
  obtain ⟨f, missed⟩ := d.no_section exists_fresh_nat false Bool.not (by decide) (fun r => streamToFn r.1)
  refine ⟨fnToStream f, ?_⟩
  rw [streamToFn_fnToStream]
  intro diagonal
  exact missed ((congrArg (fun r => streamToFn r.1) diagonal).trans (streamToFn_fnToStream f))

/-- Catamorphic duplication of every initial algebra and the oracle obstruction
for Boolean streams in the same description universe. -/
theorem mu_nu_duplicability_duality (D : Desc) :
    (∃ encode : Mu D → Nat, Function.Injective encode) ∧
    (∀ x : Mu D, dupMu D x = (x, x)) ∧
    (∀ g : Mu D → Nu streamBoolDesc, ¬ Function.Surjective g) ∧
    Nonempty (Equiv (Nu streamBoolDesc) (Nat → Bool)) ∧
    (∀ d : QueryTree Nat Bool (Nu streamBoolDesc × Nu streamBoolDesc),
      ∃ t, d.eval (streamToFn t) ≠ (t, t)) :=
  ⟨descMu_enumerable D, dupMu_diag D, no_surjection_mu_to_streamNu D,
    ⟨streamBoolNu_equiv_nat_bool⟩, no_queryTree_dup_streamNu⟩

end DisplayedSelf.Functorial.Coind
