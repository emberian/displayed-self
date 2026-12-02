/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Grades

/-!
# Uniqueness, Linearity and Borrowing as a Skew-Semiring (`DisplayedSelf.FIP.SkewRig`)

`Core.Grades` is the `{0, 1, ω}` rig of quantitative type theory. Its `1` is *linearity*, a
restriction on the future of a value: `SubGrade .one .omega` (dereliction) lets shared data
flow into a `1`-graded parameter. That is sound for a copying semantics and unsound for
in-place overwrite.

This module separates the two readings of "one":

* `uniq` is a *past guarantee*: exactly one reference to the cell exists, so the holder
  may overwrite it in place. Uniqueness can be forgotten (`uniq` supplies an `omega`
  demand: the cell is frozen and shared from then on) and can never be regained.
* `lin` is a *future restriction*: one read-only use. It is satisfied by shared data
  (dereliction) and by borrowed unique data.

The operations follow Marshall–Vollmer–Orchard (ESOP 2022) for the two opposite coercions
and Lorenzen–Gupta–Lindley (2026) for the algebra. Multiplication `q · r` scales the grade
`r` of a captured variable by the grade `q` of the closure capturing it. A closure that may
run many times cannot capture a unique cell (`omega · uniq = bot`), so multiplication is
only *skew*-associative: `(q · r) · s ≤ q · (r · s)`, strictly so at
`(omega, uniq, omega)`. The `unique many` mode of the 2026 paper is not represented; its
role as an error is played by `bot`.

`forgetUniq` collapses `uniq` and `lin` onto `Grade.one`. It preserves `0`, `1`, `+` and
`·` wherever the result is not `bot`, and preserves the order on the uniqueness-free
fragment; the one edge it cannot preserve is the freeze edge `uniq ⟶ omega`.
-/

namespace DisplayedSelf.FIP.SkewRig

open DisplayedSelf.Core.Grades

/-- Resource grades for fully-in-place programs. -/
inductive FIPGrade where
  /-- Erased: compile-time only, zero physical words. -/
  | zero
  /-- Unique: the sole reference to a heap cell; may be overwritten in place. -/
  | uniq
  /-- Linear: one read-only use (a borrow, or a single read of shared data). -/
  | lin
  /-- Shared: aliased, immutable, usable any number of times. -/
  | omega
  /-- Error: an ill-moded use; no supply satisfies it. -/
  | bot
  deriving DecidableEq, Repr, Inhabited

namespace FIPGrade

/-- Sequential composition of two demands on one variable. Two uses make the variable
shared, and a unique use tolerates no other use. -/
def add : FIPGrade → FIPGrade → FIPGrade
  | .zero, q => q
  | q, .zero => q
  | .bot, _ => .bot
  | _, .bot => .bot
  | .uniq, _ => .bot
  | _, .uniq => .bot
  | _, _ => .omega

/-- Scaling: the demand on a variable used at grade `r` inside a closure used at grade
`q`. Erasure absorbs on both sides (including against `bot`), once-closures (`uniq`,
`lin`) pass the inner grade through, and a many-shot closure rejects unique captures. -/
def mul : FIPGrade → FIPGrade → FIPGrade
  | .zero, _ => .zero
  | _, .zero => .zero
  | .bot, _ => .bot
  | _, .bot => .bot
  | .uniq, r => r
  | .lin, r => r
  | .omega, .uniq => .bot
  | .omega, _ => .omega

instance : Add FIPGrade := ⟨add⟩
instance : Mul FIPGrade := ⟨mul⟩

/-- Boolean form of `SubFIP`. -/
def subB : FIPGrade → FIPGrade → Bool
  | .zero, .zero | .zero, .omega | .zero, .uniq => true
  | .lin, .lin | .lin, .omega | .lin, .uniq => true
  | .omega, .omega | .omega, .uniq => true
  | .uniq, .uniq => true
  | .bot, .bot => true
  | _, _ => false

/-- `SubFIP demand supply`: a variable supplied at grade `supply` may be used at grade
`demand`. On valid grades this is the chain `lin ⊑ omega ⊑ uniq` together with
`zero ⊑ omega`: a unique cell may be frozen, frozen data may be read once or dropped, and
nothing flows back into `uniq`. -/
def SubFIP (demand supply : FIPGrade) : Prop := subB demand supply = true

instance (a b : FIPGrade) : Decidable (SubFIP a b) := by
  unfold SubFIP; infer_instance

/-- The skew-semiring order: `a` needs at least as many resources as `b`. The error grade
is least, and on valid grades the order is the converse of `SubFIP`. -/
def SkewLe (a b : FIPGrade) : Prop := a = .bot ∨ SubFIP b a

instance (a b : FIPGrade) : Decidable (SkewLe a b) := by
  unfold SkewLe; infer_instance

/-! ## Sub-grading is a partial order -/

theorem sub_refl (a : FIPGrade) : SubFIP a a := by
  cases a <;> decide

theorem sub_trans {a b c : FIPGrade} : SubFIP a b → SubFIP b c → SubFIP a c := by
  cases a <;> cases b <;> cases c <;> decide

theorem sub_antisymm {a b : FIPGrade} : SubFIP a b → SubFIP b a → a = b := by
  cases a <;> cases b <;> decide

theorem skewLe_refl (a : FIPGrade) : SkewLe a a := by
  cases a <;> decide

theorem skewLe_trans {a b c : FIPGrade} : SkewLe a b → SkewLe b c → SkewLe a c := by
  cases a <;> cases b <;> cases c <;> decide

theorem skewLe_antisymm {a b : FIPGrade} : SkewLe a b → SkewLe b a → a = b := by
  cases a <;> cases b <;> decide

theorem bot_skewLe (a : FIPGrade) : SkewLe .bot a := Or.inl rfl

/-- `a` needs more than `b` exactly when every valid supply for `a` is a supply for `b`. -/
theorem skewLe_iff_supplies (a b : FIPGrade) :
    SkewLe a b ↔ ∀ s, s ≠ .bot → SubFIP a s → SubFIP b s := by
  constructor
  · intro h s
    revert h
    cases a <;> cases b <;> cases s <;> decide
  · intro h
    have hz := h .zero
    have hu := h .uniq
    have hl := h .lin
    have ho := h .omega
    revert hz hu hl ho
    cases a <;> cases b <;> decide

/-! ## Uniqueness and linearity are graded in opposite directions -/

/-- Forgetting uniqueness (`*A → !A`): a unique cell may be frozen and shared, at no copy. -/
theorem uniq_freezes_to_omega : SubFIP .omega .uniq := by decide

/-- Dereliction (`!A → A`): shared data may be read once. -/
theorem omega_derelicts_to_lin : SubFIP .lin .omega := by decide

/-- A unique cell may be lent for one read-only use. -/
theorem uniq_lends_to_lin : SubFIP .lin .uniq := by decide

/-- Shared data never becomes unique. -/
theorem not_omega_to_uniq : ¬ SubFIP .uniq .omega := by decide

/-- A borrowed or once-readable value never becomes unique. -/
theorem not_lin_to_uniq : ¬ SubFIP .uniq .lin := by decide

/-- One read does not license sharing. -/
theorem not_lin_to_omega : ¬ SubFIP .omega .lin := by decide

/-- Erased data supplies no runtime use. -/
theorem zero_supplies_only_zero (d : FIPGrade) : SubFIP d .zero ↔ d = .zero := by
  cases d <;> decide

/-- The only supply for a `uniq` demand is `uniq`. -/
theorem sub_uniq_iff (s : FIPGrade) : SubFIP .uniq s ↔ s = .uniq := by
  cases s <;> decide

/-- A read-only demand is met by exactly the three live supplies. -/
theorem sub_lin_iff (s : FIPGrade) : SubFIP .lin s ↔ s = .uniq ∨ s = .lin ∨ s = .omega := by
  cases s <;> decide

/-- A sharing demand is met by shared data and by unique data about to be frozen. -/
theorem sub_omega_iff (s : FIPGrade) : SubFIP .omega s ↔ s = .uniq ∨ s = .omega := by
  cases s <;> decide

/-- No valid supply satisfies the error demand. -/
theorem sub_bot_iff (s : FIPGrade) : SubFIP .bot s ↔ s = .bot := by
  cases s <;> decide

/-- Uniqueness sits above sharing and linearity sits below it: the two coercions out of
`omega` point in opposite directions, and neither can be reversed. -/
theorem uniqueness_linearity_opposite :
    SubFIP .omega .uniq ∧ SubFIP .lin .omega ∧
    ¬ SubFIP .uniq .omega ∧ ¬ SubFIP .omega .lin ∧ ¬ SubFIP .uniq .lin := by
  decide

/-! ## Additive structure -/

@[simp] theorem zero_add (a : FIPGrade) : add .zero a = a := by cases a <;> rfl
@[simp] theorem add_zero (a : FIPGrade) : add a .zero = a := by cases a <;> rfl

theorem add_comm (a b : FIPGrade) : add a b = add b a := by
  cases a <;> cases b <;> rfl

theorem add_assoc (a b c : FIPGrade) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- A unique variable admits no second use of any kind. -/
theorem uniq_add_eq_bot {a : FIPGrade} (h : a ≠ .zero) : add .uniq a = .bot := by
  cases a <;> first | rfl | exact absurd rfl h

/-- Two read-only uses make a variable shared. -/
theorem lin_add_lin : add .lin .lin = .omega := rfl

theorem add_mono {a₁ a₂ b₁ b₂ : FIPGrade} :
    SkewLe a₁ b₁ → SkewLe a₂ b₂ → SkewLe (add a₁ a₂) (add b₁ b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

/-! ## Multiplicative structure and the closure lock -/

@[simp] theorem zero_mul (a : FIPGrade) : mul .zero a = .zero := rfl
@[simp] theorem mul_zero (a : FIPGrade) : mul a .zero = .zero := by cases a <;> rfl

/-- `lin` is a left unit: a once-closure passes the captured grade through. -/
@[simp] theorem lin_mul (a : FIPGrade) : mul .lin a = a := by cases a <;> rfl

/-- A unique closure is also a once-closure. -/
@[simp] theorem uniq_mul (a : FIPGrade) : mul .uniq a = a := by cases a <;> rfl

/-- A many-shot closure cannot capture a unique cell. -/
theorem omega_mul_uniq : mul .omega .uniq = .bot := rfl

/-- A unique once-closure may capture a unique cell. -/
theorem uniq_mul_uniq : mul .uniq .uniq = .uniq := rfl

/-- A linear once-closure may capture a unique cell. -/
theorem lin_mul_uniq : mul .lin .uniq = .uniq := rfl

/-- The closure lock, in full: a closure at grade `q` can capture a unique cell exactly
when `q` is not `omega` (and not already an error). -/
theorem closure_lock (q : FIPGrade) :
    mul q .uniq = .bot ↔ q = .omega ∨ q = .bot := by
  cases q <;> decide

/-- Scaling is monotone in the captured grade. -/
theorem mul_mono_right (q : FIPGrade) {a b : FIPGrade} :
    SkewLe a b → SkewLe (mul q a) (mul q b) := by
  cases q <;> cases a <;> cases b <;> decide

/-- Scaling is *not* monotone in the closure grade. As a supply `uniq` dominates `omega`,
but as a multiplier it means "called once": weakening the closure from `uniq` to `omega`
turns a legal unique capture into an error. The 2026 skew-semiring keeps the once/many
axis separate from the unique/aliased axis for this reason; here the five-point grade
carries both, and the price is this one failure. -/
theorem mul_not_mono_left :
    SkewLe .uniq .omega ∧ ¬ SkewLe (mul .uniq .uniq) (mul .omega .uniq) := by
  decide

/-- Skew-associativity: re-associating to the left can only demand more. This is the
direction that makes modes stable under β-reduction. -/
theorem mul_skew_assoc (q r s : FIPGrade) :
    SkewLe (mul (mul q r) s) (mul q (mul r s)) := by
  cases q <;> cases r <;> cases s <;> decide

/-- Multiplication is not associative: freezing a unique capture *before* the closure is
shared is fine, while sharing a closure that still holds the unique capture is an error. -/
theorem mul_not_assoc :
    mul (mul .omega .uniq) .omega = .bot ∧ mul .omega (mul .uniq .omega) = .omega := by
  decide

/-- Skew-associativity is an equation everywhere except where the closure lock fires. -/
theorem mul_assoc_of_ne_bot {q r s : FIPGrade} (h : mul (mul q r) s ≠ .bot) :
    mul (mul q r) s = mul q (mul r s) := by
  revert h
  cases q <;> cases r <;> cases s <;> decide

/-- Right skew-distributivity. -/
theorem right_skew_distrib (q r s : FIPGrade) :
    SkewLe (mul (add q r) s) (add (mul q s) (mul r s)) := by
  cases q <;> cases r <;> cases s <;> decide

/-- Left skew-distributivity. -/
theorem left_skew_distrib (q r s : FIPGrade) :
    SkewLe (mul q (add r s)) (add (mul q r) (mul q s)) := by
  cases q <;> cases r <;> cases s <;> decide

/-! ## The forgetful homomorphism onto the `{0, 1, ω}` rig -/

/-- Forget the distinction between a unique cell and a single read. The value at `bot` is
immaterial; every law below is stated for non-`bot` results. -/
def forgetUniq : FIPGrade → Grade
  | .zero => .zero
  | .uniq => .one
  | .lin => .one
  | .omega => .omega
  | .bot => .omega

@[simp] theorem forgetUniq_zero : forgetUniq .zero = .zero := rfl
@[simp] theorem forgetUniq_uniq : forgetUniq .uniq = .one := rfl
@[simp] theorem forgetUniq_lin : forgetUniq .lin = .one := rfl
@[simp] theorem forgetUniq_omega : forgetUniq .omega = .omega := rfl

theorem forgetUniq_add {a b : FIPGrade} (h : add a b ≠ .bot) :
    forgetUniq (add a b) = Grade.add (forgetUniq a) (forgetUniq b) := by
  revert h
  cases a <;> cases b <;> decide

theorem forgetUniq_mul {a b : FIPGrade} (h : mul a b ≠ .bot) :
    forgetUniq (mul a b) = Grade.mul (forgetUniq a) (forgetUniq b) := by
  revert h
  cases a <;> cases b <;> decide

/-- `forgetUniq` is onto, and its fibre over `1` is exactly `{uniq, lin}`. -/
theorem forgetUniq_fibre_one {a : FIPGrade} (h : a ≠ .bot) :
    forgetUniq a = .one ↔ a = .uniq ∨ a = .lin := by
  revert h
  cases a <;> decide

theorem forgetUniq_surjective (g : Grade) : ∃ a, a ≠ FIPGrade.bot ∧ forgetUniq a = g := by
  cases g
  · exact ⟨.zero, by decide, rfl⟩
  · exact ⟨.lin, by decide, rfl⟩
  · exact ⟨.omega, by decide, rfl⟩

/-- On the uniqueness-free fragment `{zero, lin, omega}` the FIP sub-grading *is* the
sub-grading of the `{0, 1, ω}` rig. -/
theorem sub_iff_subGrade_of_linear {a b : FIPGrade}
    (ha : a ≠ .uniq ∧ a ≠ .bot) (hb : b ≠ .uniq ∧ b ≠ .bot) :
    SubFIP a b ↔ Grade.SubGrade (forgetUniq a) (forgetUniq b) := by
  revert ha hb
  cases a <;> cases b <;> decide

/-- The rig homomorphism: `forgetUniq` preserves `0`, the unit, sums and products wherever
they are defined, and the order away from `uniq`. -/
theorem forgetUniq_hom :
    forgetUniq .zero = .zero ∧ forgetUniq .lin = .one ∧ forgetUniq .uniq = .one ∧
    (∀ a b, add a b ≠ .bot → forgetUniq (add a b) = Grade.add (forgetUniq a) (forgetUniq b)) ∧
    (∀ a b, mul a b ≠ .bot → forgetUniq (mul a b) = Grade.mul (forgetUniq a) (forgetUniq b)) :=
  ⟨rfl, rfl, rfl, fun _ _ => forgetUniq_add, fun _ _ => forgetUniq_mul⟩

/-- What the homomorphism loses. The freeze edge `uniq ⟶ omega` has no image in the
`{0, 1, ω}` order, and the dereliction edge `omega ⟶ 1` has, among its preimages, the
forbidden flow of shared data into a unique demand. -/
theorem forgetUniq_not_monotone_at_uniq :
    SubFIP .omega .uniq ∧ ¬ Grade.SubGrade (forgetUniq .omega) (forgetUniq .uniq) ∧
    Grade.SubGrade (forgetUniq .uniq) (forgetUniq .omega) ∧ ¬ SubFIP .uniq .omega := by
  decide

end FIPGrade

open FIPGrade

/-! ## Why shared data must not reach a destructive overwrite -/

/-- A heap of cells addressed by position, each holding a list of words. -/
abbrev CellHeap := List (List Nat)

/-- Destructive reuse through a reference: the cell is overwritten in place. -/
def overwrite (H : CellHeap) (ref : Nat) (ws : List Nat) : CellHeap := H.set ref ws

/-- Soundness counterexample for treating the `1` of `{0, 1, ω}` as a licence to overwrite.

The `{0, 1, ω}` rig admits dereliction `1 ⊑ ω`, and `forgetUniq` sends the `uniq` demand
of an in-place overwrite to that same `1`; so read through `forgetUniq`, a destructive
consumer accepts a shared argument. The FIP rig rejects that flow. And it has to: take any
heap, any cell `ℓ` reachable through two aliases, and overwrite it through the first. The
second alias, which was never touched, now reads the new contents. -/
theorem aliasing_corrupts_naive_linear_overwrite :
    Grade.SubGrade (forgetUniq .uniq) (forgetUniq .omega) ∧
    ¬ SubFIP .uniq .omega ∧
    ∀ (H : CellHeap) (alias₁ alias₂ : Nat) (old new : List Nat),
      alias₁ = alias₂ → H[alias₂]? = some old → new ≠ old →
      (overwrite H alias₁ new)[alias₂]? = some new ∧
      (overwrite H alias₁ new)[alias₂]? ≠ H[alias₂]? := by
  refine ⟨by decide, by decide, ?_⟩
  intro H a₁ a₂ old new hal hold hne
  subst hal
  have hlt : a₁ < H.length := (List.getElem?_eq_some_iff.mp hold).1
  have hnew : (overwrite H a₁ new)[a₁]? = some new := List.getElem?_set_self hlt
  refine ⟨hnew, ?_⟩
  rw [hnew, hold]
  intro h
  exact hne (Option.some.inj h)

/-- With distinct references the overwrite is invisible to the other holder: disjoint
ownership is exactly what makes in-place reuse unobservable. -/
theorem disjoint_overwrite_preserves (H : CellHeap) (own other : Nat) (new : List Nat)
    (h : own ≠ other) : (overwrite H own new)[other]? = H[other]? :=
  List.getElem?_set_ne h

end DisplayedSelf.FIP.SkewRig
