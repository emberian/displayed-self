/-
Copyright (c) 2026. All rights reserved.
-/

/-!
# Resource Semiring & Graded Usage Vectors (`DisplayedSelf.Mixin.Grades`)

This module formalizes the three-element quantitative resource rig `{0, 1, ω}`
("none-one-tons") introduced by McBride (2016) and refined in Atkey's Quantitative
Type Theory (LICS 2018) and Abel, Danielsson, and Eriksson's graded modal dependent
type theory (ICFP 2023 / JFP 2026).

In `λ_GMix`, grades classify object members and context assumptions along three axes:
* `Grade.zero` (`0`): compile-time / erased content (type members, state invariants,
  and specification proof slots), incurring zero runtime storage or execution cost.
* `Grade.one` (`1`): linear / custody resources, which must be consumed **exactly once**
  at runtime—neither dropped (`¬ SubGrade .zero .one`) nor duplicated
  (`¬ SubGrade (.add .one .one) .one`).
* `Grade.omega` (`ω`): unrestricted / shareable values and methods, permitting zero,
  single, or multiple runtime accesses (`SubGrade q .omega` for all `q`).

Following McBride (2016) and Atkey (2018), typing contexts `Γ : List Term` are
separated from parallel usage vectors `γ : Usage` (`List Grade`) of equal length,
making zero-scaling `0 • γ`, scalar multiplication `q • γ`, and context addition
`γ₁ + γ₂` clean structural operations over de Bruijn indices.
-/

namespace DisplayedSelf.Mixin.Grades

/-- Quantitative resource grades `{0, 1, ω}` ("none-one-tons", McBride 2016; Atkey 2018). -/
inductive Grade where
  /-- Compile-time only / erasable (`0`): types, invariants, and proofs. -/
  | zero
  /-- Linear custody (`1`): used at runtime exactly once. -/
  | one
  /-- Unrestricted (`ω`): shareable and discardable at runtime. -/
  | omega
  deriving DecidableEq, Repr, Inhabited

namespace Grade

/-- Semiring addition combining sequential/parallel demands on the same variable. -/
def add : Grade → Grade → Grade
  | .zero, q     => q
  | q, .zero     => q
  | _, _         => .omega

/-- Semiring multiplication scaling variable demand by context multiplicity. -/
def mul : Grade → Grade → Grade
  | .zero, _      => .zero
  | _, .zero      => .zero
  | .one, q       => q
  | q, .one       => q
  | .omega, .omega => .omega

instance : Add Grade := ⟨add⟩
instance : Mul Grade := ⟨mul⟩

/-- Strict linear sub-usage relation `SubGrade used supplied` (`used ⊑ supplied`).

* A `0`-supplied (erased) assumption permits only `0` runtime uses.
* A `1`-supplied (linear custody) assumption permits **only** `1` runtime use:
  it can neither be dropped (`¬ SubGrade .zero .one`) nor duplicated
  (`¬ SubGrade .omega .one`).
* An `ω`-supplied (unrestricted) assumption permits `0`, `1`, or `ω` uses. -/
inductive SubGrade : Grade → Grade → Prop where
  | zero_refl  : SubGrade .zero .zero
  | one_refl   : SubGrade .one .one
  | zero_omega : SubGrade .zero .omega
  | one_omega  : SubGrade .one .omega
  | omega_refl : SubGrade .omega .omega

/-- Decidable check for `SubGrade`. -/
def subGradeBool : Grade → Grade → Bool
  | .zero, .zero   => true
  | .one, .one     => true
  | _, .omega      => true
  | _, _           => false

theorem subGradeBool_iff (a b : Grade) : subGradeBool a b = true ↔ SubGrade a b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first
    | rfl
    | exact SubGrade.zero_refl
    | exact SubGrade.one_refl
    | exact SubGrade.zero_omega
    | exact SubGrade.one_omega
    | exact SubGrade.omega_refl
    | cases h

instance instDecidableSubGrade (a b : Grade) : Decidable (SubGrade a b) :=
  if h : subGradeBool a b = true then
    isTrue ((subGradeBool_iff a b).mp h)
  else
    isFalse (fun hs => h ((subGradeBool_iff a b).mpr hs))

/-! ## Semiring (Rig) Laws -/

@[simp] theorem zero_add (a : Grade) : add .zero a = a := by
  cases a <;> rfl

@[simp] theorem add_zero (a : Grade) : add a .zero = a := by
  cases a <;> rfl

theorem add_comm (a b : Grade) : add a b = add b a := by
  cases a <;> cases b <;> rfl

theorem add_assoc (a b c : Grade) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

@[simp] theorem zero_mul (a : Grade) : mul .zero a = .zero := by
  cases a <;> rfl

@[simp] theorem mul_zero (a : Grade) : mul a .zero = .zero := by
  cases a <;> rfl

@[simp] theorem one_mul (a : Grade) : mul .one a = a := by
  cases a <;> rfl

@[simp] theorem mul_one (a : Grade) : mul a .one = a := by
  cases a <;> rfl

theorem mul_comm (a b : Grade) : mul a b = mul b a := by
  cases a <;> cases b <;> rfl

theorem mul_assoc (a b c : Grade) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem left_distrib (a b c : Grade) :
    mul a (add b c) = add (mul a b) (mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem right_distrib (a b c : Grade) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Absorption law for `ω`-scaled resources across recursive unfolding (`ω·g + ω·(ω·g) = ω·g`). -/
theorem omega_absorb (g : Grade) :
    add (mul .omega g) (mul .omega (mul .omega g)) = mul .omega g := by
  cases g <;> rfl

/-- Idempotence of `ω`-scaling under addition (`ω·g + ω·g = ω·g`). -/
theorem omega_add_idem (g : Grade) :
    add (mul .omega g) (mul .omega g) = mul .omega g := by
  cases g <;> rfl

/-! ## Strict Linear Conservation & Separation Laws -/

/-- Linear non-erasure: a `1`-graded resource is distinct from erased `0`. -/
theorem one_ne_zero : Grade.one ≠ Grade.zero := by
  intro h; cases h

/-- Exact linear non-duplication: using a variable twice yields `ω`, never `1`. -/
theorem one_add_one_ne_one : add .one .one ≠ .one := by
  intro h; cases h

/-- A runtime `1`-demand cannot be satisfied by an erased `0`-assumption. -/
theorem not_one_sub_zero : ¬ SubGrade .one .zero := by
  intro h; cases h

/-- Strict linear non-dropping: a `1`-custody resource cannot be discarded (`0 ⋢ 1`). -/
theorem not_zero_sub_one : ¬ SubGrade .zero .one := by
  intro h; cases h

/-- Strict linear non-contraction: two uses (`1 + 1 = ω`) cannot fit in a `1`-custody budget. -/
theorem not_two_sub_one : ¬ SubGrade (add .one .one) .one := by
  intro h; cases h

/-- An `ω`-scaled resource can never satisfy a `1`-custody requirement (`∀ g, ω·g ⋢ 1`). -/
theorem not_omega_mul_sub_one (g : Grade) : ¬ SubGrade (mul .omega g) .one := by
  cases g <;> intro h <;> cases h

/-! ## Partial Order & Monotonicity of `SubGrade` -/

theorem subGrade_refl (a : Grade) : SubGrade a a := by
  cases a
  · exact SubGrade.zero_refl
  · exact SubGrade.one_refl
  · exact SubGrade.omega_refl

theorem subGrade_trans {a b c : Grade} (h₁ : SubGrade a b) (h₂ : SubGrade b c) :
    SubGrade a c := by
  cases h₁ <;> cases h₂ <;> first
    | exact SubGrade.zero_refl | exact SubGrade.one_refl
    | exact SubGrade.zero_omega | exact SubGrade.one_omega | exact SubGrade.omega_refl

theorem subGrade_antisymm {a b : Grade} (h₁ : SubGrade a b) (h₂ : SubGrade b a) :
    a = b := by
  cases h₁ <;> cases h₂ <;> rfl

theorem subGrade_omega (a : Grade) : SubGrade a .omega := by
  cases a
  · exact SubGrade.zero_omega
  · exact SubGrade.one_omega
  · exact SubGrade.omega_refl

theorem subGrade_zero_inv {a : Grade} (h : SubGrade a .zero) : a = .zero := by
  cases h; rfl

theorem subGrade_one_inv {a : Grade} (h : SubGrade a .one) : a = .one := by
  cases h; rfl

theorem add_mono {a₁ b₁ a₂ b₂ : Grade}
    (h₁ : SubGrade a₁ b₁) (h₂ : SubGrade a₂ b₂) :
    SubGrade (add a₁ a₂) (add b₁ b₂) := by
  cases h₁ <;> cases h₂ <;> decide

theorem mul_mono {a₁ b₁ a₂ b₂ : Grade}
    (h₁ : SubGrade a₁ b₁) (h₂ : SubGrade a₂ b₂) :
    SubGrade (mul a₁ a₂) (mul b₁ b₂) := by
  cases h₁ <;> cases h₂ <;> decide

theorem add_eq_zero_iff {a b : Grade} : add a b = .zero ↔ a = .zero ∧ b = .zero := by
  cases a <;> cases b <;> simp [add]

theorem mul_eq_zero_of_ne_zero {q g : Grade} (hq : q ≠ .zero) (h : mul q g = .zero) :
    g = .zero := by
  cases q with
  | zero => exact absurd rfl hq
  | one => cases g <;> cases h; rfl
  | omega => cases g <;> cases h; rfl

end Grade

/-! ## Atkey's Two Modes (`0` Contemplative vs. `1` Material) -/

/-- Judgement mode in Quantitative Type Theory (Atkey 2018, §2.2):
* `Mode.zero`: compile-time / contemplative world (type formation and `0`-graded arguments).
* `Mode.one`: runtime / material world (resource-sensitive computation). -/
inductive Mode where
  | zero
  | one
  deriving DecidableEq, Repr, Inhabited

namespace Mode

/-- Embeds a `Mode` into `Grade` (`0` or `1`). -/
def toGrade : Mode → Grade
  | .zero => .zero
  | .one  => .one

/-- Projects a `Grade` to the judgement `Mode` required of an argument at that multiplicity. -/
def ofGrade : Grade → Mode
  | .zero  => .zero
  | .one   => .one
  | .omega => .one

/-- Mode conjunction: runtime only when both outer context and binder multiplicity are runtime. -/
def mul : Mode → Mode → Mode
  | .one, .one => .one
  | _, _       => .zero

@[simp] theorem mul_one_left (m : Mode) : mul .one m = m := by
  cases m <;> rfl

@[simp] theorem mul_zero_left (m : Mode) : mul .zero m = .zero := rfl

@[simp] theorem mul_zero_right (m : Mode) : mul m .zero = .zero := by
  cases m <;> rfl

theorem toGrade_mul_eq_zero_iff (σ : Mode) (q : Grade) :
    Grade.mul σ.toGrade q = .zero ↔ mul σ (ofGrade q) = .zero := by
  cases σ <;> cases q <;> simp [toGrade, ofGrade, mul, Grade.mul]

end Mode

/-! ## Graded Contexts & Parallel Usage Vectors -/

/-- A parallel usage vector assigning a `Grade` to each de Bruijn entry of a typing context. -/
abbrev Usage := List Grade

/-- An explicit graded context pairing variable types with their grades `List (α × Grade)`. -/
abbrev GCtx (α : Type) := List (α × Grade)

namespace GCtx

/-- Projects the underlying type context `Γ` from a `GCtx`. -/
def types {α : Type} (G : GCtx α) : List α :=
  G.map Prod.fst

/-- Projects the parallel `Usage` vector `γ` from a `GCtx`. -/
def usage {α : Type} (G : GCtx α) : Usage :=
  G.map Prod.snd

/-- Zips a type context `Γ` and a `Usage` vector `γ` back into a `GCtx`. -/
def ofPair {α : Type} : List α → Usage → GCtx α
  | x :: xs, g :: gs => (x, g) :: ofPair xs gs
  | _, _             => []

theorem types_length {α : Type} (G : GCtx α) : (types G).length = G.length :=
  List.length_map _

theorem usage_length {α : Type} (G : GCtx α) : (usage G).length = G.length :=
  List.length_map _

end GCtx

/-- All-zero usage vector `0 • Γ` of length `n`. -/
def zeroVec : Nat → Usage
  | 0     => []
  | n + 1 => .zero :: zeroVec n

/-- Scalar multiplication `q • γ` on a usage vector. -/
def scaleVec (q : Grade) : Usage → Usage
  | []      => []
  | g :: gs => Grade.mul q g :: scaleVec q gs

/-- Pointwise addition `γ₁ + γ₂` of usage vectors. -/
def addVec : Usage → Usage → Usage
  | [], []                 => []
  | g₁ :: gs₁, g₂ :: gs₂   => Grade.add g₁ g₂ :: addVec gs₁ gs₂
  | gs₁, []                => gs₁
  | [], gs₂                => gs₂

/-- Basis usage vector of length `n` with grade `q` at de Bruijn index `i` and `0` elsewhere. -/
def unitVec : Nat → Nat → Grade → Usage
  | 0, _, _         => []
  | n + 1, 0, q     => q :: zeroVec n
  | n + 1, i + 1, q => .zero :: unitVec n i q

/-- Lookup grade at de Bruijn index `i` (defaulting to `.zero` out of bounds). -/
def lookupGrade : Usage → Nat → Grade
  | [], _         => .zero
  | g :: _, 0     => g
  | _ :: gs, i + 1 => lookupGrade gs i

/-- Pointwise sub-usage ordering `γ₁ ⊑ γ₂` between usage vectors of equal length. -/
inductive SubUsage : Usage → Usage → Prop where
  | nil : SubUsage [] []
  | cons {g₁ g₂ : Grade} {γ₁ γ₂ : Usage} :
      Grade.SubGrade g₁ g₂ → SubUsage γ₁ γ₂ → SubUsage (g₁ :: γ₁) (g₂ :: γ₂)

/-! ## Vector Algebraic & Structural Lemmas -/

@[simp] theorem zeroVec_length (n : Nat) : (zeroVec n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeroVec, ih]

@[simp] theorem scaleVec_length (q : Grade) (γ : Usage) :
    (scaleVec q γ).length = γ.length := by
  induction γ with
  | nil => rfl
  | cons _ gs ih => simp [scaleVec, ih]

theorem addVec_length {γ₁ γ₂ : Usage} (h : γ₁.length = γ₂.length) :
    (addVec γ₁ γ₂).length = γ₁.length := by
  induction γ₁ generalizing γ₂ with
  | nil =>
    cases γ₂ with
    | nil => rfl
    | cons _ _ => cases h
  | cons g₁ gs₁ ih =>
    cases γ₂ with
    | nil => cases h
    | cons g₂ gs₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [addVec, ih h]

@[simp] theorem unitVec_length (n i : Nat) (q : Grade) :
    (unitVec n i q).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => simp [unitVec]
    | succ i => simp [unitVec, ih]

theorem unitVec_zero_eq_zeroVec (n i : Nat) :
    unitVec n i .zero = zeroVec n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => simp [unitVec, zeroVec, ih]

@[simp] theorem scaleVec_zero (γ : Usage) :
    scaleVec .zero γ = zeroVec γ.length := by
  induction γ with
  | nil => rfl
  | cons g gs ih => simp [scaleVec, zeroVec, ih]

@[simp] theorem scaleVec_one (γ : Usage) :
    scaleVec .one γ = γ := by
  induction γ with
  | nil => rfl
  | cons g gs ih => simp [scaleVec, ih]

@[simp] theorem scaleVec_zeroVec (q : Grade) (n : Nat) :
    scaleVec q (zeroVec n) = zeroVec n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeroVec, scaleVec, ih]

theorem scaleVec_mul (p q : Grade) (γ : Usage) :
    scaleVec p (scaleVec q γ) = scaleVec (Grade.mul p q) γ := by
  induction γ with
  | nil => rfl
  | cons g gs ih => simp [scaleVec, Grade.mul_assoc, ih]

theorem scaleVec_append (q : Grade) (γ₁ γ₂ : Usage) :
    scaleVec q (γ₁ ++ γ₂) = scaleVec q γ₁ ++ scaleVec q γ₂ := by
  induction γ₁ with
  | nil => rfl
  | cons g gs ih => simp [scaleVec, ih]

theorem zeroVec_append (m n : Nat) :
    zeroVec (m + n) = zeroVec m ++ zeroVec n := by
  induction m with
  | zero => simp [zeroVec]
  | succ m ih => simp [Nat.succ_add, zeroVec, ih]

theorem zero_addVec {γ : Usage} :
    addVec (zeroVec γ.length) γ = γ := by
  induction γ with
  | nil => rfl
  | cons g gs ih => simp [zeroVec, addVec, ih]

theorem addVec_zero {γ : Usage} :
    addVec γ (zeroVec γ.length) = γ := by
  induction γ with
  | nil => rfl
  | cons g gs ih => simp [zeroVec, addVec, ih]

theorem addVec_comm {γ₁ γ₂ : Usage} (h : γ₁.length = γ₂.length) :
    addVec γ₁ γ₂ = addVec γ₂ γ₁ := by
  induction γ₁ generalizing γ₂ with
  | nil =>
    cases γ₂ with
    | nil => rfl
    | cons _ _ => cases h
  | cons g₁ gs₁ ih =>
    cases γ₂ with
    | nil => cases h
    | cons g₂ gs₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [addVec, Grade.add_comm, ih h]

theorem addVec_assoc {γ₁ γ₂ γ₃ : Usage}
    (h₁₂ : γ₁.length = γ₂.length) (h₂₃ : γ₂.length = γ₃.length) :
    addVec (addVec γ₁ γ₂) γ₃ = addVec γ₁ (addVec γ₂ γ₃) := by
  induction γ₁ generalizing γ₂ γ₃ with
  | nil =>
    cases γ₂ <;> cases γ₃ <;> first | rfl | cases h₁₂ | cases h₂₃
  | cons g₁ gs₁ ih =>
    cases γ₂ with
    | nil => cases h₁₂
    | cons g₂ gs₂ =>
      cases γ₃ with
      | nil => cases h₂₃
      | cons g₃ gs₃ =>
        simp only [List.length_cons, Nat.succ.injEq] at h₁₂ h₂₃
        simp [addVec, Grade.add_assoc, ih h₁₂ h₂₃]

theorem scaleVec_addVec (q : Grade) {γ₁ γ₂ : Usage} (h : γ₁.length = γ₂.length) :
    scaleVec q (addVec γ₁ γ₂) = addVec (scaleVec q γ₁) (scaleVec q γ₂) := by
  induction γ₁ generalizing γ₂ with
  | nil =>
    cases γ₂ with
    | nil => rfl
    | cons _ _ => cases h
  | cons g₁ gs₁ ih =>
    cases γ₂ with
    | nil => cases h
    | cons g₂ gs₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [scaleVec, addVec, Grade.left_distrib, ih h]

theorem add_scaleVec (p q : Grade) (γ : Usage) :
    scaleVec (Grade.add p q) γ = addVec (scaleVec p γ) (scaleVec q γ) := by
  induction γ with
  | nil => rfl
  | cons g gs ih => simp [scaleVec, addVec, Grade.right_distrib, ih]

theorem addVec_append {α₁ α₂ β₁ β₂ : Usage} (h : α₁.length = β₁.length) :
    addVec (α₁ ++ α₂) (β₁ ++ β₂) = addVec α₁ β₁ ++ addVec α₂ β₂ := by
  induction α₁ generalizing β₁ with
  | nil =>
    cases β₁ with
    | nil => rfl
    | cons _ _ => cases h
  | cons a as ih =>
    cases β₁ with
    | nil => cases h
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [addVec, ih h]

/-- Key semiring identity for general recursion unfolding: `(ω • γ) + ω • (ω • γ) = ω • γ`. -/
theorem omega_absorbVec (γ : Usage) :
    addVec (scaleVec .omega γ) (scaleVec .omega (scaleVec .omega γ)) = scaleVec .omega γ := by
  induction γ with
  | nil => rfl
  | cons g gs ih => simp [scaleVec, addVec, Grade.omega_absorb, ih]

/-- Idempotence of `ω`-scaled context vectors under addition: `(ω • γ) + (ω • γ) = ω • γ`. -/
theorem omega_addVec_idem (γ : Usage) :
    addVec (scaleVec .omega γ) (scaleVec .omega γ) = scaleVec .omega γ := by
  induction γ with
  | nil => rfl
  | cons g gs ih => simp [scaleVec, addVec, Grade.omega_add_idem, ih]

/-! ## `SubUsage` Lemmas -/

theorem subUsage_length {γ₁ γ₂ : Usage} (h : SubUsage γ₁ γ₂) :
    γ₁.length = γ₂.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem subUsage_refl (γ : Usage) : SubUsage γ γ := by
  induction γ with
  | nil => exact SubUsage.nil
  | cons g gs ih => exact SubUsage.cons (Grade.subGrade_refl g) ih

theorem subUsage_trans {γ₁ γ₂ γ₃ : Usage}
    (h₁ : SubUsage γ₁ γ₂) (h₂ : SubUsage γ₂ γ₃) : SubUsage γ₁ γ₃ := by
  induction h₁ generalizing γ₃ with
  | nil =>
    cases h₂
    exact SubUsage.nil
  | cons hg _ ih =>
    cases h₂ with
    | cons hg' hrest =>
      exact SubUsage.cons (Grade.subGrade_trans hg hg') (ih hrest)

theorem subUsage_append {α₁ α₂ β₁ β₂ : Usage}
    (h₁ : SubUsage α₁ β₁) (h₂ : SubUsage α₂ β₂) :
    SubUsage (α₁ ++ α₂) (β₁ ++ β₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hg _ ih => exact SubUsage.cons hg ih

theorem subUsage_split {α₁ α₂ γ : Usage} (h : SubUsage γ (α₁ ++ α₂)) :
    ∃ β₁ β₂, γ = β₁ ++ β₂ ∧ SubUsage β₁ α₁ ∧ SubUsage β₂ α₂ := by
  induction α₁ generalizing γ with
  | nil =>
    exact ⟨[], γ, rfl, SubUsage.nil, h⟩
  | cons a as ih =>
    cases γ with
    | nil => cases h
    | cons g gs =>
      cases h with
      | cons hg hrest =>
        obtain ⟨β₁, β₂, rfl, h₁, h₂⟩ := ih hrest
        exact ⟨g :: β₁, β₂, rfl, SubUsage.cons hg h₁, h₂⟩

theorem addVec_mono {α₁ β₁ α₂ β₂ : Usage}
    (h₁ : SubUsage α₁ β₁) (h₂ : SubUsage α₂ β₂) :
    SubUsage (addVec α₁ α₂) (addVec β₁ β₂) := by
  induction h₁ generalizing α₂ β₂ with
  | nil =>
    cases h₂ with
    | nil => exact SubUsage.nil
    | cons hg hrest => exact SubUsage.cons hg hrest
  | cons hg₁ hrest₁ ih =>
    cases h₂ with
    | nil => exact SubUsage.cons hg₁ hrest₁
    | cons hg₂ hrest₂ =>
      exact SubUsage.cons (Grade.add_mono hg₁ hg₂) (ih hrest₂)

theorem scaleVec_mono {q₁ q₂ : Grade} {γ₁ γ₂ : Usage}
    (hq : Grade.SubGrade q₁ q₂) (hγ : SubUsage γ₁ γ₂) :
    SubUsage (scaleVec q₁ γ₁) (scaleVec q₂ γ₂) := by
  induction hγ with
  | nil => exact SubUsage.nil
  | cons hg _ ih => exact SubUsage.cons (Grade.mul_mono hq hg) ih

/-- Adding a vector `γ_c` that dominates `0` (`∀ i, 0 ⊑ γ_c[i]`, so `γ_c[i] ∈ {0, ω}`)
to `γ` always yields an upper bound on `γ`. Used for `ifDep` and `natElim` β/ι steps. -/
theorem subUsage_addVec_of_zero_sub {γ_c γ : Usage}
    (hc : SubUsage (zeroVec γ.length) γ_c) :
    SubUsage γ (addVec γ_c γ) := by
  induction γ generalizing γ_c with
  | nil =>
    cases hc
    exact SubUsage.nil
  | cons g gs ih =>
    match γ_c, hc with
    | c :: cs, SubUsage.cons hg₀ hrest =>
      have hsub : Grade.SubGrade g (Grade.add c g) := by
        cases hg₀ with
        | zero_refl =>
          rw [Grade.zero_add]
          exact Grade.subGrade_refl g
        | zero_omega =>
          cases g <;> exact Grade.subGrade_omega _
      exact SubUsage.cons hsub (ih hrest)

/-- Every `ω`-scaled vector dominates `0` (`∀ i, 0 ⊑ (ω • γ)[i]`). -/
theorem zeroVec_subUsage_omega_scale (γ : Usage) :
    SubUsage (zeroVec γ.length) (scaleVec .omega γ) := by
  induction γ with
  | nil => exact SubUsage.nil
  | cons g gs ih =>
    have hg : Grade.SubGrade .zero (Grade.mul .omega g) := by
      cases g
      · exact Grade.SubGrade.zero_refl
      · exact Grade.SubGrade.zero_omega
      · exact Grade.SubGrade.zero_omega
    exact SubUsage.cons hg ih

theorem subUsage_zeroVec_inv {γ : Usage} {n : Nat}
    (h : SubUsage γ (zeroVec n)) : γ = zeroVec n := by
  induction n generalizing γ with
  | zero =>
    cases h
    rfl
  | succ n ih =>
    cases h with
    | cons hg hrest =>
      rw [Grade.subGrade_zero_inv hg, ih hrest]
      rfl

theorem lookupGrade_subUsage {γ₁ γ₂ : Usage} (h : SubUsage γ₁ γ₂) (i : Nat) :
    Grade.SubGrade (lookupGrade γ₁ i) (lookupGrade γ₂ i) := by
  induction h generalizing i with
  | nil => exact Grade.SubGrade.zero_refl
  | cons hg _ ih =>
    cases i with
    | zero => exact hg
    | succ i => exact ih i

theorem lookupGrade_addVec (γ₁ γ₂ : Usage) (h : γ₁.length = γ₂.length) (i : Nat) :
    lookupGrade (addVec γ₁ γ₂) i = Grade.add (lookupGrade γ₁ i) (lookupGrade γ₂ i) := by
  induction γ₁ generalizing γ₂ i with
  | nil =>
    cases γ₂ with
    | nil => rfl
    | cons _ _ => cases h
  | cons g₁ gs₁ ih =>
    cases γ₂ with
    | nil => cases h
    | cons g₂ gs₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      cases i with
      | zero => rfl
      | succ i => exact ih gs₂ h i

theorem lookupGrade_scaleVec (q : Grade) (γ : Usage) (i : Nat) :
    lookupGrade (scaleVec q γ) i = Grade.mul q (lookupGrade γ i) := by
  induction γ generalizing i with
  | nil => simp [scaleVec, lookupGrade]
  | cons g gs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem lookupGrade_unitVec_self {n i : Nat} (hi : i < n) (q : Grade) :
    lookupGrade (unitVec n i q) i = q := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

end DisplayedSelf.Mixin.Grades
