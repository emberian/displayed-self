/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Functorial.Dilemma
import DisplayedSelf.Core.Parametricity

/-!
# Mechanized Evaluation of `nat_by_j.v` (Impredicative Hedberg-Retract `Nat` via `J`)

Primary source archived verbatim at `repros/nat_by_j.v`
(`https://gist.github.com/EduardoRFS/8ba5eebda8ae9d52f98801e7f6d925ee`, 262 lines, Rocq/Coq).

Unlike the unsound self-type prototypes audited in `SelfTypesAreGreat` and `PiSigmaSelf`,
Eduardo Rafael's `nat_by_j.v` is a **genuinely sound** Awodey–Frey–Speight (LICS 2018)–style
impredicative idempotent-retract encoding `Nat := { x : C_Nat | c_next x = x }` that avoids
Axiom K by using a Hedberg-style decidable equality witness (`c_next_dec → c_next_eq → wrap_mod`).

### Empirical Check on Rocq 9.3.0 (`repros/nat_by_j.v`)
- Default `coqc nat_by_j.v`: **compiles with exit code 0**, `Print Assumptions ind` =
  `Closed under the global context` (zero axioms, zero K).
- Closed numeral β-reduction: `ind zero P z s ≡ z` and `ind (succ zero) P z s ≡ s zero z`
  check by `eq_refl` in Rocq 9.3.0.
- Open β-reduction: `ind (succ n) P z s ≡ s n (ind n P z s)` **fails** `eq_refl` (stuck on
  `wrap_mod` / `c_next_dec`).
- Because `Nat : Prop` in default Rocq, `ind` only eliminates into `Prop` (no elimination into
  `Set`/`Type` and no large elimination), and under Coq's consistent `Stdlib.Logic.ProofIrrelevance`,
  `zero = succ zero` holds — so `zero ≠ succ zero` (`zero = succ zero → False`) is unprovable in
  default Rocq (`Neq` only proves `∀ A : Prop, ∀ t f : A, t = f`).
- Lifting `nat_by_j.v` from `Prop` to `Set` + `sigT` fails in default predicative Rocq at line 92
  (`Cannot enforce Set+1 <= Set`), and succeeds only under `coqc -impredicative-set`.

### What This Module Mechanizes (100% Constructive, Zero `Classical.choice`, Zero Axiom K)
1. **Positive Mechanization (`Wrap`, `wrap_elim`, `wrap_mod`, `wrapInd`)**:
   Using a **proof-relevant** `Type u` Martin-Löf identity type `Id` (with only `Id.refl` and
   path-induction `J`, avoiding Lean's built-in `Prop` proof-irrelevance!), we mechanize Eduardo's
   exact `wrap_I` / `wrap_elim` / `wrap_mod` proof in arbitrary `Type u`, proving that `wrap_mod`
   genuinely equates any two retract witnesses `h₁ h₂ : Id (f x) x` purely from `J`, and derives
   definitional `zero` + propositional `succ` induction laws (`wrapInd_zero_std`, `wrapInd_succ_std`).
2. **Predicative Universe Obstruction & `Prop`-Collapse**:
   - `predicative_level_obstruction_natByJ`: proves no predicative universe level assignment
     `(u_A, u_CNat, u_INat, u_WNat : Nat)` satisfies the `C_Nat` / `W_Nat` self-instantiation
     constraints (`u_A + 1 ≤ u_CNat ≤ u_WNat ≤ u_A`).
   - `prop_natByJ_collapses_under_PI`: formalizes why placing `Nat` in an impredicative `Prop`
     makes `zero = succ zero` and `NeqProp zero (succ zero)` simultaneously provable under
     proof irrelevance, refuting `zero ≠ succ zero` without leaving `Prop`.
3. **Quadratic `c_next_dec` Overhead**:
   - `decEq_total_comparisons_quadratic`: establishes the exact triangular comparison count
     `2 * indDecEqTotalCost n = (n + 1) * (n + 2)` of per-step `c_next_dec` inside `wrap_mod`
     vs `O(n)` primitive recursion in `box polyNat` (`indBox`).
4. **Hedberg / Decidable-Equality Obstruction for Higher-Order Inductives**:
   - `no_queryTree_decEq_nat_bool`: using `DisplayedSelf.Functorial.Dilemma.QueryTree`, proves
     no well-founded adaptive two-oracle query tree can decide equality on `Nat → Bool`, showing
     why `c_next_dec → wrap_mod` cannot generalize to infinitary/higher-order inductives carrying
     function payloads (e.g., Brouwer ordinals `Ord := zero | succ Ord | lim (Nat → Ord)`) without
     FunExt / HoTT quotient machinery.
5. **Linearity Contrast with `λ_GDS` (`natByJ_vs_linear_box_contrast`)**:
   - Connects directly to `DisplayedSelf.Core.Parametricity.box_vs_linear_church_separation`:
     Church-numeral `C_Nat` collapses to head bound `≤ 1` under linearity, whereas `λ_GDS`'s
     strictly positive `box polyNat` supports linear duplication, open definitional `indBox`
     β-reduction, and large elimination into every cumulative `U_l`.
-/

namespace DisplayedSelf.Audit.NatByJ

open DisplayedSelf.Functorial.Dilemma (QueryTree exists_fresh_nat)
open DisplayedSelf.Core.Parametricity (box_vs_linear_church_separation)

universe u v

/-! ## 1. Positive Side: Proof-Relevant `Type u` Mechanization of `Wrap`, `wrap_elim`, & `wrap_mod` -/

/-- Proof-relevant Martin-Löf identity type in `Type u` with ONLY `Id.refl` and `J` (path
induction). Unlike Lean's `Prop`-valued `Eq`, `Id` has NO built-in proof irrelevance and NO
Axiom K. -/
inductive Id {A : Type u} (a : A) : A → Type u where
  | refl : Id a a

/-- Path inversion defined strictly from `J`. -/
def Id.symm {A : Type u} {x y : A} : Id x y → Id y x
  | Id.refl => Id.refl

/-- Path transitivity defined strictly from `J`. -/
def Id.trans {A : Type u} {x y z : A} (p : Id x y) : Id y z → Id x z
  | Id.refl => p

/-- Congruence `ap f` defined strictly from `J`. -/
def Id.ap {A : Type u} {B : Type v} (f : A → B) {x y : A} : Id x y → Id (f x) (f y)
  | Id.refl => Id.refl

/-- Transport along a proof-relevant path defined strictly from `J`. -/
def Id.transp {A : Type u} (B : A → Type v) {x y : A} (p : Id x y) (b : B x) : B y :=
  match p with
  | Id.refl => b

/-- Right-inverse groupoid law `p · p⁻¹ = refl` via `J`. -/
def Id.trans_symm_right {A : Type u} {x y : A} : (p : Id x y) → Id (Id.trans p (Id.symm p)) Id.refl
  | Id.refl => Id.refl

/-- Left-identity groupoid law `refl · p = p` via `J`. -/
def Id.refl_trans {A : Type u} {x y : A} : (p : Id x y) → Id (Id.trans Id.refl p) p
  | Id.refl => Id.refl

/-- Left-inverse groupoid law `p⁻¹ · p = refl` via `J`. -/
def Id.symm_trans_left {A : Type u} {x y : A} : (p : Id x y) → Id (Id.trans (Id.symm p) p) Id.refl
  | Id.refl => Id.refl

/-- Proof-relevant dependent pair (`Σ`) in `Type (max u v)`. -/
structure Sig (A : Type u) (B : A → Type v) : Type (max u v) where
  fst : A
  snd : B fst

/-- Dependent pair extensionality via `J` (`sig_ext` of `nat_by_j.v`, lines 11–18). -/
def sigExt {A : Type u} {B : A → Type v} (p q : Sig A B)
    (h₁ : Id p.fst q.fst) (h₂ : Id (Id.transp B h₁ p.snd) q.snd) : Id p q :=
  match p, q with
  | ⟨px, pb⟩, ⟨_, qb⟩ =>
      let rec go : ∀ {qx' : A} (qb' : B qx') (h₁' : Id px qx'),
          Id (Id.transp B h₁' pb) qb' → Id (⟨px, pb⟩ : Sig A B) ⟨qx', qb'⟩
        | _, _, Id.refl, Id.refl => Id.refl
      go qb h₁ h₂

/-- Fixed-point retract wrapper `Wrap A f := Σ (x : A), Id (f x) x` (`nat_by_j.v`, line 25). -/
abbrev Wrap (A : Type u) (f : A → A) : Type u :=
  Sig A (fun x => Id (f x) x)

/-- Transported idempotence witness `wrap_I` (`nat_by_j.v`, lines 27–36). -/
def wrapI {A : Type u} {f : A → A} {x : A}
    (f_eq : ∀ (x y : A), Id (f x) y → Id (f x) (f y))
    (h : Id (f x) x) : Id (f (f x)) (f x) :=
  Id.symm (f_eq x (f x) (Id.transp (fun y => Id (f y) (f x)) h (Id.ap f h)))

/-- Wrapper endomorphism `wrap` (`nat_by_j.v`, lines 38–40). -/
def wrap {A : Type u} {f : A → A}
    (f_eq : ∀ (x y : A), Id (f x) y → Id (f x) (f y))
    (w : Wrap A f) : Wrap A f :=
  ⟨f w.fst, wrapI f_eq w.snd⟩

/-- Helper lemma matching lines 62–78 of `nat_by_j.v` strictly via `J`:
relates transporting `wrapI f_eq h₁` along `h₂ : Id (f x) y` to transporting `h₂` along `f_eq x y h₂`. -/
private def wrap_elim_transport {A : Type u} {f : A → A}
    (f_eq : ∀ (x y : A), Id (f x) y → Id (f x) (f y))
    {x : A} (h₁ : Id (f x) x) :
    ∀ {y : A} (h₂ : Id (f x) y),
      Id (Id.transp (fun a => Id (f a) a) h₂ (wrapI f_eq h₁))
         (Id.transp (fun a => Id a y) (f_eq x y h₂) h₂)
  | _, Id.refl =>
      -- Abstract `x` along `h₁ : Id (f x) x` (matching Rocq's `match H1 as e0 in _ = a ...`):
      let rec go : ∀ {a : A} (e₀ : Id (f x) a),
          Id (Id.symm (f_eq a (f a) (Id.transp (fun y => Id (f y) (f a)) e₀ (Id.ap f e₀))))
             (Id.transp (fun a₀ => Id a₀ (f a)) (f_eq a (f a) Id.refl) Id.refl)
        | _, Id.refl => Id.refl
      go h₁

/-- **Positive Result 1 (`wrap_elim`, `nat_by_j.v` lines 44–79)**:
For ANY type `A : Type u` and endomorphism `f : A → A` equipped with a refl-preserving
equality transport `f_eq` (`f_eq_refl`), `wrap f_eq w` is proof-relevantly equal to `w`
using **strictly `J`** — zero Axiom K, zero UIP, zero `Classical.choice`. -/
def wrap_elim {A : Type u} {f : A → A}
    (f_eq : ∀ (x y : A), Id (f x) y → Id (f x) (f y))
    (f_eq_refl : ∀ (x : A) (h : Id (f x) x), Id Id.refl (f_eq x x h))
    (w : Wrap A f) : Id (wrap f_eq w) w :=
  match w with
  | ⟨x, h₁⟩ =>
      sigExt (wrap f_eq ⟨x, h₁⟩) ⟨x, h₁⟩ h₁
        (Id.trans (wrap_elim_transport f_eq h₁ h₁)
          (match f_eq x x h₁, f_eq_refl x h₁ with
           | _, Id.refl => Id.refl))

private def wrapI_const_arg {A : Type u} {f : A → A} {x : A} :
    ∀ {a : A} (e : Id (f x) a),
      Id (Id.transp (fun y => Id (f y) (f a)) e (Id.ap f e)) Id.refl
  | _, Id.refl => Id.refl

/-- **Positive Result 2 (`wrap_mod`, `nat_by_j.v` lines 81–89)**:
Any two retract witnesses `h₁ h₂ : Id (f x) x` yield proof-relevantly equal elements of
`Wrap A f` purely from `J`, demonstrating Hedberg-style retract proof irrelevance in
arbitrary `Type u` without Axiom K or `Prop` collapse. -/
def wrap_mod {A : Type u} {f : A → A}
    (f_eq : ∀ (x y : A), Id (f x) y → Id (f x) (f y))
    (f_eq_refl : ∀ (x : A) (h : Id (f x) x), Id Id.refl (f_eq x x h))
    (x : A) (h₁ h₂ : Id (f x) x) :
    Id (⟨x, h₁⟩ : Wrap A f) ⟨x, h₂⟩ :=
  let he₁ := wrap_elim f_eq f_eq_refl ⟨x, h₁⟩
  let he₂ := wrap_elim f_eq f_eq_refl ⟨x, h₂⟩
  let hI₁ : Id (wrapI f_eq h₁) (Id.symm (f_eq x (f x) Id.refl)) :=
    Id.ap (fun p => Id.symm (f_eq x (f x) p)) (wrapI_const_arg h₁)
  let hI₂ : Id (wrapI f_eq h₂) (Id.symm (f_eq x (f x) Id.refl)) :=
    Id.ap (fun p => Id.symm (f_eq x (f x) p)) (wrapI_const_arg h₂)
  let hwrap_eq : Id (wrap f_eq ⟨x, h₁⟩) (wrap f_eq ⟨x, h₂⟩) :=
    Id.ap (fun p => (⟨f x, p⟩ : Wrap A f)) (Id.trans hI₁ (Id.symm hI₂))
  Id.trans (Id.symm he₁) (Id.trans hwrap_eq he₂)

/-- Concrete positive verification: `wrap_mod` instantiates cleanly on standard `Nat` with
`f := id` and decidable equality, yielding proof-relevant retract uniqueness with zero axioms. -/
def natDecEqId (x y : Nat) (h : Id x y) : Id x y :=
  match decEq x y with
  | isTrue eq  => eq ▸ Id.refl
  | isFalse ne => absurd (match h with | Id.refl => rfl) ne

def natDecEqId_refl (x : Nat) (h : Id x x) : Id Id.refl (natDecEqId x x h) := by
  unfold natDecEqId
  cases decEq x x with
  | isTrue eq  => cases eq; exact Id.refl
  | isFalse ne => exact absurd rfl ne

def wrap_mod_nat_example (n : Nat) (h₁ h₂ : Id n n) :
    Id (⟨n, h₁⟩ : Wrap Nat id) ⟨n, h₂⟩ :=
  wrap_mod (f := id) natDecEqId natDecEqId_refl n h₁ h₂

/-! ## 2. Exact Impredicativity Obstruction & Default-Rocq `Prop`-Collapse -/

/-- Universe-level constraints imposed by `nat_by_j.v`'s Awodey–Frey–Speight encoding in a
predicative hierarchy `U_0 : U_1 : U_2 : ⋯`:
1. `C_Nat := ∀ (A : U_{u_A}), A → (A → A) → A` forces `u_A + 1 ≤ u_CNat` (predicative `Π`).
2. `W_Nat := Σ (c_n : C_Nat), I_Nat c_n` forces `u_CNat ≤ u_WNat` and `u_INat ≤ u_WNat`.
3. `c_next c_n := proj1 (c_n W_Nat w_zero w_succ)` instantiates `A := W_Nat`, forcing `u_WNat ≤ u_A`. -/
structure PredicativeNatByJLevels where
  u_A    : Nat
  u_CNat : Nat
  u_INat : Nat
  u_WNat : Nat
  cNat_predicative : u_A + 1 ≤ u_CNat
  wNat_contains_cNat : u_CNat ≤ u_WNat
  wNat_contains_iNat : u_INat ≤ u_WNat
  cNext_instantiates_wNat : u_WNat ≤ u_A

/-- **Thorn 1a (`predicative_level_obstruction_natByJ`)**:
No predicative universe assignment `(u_A, u_CNat, u_INat, u_WNat : Nat)` can type `C_Nat` and
`c_next` (`c_n W_Nat w_zero w_succ`). This matches Rocq 9.3.0's exact error when lifting
`nat_by_j.v` from `Prop` to `Set` (`Cannot enforce Set+1 <= Set`), showing the encoding
inherently requires an impredicative universe with small strong `Σ` (either `Prop` with
template-polymorphic `sig`, or `-impredicative-set` + `sigT`). -/
theorem predicative_level_obstruction_natByJ :
    PredicativeNatByJLevels → False := fun L => by
  have h1 := L.cNat_predicative
  have h2 := L.wNat_contains_cNat
  have h3 := L.cNext_instantiates_wNat
  omega

/-- Exact Lean transcription of `nat_by_j.v`'s `Neq` (line 115):
`Neq x y := x = y → ∀ (A : Prop) (t f : A), t = f`. -/
def NeqProp {A : Prop} (x y : A) : Prop :=
  x = y → ∀ (B : Prop) (t f : B), t = f

/-- **Thorn 1b (`prop_natByJ_collapses_under_PI`)**:
In default Rocq (without `-impredicative-set`), `nat_by_j.v` compiles by placing `Nat : Prop`.
Under standard `Prop` proof irrelevance (`∀ (P : Prop) (x y : P), x = y`, consistent with CIC
and built into Lean's `Prop`), ANY `N : Prop` with `z s : N` simultaneously satisfies:
1. `z = s` (so `zero = succ zero` collapses `Nat` to a subsingleton),
2. `NeqProp z s` (so `nat_by_j.v`'s `c_zero_neq_c_succ` does **not** refute `zero = succ zero`), and
3. `¬ (z = s → False)` (making `0 ≠ 1` unprovable inside `Prop` without leaving `Prop`). -/
theorem prop_natByJ_collapses_under_PI (N : Prop) (z s : N) :
    z = s ∧ NeqProp z s ∧ ¬ (z = s → False) :=
  ⟨Subsingleton.elim z s,
   fun _ _ t f => Subsingleton.elim t f,
   fun h => h (Subsingleton.elim z s)⟩

/-! ## 3. Abstract `Wrap`-Induction, Propositional β-Laws, & Quadratic `c_next_dec` Overhead -/

/-- Abstract interface capturing the `C_Nat` / `c_next` / `c_next_ind` / `c_next_eq` ingredients
of `nat_by_j.v` (lines 119–241) inside proof-relevant `Type u`. -/
structure WrapNatAlg (A : Type u) where
  czero      : A
  csucc      : A → A
  cnext      : A → A
  cnext_zero : Id (cnext czero) czero
  cnext_succ : ∀ x, Id (cnext (csucc x)) (csucc (cnext x))
  cnext_I    : ∀ x, Id (cnext (cnext x)) (cnext x)
  cnext_ind  : ∀ (P : A → Type v),
    P czero → (∀ x, P (cnext x) → P (csucc (cnext x))) → ∀ x, P (cnext x)
  f_eq       : ∀ (x y : A), Id (cnext x) y → Id (cnext x) (cnext y)
  f_eq_refl  : ∀ (x : A) (h : Id (cnext x) x), Id Id.refl (f_eq x x h)

/-- Canonical `Wrap`-encoded natural numbers over an abstract `WrapNatAlg`. -/
abbrev WrapNat {A : Type u} (W : WrapNatAlg A) : Type u := Wrap A W.cnext

/-- Encoded `zero : WrapNat W`. -/
def wrapZero {A : Type u} (W : WrapNatAlg A) : WrapNat W :=
  ⟨W.czero, W.cnext_zero⟩

/-- Encoded `succ : WrapNat W → WrapNat W`. -/
def wrapSucc {A : Type u} (W : WrapNatAlg A) (n : WrapNat W) : WrapNat W :=
  ⟨W.csucc n.fst, Id.trans (W.cnext_succ n.fst) (Id.ap W.csucc n.snd)⟩

/-- Helper lifting `cnext x` into `WrapNat W`. -/
def toWrap {A : Type u} (W : WrapNatAlg A) (x : A) : WrapNat W :=
  ⟨W.cnext x, W.cnext_I x⟩

/-- Direct path from `⟨cnext c_n, cnext_I c_n⟩` to `⟨c_n, h₁⟩` using ONLY `J` and
`wrap_mod` (matching lines 253–255 of `nat_by_j.v`). -/
def toWrap_eq_self {A : Type u} (W : WrapNatAlg A) (n : WrapNat W) :
    Id (toWrap W n.fst) n :=
  match n with
  | ⟨c_n, h₁⟩ =>
      let rec go : ∀ {y : A} (_ : Id (W.cnext c_n) y) (hy : Id (W.cnext y) y),
          Id (toWrap W c_n) ⟨y, hy⟩
        | _, Id.refl, hy => wrap_mod W.f_eq W.f_eq_refl (W.cnext c_n) (W.cnext_I c_n) hy
      go h₁ h₁

/-- Faithful proof-relevant transcription of `nat_by_j.v`'s `ind` (lines 248–262) using
`toWrap_eq_self` and `wrap_mod` strictly via `J`. -/
def wrapInd {A : Type u} (W : WrapNatAlg A)
    (P : WrapNat W → Type v) (z : P (wrapZero W))
    (s : ∀ n, P n → P (wrapSucc W n)) (n : WrapNat W) : P n :=
  let core : P (toWrap W n.fst) :=
    W.cnext_ind (fun y => ∀ hy : Id (W.cnext y) y, P ⟨y, hy⟩)
      (fun hy => Id.transp P (wrap_mod W.f_eq W.f_eq_refl W.czero W.cnext_zero hy) z)
      (fun x ih hy =>
        let prev : WrapNat W := toWrap W x
        let stepEq : Id (wrapSucc W prev) ⟨W.csucc (W.cnext x), hy⟩ :=
          wrap_mod W.f_eq W.f_eq_refl (W.csucc (W.cnext x))
            (Id.trans (W.cnext_succ (W.cnext x)) (Id.ap W.csucc (W.cnext_I x))) hy
        Id.transp P stepEq (s prev (ih (W.cnext_I x))))
      n.fst (W.cnext_I n.fst)
  Id.transp P (toWrap_eq_self W n) core

/-- Concrete `WrapNatAlg` over Lean's `Nat` (`cnext := id`, `f_eq := natDecEqId`), certifying
`WrapNatAlg` is constructively inhabited. -/
def stdWrapNatAlg : WrapNatAlg Nat where
  czero      := 0
  csucc      := Nat.succ
  cnext      := id
  cnext_zero := Id.refl
  cnext_succ := fun _ => Id.refl
  cnext_I    := fun _ => Id.refl
  cnext_ind  := fun _ z s n => Nat.rec z s n
  f_eq       := natDecEqId
  f_eq_refl  := natDecEqId_refl

/-- Diagonal coherence law for `wrap_mod`: for ANY `Wrap A f` in arbitrary `Type u`,
`wrap_mod f_eq f_eq_refl x h h` is proof-relevantly equal to `Id.refl` purely from `J`! -/
def wrap_mod_self {A : Type u} {f : A → A}
    (f_eq : ∀ (x y : A), Id (f x) y → Id (f x) (f y))
    (f_eq_refl : ∀ (x : A) (h : Id (f x) x), Id Id.refl (f_eq x x h))
    (x : A) (h : Id (f x) x) :
    Id (wrap_mod f_eq f_eq_refl x h h) Id.refl := by
  dsimp only [wrap_mod]
  let hI : Id (wrapI f_eq h) (Id.symm (f_eq x (f x) Id.refl)) :=
    Id.ap (fun p => Id.symm (f_eq x (f x) p)) (wrapI_const_arg h)
  let he : Id (wrap f_eq ⟨x, h⟩) ⟨x, h⟩ := wrap_elim f_eq f_eq_refl ⟨x, h⟩
  have hmid : Id (Id.trans hI (Id.symm hI)) Id.refl := Id.trans_symm_right hI
  have hstep : ∀ (q : Id (wrapI f_eq h) (wrapI f_eq h)),
      Id q Id.refl →
      Id (Id.trans (Id.symm he) (Id.trans (Id.ap (fun p => (⟨f x, p⟩ : Wrap A f)) q) he)) Id.refl := by
    intro q hq
    cases hq
    exact Id.trans (Id.ap (Id.trans (Id.symm he)) (Id.refl_trans he)) (Id.symm_trans_left he)
  exact hstep _ hmid

/-- **Positive Check (`wrapInd_zero_std`)**:
On closed `0`, `wrapInd stdWrapNatAlg` computes `z` via `wrap_mod_self` (`J`-only). -/
def wrapInd_zero_std (P : WrapNat stdWrapNatAlg → Type v)
    (z : P (wrapZero stdWrapNatAlg))
    (s : ∀ n, P n → P (wrapSucc stdWrapNatAlg n)) :
    Id (wrapInd stdWrapNatAlg P z s (wrapZero stdWrapNatAlg)) z := by
  change Id
    (Id.transp P (wrap_mod natDecEqId natDecEqId_refl 0 Id.refl Id.refl)
      (Id.transp P (wrap_mod natDecEqId natDecEqId_refl 0 Id.refl Id.refl) z))
    z
  have h : ∀ (p : Id (⟨0, Id.refl⟩ : Wrap Nat id) ⟨0, Id.refl⟩),
      Id p Id.refl → Id (Id.transp P p (Id.transp P p z)) z := by
    intro p hp
    cases hp
    exact Id.refl
  exact h _ (wrap_mod_self natDecEqId natDecEqId_refl 0 Id.refl)

/-- **Positive Check (`wrapInd_succ_std`)**:
For **every** `n : WrapNat stdWrapNatAlg` (including arbitrary open `⟨k, hk⟩`), `wrapInd` satisfies
the propositional successor β-law strictly via `J` and `wrap_mod` — with zero Axiom K.
Notice why this holds only propositionally (not by `Id.refl`): it must evaluate `decEq` inside
`wrap_mod` and transport along `wrap_mod k Id.refl hk`. -/
def wrapInd_succ_std (P : WrapNat stdWrapNatAlg → Type v)
    (z : P (wrapZero stdWrapNatAlg))
    (s : ∀ n, P n → P (wrapSucc stdWrapNatAlg n))
    (n : WrapNat stdWrapNatAlg) :
    Id (wrapInd stdWrapNatAlg P z s (wrapSucc stdWrapNatAlg n))
       (s n (wrapInd stdWrapNatAlg P z s n)) := by
  rcases n with ⟨k, hk⟩
  let coreFn : (m : Nat) → ∀ hy : Id m m, P ⟨m, hy⟩ :=
    Nat.rec
      (motive := fun m => ∀ hy : Id m m, P ⟨m, hy⟩)
      (fun hy => Id.transp P (wrap_mod natDecEqId natDecEqId_refl 0 Id.refl hy) z)
      (fun x ih hy =>
        Id.transp P (wrap_mod natDecEqId natDecEqId_refl (x + 1) Id.refl hy)
          (s ⟨x, Id.refl⟩ (ih Id.refl)))
  have hcanon :
      Id (wrapInd stdWrapNatAlg P z s (wrapSucc stdWrapNatAlg ⟨k, Id.refl⟩))
         (s ⟨k, Id.refl⟩ (wrapInd stdWrapNatAlg P z s ⟨k, Id.refl⟩)) := by
    change Id
      (Id.transp P (wrap_mod natDecEqId natDecEqId_refl (k + 1) Id.refl Id.refl)
        (Id.transp P (wrap_mod natDecEqId natDecEqId_refl (k + 1) Id.refl Id.refl)
          (s ⟨k, Id.refl⟩ (coreFn k Id.refl))))
      (s ⟨k, Id.refl⟩
        (Id.transp P (wrap_mod natDecEqId natDecEqId_refl k Id.refl Id.refl) (coreFn k Id.refl)))
    have h1 : ∀ (p : Id (⟨k + 1, Id.refl⟩ : Wrap Nat id) ⟨k + 1, Id.refl⟩),
        Id p Id.refl →
        ∀ (q : Id (⟨k, Id.refl⟩ : Wrap Nat id) ⟨k, Id.refl⟩),
        Id q Id.refl →
        Id (Id.transp P p (Id.transp P p (s ⟨k, Id.refl⟩ (coreFn k Id.refl))))
           (s ⟨k, Id.refl⟩ (Id.transp P q (coreFn k Id.refl))) := by
      intro p hp q hq
      cases hp
      cases hq
      exact Id.refl
    exact h1 _ (wrap_mod_self natDecEqId natDecEqId_refl (k + 1) Id.refl) _
      (wrap_mod_self natDecEqId natDecEqId_refl k Id.refl)
  -- Transport `hcanon` from `⟨k, Id.refl⟩` to arbitrary `⟨k, hk⟩` along `wrap_mod`!
  exact Id.transp
    (fun m =>
      Id (wrapInd stdWrapNatAlg P z s (wrapSucc stdWrapNatAlg m))
         (s m (wrapInd stdWrapNatAlg P z s m)))
    (wrap_mod natDecEqId natDecEqId_refl k Id.refl hk)
    hcanon

/-- Exact comparison cost of `c_next_dec` (`nat_by_j.v`, lines 195–214):
deciding `c_next k = c_next k` traverses both `k`s in lockstep (`k + 1` recursive calls). -/
def decEqCost (k : Nat) : Nat := k + 1

/-- Total `c_next_dec` comparisons executed by `nat_by_j.v`'s `ind` across `0, 1, ..., n`
(each successor step invokes `wrap_mod c_next_eq c_next_eq_refl` at `c_succ k`, calling `c_next_dec`). -/
def indDecEqTotalCost : Nat → Nat
  | 0     => decEqCost 0
  | n + 1 => indDecEqTotalCost n + decEqCost (n + 1)

/-- **Thorn 2 (`decEq_total_comparisons_quadratic`)**:
Calling `wrap_mod` with `c_next_dec` at every successor step of `ind` incurs exact triangular
(quadratic) comparison overhead `2 * indDecEqTotalCost n = (n + 1) * (n + 2)` vs `O(n)`
primitive recursion in `box polyNat` (`indBox`). -/
theorem decEq_total_comparisons_quadratic (n : Nat) :
    2 * indDecEqTotalCost n = (n + 1) * (n + 2) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [indDecEqTotalCost, decEqCost]
    have hmul : 2 * (indDecEqTotalCost k + (k + 1 + 1)) =
        2 * indDecEqTotalCost k + 2 * (k + 2) := by omega
    rw [hmul, ih]
    have h1 : (k + 1) * (k + 2) + 2 * (k + 2) = ((k + 1) + 2) * (k + 2) :=
      (Nat.add_mul (k + 1) 2 (k + 2)).symm
    rw [h1, Nat.mul_comm]

/-! ## 4. Hedberg / Decidable-Equality Obstruction for Higher-Order Inductives -/

/-- Two-oracle query interface pairing `(f, g) : (Nat → Bool) × (Nat → Bool)`:
query `(false, n)` inspects `f n`; query `(true, n)` inspects `g n`. -/
def pairOracle (f g : Nat → Bool) : (Bool × Nat) → Bool
  | (false, n) => f n
  | (true,  n) => g n

/-- **Thorn 3 (`no_queryTree_decEq_nat_bool`)**:
No well-founded adaptive two-oracle query tree `d : QueryTree (Bool × Nat) Bool Bool` can
decide extensional equality on `Nat → Bool`. Consequently, `nat_by_j.v`'s Hedberg strategy
(`c_next_dec → c_next_eq → wrap_mod`) cannot extend to higher-order / infinitary inductive
types carrying function payloads (e.g., Brouwer ordinals `Ord := zero | succ Ord | lim (Nat → Ord)`)
without external FunExt / HoTT quotient machinery. -/
theorem no_queryTree_decEq_nat_bool (d : QueryTree (Bool × Nat) Bool Bool) :
    ¬ (∀ f g : Nat → Bool, d.eval (pairOracle f g) = true ↔ f = g) := by
  intro hdec
  let f₀ : Nat → Bool := fun _ => false
  have htrue : d.eval (pairOracle f₀ f₀) = true := (hdec f₀ f₀).mpr rfl
  let queriedNats : List Nat := (d.queries (pairOracle f₀ f₀)).map Prod.snd
  obtain ⟨m, hm⟩ := exists_fresh_nat queriedNats
  let g₁ : Nat → Bool := fun q => if q = m then true else false
  have hagree : ∀ p ∈ d.queries (pairOracle f₀ f₀), pairOracle f₀ f₀ p = pairOracle f₀ g₁ p := by
    intro ⟨b, n⟩ hmem
    have hne : n ≠ m := fun heq => hm (heq ▸ List.mem_map.mpr ⟨(b, n), hmem, rfl⟩)
    cases b with
    | false => rfl
    | true  => simp [pairOracle, f₀, g₁, hne]
  have heq_eval : d.eval (pairOracle f₀ g₁) = true := by
    rw [← d.eval_congr (pairOracle f₀ f₀) (pairOracle f₀ g₁) hagree]
    exact htrue
  have hfg : f₀ = g₁ := (hdec f₀ g₁).mp heq_eval
  have hcontra : false = true := by
    simpa [f₀, g₁] using congrFun hfg m
  cases hcontra

/-- Corollary: even fixing one argument to `fun _ => false`, no single-oracle `QueryTree`
can decide `g = (fun _ => false)`. -/
theorem no_singleOracle_decEq_nat_bool (d : QueryTree Nat Bool Bool) :
    ¬ (∀ g : Nat → Bool, d.eval g = true ↔ g = (fun _ => false)) := by
  intro hdec
  let f₀ : Nat → Bool := fun _ => false
  have htrue : d.eval f₀ = true := (hdec f₀).mpr rfl
  obtain ⟨m, hm⟩ := d.free_coordinate exists_fresh_nat f₀
  let g₁ : Nat → Bool := fun q => if q = m then true else false
  have hg₁ : d.eval g₁ = true := (hm true).trans htrue
  have hfg : g₁ = f₀ := (hdec g₁).mp hg₁
  have hcontra : true = false := by
    simpa [f₀, g₁] using congrFun hfg m
  cases hcontra

/-! ## 5. Linearity Contrast with `λ_GDS` (`natByJ_vs_linear_box_contrast`) -/

/-- **Thorn 4 (`natByJ_vs_linear_box_contrast`)**:
Synthesizes the exact structural separation between `nat_by_j.v` and `λ_GDS`'s `box polyNat`:
1. Predicative universe obstruction (`predicative_level_obstruction_natByJ`) forces impredicativity
   (`Prop` or `-impredicative-set`).
2. Inside `Prop`, `Nat` collapses under proof irrelevance (`prop_natByJ_collapses_under_PI`).
3. Per-step `c_next_dec` incurs quadratic comparison cost (`decEq_total_comparisons_quadratic`).
4. Higher-order function equality is undecidable for any well-founded `QueryTree`
   (`no_queryTree_decEq_nat_bool`), blocking Hedberg `wrap_mod` on function-branching inductives.
5. Under QTT linearity, Church numerals collapse to head bound `≤ 1`
   (`linear_church_numeral_collapse`), whereas `λ_GDS`'s strictly positive `box polyNat`
   separates every numeral, duplicates linearly via `dupBox`, and supports definitional open
   `indBox` large elimination across all cumulative `U_l` (`box_vs_linear_church_separation`). -/
theorem natByJ_vs_linear_box_contrast (l : Nat) :
    (PredicativeNatByJLevels → False) ∧
    (∀ (N : Prop) (z s : N), z = s ∧ NeqProp z s ∧ ¬ (z = s → False)) ∧
    (∀ n : Nat, 2 * indDecEqTotalCost n = (n + 1) * (n + 2)) ∧
    (∀ d : QueryTree (Bool × Nat) Bool Bool,
      ¬ (∀ f g : Nat → Bool, d.eval (pairOracle f g) = true ↔ f = g)) ∧
    (∀ t, DisplayedSelf.Core.HasQType [] [] t (DisplayedSelf.Core.Parametricity.linearChurch l) →
      DisplayedSelf.Core.Conv (DisplayedSelf.Core.Parametricity.applyThree t) (.app .one (.var 1) (.var 0))) ∧
    (∀ m n : Nat, m ≠ n → ¬ DisplayedSelf.Core.Conv (DisplayedSelf.Core.natLit m) (DisplayedSelf.Core.natLit n)) ∧
    DisplayedSelf.Core.HasQType [] []
      (DisplayedSelf.Core.FunctorialBox.dupBox DisplayedSelf.Functorial.Dilemma.polyNat)
      (.pi .one DisplayedSelf.Core.natTy (.sigma .one DisplayedSelf.Core.natTy DisplayedSelf.Core.natTy)) := by
  have hsep := box_vs_linear_church_separation l
  exact ⟨predicative_level_obstruction_natByJ, prop_natByJ_collapses_under_PI,
    decEq_total_comparisons_quadratic, no_queryTree_decEq_nat_bool,
    hsep.1, hsep.2.2.2.2.1, hsep.2.2.2.2.2.1⟩

end DisplayedSelf.Audit.NatByJ
