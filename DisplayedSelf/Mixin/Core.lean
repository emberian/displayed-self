/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Mixin.Grades

/-!
# Quantitative + Lax-Partiality Dependent Core (`DisplayedSelf.Mixin.Core`)

This module mechanizes `λ_QComp`, the core dependent calculus underlying Graded Modal
Dependent Mixins (`λ_GMix`). It combines two orthogonal modal boundaries within a single
de Bruijn dependent type theory:

1. **Quantitative Type Theory (McBride 2016; Atkey LICS 2018; Abel–Danielsson–Eriksson
   ICFP 2023 / JFP 2026)**:
   Every type-formation judgement (`HasZeroType Γ A (.univ l)`) lives in the `0`-graded
   contemplative world (`0 • Γ ⊢^0 A : U_l`). In particular, `Π (x :^q A), B` checks its
   codomain under `0 • Γ, x :^0 A ⊢^0 B : U_l`. Consequently, substituting a term `a`
   into `B[x := a]` scales `a`'s runtime usage by `0`, preserving `0 • Γ ⊢^0 B[x := a] : U_l`
   even when `q = 0` and `x` occurs multiple times in `B`—closing the zero-grade leakage
   bug exhibited in naive graded MLTT formulations.

2. **Lax Computation Modality `Comp A` (Moggi 1991; Casinghino–Sjöberg–Weirich POPL 2014)**:
   General open recursion (`fixComp A body`) is confined to the monadic type `Comp A`,
   keeping pure dependent types normalizing and separate from general recursive loops,
   while scaling captured outer assumptions by `ω` (`ω • γ`) so that recursive loops can
   never capture and duplicate/discard linear `1`-custody resources.
-/

namespace DisplayedSelf.Mixin.Core

open DisplayedSelf.Mixin.Grades

/-! ## Universe Levels & Core Term Syntax -/

/-- Universe maximum over the two-level hierarchy `U₀ : U₁` (`Fin 2`). -/
def uMax (l₁ l₂ : Fin 2) : Fin 2 :=
  if l₁ = 1 ∨ l₂ = 1 then 1 else 0

/-- Core expressions of `λ_QComp` (de Bruijn indexed). -/
inductive Term where
  /-- De Bruijn variable `ix`. -/
  | var (ix : Nat)
  /-- Universe `U_l` (`l ∈ {0, 1}`, with `U₀ : U₁`). -/
  | univ (l : Fin 2)
  /-- Graded dependent function type `Π (x :^q A), B`. -/
  | pi (q : Grade) (A B : Term)
  /-- Graded lambda abstraction `λ (x :^q A). body`. -/
  | lam (q : Grade) (A body : Term)
  /-- Graded application `f ^q a`. -/
  | app (q : Grade) (f a : Term)
  /-- Graded dependent pair (tensor Σ) type `Σ (x :^q A), B`. -/
  | sigma (q : Grade) (A B : Term)
  /-- Graded dependent pair introduction `(a :^q A, b : B[a])`. -/
  | pair (q : Grade) (A B a b : Term)
  /-- Graded dependent pair elimination `let (x :^q, y) =^r scrut in body` with motive `C`. -/
  | letPair (q r : Grade) (C scrut body : Term)
  /-- Natural number type `Nat : U₀`. -/
  | nat
  /-- Zero constructor `0 : Nat`. -/
  | zeroNat
  /-- Successor constructor `succ n : Nat`. -/
  | succNat (n : Term)
  /-- Dependent `Nat` recursor (supporting large elimination into `U_l`). -/
  | natElim (C z s n : Term)
  /-- Boolean type `Bool : U₀`. -/
  | bool
  /-- Boolean `true : Bool`. -/
  | trueB
  /-- Boolean `false : Bool`. -/
  | falseB
  /-- Dependent `Bool` conditional with motive `C`. -/
  | ifDep (C cond t f : Term)
  /-- Intensional identity type `Eq A x y : U_l`. -/
  | eqTy (A x y : Term)
  /-- Reflexivity proof `refl x : Eq A x x`. -/
  | refl (x : Term)
  /-- Empty type `Empty : U₀`. -/
  | empty
  /-- Lax partial computation modality `Comp A : U_l`. -/
  | comp (A : Term)
  /-- Pure monadic return `ret e : Comp A`. -/
  | ret (e : Term)
  /-- Monadic sequential bind `let x :^q ← m in k`. -/
  | bindComp (q : Grade) (m k : Term)
  /-- General open recursion `fix (self :^ω Comp A). body`. -/
  | fixComp (A body : Term)
  deriving DecidableEq, Repr, Inhabited

/-- Typing context mapping de Bruijn indices (`0` = innermost) to unshifted types. -/
abbrev Ctx := List Term

/-- Total context lookup by de Bruijn index. -/
def lookupCtx {α : Type} : List α → Nat → Option α
  | [], _         => none
  | x :: _, 0     => some x
  | _ :: xs, i + 1 => lookupCtx xs i

/-- Encodes a `Nat` literal as iterated `.succNat` over `.zeroNat`. -/
def natLit : Nat → Term
  | 0     => .zeroNat
  | n + 1 => .succNat (natLit n)

/-- Syntactic boolean test for whether de Bruijn index `k` occurs free in `t`. -/
def freeIn (k : Nat) : Term → Bool
  | .var i                => decide (i = k)
  | .univ _               => false
  | .pi _ A B             => freeIn k A || freeIn (k + 1) B
  | .lam _ A body         => freeIn k A || freeIn (k + 1) body
  | .app _ f a            => freeIn k f || freeIn k a
  | .sigma _ A B          => freeIn k A || freeIn (k + 1) B
  | .pair _ A B a b       => freeIn k A || freeIn (k + 1) B || freeIn k a || freeIn k b
  | .letPair _ _ C s body => freeIn (k + 1) C || freeIn k s || freeIn (k + 2) body
  | .nat | .zeroNat       => false
  | .succNat n            => freeIn k n
  | .natElim C z s n      => freeIn (k + 1) C || freeIn k z || freeIn k s || freeIn k n
  | .bool | .trueB | .falseB => false
  | .ifDep C c t f        => freeIn (k + 1) C || freeIn k c || freeIn k t || freeIn k f
  | .eqTy A x y           => freeIn k A || freeIn k x || freeIn k y
  | .refl x               => freeIn k x
  | .empty                => false
  | .comp A               => freeIn k A
  | .ret e                => freeIn k e
  | .bindComp _ m body    => freeIn k m || freeIn (k + 1) body
  | .fixComp A body       => freeIn k A || freeIn (k + 1) body

/-! ## Parallel Renaming & Substitution Algebra (Autosubst Style) -/

/-- Lifts a renaming `ξ : Nat → Nat` under one binder. -/
def liftRen (ξ : Nat → Nat) : Nat → Nat
  | 0     => 0
  | i + 1 => ξ i + 1

/-- Iterated binder lift `liftRenN d ξ`. -/
def liftRenN : Nat → (Nat → Nat) → Nat → Nat
  | 0, ξ     => ξ
  | d + 1, ξ => liftRen (liftRenN d ξ)

/-- Applies a parallel variable renaming `ξ` to `t`. -/
def rename (ξ : Nat → Nat) : Term → Term
  | .var i                => .var (ξ i)
  | .univ l               => .univ l
  | .pi q A B             => .pi q (rename ξ A) (rename (liftRen ξ) B)
  | .lam q A body         => .lam q (rename ξ A) (rename (liftRen ξ) body)
  | .app q f a            => .app q (rename ξ f) (rename ξ a)
  | .sigma q A B          => .sigma q (rename ξ A) (rename (liftRen ξ) B)
  | .pair q A B a b       => .pair q (rename ξ A) (rename (liftRen ξ) B) (rename ξ a) (rename ξ b)
  | .letPair q r C s body =>
      .letPair q r (rename (liftRen ξ) C) (rename ξ s) (rename (liftRen (liftRen ξ)) body)
  | .nat                  => .nat
  | .zeroNat              => .zeroNat
  | .succNat n            => .succNat (rename ξ n)
  | .natElim C z s n      =>
      .natElim (rename (liftRen ξ) C) (rename ξ z) (rename ξ s) (rename ξ n)
  | .bool                 => .bool
  | .trueB                => .trueB
  | .falseB               => .falseB
  | .ifDep C c t f        =>
      .ifDep (rename (liftRen ξ) C) (rename ξ c) (rename ξ t) (rename ξ f)
  | .eqTy A x y           => .eqTy (rename ξ A) (rename ξ x) (rename ξ y)
  | .refl x               => .refl (rename ξ x)
  | .empty                => .empty
  | .comp A               => .comp (rename ξ A)
  | .ret e                => .ret (rename ξ e)
  | .bindComp q m body    => .bindComp q (rename ξ m) (rename (liftRen ξ) body)
  | .fixComp A body       => .fixComp (rename ξ A) (rename (liftRen ξ) body)

/-- Identity substitution `varSub i = .var i`. -/
def varSub (i : Nat) : Term := .var i

/-- Prepends `u` at index `0` in front of substitution `σ`. -/
def consSub (u : Term) (σ : Nat → Term) : Nat → Term
  | 0     => u
  | i + 1 => σ i

/-- Lifts a parallel substitution `σ` under one binder. -/
def liftSub (σ : Nat → Term) : Nat → Term
  | 0     => .var 0
  | i + 1 => rename (· + 1) (σ i)

/-- Applies a parallel substitution `σ` to `t`. -/
def psubst (σ : Nat → Term) : Term → Term
  | .var i                => σ i
  | .univ l               => .univ l
  | .pi q A B             => .pi q (psubst σ A) (psubst (liftSub σ) B)
  | .lam q A body         => .lam q (psubst σ A) (psubst (liftSub σ) body)
  | .app q f a            => .app q (psubst σ f) (psubst σ a)
  | .sigma q A B          => .sigma q (psubst σ A) (psubst (liftSub σ) B)
  | .pair q A B a b       => .pair q (psubst σ A) (psubst (liftSub σ) B) (psubst σ a) (psubst σ b)
  | .letPair q r C s body =>
      .letPair q r (psubst (liftSub σ) C) (psubst σ s) (psubst (liftSub (liftSub σ)) body)
  | .nat                  => .nat
  | .zeroNat              => .zeroNat
  | .succNat n            => .succNat (psubst σ n)
  | .natElim C z s n      =>
      .natElim (psubst (liftSub σ) C) (psubst σ z) (psubst σ s) (psubst σ n)
  | .bool                 => .bool
  | .trueB                => .trueB
  | .falseB               => .falseB
  | .ifDep C c t f        =>
      .ifDep (psubst (liftSub σ) C) (psubst σ c) (psubst σ t) (psubst σ f)
  | .eqTy A x y           => .eqTy (psubst σ A) (psubst σ x) (psubst σ y)
  | .refl x               => .refl (psubst σ x)
  | .empty                => .empty
  | .comp A               => .comp (psubst σ A)
  | .ret e                => .ret (psubst σ e)
  | .bindComp q m body    => .bindComp q (psubst σ m) (psubst (liftSub σ) body)
  | .fixComp A body       => .fixComp (psubst σ A) (psubst (liftSub σ) body)

/-- Single substitution replacing de Bruijn index `0` with `u`. -/
def subst0 (u t : Term) : Term :=
  psubst (consSub u varSub) t

/-- Two-variable substitution replacing index `0` with `b` and index `1` with `a`
(matching `letPair` binder order `B :: A :: Γ`). -/
def subst2 (a b t : Term) : Term :=
  psubst (consSub b (consSub a varSub)) t

/-- Shifts free variables `≥ c` up by `1` (`shiftRen c`). -/
def shiftRen (c : Nat) (i : Nat) : Nat :=
  if i < c then i else i + 1

/-- Shifts free variables `≥ c` up by `1` in `t`. -/
def shiftAt (c : Nat) (t : Term) : Term :=
  rename (shiftRen c) t

/-- Substitutes index `k` with `rename (· + k) a` and decrements indices `> k`. -/
def substAtSub (k : Nat) (a : Term) (i : Nat) : Term :=
  if i < k then .var i
  else if i = k then rename (· + k) a
  else .var (i - 1)

/-- Substitutes variable at depth `k` with `a` (which lives `k` binders out). -/
def substAt (k : Nat) (a t : Term) : Term :=
  psubst (substAtSub k a) t

/-- Motive of `letPair` specialized to `pair q A B (var 1) (var 0)` in `B :: A :: Γ`. -/
def pairMotive (q : Grade) (A B C : Term) : Term :=
  let p := Term.pair q (rename (· + 2) A) (rename (liftRen (· + 2)) B) (.var 1) (.var 0)
  psubst (consSub p (fun j => .var (j + 2))) C

/-- Motive of `natElim` step case specialized to `succ (var 1)` in `C :: Nat :: Γ`. -/
def succMotive (C : Term) : Term :=
  psubst (consSub (.succNat (.var 1)) (fun j => .var (j + 2))) C

/-! ## Extensionality & Composition Laws for `rename` and `psubst` -/

theorem liftRen_ext {ξ₁ ξ₂ : Nat → Nat} (h : ∀ i, ξ₁ i = ξ₂ i) :
    ∀ i, liftRen ξ₁ i = liftRen ξ₂ i
  | 0     => rfl
  | i + 1 => congrArg (· + 1) (h i)

theorem rename_ext {ξ₁ ξ₂ : Nat → Nat} (t : Term) (h : ∀ i, ξ₁ i = ξ₂ i) :
    rename ξ₁ t = rename ξ₂ t := by
  induction t generalizing ξ₁ ξ₂ with
  | var i => exact congrArg Term.var (h i)
  | univ _ | nat | zeroNat | bool | trueB | falseB | empty => rfl
  | pi _ _ _ ihA ihB => simp [rename, ihA h, ihB (liftRen_ext h)]
  | lam _ _ _ ihA ihB => simp [rename, ihA h, ihB (liftRen_ext h)]
  | app _ _ _ ihf iha => simp [rename, ihf h, iha h]
  | sigma _ _ _ ihA ihB => simp [rename, ihA h, ihB (liftRen_ext h)]
  | pair _ _ _ _ _ ihA ihB iha ihb => simp [rename, ihA h, ihB (liftRen_ext h), iha h, ihb h]
  | letPair _ _ _ _ _ ihC ihs ihb =>
      simp [rename, ihC (liftRen_ext h), ihs h, ihb (liftRen_ext (liftRen_ext h))]
  | succNat _ ihn => simp [rename, ihn h]
  | natElim _ _ _ _ ihC ihz ihs ihn =>
      simp [rename, ihC (liftRen_ext h), ihz h, ihs h, ihn h]
  | ifDep _ _ _ _ ihC ihc iht ihf =>
      simp [rename, ihC (liftRen_ext h), ihc h, iht h, ihf h]
  | eqTy _ _ _ ihA ihx ihy => simp [rename, ihA h, ihx h, ihy h]
  | refl _ ihx => simp [rename, ihx h]
  | comp _ ihA => simp [rename, ihA h]
  | ret _ ihe => simp [rename, ihe h]
  | bindComp _ _ _ ihm ihk => simp [rename, ihm h, ihk (liftRen_ext h)]
  | fixComp _ _ ihA ihb => simp [rename, ihA h, ihb (liftRen_ext h)]

theorem rename_id (t : Term) : rename (fun i => i) t = t := by
  induction t with
  | var _ | univ _ | nat | zeroNat | bool | trueB | falseB | empty => rfl
  | pi _ A B ihA ihB =>
    have hl : ∀ i, liftRen (fun j => j) i = i := fun | 0 => rfl | _ + 1 => rfl
    simp [rename, ihA, rename_ext B hl, ihB]
  | lam _ A b ihA ihB =>
    have hl : ∀ i, liftRen (fun j => j) i = i := fun | 0 => rfl | _ + 1 => rfl
    simp [rename, ihA, rename_ext b hl, ihB]
  | app _ _ _ ihf iha => simp [rename, ihf, iha]
  | sigma _ A B ihA ihB =>
    have hl : ∀ i, liftRen (fun j => j) i = i := fun | 0 => rfl | _ + 1 => rfl
    simp [rename, ihA, rename_ext B hl, ihB]
  | pair _ A B _ _ ihA ihB iha ihb =>
    have hl : ∀ i, liftRen (fun j => j) i = i := fun | 0 => rfl | _ + 1 => rfl
    simp [rename, ihA, rename_ext B hl, ihB, iha, ihb]
  | letPair _ _ C _ body ihC ihs ihb =>
    have hl : ∀ i, liftRen (fun j => j) i = i := fun | 0 => rfl | _ + 1 => rfl
    have hl2 : ∀ i, liftRen (liftRen (fun j => j)) i = i := fun i => (liftRen_ext hl i).trans (hl i)
    simp [rename, rename_ext C hl, ihC, ihs, rename_ext body hl2, ihb]
  | succNat _ ihn => simp [rename, ihn]
  | natElim C _ _ _ ihC ihz ihs ihn =>
    have hl : ∀ i, liftRen (fun j => j) i = i := fun | 0 => rfl | _ + 1 => rfl
    simp [rename, rename_ext C hl, ihC, ihz, ihs, ihn]
  | ifDep C _ _ _ ihC ihc iht ihf =>
    have hl : ∀ i, liftRen (fun j => j) i = i := fun | 0 => rfl | _ + 1 => rfl
    simp [rename, rename_ext C hl, ihC, ihc, iht, ihf]
  | eqTy _ _ _ ihA ihx ihy => simp [rename, ihA, ihx, ihy]
  | refl _ ihx => simp [rename, ihx]
  | comp _ ihA => simp [rename, ihA]
  | ret _ ihe => simp [rename, ihe]
  | bindComp _ _ body ihm ihk =>
    have hl : ∀ i, liftRen (fun j => j) i = i := fun | 0 => rfl | _ + 1 => rfl
    simp [rename, ihm, rename_ext body hl, ihk]
  | fixComp _ body ihA ihb =>
    have hl : ∀ i, liftRen (fun j => j) i = i := fun | 0 => rfl | _ + 1 => rfl
    simp [rename, ihA, rename_ext body hl, ihb]

theorem rename_rename (ξ₁ ξ₂ : Nat → Nat) (t : Term) :
    rename ξ₁ (rename ξ₂ t) = rename (fun i => ξ₁ (ξ₂ i)) t := by
  induction t generalizing ξ₁ ξ₂ with
  | var _ | univ _ | nat | zeroNat | bool | trueB | falseB | empty => rfl
  | pi _ _ B ihA ihB =>
    have hl : ∀ i, liftRen ξ₁ (liftRen ξ₂ i) = liftRen (fun j => ξ₁ (ξ₂ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, ihA, ihB] ; exact rename_ext B hl
  | lam _ _ body ihA ihB =>
    have hl : ∀ i, liftRen ξ₁ (liftRen ξ₂ i) = liftRen (fun j => ξ₁ (ξ₂ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, ihA, ihB] ; exact rename_ext body hl
  | app _ _ _ ihf iha => simp [rename, ihf, iha]
  | sigma _ _ B ihA ihB =>
    have hl : ∀ i, liftRen ξ₁ (liftRen ξ₂ i) = liftRen (fun j => ξ₁ (ξ₂ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, ihA, ihB] ; exact rename_ext B hl
  | pair _ _ B _ _ ihA ihB iha ihb =>
    have hl : ∀ i, liftRen ξ₁ (liftRen ξ₂ i) = liftRen (fun j => ξ₁ (ξ₂ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, ihA, ihB, iha, ihb] ; exact rename_ext B hl
  | letPair _ _ C _ body ihC ihs ihb =>
    have hl : ∀ i, liftRen ξ₁ (liftRen ξ₂ i) = liftRen (fun j => ξ₁ (ξ₂ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    have hl2 : ∀ i, liftRen (liftRen ξ₁) (liftRen (liftRen ξ₂) i) =
        liftRen (liftRen (fun j => ξ₁ (ξ₂ j))) i :=
      fun | 0 => rfl | 1 => rfl | _ + 2 => rfl
    simp [rename, ihC, ihs, ihb, rename_ext C hl, rename_ext body hl2]
  | succNat _ ihn => simp [rename, ihn]
  | natElim C _ _ _ ihC ihz ihs ihn =>
    have hl : ∀ i, liftRen ξ₁ (liftRen ξ₂ i) = liftRen (fun j => ξ₁ (ξ₂ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, ihC, ihz, ihs, ihn, rename_ext C hl]
  | ifDep C _ _ _ ihC ihc iht ihf =>
    have hl : ∀ i, liftRen ξ₁ (liftRen ξ₂ i) = liftRen (fun j => ξ₁ (ξ₂ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, ihC, ihc, iht, ihf, rename_ext C hl]
  | eqTy _ _ _ ihA ihx ihy => simp [rename, ihA, ihx, ihy]
  | refl _ ihx => simp [rename, ihx]
  | comp _ ihA => simp [rename, ihA]
  | ret _ ihe => simp [rename, ihe]
  | bindComp _ _ body ihm ihk =>
    have hl : ∀ i, liftRen ξ₁ (liftRen ξ₂ i) = liftRen (fun j => ξ₁ (ξ₂ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, ihm, ihk, rename_ext body hl]
  | fixComp _ body ihA ihb =>
    have hl : ∀ i, liftRen ξ₁ (liftRen ξ₂ i) = liftRen (fun j => ξ₁ (ξ₂ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, ihA, ihb, rename_ext body hl]

theorem liftSub_ext {σ₁ σ₂ : Nat → Term} (h : ∀ i, σ₁ i = σ₂ i) :
    ∀ i, liftSub σ₁ i = liftSub σ₂ i
  | 0     => rfl
  | i + 1 => congrArg (rename (· + 1)) (h i)

theorem psubst_ext {σ₁ σ₂ : Nat → Term} (t : Term) (h : ∀ i, σ₁ i = σ₂ i) :
    psubst σ₁ t = psubst σ₂ t := by
  induction t generalizing σ₁ σ₂ with
  | var i => exact h i
  | univ _ | nat | zeroNat | bool | trueB | falseB | empty => rfl
  | pi _ _ _ ihA ihB => simp [psubst, ihA h, ihB (liftSub_ext h)]
  | lam _ _ _ ihA ihB => simp [psubst, ihA h, ihB (liftSub_ext h)]
  | app _ _ _ ihf iha => simp [psubst, ihf h, iha h]
  | sigma _ _ _ ihA ihB => simp [psubst, ihA h, ihB (liftSub_ext h)]
  | pair _ _ _ _ _ ihA ihB iha ihb => simp [psubst, ihA h, ihB (liftSub_ext h), iha h, ihb h]
  | letPair _ _ _ _ _ ihC ihs ihb =>
      simp [psubst, ihC (liftSub_ext h), ihs h, ihb (liftSub_ext (liftSub_ext h))]
  | succNat _ ihn => simp [psubst, ihn h]
  | natElim _ _ _ _ ihC ihz ihs ihn =>
      simp [psubst, ihC (liftSub_ext h), ihz h, ihs h, ihn h]
  | ifDep _ _ _ _ ihC ihc iht ihf =>
      simp [psubst, ihC (liftSub_ext h), ihc h, iht h, ihf h]
  | eqTy _ _ _ ihA ihx ihy => simp [psubst, ihA h, ihx h, ihy h]
  | refl _ ihx => simp [psubst, ihx h]
  | comp _ ihA => simp [psubst, ihA h]
  | ret _ ihe => simp [psubst, ihe h]
  | bindComp _ _ _ ihm ihk => simp [psubst, ihm h, ihk (liftSub_ext h)]
  | fixComp _ _ ihA ihb => simp [psubst, ihA h, ihb (liftSub_ext h)]

theorem psubst_varSub (t : Term) : psubst varSub t = t := by
  induction t with
  | var _ | univ _ | nat | zeroNat | bool | trueB | falseB | empty => rfl
  | pi _ _ B ihA ihB =>
    have hl : ∀ i, liftSub varSub i = varSub i := fun | 0 => rfl | _ + 1 => rfl
    simp [psubst, ihA, psubst_ext B hl, ihB]
  | lam _ _ body ihA ihB =>
    have hl : ∀ i, liftSub varSub i = varSub i := fun | 0 => rfl | _ + 1 => rfl
    simp [psubst, ihA, psubst_ext body hl, ihB]
  | app _ _ _ ihf iha => simp [psubst, ihf, iha]
  | sigma _ _ B ihA ihB =>
    have hl : ∀ i, liftSub varSub i = varSub i := fun | 0 => rfl | _ + 1 => rfl
    simp [psubst, ihA, psubst_ext B hl, ihB]
  | pair _ _ B _ _ ihA ihB iha ihb =>
    have hl : ∀ i, liftSub varSub i = varSub i := fun | 0 => rfl | _ + 1 => rfl
    simp [psubst, ihA, psubst_ext B hl, ihB, iha, ihb]
  | letPair _ _ C _ body ihC ihs ihb =>
    have hl : ∀ i, liftSub varSub i = varSub i := fun | 0 => rfl | _ + 1 => rfl
    have hl2 : ∀ i, liftSub (liftSub varSub) i = varSub i := fun i => (liftSub_ext hl i).trans (hl i)
    simp [psubst, psubst_ext C hl, ihC, ihs, psubst_ext body hl2, ihb]
  | succNat _ ihn => simp [psubst, ihn]
  | natElim C _ _ _ ihC ihz ihs ihn =>
    have hl : ∀ i, liftSub varSub i = varSub i := fun | 0 => rfl | _ + 1 => rfl
    simp [psubst, psubst_ext C hl, ihC, ihz, ihs, ihn]
  | ifDep C _ _ _ ihC ihc iht ihf =>
    have hl : ∀ i, liftSub varSub i = varSub i := fun | 0 => rfl | _ + 1 => rfl
    simp [psubst, psubst_ext C hl, ihC, ihc, iht, ihf]
  | eqTy _ _ _ ihA ihx ihy => simp [psubst, ihA, ihx, ihy]
  | refl _ ihx => simp [psubst, ihx]
  | comp _ ihA => simp [psubst, ihA]
  | ret _ ihe => simp [psubst, ihe]
  | bindComp _ _ body ihm ihk =>
    have hl : ∀ i, liftSub varSub i = varSub i := fun | 0 => rfl | _ + 1 => rfl
    simp [psubst, ihm, psubst_ext body hl, ihk]
  | fixComp _ body ihA ihb =>
    have hl : ∀ i, liftSub varSub i = varSub i := fun | 0 => rfl | _ + 1 => rfl
    simp [psubst, ihA, psubst_ext body hl, ihb]

theorem psubst_rename (σ : Nat → Term) (ξ : Nat → Nat) (t : Term) :
    psubst σ (rename ξ t) = psubst (fun i => σ (ξ i)) t := by
  induction t generalizing σ ξ with
  | var _ | univ _ | nat | zeroNat | bool | trueB | falseB | empty => rfl
  | pi _ _ B ihA ihB =>
    have hl : ∀ i, liftSub σ (liftRen ξ i) = liftSub (fun j => σ (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, psubst, ihA, ihB, psubst_ext B hl]
  | lam _ _ body ihA ihB =>
    have hl : ∀ i, liftSub σ (liftRen ξ i) = liftSub (fun j => σ (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, psubst, ihA, ihB, psubst_ext body hl]
  | app _ _ _ ihf iha => simp [rename, psubst, ihf, iha]
  | sigma _ _ B ihA ihB =>
    have hl : ∀ i, liftSub σ (liftRen ξ i) = liftSub (fun j => σ (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, psubst, ihA, ihB, psubst_ext B hl]
  | pair _ _ B _ _ ihA ihB iha ihb =>
    have hl : ∀ i, liftSub σ (liftRen ξ i) = liftSub (fun j => σ (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, psubst, ihA, ihB, iha, ihb, psubst_ext B hl]
  | letPair _ _ C _ body ihC ihs ihb =>
    have hl : ∀ i, liftSub σ (liftRen ξ i) = liftSub (fun j => σ (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    have hl2 : ∀ i, liftSub (liftSub σ) (liftRen (liftRen ξ) i) =
        liftSub (liftSub (fun j => σ (ξ j))) i :=
      fun | 0 => rfl | 1 => rfl | _ + 2 => rfl
    simp [rename, psubst, ihC, ihs, ihb, psubst_ext C hl, psubst_ext body hl2]
  | succNat _ ihn => simp [rename, psubst, ihn]
  | natElim C _ _ _ ihC ihz ihs ihn =>
    have hl : ∀ i, liftSub σ (liftRen ξ i) = liftSub (fun j => σ (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, psubst, ihC, ihz, ihs, ihn, psubst_ext C hl]
  | ifDep C _ _ _ ihC ihc iht ihf =>
    have hl : ∀ i, liftSub σ (liftRen ξ i) = liftSub (fun j => σ (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, psubst, ihC, ihc, iht, ihf, psubst_ext C hl]
  | eqTy _ _ _ ihA ihx ihy => simp [rename, psubst, ihA, ihx, ihy]
  | refl _ ihx => simp [rename, psubst, ihx]
  | comp _ ihA => simp [rename, psubst, ihA]
  | ret _ ihe => simp [rename, psubst, ihe]
  | bindComp _ _ body ihm ihk =>
    have hl : ∀ i, liftSub σ (liftRen ξ i) = liftSub (fun j => σ (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, psubst, ihm, ihk, psubst_ext body hl]
  | fixComp _ body ihA ihb =>
    have hl : ∀ i, liftSub σ (liftRen ξ i) = liftSub (fun j => σ (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, psubst, ihA, ihb, psubst_ext body hl]

theorem rename_psubst (ξ : Nat → Nat) (σ : Nat → Term) (t : Term) :
    rename ξ (psubst σ t) = psubst (fun i => rename ξ (σ i)) t := by
  have hcomm : ∀ (ζ : Nat → Nat) (τ : Nat → Term) (i : Nat),
      rename (liftRen ζ) (liftSub τ i) = liftSub (fun j => rename ζ (τ j)) i := by
    intro ζ τ i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [liftSub]
      rw [rename_rename, rename_rename]
      exact rename_ext (τ i) (fun _ => rfl)
  induction t generalizing ξ σ with
  | var _ | univ _ | nat | zeroNat | bool | trueB | falseB | empty => rfl
  | pi _ _ B ihA ihB =>
    simp [psubst, rename, ihA, ihB, psubst_ext B (hcomm ξ σ)]
  | lam _ _ body ihA ihB =>
    simp [psubst, rename, ihA, ihB, psubst_ext body (hcomm ξ σ)]
  | app _ _ _ ihf iha => simp [psubst, rename, ihf, iha]
  | sigma _ _ B ihA ihB =>
    simp [psubst, rename, ihA, ihB, psubst_ext B (hcomm ξ σ)]
  | pair _ _ B _ _ ihA ihB iha ihb =>
    simp [psubst, rename, ihA, ihB, iha, ihb, psubst_ext B (hcomm ξ σ)]
  | letPair _ _ C _ body ihC ihs ihb =>
    have h2 : ∀ i, rename (liftRen (liftRen ξ)) (liftSub (liftSub σ) i) =
        liftSub (liftSub (fun j => rename ξ (σ j))) i := fun i =>
      (hcomm (liftRen ξ) (liftSub σ) i).trans (liftSub_ext (hcomm ξ σ) i)
    simp [psubst, rename, ihC, ihs, ihb, psubst_ext C (hcomm ξ σ), psubst_ext body h2]
  | succNat _ ihn => simp [psubst, rename, ihn]
  | natElim C _ _ _ ihC ihz ihs ihn =>
    simp [psubst, rename, ihC, ihz, ihs, ihn, psubst_ext C (hcomm ξ σ)]
  | ifDep C _ _ _ ihC ihc iht ihf =>
    simp [psubst, rename, ihC, ihc, iht, ihf, psubst_ext C (hcomm ξ σ)]
  | eqTy _ _ _ ihA ihx ihy => simp [psubst, rename, ihA, ihx, ihy]
  | refl _ ihx => simp [psubst, rename, ihx]
  | comp _ ihA => simp [psubst, rename, ihA]
  | ret _ ihe => simp [psubst, rename, ihe]
  | bindComp _ _ body ihm ihk =>
    simp [psubst, rename, ihm, ihk, psubst_ext body (hcomm ξ σ)]
  | fixComp _ body ihA ihb =>
    simp [psubst, rename, ihA, ihb, psubst_ext body (hcomm ξ σ)]

theorem psubst_psubst (σ₁ σ₂ : Nat → Term) (t : Term) :
    psubst σ₁ (psubst σ₂ t) = psubst (fun i => psubst σ₁ (σ₂ i)) t := by
  have hcomm : ∀ (τ₁ τ₂ : Nat → Term) (i : Nat),
      psubst (liftSub τ₁) (liftSub τ₂ i) = liftSub (fun j => psubst τ₁ (τ₂ j)) i := by
    intro τ₁ τ₂ i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [liftSub]
      rw [psubst_rename, rename_psubst]
      exact psubst_ext (τ₂ i) (fun _ => rfl)
  induction t generalizing σ₁ σ₂ with
  | var _ | univ _ | nat | zeroNat | bool | trueB | falseB | empty => rfl
  | pi _ _ B ihA ihB =>
    simp [psubst, ihA, ihB, psubst_ext B (hcomm σ₁ σ₂)]
  | lam _ _ body ihA ihB =>
    simp [psubst, ihA, ihB, psubst_ext body (hcomm σ₁ σ₂)]
  | app _ _ _ ihf iha => simp [psubst, ihf, iha]
  | sigma _ _ B ihA ihB =>
    simp [psubst, ihA, ihB, psubst_ext B (hcomm σ₁ σ₂)]
  | pair _ _ B _ _ ihA ihB iha ihb =>
    simp [psubst, ihA, ihB, iha, ihb, psubst_ext B (hcomm σ₁ σ₂)]
  | letPair _ _ C _ body ihC ihs ihb =>
    have h2 : ∀ i, psubst (liftSub (liftSub σ₁)) (liftSub (liftSub σ₂) i) =
        liftSub (liftSub (fun j => psubst σ₁ (σ₂ j))) i := fun i =>
      (hcomm (liftSub σ₁) (liftSub σ₂) i).trans (liftSub_ext (hcomm σ₁ σ₂) i)
    simp [psubst, ihC, ihs, ihb, psubst_ext C (hcomm σ₁ σ₂), psubst_ext body h2]
  | succNat _ ihn => simp [psubst, ihn]
  | natElim C _ _ _ ihC ihz ihs ihn =>
    simp [psubst, ihC, ihz, ihs, ihn, psubst_ext C (hcomm σ₁ σ₂)]
  | ifDep C _ _ _ ihC ihc iht ihf =>
    simp [psubst, ihC, ihc, iht, ihf, psubst_ext C (hcomm σ₁ σ₂)]
  | eqTy _ _ _ ihA ihx ihy => simp [psubst, ihA, ihx, ihy]
  | refl _ ihx => simp [psubst, ihx]
  | comp _ ihA => simp [psubst, ihA]
  | ret _ ihe => simp [psubst, ihe]
  | bindComp _ _ body ihm ihk =>
    simp [psubst, ihm, ihk, psubst_ext body (hcomm σ₁ σ₂)]
  | fixComp _ body ihA ihb =>
    simp [psubst, ihA, ihb, psubst_ext body (hcomm σ₁ σ₂)]

/-! ### Derived Substitution Identities -/

theorem rename_eq_psubst (ξ : Nat → Nat) (t : Term) :
    rename ξ t = psubst (fun i => .var (ξ i)) t := by
  induction t generalizing ξ with
  | var _ | univ _ | nat | zeroNat | bool | trueB | falseB | empty => rfl
  | pi _ _ B ihA ihB =>
    have hl : ∀ i, (Term.var (liftRen ξ i)) = liftSub (fun j => .var (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, psubst, ihA, ihB, psubst_ext B hl]
  | lam _ _ body ihA ihB =>
    have hl : ∀ i, (Term.var (liftRen ξ i)) = liftSub (fun j => .var (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, psubst, ihA, ihB, psubst_ext body hl]
  | app _ _ _ ihf iha => simp [rename, psubst, ihf, iha]
  | sigma _ _ B ihA ihB =>
    have hl : ∀ i, (Term.var (liftRen ξ i)) = liftSub (fun j => .var (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, psubst, ihA, ihB, psubst_ext B hl]
  | pair _ _ B _ _ ihA ihB iha ihb =>
    have hl : ∀ i, (Term.var (liftRen ξ i)) = liftSub (fun j => .var (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, psubst, ihA, ihB, iha, ihb, psubst_ext B hl]
  | letPair _ _ C _ body ihC ihs ihb =>
    have hl : ∀ i, (Term.var (liftRen ξ i)) = liftSub (fun j => .var (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    have hl2 : ∀ i, (Term.var (liftRen (liftRen ξ) i)) =
        liftSub (liftSub (fun j => .var (ξ j))) i :=
      fun | 0 => rfl | 1 => rfl | _ + 2 => rfl
    simp [rename, psubst, ihC, ihs, ihb, psubst_ext C hl, psubst_ext body hl2]
  | succNat _ ihn => simp [rename, psubst, ihn]
  | natElim C _ _ _ ihC ihz ihs ihn =>
    have hl : ∀ i, (Term.var (liftRen ξ i)) = liftSub (fun j => .var (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, psubst, ihC, ihz, ihs, ihn, psubst_ext C hl]
  | ifDep C _ _ _ ihC ihc iht ihf =>
    have hl : ∀ i, (Term.var (liftRen ξ i)) = liftSub (fun j => .var (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, psubst, ihC, ihc, iht, ihf, psubst_ext C hl]
  | eqTy _ _ _ ihA ihx ihy => simp [rename, psubst, ihA, ihx, ihy]
  | refl _ ihx => simp [rename, psubst, ihx]
  | comp _ ihA => simp [rename, psubst, ihA]
  | ret _ ihe => simp [rename, psubst, ihe]
  | bindComp _ _ body ihm ihk =>
    have hl : ∀ i, (Term.var (liftRen ξ i)) = liftSub (fun j => .var (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, psubst, ihm, ihk, psubst_ext body hl]
  | fixComp _ body ihA ihb =>
    have hl : ∀ i, (Term.var (liftRen ξ i)) = liftSub (fun j => .var (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rename, psubst, ihA, ihb, psubst_ext body hl]

theorem subst0_rename_one (u t : Term) :
    subst0 u (rename (· + 1) t) = t := by
  simp only [subst0]
  rw [psubst_rename]
  exact (psubst_ext t (fun _ => rfl)).trans (psubst_varSub t)

theorem subst2_eq_iterated (a b t : Term) :
    subst2 a b t = subst0 a (psubst (consSub (rename (· + 1) b) (liftSub varSub)) t) := by
  simp only [subst2, subst0]
  rw [psubst_psubst]
  apply psubst_ext
  intro i
  cases i with
  | zero => exact (subst0_rename_one a b).symm
  | succ i =>
    cases i <;> rfl

theorem subst2_pairMotive (q : Grade) (A B C a b : Term) :
    subst2 a b (pairMotive q A B C) = subst0 (.pair q A B a b) C := by
  simp only [subst2, pairMotive, subst0]
  rw [psubst_psubst]
  apply psubst_ext
  intro i
  cases i with
  | zero =>
    simp only [consSub, psubst]
    have hA : psubst (consSub b (consSub a varSub)) (rename (· + 2) A) = A := by
      rw [psubst_rename]
      exact (psubst_ext A (fun _ => rfl)).trans (psubst_varSub A)
    have hB : psubst (liftSub (consSub b (consSub a varSub))) (rename (liftRen (· + 2)) B) = B := by
      rw [psubst_rename]
      have hl : ∀ j, liftSub (consSub b (consSub a varSub)) (liftRen (· + 2) j) = varSub j :=
        fun | 0 => rfl | _ + 1 => rfl
      exact (psubst_ext B hl).trans (psubst_varSub B)
    rw [hA, hB]
  | succ j => rfl

theorem subst_succMotive (C m ih : Term) :
    subst0 ih (psubst (liftSub (consSub m varSub)) (succMotive C)) =
    subst0 (.succNat m) C := by
  simp only [subst0, succMotive]
  rw [psubst_psubst, psubst_psubst]
  apply psubst_ext
  intro i
  cases i with
  | zero =>
    simp only [consSub, psubst, liftSub]
    exact congrArg Term.succNat (subst0_rename_one ih m)
  | succ j => rfl

theorem substAt_zero (a t : Term) : substAt 0 a t = subst0 a t := by
  simp only [substAt, subst0]
  apply psubst_ext
  intro i
  cases i with
  | zero =>
    simp only [substAtSub, Nat.lt_irrefl, ite_false, consSub]
    exact rename_id a
  | succ i =>
    simp [substAtSub, consSub, varSub]

theorem liftSub_substAtSub (k : Nat) (a : Term) :
    ∀ i, liftSub (substAtSub k a) i = substAtSub (k + 1) a i := by
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [liftSub, substAtSub]
    by_cases hlt : i < k
    · have hlt' : i + 1 < k + 1 := Nat.succ_lt_succ hlt
      simp [hlt, hlt', rename]
    · by_cases heq : i = k
      · subst heq
        simp only [Nat.lt_irrefl, ite_false, ite_true]
        rw [rename_rename]
        exact rename_ext a (fun j => Nat.add_assoc j i 1)
      · have hlt' : ¬ (i + 1 < k + 1) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
        have heq' : ¬ (i + 1 = k + 1) := fun h => heq (Nat.succ.inj h)
        have hpos : 0 < i := by omega
        simp only [hlt, heq, hlt', heq', ite_false, rename]
        exact congrArg Term.var (by omega)

theorem liftRen_shiftRen (c : Nat) :
    ∀ i, liftRen (shiftRen c) i = shiftRen (c + 1) i := by
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [liftRen, shiftRen]
    by_cases h : i < c
    · have h' : i + 1 < c + 1 := Nat.succ_lt_succ h
      simp [h, h']
    · have h' : ¬ (i + 1 < c + 1) := fun h1 => h (Nat.lt_of_succ_lt_succ h1)
      simp [h, h']

theorem substAt_subst0_comm (k : Nat) (a u t : Term) :
    substAt k a (subst0 u t) = subst0 (substAt k a u) (substAt (k + 1) a t) := by
  simp only [substAt, subst0]
  rw [psubst_psubst, psubst_psubst]
  apply psubst_ext
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [consSub, varSub, psubst]
    by_cases hlt : i < k
    · have hlt' : i + 1 < k + 1 := Nat.succ_lt_succ hlt
      simp only [substAtSub, hlt, hlt', ite_true]
      rfl
    · by_cases heq : i = k
      · subst heq
        simp only [substAtSub, Nat.lt_irrefl, ite_false, ite_true]
        rw [psubst_rename]
        exact (rename_eq_psubst (· + i) a).trans (psubst_ext a (fun _ => rfl))
      · have hlt' : ¬ (i + 1 < k + 1) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
        have heq' : ¬ (i + 1 = k + 1) := fun h => heq (Nat.succ.inj h)
        simp only [substAtSub, hlt, heq, hlt', heq', ite_false]
        have hidx : i + 1 - 1 = (i - 1) + 1 := by omega
        rw [hidx]
        rfl

theorem substAt_subst2_comm (k : Nat) (v a b t : Term) :
    substAt k v (subst2 a b t) =
    subst2 (substAt k v a) (substAt k v b) (substAt (k + 2) v t) := by
  simp only [substAt, subst2]
  rw [psubst_psubst, psubst_psubst]
  apply psubst_ext
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [consSub, varSub, psubst]
      by_cases hlt : i < k
      · have h2 : i + 2 < k + 2 := Nat.succ_lt_succ (Nat.succ_lt_succ hlt)
        simp only [substAtSub, hlt, h2, ite_true]
        rfl
      · by_cases heq : i = k
        · subst heq
          have hlt2 : ¬ (i + 2 < i + 2) := Nat.lt_irrefl _
          simp only [substAtSub, Nat.lt_irrefl, hlt2, ite_false, ite_true]
          rw [psubst_rename]
          exact (rename_eq_psubst (· + i) v).trans (psubst_ext v (fun _ => rfl))
        · have h2 : ¬ (i + 2 < k + 2) := fun h => hlt (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))
          have heq2 : ¬ (i + 2 = k + 2) := fun h => heq (Nat.succ.inj (Nat.succ.inj h))
          simp only [substAtSub, hlt, heq, h2, heq2, ite_false]
          have hidx : i + 2 - 1 = (i - 1) + 2 := by omega
          rw [hidx]
          rfl

theorem shiftAt_subst0_comm (c : Nat) (u t : Term) :
    shiftAt c (subst0 u t) = subst0 (shiftAt c u) (shiftAt (c + 1) t) := by
  simp only [shiftAt, subst0]
  rw [rename_psubst, psubst_rename]
  apply psubst_ext
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [consSub, varSub, rename]
    by_cases hlt : i < c
    · have h1 : i + 1 < c + 1 := Nat.succ_lt_succ hlt
      simp only [shiftRen, hlt, h1, ite_true]
    · have h1 : ¬ (i + 1 < c + 1) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
      simp only [shiftRen, hlt, h1, ite_false]

/-! ## Small-Step Operational Reduction (`Step`) -/

/-- Small-step operational semantics of `λ_QComp`, covering pure β/ι-reductions,
monadic `bindComp`/`ret` sequencing, and `fixComp` open-recursion unfolding. -/
inductive Step : Term → Term → Prop where
  | appFun {q : Grade} {f f' a : Term} :
      Step f f' → Step (.app q f a) (.app q f' a)
  | appBeta {q : Grade} {A body a : Term} :
      Step (.app q (.lam q A body) a) (subst0 a body)
  | letPairScrut {q r : Grade} {C s s' body : Term} :
      Step s s' → Step (.letPair q r C s body) (.letPair q r C s' body)
  | letPairBeta {q r : Grade} {C A B a b body : Term} :
      Step (.letPair q r C (.pair q A B a b) body) (subst2 a b body)
  | natElimScrut {C z s n n' : Term} :
      Step n n' → Step (.natElim C z s n) (.natElim C z s n')
  | natElimZero {C z s : Term} :
      Step (.natElim C z s .zeroNat) z
  | natElimSucc {C z s m : Term} :
      Step (.natElim C z s (.succNat m)) (.app .one (.app .omega s m) (.natElim C z s m))
  | ifCond {C c c' t f : Term} :
      Step c c' → Step (.ifDep C c t f) (.ifDep C c' t f)
  | ifTrue {C t f : Term} :
      Step (.ifDep C .trueB t f) t
  | ifFalse {C t f : Term} :
      Step (.ifDep C .falseB t f) f
  | succCong {n n' : Term} :
      Step n n' → Step (.succNat n) (.succNat n')
  | retCong {e e' : Term} :
      Step e e' → Step (.ret e) (.ret e')
  | bindLeft {q : Grade} {m m' k : Term} :
      Step m m' → Step (.bindComp q m k) (.bindComp q m' k)
  | bindRet {q : Grade} {v k : Term} :
      Step (.bindComp q (.ret v) k) (subst0 v k)
  | fixUnfold {A body : Term} :
      Step (.fixComp A body) (subst0 (.fixComp A body) body)

/-- Reflexive-transitive closure of `Step`. -/
inductive Steps : Term → Term → Prop where
  | refl (t : Term) : Steps t t
  | step {t₁ t₂ t₃ : Term} : Step t₁ t₂ → Steps t₂ t₃ → Steps t₁ t₃

theorem Steps.trans {t₁ t₂ t₃ : Term} (h₁ : Steps t₁ t₂) (h₂ : Steps t₂ t₃) :
    Steps t₁ t₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact Steps.step hs (ih h₂)

/-! ## Parallel Reduction (`ParRed`), Complete Development, & Confluence (`Conv`) -/

/-- Parallel reduction across all subterms (Takahashi 1995), used to establish
Church–Rosser confluence and constructor injectivity for definitional conversion `Conv`. -/
inductive ParRed : Term → Term → Prop where
  | var (i : Nat) : ParRed (.var i) (.var i)
  | univ (l : Fin 2) : ParRed (.univ l) (.univ l)
  | pi {q : Grade} {A A' B B' : Term} :
      ParRed A A' → ParRed B B' → ParRed (.pi q A B) (.pi q A' B')
  | lam {q : Grade} {A A' body body' : Term} :
      ParRed A A' → ParRed body body' → ParRed (.lam q A body) (.lam q A' body')
  | appCong {q : Grade} {f f' a a' : Term} :
      ParRed f f' → ParRed a a' → ParRed (.app q f a) (.app q f' a')
  | appBeta {q : Grade} {A body body' a a' : Term} :
      ParRed body body' → ParRed a a' →
      ParRed (.app q (.lam q A body) a) (subst0 a' body')
  | sigma {q : Grade} {A A' B B' : Term} :
      ParRed A A' → ParRed B B' → ParRed (.sigma q A B) (.sigma q A' B')
  | pair {q : Grade} {A A' B B' a a' b b' : Term} :
      ParRed A A' → ParRed B B' → ParRed a a' → ParRed b b' →
      ParRed (.pair q A B a b) (.pair q A' B' a' b')
  | letPairCong {q r : Grade} {C C' s s' body body' : Term} :
      ParRed C C' → ParRed s s' → ParRed body body' →
      ParRed (.letPair q r C s body) (.letPair q r C' s' body')
  | letPairBeta {q r : Grade} {C A B a a' b b' body body' : Term} :
      ParRed a a' → ParRed b b' → ParRed body body' →
      ParRed (.letPair q r C (.pair q A B a b) body) (subst2 a' b' body')
  | nat : ParRed .nat .nat
  | zeroNat : ParRed .zeroNat .zeroNat
  | succNat {n n' : Term} : ParRed n n' → ParRed (.succNat n) (.succNat n')
  | natElimCong {C C' z z' s s' n n' : Term} :
      ParRed C C' → ParRed z z' → ParRed s s' → ParRed n n' →
      ParRed (.natElim C z s n) (.natElim C' z' s' n')
  | natElimZero {C z z' s : Term} :
      ParRed z z' → ParRed (.natElim C z s .zeroNat) z'
  | natElimSucc {C C' z z' s s' m m' : Term} :
      ParRed C C' → ParRed z z' → ParRed s s' → ParRed m m' →
      ParRed (.natElim C z s (.succNat m))
        (.app .one (.app .omega s' m') (.natElim C' z' s' m'))
  | bool : ParRed .bool .bool
  | trueB : ParRed .trueB .trueB
  | falseB : ParRed .falseB .falseB
  | ifCong {C C' c c' t t' f f' : Term} :
      ParRed C C' → ParRed c c' → ParRed t t' → ParRed f f' →
      ParRed (.ifDep C c t f) (.ifDep C' c' t' f')
  | ifTrue {C t t' f : Term} :
      ParRed t t' → ParRed (.ifDep C .trueB t f) t'
  | ifFalse {C t f f' : Term} :
      ParRed f f' → ParRed (.ifDep C .falseB t f) f'
  | eqTy {A A' x x' y y' : Term} :
      ParRed A A' → ParRed x x' → ParRed y y' →
      ParRed (.eqTy A x y) (.eqTy A' x' y')
  | reflCong {x x' : Term} : ParRed x x' → ParRed (.refl x) (.refl x')
  | empty : ParRed .empty .empty
  | comp {A A' : Term} : ParRed A A' → ParRed (.comp A) (.comp A')
  | ret {e e' : Term} : ParRed e e' → ParRed (.ret e) (.ret e')
  | bindCong {q : Grade} {m m' k k' : Term} :
      ParRed m m' → ParRed k k' → ParRed (.bindComp q m k) (.bindComp q m' k')
  | bindRet {q : Grade} {v v' k k' : Term} :
      ParRed v v' → ParRed k k' → ParRed (.bindComp q (.ret v) k) (subst0 v' k')
  | fixCong {A A' body body' : Term} :
      ParRed A A' → ParRed body body' → ParRed (.fixComp A body) (.fixComp A' body')
  | fixBeta {A A' body body' : Term} :
      ParRed A A' → ParRed body body' →
      ParRed (.fixComp A body) (subst0 (.fixComp A' body') body')

theorem ParRed.refl (t : Term) : ParRed t t := by
  induction t with
  | var i => exact ParRed.var i
  | univ l => exact ParRed.univ l
  | pi _ _ _ ihA ihB => exact ParRed.pi ihA ihB
  | lam _ _ _ ihA ihB => exact ParRed.lam ihA ihB
  | app _ _ _ ihf iha => exact ParRed.appCong ihf iha
  | sigma _ _ _ ihA ihB => exact ParRed.sigma ihA ihB
  | pair _ _ _ _ _ ihA ihB iha ihb => exact ParRed.pair ihA ihB iha ihb
  | letPair _ _ _ _ _ ihC ihs ihb => exact ParRed.letPairCong ihC ihs ihb
  | nat => exact ParRed.nat
  | zeroNat => exact ParRed.zeroNat
  | succNat _ ihn => exact ParRed.succNat ihn
  | natElim _ _ _ _ ihC ihz ihs ihn => exact ParRed.natElimCong ihC ihz ihs ihn
  | bool => exact ParRed.bool
  | trueB => exact ParRed.trueB
  | falseB => exact ParRed.falseB
  | ifDep _ _ _ _ ihC ihc iht ihf => exact ParRed.ifCong ihC ihc iht ihf
  | eqTy _ _ _ ihA ihx ihy => exact ParRed.eqTy ihA ihx ihy
  | refl _ ihx => exact ParRed.reflCong ihx
  | empty => exact ParRed.empty
  | comp _ ihA => exact ParRed.comp ihA
  | ret _ ihe => exact ParRed.ret ihe
  | bindComp _ _ _ ihm ihk => exact ParRed.bindCong ihm ihk
  | fixComp _ _ ihA ihb => exact ParRed.fixCong ihA ihb

theorem step_to_parRed {t t' : Term} (h : Step t t') : ParRed t t' := by
  induction h with
  | appFun _ ih => exact ParRed.appCong ih (ParRed.refl _)
  | appBeta => exact ParRed.appBeta (ParRed.refl _) (ParRed.refl _)
  | letPairScrut _ ih => exact ParRed.letPairCong (ParRed.refl _) ih (ParRed.refl _)
  | letPairBeta => exact ParRed.letPairBeta (ParRed.refl _) (ParRed.refl _) (ParRed.refl _)
  | natElimScrut _ ih =>
      exact ParRed.natElimCong (ParRed.refl _) (ParRed.refl _) (ParRed.refl _) ih
  | natElimZero => exact ParRed.natElimZero (ParRed.refl _)
  | natElimSucc =>
      exact ParRed.natElimSucc (ParRed.refl _) (ParRed.refl _) (ParRed.refl _) (ParRed.refl _)
  | ifCond _ ih => exact ParRed.ifCong (ParRed.refl _) ih (ParRed.refl _) (ParRed.refl _)
  | ifTrue => exact ParRed.ifTrue (ParRed.refl _)
  | ifFalse => exact ParRed.ifFalse (ParRed.refl _)
  | succCong _ ih => exact ParRed.succNat ih
  | retCong _ ih => exact ParRed.ret ih
  | bindLeft _ ih => exact ParRed.bindCong ih (ParRed.refl _)
  | bindRet => exact ParRed.bindRet (ParRed.refl _) (ParRed.refl _)
  | fixUnfold => exact ParRed.fixBeta (ParRed.refl _) (ParRed.refl _)

theorem ParRed.rename {t t' : Term} (ξ : Nat → Nat) (h : ParRed t t') :
    ParRed (Core.rename ξ t) (Core.rename ξ t') := by
  induction h generalizing ξ with
  | var i => exact ParRed.var (ξ i)
  | univ l => exact ParRed.univ l
  | pi _ _ ihA ihB => exact ParRed.pi (ihA ξ) (ihB (liftRen ξ))
  | lam _ _ ihA ihB => exact ParRed.lam (ihA ξ) (ihB (liftRen ξ))
  | appCong _ _ ihf iha => exact ParRed.appCong (ihf ξ) (iha ξ)
  | @appBeta q A body body' a a' _ _ ihb iha =>
    have heq : Core.rename ξ (subst0 a' body') =
        subst0 (Core.rename ξ a') (Core.rename (liftRen ξ) body') := by
      simp only [subst0]
      rw [rename_psubst, psubst_rename]
      apply psubst_ext
      intro i; cases i <;> rfl
    rw [heq]
    exact ParRed.appBeta (ihb (liftRen ξ)) (iha ξ)
  | sigma _ _ ihA ihB => exact ParRed.sigma (ihA ξ) (ihB (liftRen ξ))
  | pair _ _ _ _ ihA ihB iha ihb =>
      exact ParRed.pair (ihA ξ) (ihB (liftRen ξ)) (iha ξ) (ihb ξ)
  | letPairCong _ _ _ ihC ihs ihb =>
      exact ParRed.letPairCong (ihC (liftRen ξ)) (ihs ξ) (ihb (liftRen (liftRen ξ)))
  | @letPairBeta q r C A B a a' b b' body body' _ _ _ iha ihb ihbody =>
    have heq : Core.rename ξ (subst2 a' b' body') =
        subst2 (Core.rename ξ a') (Core.rename ξ b') (Core.rename (liftRen (liftRen ξ)) body') := by
      simp only [subst2]
      rw [rename_psubst, psubst_rename]
      apply psubst_ext
      intro i; cases i with | zero => rfl | succ i => cases i <;> rfl
    rw [heq]
    exact ParRed.letPairBeta (iha ξ) (ihb ξ) (ihbody (liftRen (liftRen ξ)))
  | nat => exact ParRed.nat
  | zeroNat => exact ParRed.zeroNat
  | succNat _ ihn => exact ParRed.succNat (ihn ξ)
  | natElimCong _ _ _ _ ihC ihz ihs ihn =>
      exact ParRed.natElimCong (ihC (liftRen ξ)) (ihz ξ) (ihs ξ) (ihn ξ)
  | natElimZero _ ihz => exact ParRed.natElimZero (ihz ξ)
  | natElimSucc _ _ _ _ ihC ihz ihs ihm =>
      exact ParRed.natElimSucc (ihC (liftRen ξ)) (ihz ξ) (ihs ξ) (ihm ξ)
  | bool => exact ParRed.bool
  | trueB => exact ParRed.trueB
  | falseB => exact ParRed.falseB
  | ifCong _ _ _ _ ihC ihc iht ihf =>
      exact ParRed.ifCong (ihC (liftRen ξ)) (ihc ξ) (iht ξ) (ihf ξ)
  | ifTrue _ iht => exact ParRed.ifTrue (iht ξ)
  | ifFalse _ ihf => exact ParRed.ifFalse (ihf ξ)
  | eqTy _ _ _ ihA ihx ihy => exact ParRed.eqTy (ihA ξ) (ihx ξ) (ihy ξ)
  | reflCong _ ihx => exact ParRed.reflCong (ihx ξ)
  | empty => exact ParRed.empty
  | comp _ ihA => exact ParRed.comp (ihA ξ)
  | ret _ ihe => exact ParRed.ret (ihe ξ)
  | bindCong _ _ ihm ihk => exact ParRed.bindCong (ihm ξ) (ihk (liftRen ξ))
  | @bindRet q v v' k k' _ _ ihv ihk =>
    have heq : Core.rename ξ (subst0 v' k') =
        subst0 (Core.rename ξ v') (Core.rename (liftRen ξ) k') := by
      simp only [subst0]
      rw [rename_psubst, psubst_rename]
      apply psubst_ext
      intro i; cases i <;> rfl
    rw [heq]
    exact ParRed.bindRet (ihv ξ) (ihk (liftRen ξ))
  | fixCong _ _ ihA ihb => exact ParRed.fixCong (ihA ξ) (ihb (liftRen ξ))
  | @fixBeta A A' body body' _ _ ihA ihb =>
    have heq : Core.rename ξ (subst0 (.fixComp A' body') body') =
        subst0 (.fixComp (Core.rename ξ A') (Core.rename (liftRen ξ) body'))
          (Core.rename (liftRen ξ) body') := by
      simp only [subst0]
      rw [rename_psubst, psubst_rename]
      apply psubst_ext
      intro i; cases i <;> rfl
    rw [heq]
    exact ParRed.fixBeta (ihA ξ) (ihb (liftRen ξ))

theorem ParRed.liftSub {σ₁ σ₂ : Nat → Term} (hσ : ∀ i, ParRed (σ₁ i) (σ₂ i)) :
    ∀ i, ParRed (Core.liftSub σ₁ i) (Core.liftSub σ₂ i)
  | 0     => ParRed.var 0
  | i + 1 => ParRed.rename (· + 1) (hσ i)

theorem ParRed.psubst {σ₁ σ₂ : Nat → Term} {t₁ t₂ : Term}
    (hσ : ∀ i, ParRed (σ₁ i) (σ₂ i)) (ht : ParRed t₁ t₂) :
    ParRed (Core.psubst σ₁ t₁) (Core.psubst σ₂ t₂) := by
  induction ht generalizing σ₁ σ₂ with
  | var i => exact hσ i
  | univ l => exact ParRed.univ l
  | pi _ _ ihA ihB => exact ParRed.pi (ihA hσ) (ihB (ParRed.liftSub hσ))
  | lam _ _ ihA ihB => exact ParRed.lam (ihA hσ) (ihB (ParRed.liftSub hσ))
  | appCong _ _ ihf iha => exact ParRed.appCong (ihf hσ) (iha hσ)
  | @appBeta q A body body' a a' _ _ ihb iha =>
    have heq : Core.psubst σ₂ (subst0 a' body') =
        subst0 (Core.psubst σ₂ a') (Core.psubst (Core.liftSub σ₂) body') := by
      simp only [subst0]
      rw [psubst_psubst, psubst_psubst]
      apply psubst_ext
      intro i
      cases i with
      | zero => rfl
      | succ i => exact (subst0_rename_one (Core.psubst σ₂ a') (σ₂ i)).symm
    rw [heq]
    exact ParRed.appBeta (ihb (ParRed.liftSub hσ)) (iha hσ)
  | sigma _ _ ihA ihB => exact ParRed.sigma (ihA hσ) (ihB (ParRed.liftSub hσ))
  | pair _ _ _ _ ihA ihB iha ihb =>
      exact ParRed.pair (ihA hσ) (ihB (ParRed.liftSub hσ)) (iha hσ) (ihb hσ)
  | letPairCong _ _ _ ihC ihs ihb =>
      exact ParRed.letPairCong (ihC (ParRed.liftSub hσ)) (ihs hσ)
        (ihb (ParRed.liftSub (ParRed.liftSub hσ)))
  | @letPairBeta q r C A B a a' b b' body body' _ _ _ iha ihb ihbody =>
    have heq : Core.psubst σ₂ (subst2 a' b' body') =
        subst2 (Core.psubst σ₂ a') (Core.psubst σ₂ b')
          (Core.psubst (Core.liftSub (Core.liftSub σ₂)) body') := by
      simp only [subst2]
      rw [psubst_psubst, psubst_psubst]
      apply psubst_ext
      intro i
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i =>
          simp only [consSub, varSub, Core.liftSub]
          rw [psubst_rename, psubst_rename]
          exact (psubst_ext (σ₂ i) (fun _ => rfl)).trans (psubst_varSub (σ₂ i)) |>.symm
    rw [heq]
    exact ParRed.letPairBeta (iha hσ) (ihb hσ) (ihbody (ParRed.liftSub (ParRed.liftSub hσ)))
  | nat => exact ParRed.nat
  | zeroNat => exact ParRed.zeroNat
  | succNat _ ihn => exact ParRed.succNat (ihn hσ)
  | natElimCong _ _ _ _ ihC ihz ihs ihn =>
      exact ParRed.natElimCong (ihC (ParRed.liftSub hσ)) (ihz hσ) (ihs hσ) (ihn hσ)
  | natElimZero _ ihz => exact ParRed.natElimZero (ihz hσ)
  | natElimSucc _ _ _ _ ihC ihz ihs ihm =>
      exact ParRed.natElimSucc (ihC (ParRed.liftSub hσ)) (ihz hσ) (ihs hσ) (ihm hσ)
  | bool => exact ParRed.bool
  | trueB => exact ParRed.trueB
  | falseB => exact ParRed.falseB
  | ifCong _ _ _ _ ihC ihc iht ihf =>
      exact ParRed.ifCong (ihC (ParRed.liftSub hσ)) (ihc hσ) (iht hσ) (ihf hσ)
  | ifTrue _ iht => exact ParRed.ifTrue (iht hσ)
  | ifFalse _ ihf => exact ParRed.ifFalse (ihf hσ)
  | eqTy _ _ _ ihA ihx ihy => exact ParRed.eqTy (ihA hσ) (ihx hσ) (ihy hσ)
  | reflCong _ ihx => exact ParRed.reflCong (ihx hσ)
  | empty => exact ParRed.empty
  | comp _ ihA => exact ParRed.comp (ihA hσ)
  | ret _ ihe => exact ParRed.ret (ihe hσ)
  | bindCong _ _ ihm ihk => exact ParRed.bindCong (ihm hσ) (ihk (ParRed.liftSub hσ))
  | @bindRet q v v' k k' _ _ ihv ihk =>
    have heq : Core.psubst σ₂ (subst0 v' k') =
        subst0 (Core.psubst σ₂ v') (Core.psubst (Core.liftSub σ₂) k') := by
      simp only [subst0]
      rw [psubst_psubst, psubst_psubst]
      apply psubst_ext
      intro i
      cases i with
      | zero => rfl
      | succ i => exact (subst0_rename_one (Core.psubst σ₂ v') (σ₂ i)).symm
    rw [heq]
    exact ParRed.bindRet (ihv hσ) (ihk (ParRed.liftSub hσ))
  | fixCong _ _ ihA ihb => exact ParRed.fixCong (ihA hσ) (ihb (ParRed.liftSub hσ))
  | @fixBeta A A' body body' _ _ ihA ihb =>
    have heq : Core.psubst σ₂ (subst0 (.fixComp A' body') body') =
        subst0 (.fixComp (Core.psubst σ₂ A') (Core.psubst (Core.liftSub σ₂) body'))
          (Core.psubst (Core.liftSub σ₂) body') := by
      simp only [subst0]
      rw [psubst_psubst, psubst_psubst]
      apply psubst_ext
      intro i
      cases i with
      | zero => rfl
      | succ i =>
        exact (subst0_rename_one
          (.fixComp (Core.psubst σ₂ A') (Core.psubst (Core.liftSub σ₂) body')) (σ₂ i)).symm
    rw [heq]
    exact ParRed.fixBeta (ihA hσ) (ihb (ParRed.liftSub hσ))

theorem ParRed.subst0 {u₁ u₂ t₁ t₂ : Term} (hu : ParRed u₁ u₂) (ht : ParRed t₁ t₂) :
    ParRed (Core.subst0 u₁ t₁) (Core.subst0 u₂ t₂) :=
  ParRed.psubst (fun | 0 => hu | i + 1 => ParRed.var i) ht

theorem ParRed.subst2 {a₁ a₂ b₁ b₂ t₁ t₂ : Term}
    (ha : ParRed a₁ a₂) (hb : ParRed b₁ b₂) (ht : ParRed t₁ t₂) :
    ParRed (Core.subst2 a₁ b₁ t₁) (Core.subst2 a₂ b₂ t₂) :=
  ParRed.psubst (fun | 0 => hb | 1 => ha | i + 2 => ParRed.var i) ht

/-- Takahashi's complete development `completeDev t`, contracting all visible redexes in `t`. -/
def completeDev : Term → Term
  | .var i => .var i
  | .univ l => .univ l
  | .pi q A B => .pi q (completeDev A) (completeDev B)
  | .lam q A body => .lam q (completeDev A) (completeDev body)
  | .app q (.lam q' A body) a =>
      if q = q' then
        subst0 (completeDev a) (completeDev body)
      else
        .app q (.lam q' (completeDev A) (completeDev body)) (completeDev a)
  | .app q f a => .app q (completeDev f) (completeDev a)
  | .sigma q A B => .sigma q (completeDev A) (completeDev B)
  | .pair q A B a b =>
      .pair q (completeDev A) (completeDev B) (completeDev a) (completeDev b)
  | .letPair q r C (.pair q' A B a b) body =>
      if q = q' then
        subst2 (completeDev a) (completeDev b) (completeDev body)
      else
        .letPair q r (completeDev C)
          (.pair q' (completeDev A) (completeDev B) (completeDev a) (completeDev b))
          (completeDev body)
  | .letPair q r C s body =>
      .letPair q r (completeDev C) (completeDev s) (completeDev body)
  | .nat => .nat
  | .zeroNat => .zeroNat
  | .succNat n => .succNat (completeDev n)
  | .natElim _ z _ .zeroNat => completeDev z
  | .natElim C z s (.succNat m) =>
      .app .one (.app .omega (completeDev s) (completeDev m))
        (.natElim (completeDev C) (completeDev z) (completeDev s) (completeDev m))
  | .natElim C z s n =>
      .natElim (completeDev C) (completeDev z) (completeDev s) (completeDev n)
  | .bool => .bool
  | .trueB => .trueB
  | .falseB => .falseB
  | .ifDep _ .trueB t _ => completeDev t
  | .ifDep _ .falseB _ f => completeDev f
  | .ifDep C c t f => .ifDep (completeDev C) (completeDev c) (completeDev t) (completeDev f)
  | .eqTy A x y => .eqTy (completeDev A) (completeDev x) (completeDev y)
  | .refl x => .refl (completeDev x)
  | .empty => .empty
  | .comp A => .comp (completeDev A)
  | .ret e => .ret (completeDev e)
  | .bindComp _ (.ret v) k => subst0 (completeDev v) (completeDev k)
  | .bindComp q m k => .bindComp q (completeDev m) (completeDev k)
  | .fixComp A body => subst0 (.fixComp (completeDev A) (completeDev body)) (completeDev body)

/-- Takahashi's triangle property: any parallel reduct `t'` of `t` reduces in one parallel
step to `completeDev t`. -/
theorem parRed_triangle {t t' : Term} (h : ParRed t t') : ParRed t' (completeDev t) := by
  induction h with
  | var i => exact ParRed.var i
  | univ l => exact ParRed.univ l
  | pi _ _ ihA ihB => exact ParRed.pi ihA ihB
  | lam _ _ ihA ihB => exact ParRed.lam ihA ihB
  | @appCong q f f' a a' hf _ ihf iha =>
    cases f with
    | lam q' A body =>
      cases hf with
      | lam hA hbody =>
        by_cases hq : q = q'
        · subst hq
          simp only [completeDev, ite_true]
          exact ParRed.appBeta (by cases ihf with | lam _ ihb => exact ihb) iha
        · simp only [completeDev, hq, ite_false]
          exact ParRed.appCong ihf iha
    | _ => exact ParRed.appCong ihf iha
  | @appBeta q A body body' a a' _ _ ihb iha =>
    simp only [completeDev, ite_true]
    exact ParRed.subst0 iha ihb
  | sigma _ _ ihA ihB => exact ParRed.sigma ihA ihB
  | pair _ _ _ _ ihA ihB iha ihb => exact ParRed.pair ihA ihB iha ihb
  | @letPairCong q r C C' s s' body body' _ hs _ ihC ihs ihb =>
    cases s with
    | pair q' A B a b =>
      cases hs with
      | pair _ _ ha hb =>
        by_cases hq : q = q'
        · subst hq
          simp only [completeDev, ite_true]
          cases ihs with
          | pair _ _ iha ihb' =>
            exact ParRed.letPairBeta iha ihb' ihb
        · simp only [completeDev, hq, ite_false]
          exact ParRed.letPairCong ihC ihs ihb
    | _ => exact ParRed.letPairCong ihC ihs ihb
  | letPairBeta _ _ _ iha ihb ihbody =>
    simp only [completeDev, ite_true]
    exact ParRed.subst2 iha ihb ihbody
  | nat => exact ParRed.nat
  | zeroNat => exact ParRed.zeroNat
  | succNat _ ihn => exact ParRed.succNat ihn
  | @natElimCong C C' z z' s s' n n' _ _ _ hn ihC ihz ihs ihn =>
    cases n with
    | zeroNat =>
      cases hn
      exact ParRed.natElimZero ihz
    | succNat m =>
      cases hn with
      | succNat hm =>
        cases ihn with
        | succNat ihm =>
          exact ParRed.natElimSucc ihC ihz ihs ihm
    | _ => exact ParRed.natElimCong ihC ihz ihs ihn
  | natElimZero _ ihz => exact ihz
  | natElimSucc _ _ _ _ ihC ihz ihs ihm =>
    exact ParRed.appCong (ParRed.appCong ihs ihm) (ParRed.natElimCong ihC ihz ihs ihm)
  | bool => exact ParRed.bool
  | trueB => exact ParRed.trueB
  | falseB => exact ParRed.falseB
  | @ifCong C C' c c' t t' f f' _ hc _ _ ihC ihc iht ihf =>
    cases c with
    | trueB =>
      cases hc
      exact ParRed.ifTrue iht
    | falseB =>
      cases hc
      exact ParRed.ifFalse ihf
    | _ => exact ParRed.ifCong ihC ihc iht ihf
  | ifTrue _ iht => exact iht
  | ifFalse _ ihf => exact ihf
  | eqTy _ _ _ ihA ihx ihy => exact ParRed.eqTy ihA ihx ihy
  | reflCong _ ihx => exact ParRed.reflCong ihx
  | empty => exact ParRed.empty
  | comp _ ihA => exact ParRed.comp ihA
  | ret _ ihe => exact ParRed.ret ihe
  | @bindCong q m m' k k' hm _ ihm ihk =>
    cases m with
    | ret v =>
      cases hm with
      | ret hv =>
        cases ihm with
        | ret ihv => exact ParRed.bindRet ihv ihk
    | _ => exact ParRed.bindCong ihm ihk
  | bindRet _ _ ihv ihk => exact ParRed.subst0 ihv ihk
  | fixCong _ _ ihA ihb => exact ParRed.fixBeta ihA ihb
  | fixBeta _ _ ihA ihb => exact ParRed.subst0 (ParRed.fixCong ihA ihb) ihb

/-- Diamond property of `ParRed`. -/
theorem parRed_diamond {t t₁ t₂ : Term} (h₁ : ParRed t t₁) (h₂ : ParRed t t₂) :
    ∃ u, ParRed t₁ u ∧ ParRed t₂ u :=
  ⟨completeDev t, parRed_triangle h₁, parRed_triangle h₂⟩

/-- Multi-step parallel reduction. -/
inductive ParSteps : Term → Term → Prop where
  | refl (t : Term) : ParSteps t t
  | step {t₁ t₂ t₃ : Term} : ParRed t₁ t₂ → ParSteps t₂ t₃ → ParSteps t₁ t₃

theorem ParSteps.trans {t₁ t₂ t₃ : Term} (h₁ : ParSteps t₁ t₂) (h₂ : ParSteps t₂ t₃) :
    ParSteps t₁ t₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact ParSteps.step hs (ih h₂)

theorem parRed_strip {t t₁ t₂ : Term} (h₁ : ParRed t t₁) (h₂ : ParSteps t t₂) :
    ∃ u, ParSteps t₁ u ∧ ParRed t₂ u := by
  induction h₂ generalizing t₁ with
  | refl _ => exact ⟨t₁, ParSteps.refl t₁, h₁⟩
  | step hs _ ih =>
    obtain ⟨w, hw₁, hw₂⟩ := parRed_diamond h₁ hs
    obtain ⟨u, hu₁, hu₂⟩ := ih hw₂
    exact ⟨u, ParSteps.step hw₁ hu₁, hu₂⟩

theorem parSteps_confluence {t t₁ t₂ : Term}
    (h₁ : ParSteps t t₁) (h₂ : ParSteps t t₂) :
    ∃ u, ParSteps t₁ u ∧ ParSteps t₂ u := by
  induction h₁ generalizing t₂ with
  | refl _ => exact ⟨t₂, h₂, ParSteps.refl t₂⟩
  | step hs _ ih =>
    obtain ⟨w, hw₁, hw₂⟩ := parRed_strip hs h₂
    obtain ⟨u, hu₁, hu₂⟩ := ih hw₁
    exact ⟨u, hu₁, ParSteps.step hw₂ hu₂⟩

/-- Definitional conversion `Conv t₁ t₂` generated by parallel β/ι/monadic/fix reduction. -/
inductive Conv : Term → Term → Prop where
  | refl (t : Term) : Conv t t
  | par {t₁ t₂ : Term} : ParRed t₁ t₂ → Conv t₁ t₂
  | symm {t₁ t₂ : Term} : Conv t₁ t₂ → Conv t₂ t₁
  | trans {t₁ t₂ t₃ : Term} : Conv t₁ t₂ → Conv t₂ t₃ → Conv t₁ t₃

theorem step_to_conv {t t' : Term} (h : Step t t') : Conv t t' :=
  Conv.par (step_to_parRed h)

theorem steps_to_conv {t t' : Term} (h : Steps t t') : Conv t t' := by
  induction h with
  | refl t => exact Conv.refl t
  | step hs _ ih => exact Conv.trans (step_to_conv hs) ih

theorem parSteps_to_conv {t t' : Term} (h : ParSteps t t') : Conv t t' := by
  induction h with
  | refl t => exact Conv.refl t
  | step hs _ ih => exact Conv.trans (Conv.par hs) ih

/-- **Church–Rosser Confluence**: definitionally convertible terms have a common reduct. -/
theorem conv_confluence {t₁ t₂ : Term} (h : Conv t₁ t₂) :
    ∃ u, ParSteps t₁ u ∧ ParSteps t₂ u := by
  induction h with
  | refl t => exact ⟨t, ParSteps.refl t, ParSteps.refl t⟩
  | par hp => exact ⟨_, ParSteps.step hp (ParSteps.refl _), ParSteps.refl _⟩
  | symm _ ih =>
    obtain ⟨u, h₁, h₂⟩ := ih
    exact ⟨u, h₂, h₁⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨u₁, ha₁, ha₂⟩ := ih₁
    obtain ⟨u₂, hb₁, hb₂⟩ := ih₂
    obtain ⟨w, hw₁, hw₂⟩ := parSteps_confluence ha₂ hb₁
    exact ⟨w, ParSteps.trans ha₁ hw₁, ParSteps.trans hb₂ hw₂⟩

theorem Conv.rename {t₁ t₂ : Term} (ξ : Nat → Nat) (h : Conv t₁ t₂) :
    Conv (Core.rename ξ t₁) (Core.rename ξ t₂) := by
  induction h with
  | refl t => exact Conv.refl (Core.rename ξ t)
  | par hp => exact Conv.par (ParRed.rename ξ hp)
  | symm _ ih => exact Conv.symm ih
  | trans _ _ ih₁ ih₂ => exact Conv.trans ih₁ ih₂

theorem Conv.psubst_right {t₁ t₂ : Term} (σ : Nat → Term) (h : Conv t₁ t₂) :
    Conv (Core.psubst σ t₁) (Core.psubst σ t₂) := by
  induction h with
  | refl _ => exact Conv.refl _
  | par hp => exact Conv.par (ParRed.psubst (fun i => ParRed.refl (σ i)) hp)
  | symm _ ih => exact Conv.symm ih
  | trans _ _ ih₁ ih₂ => exact Conv.trans ih₁ ih₂

theorem Conv.subst0 {u₁ u₂ t₁ t₂ : Term} (hu : Conv u₁ u₂) (ht : Conv t₁ t₂) :
    Conv (Core.subst0 u₁ t₁) (Core.subst0 u₂ t₂) := by
  have h₁ : Conv (Core.subst0 u₁ t₁) (Core.subst0 u₂ t₁) := by
    induction hu with
    | refl _ => exact Conv.refl _
    | par hp => exact Conv.par (ParRed.subst0 hp (ParRed.refl t₁))
    | symm _ ih => exact Conv.symm ih
    | trans _ _ ih₁ ih₂ => exact Conv.trans ih₁ ih₂
  exact Conv.trans h₁ (Conv.psubst_right (consSub u₂ varSub) ht)

/-! ### Constructor Injectivity & Disjointness up to `Conv` -/

theorem parSteps_pi_inv {q : Grade} {A B u : Term} (h : ParSteps (.pi q A B) u) :
    ∃ A' B', u = .pi q A' B' ∧ ParSteps A A' ∧ ParSteps B B' := by
  generalize hp : Term.pi q A B = p at h
  induction h generalizing A B with
  | refl _ => subst hp; exact ⟨A, B, rfl, ParSteps.refl A, ParSteps.refl B⟩
  | step hs _ ih =>
    subst hp
    cases hs with
    | pi hA hB =>
      obtain ⟨A'', B'', rfl, hsA, hsB⟩ := ih rfl
      exact ⟨A'', B'', rfl, ParSteps.step hA hsA, ParSteps.step hB hsB⟩

theorem parSteps_sigma_inv {q : Grade} {A B u : Term} (h : ParSteps (.sigma q A B) u) :
    ∃ A' B', u = .sigma q A' B' ∧ ParSteps A A' ∧ ParSteps B B' := by
  generalize hp : Term.sigma q A B = p at h
  induction h generalizing A B with
  | refl _ => subst hp; exact ⟨A, B, rfl, ParSteps.refl A, ParSteps.refl B⟩
  | step hs _ ih =>
    subst hp
    cases hs with
    | sigma hA hB =>
      obtain ⟨A'', B'', rfl, hsA, hsB⟩ := ih rfl
      exact ⟨A'', B'', rfl, ParSteps.step hA hsA, ParSteps.step hB hsB⟩

theorem parSteps_comp_inv {A u : Term} (h : ParSteps (.comp A) u) :
    ∃ A', u = .comp A' ∧ ParSteps A A' := by
  generalize hp : Term.comp A = p at h
  induction h generalizing A with
  | refl _ => subst hp; exact ⟨A, rfl, ParSteps.refl A⟩
  | step hs _ ih =>
    subst hp
    cases hs with
    | comp hA =>
      obtain ⟨A'', rfl, hsA⟩ := ih rfl
      exact ⟨A'', rfl, ParSteps.step hA hsA⟩

theorem parSteps_eqTy_inv {A x y u : Term} (h : ParSteps (.eqTy A x y) u) :
    ∃ A' x' y', u = .eqTy A' x' y' ∧ ParSteps A A' ∧ ParSteps x x' ∧ ParSteps y y' := by
  generalize hp : Term.eqTy A x y = p at h
  induction h generalizing A x y with
  | refl _ => subst hp; exact ⟨A, x, y, rfl, ParSteps.refl A, ParSteps.refl x, ParSteps.refl y⟩
  | step hs _ ih =>
    subst hp
    cases hs with
    | eqTy hA hx hy =>
      obtain ⟨A'', x'', y'', rfl, hsA, hsx, hsy⟩ := ih rfl
      exact ⟨A'', x'', y'', rfl,
        ParSteps.step hA hsA, ParSteps.step hx hsx, ParSteps.step hy hsy⟩

theorem parSteps_bool_inv {p u : Term} (h : ParSteps p u) :
    (p = .trueB → u = .trueB) ∧ (p = .falseB → u = .falseB) := by
  induction h with
  | refl _ => exact ⟨id, id⟩
  | step hs _ ih =>
    constructor
    · intro hp; subst hp; cases hs; exact ih.1 rfl
    · intro hp; subst hp; cases hs; exact ih.2 rfl

theorem parSteps_trueB_inv {u : Term} (h : ParSteps .trueB u) : u = .trueB :=
  (parSteps_bool_inv h).1 rfl

theorem parSteps_falseB_inv {u : Term} (h : ParSteps .falseB u) : u = .falseB :=
  (parSteps_bool_inv h).2 rfl

theorem pi_inj {q₁ q₂ : Grade} {A₁ B₁ A₂ B₂ : Term}
    (h : Conv (.pi q₁ A₁ B₁) (.pi q₂ A₂ B₂)) :
    q₁ = q₂ ∧ Conv A₁ A₂ ∧ Conv B₁ B₂ := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence h
  obtain ⟨A₁', B₁', rfl, hsA₁, hsB₁⟩ := parSteps_pi_inv h₁
  obtain ⟨A₂', B₂', heq, hsA₂, hsB₂⟩ := parSteps_pi_inv h₂
  cases heq
  exact ⟨rfl,
    Conv.trans (parSteps_to_conv hsA₁) (Conv.symm (parSteps_to_conv hsA₂)),
    Conv.trans (parSteps_to_conv hsB₁) (Conv.symm (parSteps_to_conv hsB₂))⟩

theorem sigma_inj {q₁ q₂ : Grade} {A₁ B₁ A₂ B₂ : Term}
    (h : Conv (.sigma q₁ A₁ B₁) (.sigma q₂ A₂ B₂)) :
    q₁ = q₂ ∧ Conv A₁ A₂ ∧ Conv B₁ B₂ := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence h
  obtain ⟨A₁', B₁', rfl, hsA₁, hsB₁⟩ := parSteps_sigma_inv h₁
  obtain ⟨A₂', B₂', heq, hsA₂, hsB₂⟩ := parSteps_sigma_inv h₂
  cases heq
  exact ⟨rfl,
    Conv.trans (parSteps_to_conv hsA₁) (Conv.symm (parSteps_to_conv hsA₂)),
    Conv.trans (parSteps_to_conv hsB₁) (Conv.symm (parSteps_to_conv hsB₂))⟩

theorem comp_inj {A₁ A₂ : Term} (h : Conv (.comp A₁) (.comp A₂)) : Conv A₁ A₂ := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence h
  obtain ⟨A₁', rfl, hs₁⟩ := parSteps_comp_inv h₁
  obtain ⟨A₂', heq, hs₂⟩ := parSteps_comp_inv h₂
  cases heq
  exact Conv.trans (parSteps_to_conv hs₁) (Conv.symm (parSteps_to_conv hs₂))

theorem eqTy_inj {A₁ x₁ y₁ A₂ x₂ y₂ : Term}
    (h : Conv (.eqTy A₁ x₁ y₁) (.eqTy A₂ x₂ y₂)) :
    Conv A₁ A₂ ∧ Conv x₁ x₂ ∧ Conv y₁ y₂ := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence h
  obtain ⟨A₁', x₁', y₁', rfl, hsA₁, hsx₁, hsy₁⟩ := parSteps_eqTy_inv h₁
  obtain ⟨A₂', x₂', y₂', heq, hsA₂, hsx₂, hsy₂⟩ := parSteps_eqTy_inv h₂
  cases heq
  exact ⟨Conv.trans (parSteps_to_conv hsA₁) (Conv.symm (parSteps_to_conv hsA₂)),
    Conv.trans (parSteps_to_conv hsx₁) (Conv.symm (parSteps_to_conv hsx₂)),
    Conv.trans (parSteps_to_conv hsy₁) (Conv.symm (parSteps_to_conv hsy₂))⟩

/-- Consistency of definitional equality: `true` and `false` are never convertible. -/
theorem true_ne_false_conv : ¬ Conv .trueB .falseB := by
  intro h
  obtain ⟨u, h₁, h₂⟩ := conv_confluence h
  have hu₁ := parSteps_trueB_inv h₁
  have hu₂ := parSteps_falseB_inv h₂
  rw [hu₁] at hu₂
  cases hu₂

/-! ## Quantitative + Lax-Partiality Typing (`HasQTypeM`) -/

/-- Mode-indexed Quantitative Type Theory judgement `Γ ; γ ⊢^σ t : A` (Atkey LICS 2018):
* At `σ = .zero` (`HasZeroType`), every derivable judgement has zero runtime usage
  `γ = zeroVec Γ.length` (`0 • Γ ⊢^0 t : A`).
* At `σ = .one` (`HasQType`), `γ` records exact linear (`1`), erased (`0`), and
  unrestricted (`ω`) runtime variable usage. -/
inductive HasQTypeM : Mode → Ctx → Usage → Term → Term → Prop where
  | var {σ : Mode} {Γ : Ctx} {i : Nat} {A₀ : Term} {l : Fin 2} :
      lookupCtx Γ i = some A₀ →
      HasQTypeM .zero Γ (zeroVec Γ.length) (rename (· + (i + 1)) A₀) (.univ l) →
      HasQTypeM σ Γ (unitVec Γ.length i σ.toGrade) (.var i) (rename (· + (i + 1)) A₀)
  | univ0 {σ : Mode} {Γ : Ctx} :
      HasQTypeM σ Γ (zeroVec Γ.length) (.univ 0) (.univ 1)
  | pi {σ : Mode} {Γ : Ctx} {q : Grade} {A B : Term} {l₁ l₂ : Fin 2} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero (A :: Γ) (.zero :: zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM σ Γ (zeroVec Γ.length) (.pi q A B) (.univ (uMax l₁ l₂))
  | lam {σ : Mode} {Γ : Ctx} {γ : Usage} {q : Grade} {A B body : Term} {l₁ l₂ : Fin 2} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero (A :: Γ) (.zero :: zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM σ (A :: Γ) (Grade.mul σ.toGrade q :: γ) body B →
      HasQTypeM σ Γ γ (.lam q A body) (.pi q A B)
  | app {σ : Mode} {Γ : Ctx} {γ₁ γ₂ : Usage} {q : Grade} {A B f a : Term} :
      HasQTypeM σ Γ γ₁ f (.pi q A B) →
      HasQTypeM (σ.mul (Mode.ofGrade q)) Γ γ₂ a A →
      HasQTypeM σ Γ (addVec γ₁ (scaleVec (Grade.mul σ.toGrade q) γ₂)) (.app q f a) (subst0 a B)
  | sigma {σ : Mode} {Γ : Ctx} {q : Grade} {A B : Term} {l₁ l₂ : Fin 2} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero (A :: Γ) (.zero :: zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM σ Γ (zeroVec Γ.length) (.sigma q A B) (.univ (uMax l₁ l₂))
  | pair {σ : Mode} {Γ : Ctx} {γ₁ γ₂ : Usage} {q : Grade} {A B a b : Term} {l₁ l₂ : Fin 2} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero (A :: Γ) (.zero :: zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM (σ.mul (Mode.ofGrade q)) Γ γ₁ a A →
      HasQTypeM σ Γ γ₂ b (subst0 a B) →
      HasQTypeM σ Γ (addVec (scaleVec (Grade.mul σ.toGrade q) γ₁) γ₂)
        (.pair q A B a b) (.sigma q A B)
  | letPair {σ : Mode} {Γ : Ctx} {γ_s γ_b : Usage} {q r : Grade}
      {A B C scrut body : Term} {l₁ l₂ l₃ : Fin 2} :
      r ≠ .zero →
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero (A :: Γ) (.zero :: zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM .zero (.sigma q A B :: Γ) (.zero :: zeroVec Γ.length) C (.univ l₃) →
      HasQTypeM σ Γ γ_s scrut (.sigma q A B) →
      HasQTypeM σ (B :: A :: Γ)
        (Grade.mul σ.toGrade r :: Grade.mul (Grade.mul σ.toGrade r) q :: γ_b)
        body (pairMotive q A B C) →
      HasQTypeM σ Γ (addVec (scaleVec (Grade.mul σ.toGrade r) γ_s) γ_b)
        (.letPair q r C scrut body) (subst0 scrut C)
  | natTy {σ : Mode} {Γ : Ctx} :
      HasQTypeM σ Γ (zeroVec Γ.length) .nat (.univ 0)
  | zeroNat {σ : Mode} {Γ : Ctx} :
      HasQTypeM σ Γ (zeroVec Γ.length) .zeroNat .nat
  | succNat {σ : Mode} {Γ : Ctx} {γ : Usage} {n : Term} :
      HasQTypeM σ Γ γ n .nat →
      HasQTypeM σ Γ γ (.succNat n) .nat
  | natElim {σ : Mode} {Γ : Ctx} {γ_z γ_s γ_n : Usage} {C z s n : Term} {l : Fin 2} :
      γ_s.length = Γ.length →
      HasQTypeM .zero (.nat :: Γ) (.zero :: zeroVec Γ.length) C (.univ l) →
      HasQTypeM σ Γ γ_z z (subst0 .zeroNat C) →
      HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ_s) s
        (.pi .omega .nat (.pi .one C (succMotive C))) →
      HasQTypeM σ Γ γ_n n .nat →
      HasQTypeM σ Γ
        (addVec (addVec γ_z (scaleVec (Grade.mul σ.toGrade .omega) γ_s))
          (scaleVec (Grade.mul σ.toGrade .omega) γ_n))
        (.natElim C z s n) (subst0 n C)
  | boolTy {σ : Mode} {Γ : Ctx} :
      HasQTypeM σ Γ (zeroVec Γ.length) .bool (.univ 0)
  | trueB {σ : Mode} {Γ : Ctx} :
      HasQTypeM σ Γ (zeroVec Γ.length) .trueB .bool
  | falseB {σ : Mode} {Γ : Ctx} :
      HasQTypeM σ Γ (zeroVec Γ.length) .falseB .bool
  | ifDep {σ : Mode} {Γ : Ctx} {γ_c γ_br : Usage} {C cond t f : Term} {l : Fin 2} :
      HasQTypeM .zero (.bool :: Γ) (.zero :: zeroVec Γ.length) C (.univ l) →
      HasQTypeM σ Γ γ_c cond .bool →
      HasQTypeM σ Γ γ_br t (subst0 .trueB C) →
      HasQTypeM σ Γ γ_br f (subst0 .falseB C) →
      HasQTypeM σ Γ (addVec γ_c γ_br) (.ifDep C cond t f) (subst0 cond C)
  | emptyTy {σ : Mode} {Γ : Ctx} :
      HasQTypeM σ Γ (zeroVec Γ.length) .empty (.univ 0)
  | eqTy {σ : Mode} {Γ : Ctx} {A x y : Term} {l : Fin 2} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l) →
      HasQTypeM .zero Γ (zeroVec Γ.length) x A →
      HasQTypeM .zero Γ (zeroVec Γ.length) y A →
      HasQTypeM σ Γ (zeroVec Γ.length) (.eqTy A x y) (.univ l)
  | refl {σ : Mode} {Γ : Ctx} {A x : Term} {l : Fin 2} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l) →
      HasQTypeM .zero Γ (zeroVec Γ.length) x A →
      HasQTypeM σ Γ (zeroVec Γ.length) (.refl x) (.eqTy A x x)
  | compTy {σ : Mode} {Γ : Ctx} {A : Term} {l : Fin 2} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l) →
      HasQTypeM σ Γ (zeroVec Γ.length) (.comp A) (.univ l)
  | ret {σ : Mode} {Γ : Ctx} {γ : Usage} {A e : Term} {l : Fin 2} :
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l) →
      HasQTypeM σ Γ γ e A →
      HasQTypeM σ Γ γ (.ret e) (.comp A)
  | bindComp {σ : Mode} {Γ : Ctx} {γ_m γ_k : Usage} {q : Grade} {A B m k : Term} {l₁ l₂ : Fin 2} :
      q ≠ .zero →
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l₁) →
      HasQTypeM .zero Γ (zeroVec Γ.length) B (.univ l₂) →
      HasQTypeM σ Γ γ_m m (.comp A) →
      HasQTypeM σ (A :: Γ) (Grade.mul σ.toGrade q :: γ_k) k (.comp (rename (· + 1) B)) →
      HasQTypeM σ Γ (addVec (scaleVec (Grade.mul σ.toGrade q) γ_m) γ_k)
        (.bindComp q m k) (.comp B)
  | fixComp {σ : Mode} {Γ : Ctx} {γ : Usage} {A body : Term} {l : Fin 2} :
      γ.length = Γ.length →
      HasQTypeM .zero Γ (zeroVec Γ.length) A (.univ l) →
      HasQTypeM σ (.comp A :: Γ)
        (Grade.mul σ.toGrade .omega :: scaleVec (Grade.mul σ.toGrade .omega) γ)
        body (.comp (rename (· + 1) A)) →
      HasQTypeM σ Γ (scaleVec (Grade.mul σ.toGrade .omega) γ) (.fixComp A body) (.comp A)
  | subUsage {Γ : Ctx} {γ' γ : Usage} {t A : Term} :
      HasQTypeM .one Γ γ' t A →
      SubUsage γ' γ →
      HasQTypeM .one Γ γ t A
  | conv {σ : Mode} {Γ : Ctx} {γ : Usage} {t A B : Term} {l : Fin 2} :
      HasQTypeM σ Γ γ t A →
      HasQTypeM .zero Γ (zeroVec Γ.length) B (.univ l) →
      Conv A B →
      HasQTypeM σ Γ γ t B

/-- Runtime resource-tracked QTT typing judgement `Γ ; γ ⊢^1 t : A`. -/
abbrev HasQType (Γ : Ctx) (γ : Usage) (t A : Term) : Prop :=
  HasQTypeM .one Γ γ t A

/-- Compile-time / contemplative QTT typing judgement `0 • Γ ⊢^0 t : A`. -/
abbrev HasZeroType (Γ : Ctx) (t A : Term) : Prop :=
  HasQTypeM .zero Γ (zeroVec Γ.length) t A

/-- Well-formedness of `A` as a valid type in `Γ` at zero runtime usage (`U₁` top sort
or `0 • Γ ⊢^0 A : U_l`). -/
def ValidType (Γ : Ctx) (A : Term) : Prop :=
  A = .univ 1 ∨ ∃ l : Fin 2, HasZeroType Γ A (.univ l)

/-! ## Basic Structural Properties of `HasQTypeM` -/

@[simp] theorem addVec_zeroVec (n : Nat) : addVec (zeroVec n) (zeroVec n) = zeroVec n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeroVec, addVec, ih]

theorem hasQTypeM_length {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (h : HasQTypeM σ Γ γ t A) : γ.length = Γ.length := by
  induction h with
  | var => exact unitVec_length _ _ _
  | univ0 | pi _ _ | sigma _ _ | natTy | zeroNat | boolTy | trueB | falseB
  | emptyTy | eqTy _ _ _ | refl _ _ | compTy _ =>
      exact zeroVec_length _
  | lam _ _ _ _ _ ihb =>
      simp only [List.length_cons, Nat.succ.injEq] at ihb
      exact ihb
  | @app σ' _ γ₁ γ₂ q _ _ _ _ _ _ ihf iha =>
      have hlen : γ₁.length = (scaleVec (Grade.mul σ'.toGrade q) γ₂).length := by simp [ihf, iha]
      exact (addVec_length hlen).trans ihf
  | @pair σ' _ γ₁ γ₂ q _ _ _ _ _ _ _ _ _ _ _ _ iha ihb =>
      have hlen : (scaleVec (Grade.mul σ'.toGrade q) γ₁).length = γ₂.length := by simp [iha, ihb]
      exact (addVec_length hlen).trans (by simp [iha])
  | @letPair σ' _ γ_s γ_b _ r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihs ihb =>
      simp only [List.length_cons, Nat.succ.injEq] at ihb
      have hlen : (scaleVec (Grade.mul σ'.toGrade r) γ_s).length = γ_b.length := by simp [ihs, ihb]
      exact (addVec_length hlen).trans (by simp [ihs])
  | succNat _ ihn => exact ihn
  | @natElim σ' _ γ_z γ_s γ_n _ _ _ _ _ hlen_s _ _ _ _ _ ihz _ ihn =>
      have h1 : γ_z.length = (scaleVec (Grade.mul σ'.toGrade .omega) γ_s).length := by
        simp [ihz, hlen_s]
      have h2 : (addVec γ_z (scaleVec (Grade.mul σ'.toGrade .omega) γ_s)).length =
          (scaleVec (Grade.mul σ'.toGrade .omega) γ_n).length := by
        rw [addVec_length h1, scaleVec_length, ihz, ihn]
      exact (addVec_length h2).trans ((addVec_length h1).trans ihz)
  | ifDep _ _ _ _ _ ihc iht _ =>
      exact (addVec_length (ihc.trans iht.symm)).trans ihc
  | ret _ _ _ ihe => exact ihe
  | @bindComp σ' _ γ_m γ_k q _ _ _ _ _ _ _ _ _ _ _ _ _ ihm ihk =>
      simp only [List.length_cons, Nat.succ.injEq] at ihk
      have hlen : (scaleVec (Grade.mul σ'.toGrade q) γ_m).length = γ_k.length := by simp [ihm, ihk]
      exact (addVec_length hlen).trans (by simp [ihm])
  | fixComp hlen _ _ _ _ => exact (scaleVec_length _ _).trans hlen
  | subUsage _ hsub ih => exact (subUsage_length hsub).symm.trans ih
  | conv _ _ _ iht _ => exact iht

/-- Every `Mode.zero` typing judgement necessarily has `γ = zeroVec Γ.length`. -/
theorem zero_mode_usage {Γ : Ctx} {γ : Usage} {t A : Term}
    (h : HasQTypeM .zero Γ γ t A) : γ = zeroVec Γ.length := by
  generalize hm : Mode.zero = m at h
  induction h with
  | var _ _ => subst hm; exact unitVec_zero_eq_zeroVec _ _
  | univ0 | pi _ _ | sigma _ _ | natTy | zeroNat | boolTy | trueB | falseB
  | emptyTy | eqTy _ _ _ | refl _ _ | compTy _ => rfl
  | lam _ _ _ _ _ ihb =>
      subst hm
      have hb := ihb rfl
      cases hb
      rfl
  | @app _ Δ γ₁ γ₂ _ _ _ _ _ _ ha ihf _ =>
      subst hm
      have hlen₂ := hasQTypeM_length ha
      rw [ihf rfl]
      simp [Mode.toGrade, Grade.mul, scaleVec_zero, hlen₂]
  | @pair _ Δ γ₁ γ₂ _ _ _ _ _ _ _ _ _ ha _ _ _ _ ihb =>
      subst hm
      have hlen₁ := hasQTypeM_length ha
      rw [ihb rfl]
      simp [Mode.toGrade, Grade.mul, scaleVec_zero, hlen₁]
  | @letPair _ Δ γ_s γ_b _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs _ _ _ _ _ ihb =>
      subst hm
      have hlen_s := hasQTypeM_length hs
      have hb := ihb rfl
      cases hb
      simp [Mode.toGrade, Grade.mul, scaleVec_zero, hlen_s]
  | succNat _ ihn => exact ihn hm
  | natElim hlen_s _ _ _ ht_n _ ihz _ _ =>
      subst hm
      have hlen_n := hasQTypeM_length ht_n
      rw [ihz rfl]
      simp [Mode.toGrade, Grade.mul, scaleVec_zero, hlen_s, hlen_n]
  | ifDep _ _ _ _ _ ihc iht _ =>
      subst hm
      rw [ihc rfl, iht rfl]
      simp
  | ret _ _ _ ihe => exact ihe hm
  | @bindComp _ Δ γ_m γ_k _ _ _ _ _ _ _ _ _ _ hm _ _ _ _ ihk =>
      subst hm
      have hlen_m := hasQTypeM_length hm
      have hk := ihk rfl
      cases hk
      simp [Mode.toGrade, Grade.mul, scaleVec_zero, hlen_m]
  | fixComp hlen _ _ _ _ =>
      subst hm
      simp [Mode.toGrade, Grade.mul, scaleVec_zero, hlen]
  | subUsage _ _ _ => cases hm
  | conv _ _ _ iht _ => exact iht hm

/-- **Mode Demotion (`0`-Scaling)**: any runtime-typed term `Γ ; γ ⊢^1 t : A` can also
be contemplated at compile-time with zero runtime usage `0 • Γ ⊢^0 t : A`. -/
theorem demote_to_zero {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (h : HasQTypeM σ Γ γ t A) : HasZeroType Γ t A := by
  induction h with
  | @var _ Δ idx _ _ hlk hA =>
      dsimp only [HasZeroType]
      rw [← unitVec_zero_eq_zeroVec Δ.length idx]
      exact HasQTypeM.var hlk hA
  | univ0 => exact HasQTypeM.univ0
  | pi hA hB => exact HasQTypeM.pi hA hB
  | lam hA hB _ _ _ ihb => exact HasQTypeM.lam hA hB ihb
  | @app _ Δ _ _ q _ _ _ _ _ _ ihf iha =>
      dsimp only [HasZeroType]
      have heq : addVec (zeroVec Δ.length)
          (scaleVec (Grade.mul Mode.zero.toGrade q) (zeroVec Δ.length)) = zeroVec Δ.length := by
        simp [Mode.toGrade, Grade.mul]
      rw [← heq]
      exact HasQTypeM.app ihf iha
  | sigma hA hB => exact HasQTypeM.sigma hA hB
  | @pair _ Δ _ _ q _ _ _ _ _ _ hA hB _ _ _ _ iha ihb =>
      dsimp only [HasZeroType]
      have heq : addVec (scaleVec (Grade.mul Mode.zero.toGrade q) (zeroVec Δ.length))
          (zeroVec Δ.length) = zeroVec Δ.length := by
        simp [Mode.toGrade, Grade.mul]
      rw [← heq]
      exact HasQTypeM.pair hA hB iha ihb
  | @letPair _ Δ _ _ q r _ _ _ _ _ _ _ _ hr hA hB hC _ _ _ _ _ ihs ihb =>
      dsimp only [HasZeroType]
      have heq : addVec (scaleVec (Grade.mul Mode.zero.toGrade r) (zeroVec Δ.length))
          (zeroVec Δ.length) = zeroVec Δ.length := by
        simp [Mode.toGrade, Grade.mul]
      rw [← heq]
      exact HasQTypeM.letPair hr hA hB hC ihs ihb
  | natTy => exact HasQTypeM.natTy
  | zeroNat => exact HasQTypeM.zeroNat
  | succNat _ ihn => exact HasQTypeM.succNat ihn
  | @natElim _ Δ _ _ _ C _ s _ _ _ hC _ _ _ _ ihz ihs ihn =>
      dsimp only [HasZeroType]
      have heq : addVec (addVec (zeroVec Δ.length)
          (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length)))
          (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length)) =
          zeroVec Δ.length := by
        simp [Mode.toGrade, Grade.mul]
      have hs' : HasQTypeM .zero Δ
          (scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length)) s
          (.pi .omega .nat (.pi .one C (succMotive C))) := by
        simpa [Mode.toGrade, Grade.mul] using ihs
      rw [← heq]
      exact HasQTypeM.natElim (zeroVec_length _) hC ihz hs' ihn
  | boolTy => exact HasQTypeM.boolTy
  | trueB => exact HasQTypeM.trueB
  | falseB => exact HasQTypeM.falseB
  | @ifDep _ Δ _ _ _ _ _ _ _ hC _ _ _ _ ihc iht ihf =>
      dsimp only [HasZeroType]
      rw [← addVec_zeroVec Δ.length]
      exact HasQTypeM.ifDep hC ihc iht ihf
  | emptyTy => exact HasQTypeM.emptyTy
  | eqTy hA hx hy => exact HasQTypeM.eqTy hA hx hy
  | refl hA hx => exact HasQTypeM.refl hA hx
  | compTy hA => exact HasQTypeM.compTy hA
  | ret hA _ _ ihe => exact HasQTypeM.ret hA ihe
  | @bindComp _ Δ _ _ q _ _ _ _ _ _ hq hA hB _ _ _ _ ihm ihk =>
      dsimp only [HasZeroType]
      have heq : addVec (scaleVec (Grade.mul Mode.zero.toGrade q) (zeroVec Δ.length))
          (zeroVec Δ.length) = zeroVec Δ.length := by
        simp [Mode.toGrade, Grade.mul]
      rw [← heq]
      exact HasQTypeM.bindComp hq hA hB ihm ihk
  | @fixComp _ Δ _ A body _ _ hA _ _ ihb =>
      dsimp only [HasZeroType]
      have hb' : HasQTypeM .zero (.comp A :: Δ)
          (Grade.mul Mode.zero.toGrade .omega ::
            scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length))
          body (.comp (rename (· + 1) A)) := by
        dsimp only [HasZeroType] at ihb
        simpa [Mode.toGrade, Grade.mul, zeroVec] using ihb
      have heq : scaleVec (Grade.mul Mode.zero.toGrade .omega) (zeroVec Δ.length) =
          zeroVec Δ.length := by simp
      rw [← heq]
      exact HasQTypeM.fixComp (zeroVec_length _) hA hb'
  | subUsage _ _ ih => exact ih
  | conv _ hB hconv iht _ => exact HasQTypeM.conv iht hB hconv

/-! ## Context Splitting, Weakening, QTT Substitution, & Regularity -/

theorem splitUsageAt {n₁ n₂ : Nat} {γ : Usage} (h : γ.length = n₁ + n₂) :
    ∃ γ₁ γ₂, γ = γ₁ ++ γ₂ ∧ γ₁.length = n₁ ∧ γ₂.length = n₂ := by
  induction n₁ generalizing γ with
  | zero =>
    simp only [Nat.zero_add] at h
    exact ⟨[], γ, rfl, rfl, h⟩
  | succ n₁ ih =>
    cases γ with
    | nil => simp only [List.length_nil] at h; omega
    | cons g gs =>
      have hs : gs.length = n₁ + n₂ := by simp only [List.length_cons] at h; omega
      obtain ⟨γ₁, γ₂, rfl, h₁, h₂⟩ := ih hs
      exact ⟨g :: γ₁, γ₂, rfl, congrArg Nat.succ h₁, h₂⟩

theorem append_inj_exact {α : Type} {xs₁ xs₂ ys₁ ys₂ : List α}
    (hlen : xs₁.length = ys₁.length) (heq : xs₁ ++ xs₂ = ys₁ ++ ys₂) :
    xs₁ = ys₁ ∧ xs₂ = ys₂ := by
  induction xs₁ generalizing ys₁ with
  | nil =>
    cases ys₁ with
    | nil => exact ⟨rfl, heq⟩
    | cons _ _ => cases hlen
  | cons x xs ih =>
    cases ys₁ with
    | nil => cases hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, heq₂⟩
      obtain ⟨h₁, h₂⟩ := ih hlen heq₂
      subst h₁
      exact ⟨rfl, h₂⟩

/-- Shifts each entry of a front context `Γ₁` at its binder depth above an inserted binding. -/
def shiftCtx : Ctx → Ctx
  | []     => []
  | T :: Δ => shiftAt Δ.length T :: shiftCtx Δ

@[simp] theorem shiftCtx_length (Δ : Ctx) : (shiftCtx Δ).length = Δ.length := by
  induction Δ with
  | nil => rfl
  | cons _ Δ ih => simp [shiftCtx, ih]

theorem lookupCtx_shiftCtx_lt {Γ₁ Γ₂ : Ctx} {W A₀ : Term} {i : Nat}
    (hi : i < Γ₁.length) (hlk : lookupCtx (Γ₁ ++ Γ₂) i = some A₀) :
    lookupCtx (shiftCtx Γ₁ ++ W :: Γ₂) i = some (shiftAt (Γ₁.length - 1 - i) A₀) := by
  induction Γ₁ generalizing i with
  | nil => simp at hi
  | cons T Δ ih =>
    cases i with
    | zero =>
      simp only [List.cons_append, lookupCtx, Option.some.injEq] at hlk
      subst hlk
      simp [shiftCtx, lookupCtx]
    | succ i =>
      have hi' : i < Δ.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.cons_append, lookupCtx] at hlk
      have heq : (T :: Δ).length - 1 - (i + 1) = Δ.length - 1 - i := by
        simp only [List.length_cons]; omega
      rw [heq]
      exact ih hi' hlk

theorem lookupCtx_shiftCtx_ge {Γ₁ Γ₂ : Ctx} {W : Term} {i : Nat}
    (hi : Γ₁.length ≤ i) :
    lookupCtx (shiftCtx Γ₁ ++ W :: Γ₂) (i + 1) = lookupCtx (Γ₁ ++ Γ₂) i := by
  induction Γ₁ generalizing i with
  | nil => rfl
  | cons T Δ ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      have hi' : Δ.length ≤ i := Nat.le_of_succ_le_succ hi
      exact ih hi'

theorem unitVec_append_lt {n₁ n₂ i : Nat} (hi : i < n₁) (q : Grade) :
    unitVec (n₁ + n₂) i q = unitVec n₁ i q ++ zeroVec n₂ := by
  induction n₁ generalizing i with
  | zero => omega
  | succ n₁ ih =>
    have hadd : n₁ + 1 + n₂ = (n₁ + n₂) + 1 := by omega
    cases i with
    | zero =>
      rw [hadd]
      simp only [unitVec, List.cons_append]
      rw [zeroVec_append]
    | succ i =>
      rw [hadd]
      simp only [unitVec, List.cons_append]
      exact congrArg (Grade.zero :: ·) (ih (Nat.lt_of_succ_lt_succ hi))

theorem unitVec_append_ge {n₁ n₂ i : Nat} (hi : n₁ ≤ i) (q : Grade) :
    unitVec (n₁ + n₂) i q = zeroVec n₁ ++ unitVec n₂ (i - n₁) q := by
  induction n₁ generalizing i with
  | zero => simp [zeroVec]
  | succ n₁ ih =>
    cases i with
    | zero => omega
    | succ i =>
      have hi' : n₁ ≤ i := Nat.le_of_succ_le_succ hi
      have hadd : n₁ + 1 + n₂ = (n₁ + n₂) + 1 := by omega
      have hsub : i + 1 - (n₁ + 1) = i - n₁ := by omega
      rw [hadd]
      simp only [unitVec, zeroVec, List.cons_append, hsub]
      exact congrArg (Grade.zero :: ·) (ih hi')

theorem unitVec_insert_lt {n₁ n₂ i : Nat} (hi : i < n₁) (q : Grade) :
    unitVec (n₁ + (n₂ + 1)) i q = unitVec n₁ i q ++ .zero :: zeroVec n₂ :=
  unitVec_append_lt hi q

theorem unitVec_insert_ge {n₁ n₂ i : Nat} (hi : n₁ ≤ i) (q : Grade) :
    unitVec (n₁ + (n₂ + 1)) (i + 1) q = zeroVec n₁ ++ .zero :: unitVec n₂ (i - n₁) q := by
  rw [unitVec_append_ge (by omega : n₁ ≤ i + 1)]
  have hsub : i + 1 - n₁ = (i - n₁) + 1 := by omega
  rw [hsub]
  rfl

theorem shiftAt_rename_lt {k i : Nat} (hi : i < k) (A₀ : Term) :
    rename (· + (i + 1)) (shiftAt (k - 1 - i) A₀) =
    shiftAt k (rename (· + (i + 1)) A₀) := by
  simp only [shiftAt]
  rw [rename_rename, rename_rename]
  apply rename_ext
  intro m
  simp only [shiftRen]
  by_cases hm : m < k - 1 - i
  · have hm' : m + (i + 1) < k := by omega
    simp [hm, hm']
  · have hm' : ¬ (m + (i + 1) < k) := by omega
    simp only [hm, hm', ite_false]
    omega

theorem shiftAt_rename_ge {k i : Nat} (hi : k ≤ i) (A₀ : Term) :
    rename (· + (i + 2)) A₀ = shiftAt k (rename (· + (i + 1)) A₀) := by
  simp only [shiftAt]
  rw [rename_rename]
  apply rename_ext
  intro m
  have hm : ¬ (m + (i + 1) < k) := by omega
  simp only [shiftRen, hm, ite_false]
  omega

theorem shiftAt_rename_one (k : Nat) (B : Term) :
    shiftAt (k + 1) (rename (· + 1) B) = rename (· + 1) (shiftAt k B) := by
  simp only [shiftAt]
  rw [rename_rename, rename_rename]
  apply rename_ext
  intro m
  simp only [shiftRen]
  by_cases hm : m < k
  · have hm' : m + 1 < k + 1 := Nat.succ_lt_succ hm
    simp [hm, hm']
  · have hm' : ¬ (m + 1 < k + 1) := fun h => hm (Nat.lt_of_succ_lt_succ h)
    simp [hm, hm']

theorem shiftAt_pairMotive (k : Nat) (q : Grade) (A B C : Term) :
    shiftAt (k + 2) (pairMotive q A B C) =
    pairMotive q (shiftAt k A) (shiftAt (k + 1) B) (shiftAt (k + 1) C) := by
  simp only [pairMotive, shiftAt]
  rw [rename_psubst, psubst_rename]
  apply psubst_ext
  intro m
  cases m with
  | zero =>
    have hv1 : shiftRen (k + 2) 1 = 1 := by simp [shiftRen]
    have hv0 : shiftRen (k + 2) 0 = 0 := by simp [shiftRen]
    have hs0 : shiftRen (k + 1) 0 = 0 := by simp [shiftRen]
    have hA : rename (shiftRen (k + 2)) (rename (· + 2) A) =
        rename (· + 2) (rename (shiftRen k) A) := by
      rw [rename_rename, rename_rename]
      apply rename_ext; intro j; simp only [shiftRen]
      by_cases hj : j < k
      · have hj2 : j + 2 < k + 2 := by omega
        simp [hj, hj2]
      · have hj2 : ¬ (j + 2 < k + 2) := by omega
        simp only [hj, hj2, ite_false]
    have hB : rename (liftRen (shiftRen (k + 2))) (rename (liftRen (· + 2)) B) =
        rename (liftRen (· + 2)) (rename (shiftRen (k + 1)) B) := by
      rw [rename_rename, rename_rename]
      apply rename_ext; intro j
      cases j with
      | zero => rfl
      | succ j =>
        simp only [liftRen, shiftRen]
        by_cases hj : j < k
        · have hj1 : j + 1 < k + 1 := by omega
          have hj2 : j + 2 < k + 2 := by omega
          simp [hj1, hj2]
        · have hj1 : ¬ (j + 1 < k + 1) := by omega
          have hj2 : ¬ (j + 2 < k + 2) := by omega
          simp only [hj1, hj2, ite_false]
    simp only [consSub, rename, hv1, hv0, hs0, hA, hB]
  | succ j =>
    by_cases hj : j < k
    · have hj1 : j + 1 < k + 1 := by omega
      have hj2 : j + 2 < k + 2 := by omega
      simp [consSub, rename, shiftRen, hj1, hj2]
    · have hj1 : ¬ (j + 1 < k + 1) := by omega
      have hj2 : ¬ (j + 2 < k + 2) := by omega
      simp [consSub, rename, shiftRen, hj1, hj2]

theorem shiftAt_succMotive (k : Nat) (C : Term) :
    shiftAt (k + 2) (succMotive C) = succMotive (shiftAt (k + 1) C) := by
  simp only [succMotive, shiftAt]
  rw [rename_psubst, psubst_rename]
  apply psubst_ext
  intro m
  cases m with
  | zero =>
    have hv1 : shiftRen (k + 2) 1 = 1 := by simp [shiftRen]
    have hs0 : shiftRen (k + 1) 0 = 0 := by simp [shiftRen]
    simp [consSub, rename, hv1, hs0]
  | succ j =>
    by_cases hj : j < k
    · have hj1 : j + 1 < k + 1 := by omega
      have hj2 : j + 2 < k + 2 := by omega
      simp [consSub, rename, shiftRen, hj1, hj2]
    · have hj1 : ¬ (j + 1 < k + 1) := by omega
      have hj2 : ¬ (j + 2 < k + 2) := by omega
      simp [consSub, rename, shiftRen, hj1, hj2]

theorem hasQTypeM_weaken_aux {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (ht : HasQTypeM σ Γ γ t A) :
    ∀ (Γ₁ Γ₂ : Ctx) (γ₁ γ₂ : Usage) (W : Term),
      Γ = Γ₁ ++ Γ₂ →
      γ = γ₁ ++ γ₂ →
      γ₁.length = Γ₁.length →
      HasQTypeM σ (shiftCtx Γ₁ ++ W :: Γ₂) (γ₁ ++ .zero :: γ₂)
        (shiftAt Γ₁.length t) (shiftAt Γ₁.length A) := by
  induction ht with
  | @var σ' Δ idx A₀ l hlk hA ihA =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    have hlen_tot : (shiftCtx Γ₁ ++ W :: Γ₂).length = Γ₁.length + (Γ₂.length + 1) := by simp
    have hzero_eq : zeroVec (Γ₁.length + Γ₂.length) = zeroVec Γ₁.length ++ zeroVec Γ₂.length :=
      zeroVec_append _ _
    have hA_wk := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
      (by simp [List.length_append, hzero_eq]) (zeroVec_length _)
    have hzero_out : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by
      simp [zeroVec_append, zeroVec]
    rw [hzero_out] at hA_wk
    by_cases hi : idx < Γ₁.length
    · have hu : unitVec (Γ₁ ++ Γ₂).length idx σ'.toGrade =
          unitVec Γ₁.length idx σ'.toGrade ++ zeroVec Γ₂.length := by
        rw [List.length_append]
        exact unitVec_append_lt hi σ'.toGrade
      have hsplit := append_inj_exact ((unitVec_length _ _ _).trans hlen₁.symm) (hu.symm.trans hγ)
      rcases hsplit with ⟨rfl, rfl⟩
      have hlk' := lookupCtx_shiftCtx_lt (W := W) hi hlk
      have hsh : shiftAt Γ₁.length (.var idx) = .var idx := by simp [shiftAt, rename, shiftRen, hi]
      rw [hsh, ← shiftAt_rename_lt hi A₀]
      rw [← shiftAt_rename_lt hi A₀] at hA_wk
      have huv : unitVec Γ₁.length idx σ'.toGrade ++ .zero :: zeroVec Γ₂.length =
          unitVec (shiftCtx Γ₁ ++ W :: Γ₂).length idx σ'.toGrade := by
        rw [hlen_tot]
        exact (unitVec_insert_lt hi σ'.toGrade).symm
      rw [huv]
      exact HasQTypeM.var hlk' hA_wk
    · have hge : Γ₁.length ≤ idx := Nat.le_of_not_lt hi
      have hu : unitVec (Γ₁ ++ Γ₂).length idx σ'.toGrade =
          zeroVec Γ₁.length ++ unitVec Γ₂.length (idx - Γ₁.length) σ'.toGrade := by
        rw [List.length_append]
        exact unitVec_append_ge hge σ'.toGrade
      have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hu.symm.trans hγ)
      rcases hsplit with ⟨rfl, rfl⟩
      have hlk' : lookupCtx (shiftCtx Γ₁ ++ W :: Γ₂) (idx + 1) = some A₀ :=
        (lookupCtx_shiftCtx_ge hge).trans hlk
      have hsh : shiftAt Γ₁.length (.var idx) = .var (idx + 1) := by
        simp [shiftAt, rename, shiftRen, hi]
      rw [hsh, ← shiftAt_rename_ge hge A₀]
      rw [← shiftAt_rename_ge hge A₀] at hA_wk
      have huv : zeroVec Γ₁.length ++ .zero :: unitVec Γ₂.length (idx - Γ₁.length) σ'.toGrade =
          unitVec (shiftCtx Γ₁ ++ W :: Γ₂).length (idx + 1) σ'.toGrade := by
        rw [hlen_tot]
        exact (unitVec_insert_ge hge σ'.toGrade).symm
      rw [huv]
      exact HasQTypeM.var hlk' hA_wk
  | univ0 =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm)
      ((by simp [zeroVec_append] : zeroVec (Γ₁ ++ Γ₂).length = zeroVec Γ₁.length ++ zeroVec Γ₂.length).symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    rw [hz]
    exact HasQTypeM.univ0
  | @pi σ' Δ q A B l₁ l₂ hA hB ihA ihB =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm)
      ((by simp [zeroVec_append] : zeroVec (Γ₁ ++ Γ₂).length = zeroVec Γ₁.length ++ zeroVec Γ₂.length).symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    have hA' := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
      (by simp [zeroVec_append]) (zeroVec_length _)
    rw [hz] at hA'
    have hB' := ihB (A :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
      (by simp [zeroVec_append]) (by simp)
    have hzB : (.zero :: zeroVec Γ₁.length) ++ .zero :: zeroVec Γ₂.length =
        .zero :: zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    rw [hzB] at hB'
    have hshB : rename (liftRen (shiftRen Γ₁.length)) B = shiftAt (Γ₁.length + 1) B :=
      rename_ext B (liftRen_shiftRen Γ₁.length)
    rw [hz]
    simp only [shiftAt, rename]
    rw [hshB]
    exact HasQTypeM.pi hA' hB'
  | @lam σ' Δ γ₀ q A B body l₁ l₂ hA hB hbody ihA ihB ihbody =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ; subst hγ
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    have hA' := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
      (by simp [zeroVec_append]) (zeroVec_length _)
    rw [hz] at hA'
    have hB' := ihB (A :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
      (by simp [zeroVec_append]) (by simp)
    have hzB : (.zero :: zeroVec Γ₁.length) ++ .zero :: zeroVec Γ₂.length =
        .zero :: zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    rw [hzB] at hB'
    have hbody' := ihbody (A :: Γ₁) Γ₂ (Grade.mul σ'.toGrade q :: γ₁) γ₂ W rfl rfl
      (congrArg Nat.succ hlen₁)
    have hshA : rename (shiftRen Γ₁.length) A = shiftAt Γ₁.length A := rfl
    have hshB : rename (liftRen (shiftRen Γ₁.length)) B = shiftAt (Γ₁.length + 1) B :=
      rename_ext B (liftRen_shiftRen Γ₁.length)
    have hshBody : rename (liftRen (shiftRen Γ₁.length)) body = shiftAt (Γ₁.length + 1) body :=
      rename_ext body (liftRen_shiftRen Γ₁.length)
    simp only [shiftAt, rename]
    rw [hshB, hshBody]
    exact HasQTypeM.lam hA' hB' hbody'
  | @app σ' Δ α β q A B f a hf ha ihf iha =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    obtain ⟨α₁, α₂, rfl, hα₁, _⟩ := splitUsageAt (hasQTypeM_length hf |>.trans (List.length_append ..))
    obtain ⟨β₁, β₂, rfl, hβ₁, _⟩ := splitUsageAt (hasQTypeM_length ha |>.trans (List.length_append ..))
    have happ : addVec (α₁ ++ α₂) (scaleVec (Grade.mul σ'.toGrade q) (β₁ ++ β₂)) =
        addVec α₁ (scaleVec (Grade.mul σ'.toGrade q) β₁) ++
          addVec α₂ (scaleVec (Grade.mul σ'.toGrade q) β₂) := by
      rw [scaleVec_append, addVec_append (hα₁.trans (by simp [hβ₁]))]
    have hsplit := append_inj_exact
      ((addVec_length (hα₁.trans (by simp [hβ₁]))).trans (hα₁.trans hlen₁.symm))
      (happ.symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hf' := ihf Γ₁ Γ₂ α₁ α₂ W rfl rfl hα₁
    have ha' := iha Γ₁ Γ₂ β₁ β₂ W rfl rfl hβ₁
    have hshPi : shiftAt Γ₁.length (.pi q A B) =
        .pi q (shiftAt Γ₁.length A) (shiftAt (Γ₁.length + 1) B) := by
      simp only [shiftAt, rename]
      exact congrArg (Term.pi q _) (rename_ext B (liftRen_shiftRen Γ₁.length))
    rw [hshPi] at hf'
    have hu : addVec α₁ (scaleVec (Grade.mul σ'.toGrade q) β₁) ++
        .zero :: addVec α₂ (scaleVec (Grade.mul σ'.toGrade q) β₂) =
        addVec (α₁ ++ .zero :: α₂)
          (scaleVec (Grade.mul σ'.toGrade q) (β₁ ++ .zero :: β₂)) := by
      rw [scaleVec_append, addVec_append (hα₁.trans (by simp [hβ₁]))]
      simp [scaleVec, addVec]
    rw [hu, shiftAt_subst0_comm]
    exact HasQTypeM.app hf' ha'
  | @sigma σ' Δ q A B l₁ l₂ hA hB ihA ihB =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm)
      ((by simp [zeroVec_append] : zeroVec (Γ₁ ++ Γ₂).length = zeroVec Γ₁.length ++ zeroVec Γ₂.length).symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    have hA' := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
      (by simp [zeroVec_append]) (zeroVec_length _)
    rw [hz] at hA'
    have hB' := ihB (A :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
      (by simp [zeroVec_append]) (by simp)
    have hzB : (.zero :: zeroVec Γ₁.length) ++ .zero :: zeroVec Γ₂.length =
        .zero :: zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    rw [hzB] at hB'
    have hshB : rename (liftRen (shiftRen Γ₁.length)) B = shiftAt (Γ₁.length + 1) B :=
      rename_ext B (liftRen_shiftRen Γ₁.length)
    rw [hz]
    simp only [shiftAt, rename]
    rw [hshB]
    exact HasQTypeM.sigma hA' hB'
  | @pair σ' Δ α β q A B a b l₁ l₂ hA hB ha hb ihA ihB iha ihb =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    obtain ⟨α₁, α₂, rfl, hα₁, _⟩ := splitUsageAt (hasQTypeM_length ha |>.trans (List.length_append ..))
    obtain ⟨β₁, β₂, rfl, hβ₁, _⟩ := splitUsageAt (hasQTypeM_length hb |>.trans (List.length_append ..))
    have happ : addVec (scaleVec (Grade.mul σ'.toGrade q) (α₁ ++ α₂)) (β₁ ++ β₂) =
        addVec (scaleVec (Grade.mul σ'.toGrade q) α₁) β₁ ++
          addVec (scaleVec (Grade.mul σ'.toGrade q) α₂) β₂ := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
    have hsplit := append_inj_exact
      ((addVec_length (by simp [hα₁, hβ₁])).trans ((scaleVec_length _ _).trans (hα₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    have hA' := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
      (by simp [zeroVec_append]) (zeroVec_length _)
    rw [hz] at hA'
    have hB' := ihB (A :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
      (by simp [zeroVec_append]) (by simp)
    have hzB : (.zero :: zeroVec Γ₁.length) ++ .zero :: zeroVec Γ₂.length =
        .zero :: zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    rw [hzB] at hB'
    have ha' := iha Γ₁ Γ₂ α₁ α₂ W rfl rfl hα₁
    have hb' := ihb Γ₁ Γ₂ β₁ β₂ W rfl rfl hβ₁
    rw [shiftAt_subst0_comm] at hb'
    have hu : addVec (scaleVec (Grade.mul σ'.toGrade q) α₁) β₁ ++
        .zero :: addVec (scaleVec (Grade.mul σ'.toGrade q) α₂) β₂ =
        addVec (scaleVec (Grade.mul σ'.toGrade q) (α₁ ++ .zero :: α₂)) (β₁ ++ .zero :: β₂) := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
      simp [scaleVec, addVec]
    have hshB : rename (liftRen (shiftRen Γ₁.length)) B = shiftAt (Γ₁.length + 1) B :=
      rename_ext B (liftRen_shiftRen Γ₁.length)
    rw [hu]
    simp only [shiftAt, rename]
    rw [hshB]
    exact HasQTypeM.pair hA' hB' ha' hb'
  | @letPair σ' Δ α β q r A B C scrut body l₁ l₂ l₃ hr hA hB hC hs hbody ihA ihB ihC ihs ihbody =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    obtain ⟨α₁, α₂, rfl, hα₁, _⟩ := splitUsageAt (hasQTypeM_length hs |>.trans (List.length_append ..))
    have hblen : β.length = (Γ₁ ++ Γ₂).length := by
      have := hasQTypeM_length hbody
      simp only [List.length_cons, Nat.succ.injEq] at this
      exact this
    obtain ⟨β₁, β₂, rfl, hβ₁, _⟩ := splitUsageAt (hblen.trans (List.length_append ..))
    have happ : addVec (scaleVec (Grade.mul σ'.toGrade r) (α₁ ++ α₂)) (β₁ ++ β₂) =
        addVec (scaleVec (Grade.mul σ'.toGrade r) α₁) β₁ ++
          addVec (scaleVec (Grade.mul σ'.toGrade r) α₂) β₂ := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
    have hsplit := append_inj_exact
      ((addVec_length (by simp [hα₁, hβ₁])).trans ((scaleVec_length _ _).trans (hα₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    have hz1 : (.zero :: zeroVec Γ₁.length) ++ .zero :: zeroVec Γ₂.length =
        .zero :: zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    have hA' := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
      (by simp [zeroVec_append]) (zeroVec_length _)
    rw [hz] at hA'
    have hB' := ihB (A :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
      (by simp [zeroVec_append]) (by simp)
    rw [hz1] at hB'
    have hC' := ihC (.sigma q A B :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
      (by simp [zeroVec_append]) (by simp)
    rw [hz1] at hC'
    have hs' := ihs Γ₁ Γ₂ α₁ α₂ W rfl rfl hα₁
    have hbody' := ihbody (B :: A :: Γ₁) Γ₂
      (Grade.mul σ'.toGrade r :: Grade.mul (Grade.mul σ'.toGrade r) q :: β₁) β₂ W rfl rfl
      (by simp [hβ₁])
    have hshB : rename (liftRen (shiftRen Γ₁.length)) B = shiftAt (Γ₁.length + 1) B :=
      rename_ext B (liftRen_shiftRen Γ₁.length)
    have hshC : rename (liftRen (shiftRen Γ₁.length)) C = shiftAt (Γ₁.length + 1) C :=
      rename_ext C (liftRen_shiftRen Γ₁.length)
    have hshBody : rename (liftRen (liftRen (shiftRen Γ₁.length))) body =
        shiftAt (Γ₁.length + 2) body :=
      rename_ext body (fun i =>
        (liftRen_ext (liftRen_shiftRen Γ₁.length) i).trans (liftRen_shiftRen (Γ₁.length + 1) i))
    have hshSig : shiftAt Γ₁.length (.sigma q A B) =
        .sigma q (shiftAt Γ₁.length A) (shiftAt (Γ₁.length + 1) B) := by
      simp only [shiftAt, rename, hshB]
    rw [hshSig] at hs'
    simp only [shiftCtx, List.length_cons] at hC' hbody'
    rw [hshSig] at hC'
    rw [shiftAt_pairMotive] at hbody'
    have hu : addVec (scaleVec (Grade.mul σ'.toGrade r) α₁) β₁ ++
        .zero :: addVec (scaleVec (Grade.mul σ'.toGrade r) α₂) β₂ =
        addVec (scaleVec (Grade.mul σ'.toGrade r) (α₁ ++ .zero :: α₂)) (β₁ ++ .zero :: β₂) := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
      simp [scaleVec, addVec]
    rw [hu, shiftAt_subst0_comm]
    simp only [shiftAt, rename]
    rw [hshC, hshBody]
    exact HasQTypeM.letPair hr hA' hB' hC' hs' hbody'
  | natTy =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm)
      ((by simp [zeroVec_append] : zeroVec (Γ₁ ++ Γ₂).length = zeroVec Γ₁.length ++ zeroVec Γ₂.length).symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    rw [hz]; exact HasQTypeM.natTy
  | zeroNat =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm)
      ((by simp [zeroVec_append] : zeroVec (Γ₁ ++ Γ₂).length = zeroVec Γ₁.length ++ zeroVec Γ₂.length).symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    rw [hz]; exact HasQTypeM.zeroNat
  | succNat _ ihn =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    exact HasQTypeM.succNat (ihn Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁)
  | @natElim σ' Δ γ_z γ_s γ_n C z s n l hlen_s hC hz hs hn ihC ihz ihs ihn =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    obtain ⟨ζ₁, ζ₂, rfl, hζ₁, _⟩ := splitUsageAt (hasQTypeM_length hz |>.trans (List.length_append ..))
    obtain ⟨σ₁, σ₂, rfl, hσ₁, hσ₂⟩ := splitUsageAt (hlen_s.trans (List.length_append ..))
    obtain ⟨ν₁, ν₂, rfl, hν₁, _⟩ := splitUsageAt (hasQTypeM_length hn |>.trans (List.length_append ..))
    let p := Grade.mul σ'.toGrade .omega
    have happ : addVec (addVec (ζ₁ ++ ζ₂) (scaleVec p (σ₁ ++ σ₂))) (scaleVec p (ν₁ ++ ν₂)) =
        addVec (addVec ζ₁ (scaleVec p σ₁)) (scaleVec p ν₁) ++
          addVec (addVec ζ₂ (scaleVec p σ₂)) (scaleVec p ν₂) := by
      rw [scaleVec_append, scaleVec_append,
        addVec_append (hζ₁.trans (by simp [hσ₁])),
        addVec_append ((addVec_length (hζ₁.trans (by simp [hσ₁]))).trans (hζ₁.trans (by simp [hν₁])))]
    have hl1 : (addVec (addVec ζ₁ (scaleVec p σ₁)) (scaleVec p ν₁)).length = Γ₁.length := by
      rw [addVec_length ((addVec_length (hζ₁.trans (by simp [hσ₁]))).trans (hζ₁.trans (by simp [hν₁]))),
        addVec_length (hζ₁.trans (by simp [hσ₁]))]
      exact hζ₁
    have hsplit := append_inj_exact (hl1.trans hlen₁.symm) (happ.symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz1 : (.zero :: zeroVec Γ₁.length) ++ .zero :: zeroVec Γ₂.length =
        .zero :: zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    have hC' := ihC (.nat :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
      (by simp [zeroVec_append]) (by simp)
    simp only [shiftCtx, List.length_cons, shiftAt, rename] at hC'
    rw [hz1] at hC'
    have hz' := ihz Γ₁ Γ₂ ζ₁ ζ₂ W rfl rfl hζ₁
    rw [shiftAt_subst0_comm] at hz'
    have hs' := ihs Γ₁ Γ₂ (scaleVec p σ₁) (scaleVec p σ₂) W rfl (scaleVec_append p σ₁ σ₂)
      (by simp [hσ₁])
    have hs_scale : scaleVec p σ₁ ++ .zero :: scaleVec p σ₂ =
        scaleVec p (σ₁ ++ .zero :: σ₂) := by simp [scaleVec_append, scaleVec]
    rw [hs_scale] at hs'
    have hshS : shiftAt Γ₁.length (.pi .omega .nat (.pi .one C (succMotive C))) =
        .pi .omega .nat (.pi .one (shiftAt (Γ₁.length + 1) C) (succMotive (shiftAt (Γ₁.length + 1) C))) := by
      simp only [shiftAt, rename]
      have h1 := rename_ext C (liftRen_shiftRen Γ₁.length)
      have h2 : rename (liftRen (liftRen (shiftRen Γ₁.length))) (succMotive C) =
          shiftAt (Γ₁.length + 2) (succMotive C) :=
        rename_ext (succMotive C) (fun i =>
          (liftRen_ext (liftRen_shiftRen Γ₁.length) i).trans (liftRen_shiftRen (Γ₁.length + 1) i))
      rw [h1, h2, shiftAt_succMotive]
      rfl
    rw [hshS] at hs'
    have hn' := ihn Γ₁ Γ₂ ν₁ ν₂ W rfl rfl hν₁
    have hu : addVec (addVec ζ₁ (scaleVec p σ₁)) (scaleVec p ν₁) ++
        .zero :: addVec (addVec ζ₂ (scaleVec p σ₂)) (scaleVec p ν₂) =
        addVec (addVec (ζ₁ ++ .zero :: ζ₂) (scaleVec p (σ₁ ++ .zero :: σ₂)))
          (scaleVec p (ν₁ ++ .zero :: ν₂)) := by
      rw [scaleVec_append, scaleVec_append,
        addVec_append (by simp [hζ₁, hσ₁]),
        addVec_append (by rw [addVec_length (by simp [hζ₁, hσ₁])]; simp [hζ₁, hν₁])]
      simp [scaleVec, addVec]
    have hshC : rename (liftRen (shiftRen Γ₁.length)) C = shiftAt (Γ₁.length + 1) C :=
      rename_ext C (liftRen_shiftRen Γ₁.length)
    rw [hu, shiftAt_subst0_comm]
    simp only [shiftAt, rename]
    rw [hshC]
    exact HasQTypeM.natElim (by simp [hσ₁, hσ₂]) hC' hz' hs' hn'
  | boolTy =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm)
      ((by simp [zeroVec_append] : zeroVec (Γ₁ ++ Γ₂).length = zeroVec Γ₁.length ++ zeroVec Γ₂.length).symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    rw [hz]; exact HasQTypeM.boolTy
  | trueB =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm)
      ((by simp [zeroVec_append] : zeroVec (Γ₁ ++ Γ₂).length = zeroVec Γ₁.length ++ zeroVec Γ₂.length).symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    rw [hz]; exact HasQTypeM.trueB
  | falseB =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm)
      ((by simp [zeroVec_append] : zeroVec (Γ₁ ++ Γ₂).length = zeroVec Γ₁.length ++ zeroVec Γ₂.length).symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    rw [hz]; exact HasQTypeM.falseB
  | @ifDep σ' Δ γ_c γ_br C cond t f l hC hc ht hf ihC ihc iht ihf =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    obtain ⟨α₁, α₂, rfl, hα₁, _⟩ := splitUsageAt (hasQTypeM_length hc |>.trans (List.length_append ..))
    obtain ⟨β₁, β₂, rfl, hβ₁, _⟩ := splitUsageAt (hasQTypeM_length ht |>.trans (List.length_append ..))
    have happ : addVec (α₁ ++ α₂) (β₁ ++ β₂) = addVec α₁ β₁ ++ addVec α₂ β₂ :=
      addVec_append (hα₁.trans hβ₁.symm)
    have hsplit := append_inj_exact
      ((addVec_length (hα₁.trans hβ₁.symm)).trans (hα₁.trans hlen₁.symm))
      (happ.symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz1 : (.zero :: zeroVec Γ₁.length) ++ .zero :: zeroVec Γ₂.length =
        .zero :: zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    have hC' := ihC (.bool :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
      (by simp [zeroVec_append]) (by simp)
    simp only [shiftCtx, List.length_cons] at hC'
    rw [hz1] at hC'
    have hc' := ihc Γ₁ Γ₂ α₁ α₂ W rfl rfl hα₁
    have ht' := iht Γ₁ Γ₂ β₁ β₂ W rfl rfl hβ₁
    have hf' := ihf Γ₁ Γ₂ β₁ β₂ W rfl rfl hβ₁
    rw [shiftAt_subst0_comm] at ht' hf'
    have hu : addVec α₁ β₁ ++ .zero :: addVec α₂ β₂ =
        addVec (α₁ ++ .zero :: α₂) (β₁ ++ .zero :: β₂) := by
      rw [addVec_append (hα₁.trans hβ₁.symm)]
      simp [addVec]
    have hshC : rename (liftRen (shiftRen Γ₁.length)) C = shiftAt (Γ₁.length + 1) C :=
      rename_ext C (liftRen_shiftRen Γ₁.length)
    rw [hu, shiftAt_subst0_comm]
    simp only [shiftAt, rename]
    rw [hshC]
    exact HasQTypeM.ifDep hC' hc' ht' hf'
  | emptyTy =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm)
      ((by simp [zeroVec_append] : zeroVec (Γ₁ ++ Γ₂).length = zeroVec Γ₁.length ++ zeroVec Γ₂.length).symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    rw [hz]; exact HasQTypeM.emptyTy
  | eqTy _ _ _ ihA ihx ihy =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm)
      ((by simp [zeroVec_append] : zeroVec (Γ₁ ++ Γ₂).length = zeroVec Γ₁.length ++ zeroVec Γ₂.length).symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    have hA' := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl (by simp [zeroVec_append]) (zeroVec_length _)
    have hx' := ihx Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl (by simp [zeroVec_append]) (zeroVec_length _)
    have hy' := ihy Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl (by simp [zeroVec_append]) (zeroVec_length _)
    rw [hz] at hA' hx' hy' ⊢
    exact HasQTypeM.eqTy hA' hx' hy'
  | refl _ _ ihA ihx =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm)
      ((by simp [zeroVec_append] : zeroVec (Γ₁ ++ Γ₂).length = zeroVec Γ₁.length ++ zeroVec Γ₂.length).symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    have hA' := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl (by simp [zeroVec_append]) (zeroVec_length _)
    have hx' := ihx Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl (by simp [zeroVec_append]) (zeroVec_length _)
    rw [hz] at hA' hx' ⊢
    exact HasQTypeM.refl hA' hx'
  | compTy _ ihA =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm)
      ((by simp [zeroVec_append] : zeroVec (Γ₁ ++ Γ₂).length = zeroVec Γ₁.length ++ zeroVec Γ₂.length).symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    have hA' := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl (by simp [zeroVec_append]) (zeroVec_length _)
    rw [hz] at hA' ⊢
    exact HasQTypeM.compTy hA'
  | ret _ _ ihA ihe =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    have hA' := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl (by simp [zeroVec_append]) (zeroVec_length _)
    rw [hz] at hA'
    exact HasQTypeM.ret hA' (ihe Γ₁ Γ₂ γ₁ γ₂ W rfl hγ hlen₁)
  | @bindComp σ' Δ γ_m γ_k q A B m k l₁ l₂ hq hA hB hm hk ihA ihB ihm ihk =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    obtain ⟨α₁, α₂, rfl, hα₁, _⟩ := splitUsageAt (hasQTypeM_length hm |>.trans (List.length_append ..))
    have hklen : γ_k.length = (Γ₁ ++ Γ₂).length := by
      have := hasQTypeM_length hk
      simp only [List.length_cons, Nat.succ.injEq] at this
      exact this
    obtain ⟨β₁, β₂, rfl, hβ₁, _⟩ := splitUsageAt (hklen.trans (List.length_append ..))
    have happ : addVec (scaleVec (Grade.mul σ'.toGrade q) (α₁ ++ α₂)) (β₁ ++ β₂) =
        addVec (scaleVec (Grade.mul σ'.toGrade q) α₁) β₁ ++
          addVec (scaleVec (Grade.mul σ'.toGrade q) α₂) β₂ := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
    have hsplit := append_inj_exact
      ((addVec_length (by simp [hα₁, hβ₁])).trans ((scaleVec_length _ _).trans (hα₁.trans hlen₁.symm)))
      (happ.symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    have hA' := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl (by simp [zeroVec_append]) (zeroVec_length _)
    have hB' := ihB Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl (by simp [zeroVec_append]) (zeroVec_length _)
    rw [hz] at hA' hB'
    have hm' := ihm Γ₁ Γ₂ α₁ α₂ W rfl rfl hα₁
    have hk' := ihk (A :: Γ₁) Γ₂ (Grade.mul σ'.toGrade q :: β₁) β₂ W rfl rfl (by simp [hβ₁])
    simp only [shiftCtx, List.length_cons] at hk'
    have hshComp : shiftAt (Γ₁.length + 1) (.comp (rename (· + 1) B)) =
        .comp (rename (· + 1) (shiftAt Γ₁.length B)) := by
      simp only [shiftAt, rename]
      exact congrArg Term.comp (shiftAt_rename_one Γ₁.length B)
    rw [hshComp] at hk'
    have hu : addVec (scaleVec (Grade.mul σ'.toGrade q) α₁) β₁ ++
        .zero :: addVec (scaleVec (Grade.mul σ'.toGrade q) α₂) β₂ =
        addVec (scaleVec (Grade.mul σ'.toGrade q) (α₁ ++ .zero :: α₂)) (β₁ ++ .zero :: β₂) := by
      rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
      simp [scaleVec, addVec]
    have hshK : rename (liftRen (shiftRen Γ₁.length)) k = shiftAt (Γ₁.length + 1) k :=
      rename_ext k (liftRen_shiftRen Γ₁.length)
    rw [hu]
    simp only [shiftAt, rename]
    rw [hshK]
    exact HasQTypeM.bindComp hq hA' hB' hm' hk'
  | @fixComp σ' Δ γ₀ A body l hlen hA hbody ihA ihb =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    obtain ⟨δ₁, δ₂, rfl, hδ₁, hδ₂⟩ := splitUsageAt (hlen.trans (List.length_append ..))
    let p := Grade.mul σ'.toGrade .omega
    have hsplit := append_inj_exact ((scaleVec_length p δ₁).trans (hδ₁.trans hlen₁.symm))
      ((scaleVec_append p δ₁ δ₂).symm.trans hγ)
    rcases hsplit with ⟨rfl, rfl⟩
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    have hA' := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl (by simp [zeroVec_append]) (zeroVec_length _)
    rw [hz] at hA'
    have hb' := ihb (.comp A :: Γ₁) Γ₂ (p :: scaleVec p δ₁) (scaleVec p δ₂) W rfl
      (congrArg (p :: ·) (scaleVec_append p δ₁ δ₂)) (by simp [hδ₁])
    simp only [shiftCtx, List.length_cons] at hb'
    have hshComp : shiftAt (Γ₁.length + 1) (.comp (rename (· + 1) A)) =
        .comp (rename (· + 1) (shiftAt Γ₁.length A)) := by
      simp only [shiftAt, rename]
      exact congrArg Term.comp (shiftAt_rename_one Γ₁.length A)
    rw [hshComp] at hb'
    have hsc : scaleVec p δ₁ ++ .zero :: scaleVec p δ₂ = scaleVec p (δ₁ ++ .zero :: δ₂) := by
      simp [scaleVec_append, scaleVec]
    have hsc_cons : (p :: scaleVec p δ₁) ++ .zero :: scaleVec p δ₂ =
        p :: scaleVec p (δ₁ ++ .zero :: δ₂) := by
      simp [hsc]
    rw [hsc_cons] at hb'
    have hshBody : rename (liftRen (shiftRen Γ₁.length)) body = shiftAt (Γ₁.length + 1) body :=
      rename_ext body (liftRen_shiftRen Γ₁.length)
    rw [hsc]
    simp only [shiftAt, rename]
    rw [hshBody]
    exact HasQTypeM.fixComp (by simp [hδ₁, hδ₂]) hA' hb'
  | @subUsage Δ γ' γ₀ t₀ A₀ ht₀ hsub iht =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ; subst hγ
    obtain ⟨γ₁', γ₂', rfl, hsub₁, hsub₂⟩ := subUsage_split hsub
    have hlen₁' : γ₁'.length = Γ₁.length := (subUsage_length hsub₁).trans hlen₁
    exact HasQTypeM.subUsage (iht Γ₁ Γ₂ γ₁' γ₂' W rfl rfl hlen₁')
      (subUsage_append hsub₁ (SubUsage.cons Grade.SubGrade.zero_refl hsub₂))
  | conv _ _ hconv iht ihB =>
    intro Γ₁ Γ₂ γ₁ γ₂ W hΓ hγ hlen₁
    subst hΓ
    have hz : zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length =
        zeroVec (shiftCtx Γ₁ ++ W :: Γ₂).length := by simp [zeroVec_append, zeroVec]
    have hB' := ihB Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) W rfl
      (by simp [zeroVec_append]) (zeroVec_length _)
    rw [hz] at hB'
    exact HasQTypeM.conv (iht Γ₁ Γ₂ γ₁ γ₂ W rfl hγ hlen₁) hB' (Conv.rename _ hconv)

/-- Single weakening at the front of `Γ` with grade `0`. -/
theorem hasQTypeM_weaken0 {σ : Mode} {Γ : Ctx} {γ : Usage} {W t A : Term}
    (ht : HasQTypeM σ Γ γ t A) :
    HasQTypeM σ (W :: Γ) (.zero :: γ) (rename (· + 1) t) (rename (· + 1) A) := by
  have h := hasQTypeM_weaken_aux ht [] Γ [] γ W rfl rfl rfl
  simp only [shiftCtx, List.nil_append, List.length_nil] at h
  have heq_t : shiftAt 0 t = rename (· + 1) t := rename_ext t (fun _ => rfl)
  have heq_A : shiftAt 0 A = rename (· + 1) A := rename_ext A (fun _ => rfl)
  rw [heq_t, heq_A] at h
  exact h

/-- Iterated weakening prepending an erased context prefix `Δ` (`zeroVec Δ.length ++ γ`). -/
theorem hasQTypeM_weaken_prefix {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (Δ : Ctx) (ht : HasQTypeM σ Γ γ t A) :
    HasQTypeM σ (Δ ++ Γ) (zeroVec Δ.length ++ γ)
      (rename (· + Δ.length) t) (rename (· + Δ.length) A) := by
  induction Δ with
  | nil =>
    simp only [List.nil_append, List.length_nil, zeroVec]
    have ht_id : rename (· + 0) t = t := rename_id t
    have hA_id : rename (· + 0) A = A := rename_id A
    rw [ht_id, hA_id]
    exact ht
  | cons W Δ ih =>
    have hw := hasQTypeM_weaken0 (W := W) ih
    rw [rename_rename, rename_rename] at hw
    have ht_eq : rename (fun i => i + Δ.length + 1) t = rename (· + (W :: Δ).length) t :=
      rename_ext t (fun i => by simp [Nat.add_assoc])
    have hA_eq : rename (fun i => i + Δ.length + 1) A = rename (· + (W :: Δ).length) A :=
      rename_ext A (fun i => by simp [Nat.add_assoc])
    rw [ht_eq, hA_eq] at hw
    exact hw

/-! ## QTT Substitution Theorem (`qtt_substitution`) -/

/-- Substitutes `a` across each entry of a front context `Γ₁` above `A :: Γ₂`. -/
def substCtx (a : Term) : Ctx → Ctx
  | []     => []
  | T :: Δ => substAt Δ.length a T :: substCtx a Δ

@[simp] theorem substCtx_length (a : Term) (Δ : Ctx) : (substCtx a Δ).length = Δ.length := by
  induction Δ with
  | nil => rfl
  | cons _ Δ ih => simp [substCtx, ih]

theorem lookupCtx_substCtx_lt {Γ₁ Γ₂ : Ctx} {A A₀ a : Term} {i : Nat}
    (hi : i < Γ₁.length) (hlk : lookupCtx (Γ₁ ++ A :: Γ₂) i = some A₀) :
    lookupCtx (substCtx a Γ₁ ++ Γ₂) i = some (substAt (Γ₁.length - 1 - i) a A₀) := by
  induction Γ₁ generalizing i with
  | nil => simp at hi
  | cons T Δ ih =>
    cases i with
    | zero =>
      simp only [List.cons_append, lookupCtx, Option.some.injEq] at hlk
      subst hlk
      simp [substCtx, lookupCtx]
    | succ i =>
      have hi' : i < Δ.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.cons_append, lookupCtx] at hlk
      have heq : (T :: Δ).length - 1 - (i + 1) = Δ.length - 1 - i := by
        simp only [List.length_cons]; omega
      rw [heq]
      exact ih hi' hlk

theorem lookupCtx_substCtx_eq (Γ₁ Γ₂ : Ctx) (A : Term) :
    lookupCtx (Γ₁ ++ A :: Γ₂) Γ₁.length = some A := by
  induction Γ₁ with
  | nil => rfl
  | cons _ Δ ih => exact ih

theorem lookupCtx_substCtx_gt {Γ₁ Γ₂ : Ctx} {A a : Term} {i : Nat}
    (hi : Γ₁.length < i) :
    lookupCtx (substCtx a Γ₁ ++ Γ₂) (i - 1) = lookupCtx (Γ₁ ++ A :: Γ₂) i := by
  induction Γ₁ generalizing i with
  | nil =>
    cases i with
    | zero => omega
    | succ j => rfl
  | cons _ Δ ih =>
    cases i with
    | zero => simp at hi
    | succ j =>
      have hi' : Δ.length < j := Nat.lt_of_succ_lt_succ hi
      cases j with
      | zero => simp at hi'
      | succ m =>
        simpa [substCtx, lookupCtx] using ih hi'

theorem substAt_rename_lt {k i : Nat} (hi : i < k) (a A₀ : Term) :
    rename (· + (i + 1)) (substAt (k - 1 - i) a A₀) =
    substAt k a (rename (· + (i + 1)) A₀) := by
  simp only [substAt]
  rw [rename_psubst, psubst_rename]
  apply psubst_ext
  intro m
  simp only [substAtSub]
  by_cases hm : m < k - 1 - i
  · have hm' : m + (i + 1) < k := by omega
    simp [hm, hm', rename]
  · by_cases heq : m = k - 1 - i
    · subst heq
      have h1 : ¬ (k - 1 - i < k - 1 - i) := Nat.lt_irrefl _
      have heq2 : k - 1 - i + (i + 1) = k := by omega
      simp only [h1, heq2, Nat.lt_irrefl, ite_false, ite_true]
      rw [rename_rename]
      exact rename_ext a (fun j => by omega)
    · have hm' : ¬ (m + (i + 1) < k) := by omega
      have heq' : ¬ (m + (i + 1) = k) := by omega
      simp only [hm, heq, hm', heq', ite_false, rename]
      exact congrArg Term.var (by omega)

theorem substAt_rename_eq (k : Nat) (a A : Term) :
    rename (· + k) A = substAt k a (rename (· + (k + 1)) A) := by
  simp only [substAt]
  rw [psubst_rename, rename_eq_psubst]
  apply psubst_ext
  intro m
  have h1 : ¬ (m + (k + 1) < k) := by omega
  have h2 : ¬ (m + (k + 1) = k) := by omega
  simp only [substAtSub, h1, h2, ite_false]
  exact congrArg Term.var (by omega)

theorem substAt_rename_gt {k i : Nat} (hi : k < i) (a A₀ : Term) :
    rename (· + i) A₀ = substAt k a (rename (· + (i + 1)) A₀) := by
  simp only [substAt]
  rw [psubst_rename, rename_eq_psubst]
  apply psubst_ext
  intro m
  have h1 : ¬ (m + (i + 1) < k) := by omega
  have h2 : ¬ (m + (i + 1) = k) := by omega
  simp only [substAtSub, h1, h2, ite_false]
  exact congrArg Term.var (by omega)

theorem substAt_rename_one (k : Nat) (a B : Term) :
    substAt (k + 1) a (rename (· + 1) B) = rename (· + 1) (substAt k a B) := by
  simp only [substAt]
  rw [psubst_rename, rename_psubst]
  apply psubst_ext
  intro m
  exact (liftSub_substAtSub k a (m + 1)).symm

theorem substAt_pairMotive (k : Nat) (q : Grade) (a A B C : Term) :
    substAt (k + 2) a (pairMotive q A B C) =
    pairMotive q (substAt k a A) (substAt (k + 1) a B) (substAt (k + 1) a C) := by
  simp only [pairMotive, substAt]
  rw [psubst_psubst, psubst_psubst]
  apply psubst_ext
  intro m
  cases m with
  | zero =>
    have hv1 : substAtSub (k + 2) a 1 = .var 1 := by simp [substAtSub]
    have hv0 : substAtSub (k + 2) a 0 = .var 0 := by simp [substAtSub]
    have hs0 : substAtSub (k + 1) a 0 = .var 0 := by simp [substAtSub]
    have hA : psubst (substAtSub (k + 2) a) (rename (· + 2) A) =
        rename (· + 2) (psubst (substAtSub k a) A) := by
      rw [psubst_rename, rename_psubst]
      apply psubst_ext
      intro j
      have hstep1 := (liftSub_substAtSub k a (j + 1)).symm
      have hstep2 := (liftSub_substAtSub (k + 1) a (j + 2)).symm
      simp only [liftSub] at hstep1 hstep2
      rw [hstep2, hstep1, rename_rename]
    have hB : psubst (liftSub (substAtSub (k + 2) a)) (rename (liftRen (· + 2)) B) =
        rename (liftRen (· + 2)) (psubst (substAtSub (k + 1) a) B) := by
      rw [psubst_rename, rename_psubst]
      apply psubst_ext
      intro j
      cases j with
      | zero => rfl
      | succ j =>
        simp only [liftRen, liftSub]
        by_cases hj : j < k
        · have hj1 : j + 1 < k + 1 := by omega
          have hj2 : j + 2 < k + 2 := by omega
          simp [substAtSub, hj1, hj2, rename, liftRen]
        · by_cases heq : j = k
          · subst heq
            have hn1 : ¬ (j + 1 < j + 1) := Nat.lt_irrefl _
            have hn2 : ¬ (j + 2 < j + 2) := Nat.lt_irrefl _
            simp only [substAtSub, hn1, hn2, ite_false, ite_true]
            rw [rename_rename, rename_rename]
            apply rename_ext
            intro n
            have hsh : n + (j + 1) = (n + j) + 1 := by omega
            rw [hsh]
            simp only [liftRen]
            omega
          · have hn1 : ¬ (j + 1 < k + 1) := by omega
            have hne1 : ¬ (j + 1 = k + 1) := by omega
            have hn2 : ¬ (j + 2 < k + 2) := by omega
            have hne2 : ¬ (j + 2 = k + 2) := by omega
            have hjpos : j = (j - 1) + 1 := by omega
            simp only [substAtSub, hn1, hne1, hn2, hne2, ite_false, rename]
            have hd2 : j + 2 - 1 = j + 1 := by omega
            have hd1 : j + 1 - 1 = (j - 1) + 1 := by omega
            rw [hd2, hd1]
            simp only [liftRen]
            exact congrArg Term.var (by omega)
    simp only [consSub, psubst, hv1, hv0, hs0, hA, hB]
  | succ j =>
    simp only [consSub, psubst]
    by_cases hj : j < k
    · have hj1 : j + 1 < k + 1 := by omega
      have hj2 : j + 2 < k + 2 := by omega
      simp only [substAtSub, hj1, hj2, ite_true, psubst, consSub]
    · by_cases heq : j = k
      · subst heq
        have hn1 : ¬ (j + 1 < j + 1) := Nat.lt_irrefl _
        have hn2 : ¬ (j + 2 < j + 2) := Nat.lt_irrefl _
        simp only [substAtSub, hn1, hn2, ite_false, ite_true]
        rw [psubst_rename, rename_eq_psubst]
        apply psubst_ext
        intro n
        have hshift : n + (j + 1) = (n + j) + 1 := by omega
        rw [hshift]
        simp only [consSub]
        exact congrArg Term.var (by omega)
      · have hn1 : ¬ (j + 1 < k + 1) := by omega
        have hne1 : ¬ (j + 1 = k + 1) := by omega
        have hn2 : ¬ (j + 2 < k + 2) := by omega
        have hne2 : ¬ (j + 2 = k + 2) := by omega
        simp only [substAtSub, hn1, hne1, hn2, hne2, ite_false, psubst]
        have hidx1 : j + 1 - 1 = (j - 1) + 1 := by omega
        have hidx2 : j + 2 - 1 = (j - 1) + 2 := by omega
        rw [hidx1, hidx2]
        rfl

theorem substAt_succMotive (k : Nat) (a C : Term) :
    substAt (k + 2) a (succMotive C) = succMotive (substAt (k + 1) a C) := by
  simp only [succMotive, substAt]
  rw [psubst_psubst, psubst_psubst]
  apply psubst_ext
  intro m
  cases m with
  | zero =>
    have hv1 : substAtSub (k + 2) a 1 = .var 1 := by simp [substAtSub]
    have hs0 : substAtSub (k + 1) a 0 = .var 0 := by simp [substAtSub]
    simp [consSub, psubst, hv1, hs0]
  | succ j =>
    simp only [consSub, psubst]
    by_cases hj : j < k
    · have hj1 : j + 1 < k + 1 := by omega
      have hj2 : j + 2 < k + 2 := by omega
      simp only [substAtSub, hj1, hj2, ite_true, psubst, consSub]
    · by_cases heq : j = k
      · subst heq
        have hn1 : ¬ (j + 1 < j + 1) := Nat.lt_irrefl _
        have hn2 : ¬ (j + 2 < j + 2) := Nat.lt_irrefl _
        simp only [substAtSub, hn1, hn2, ite_false, ite_true]
        rw [psubst_rename, rename_eq_psubst]
        apply psubst_ext
        intro n
        have hshift : n + (j + 1) = (n + j) + 1 := by omega
        rw [hshift]
        simp only [consSub]
        exact congrArg Term.var (by omega)
      · have hn1 : ¬ (j + 1 < k + 1) := by omega
        have hne1 : ¬ (j + 1 = k + 1) := by omega
        have hn2 : ¬ (j + 2 < k + 2) := by omega
        have hne2 : ¬ (j + 2 = k + 2) := by omega
        simp only [substAtSub, hn1, hne1, hn2, hne2, ite_false, psubst]
        have hidx1 : j + 1 - 1 = (j - 1) + 1 := by omega
        have hidx2 : j + 2 - 1 = (j - 1) + 2 := by omega
        rw [hidx1, hidx2]
        rfl

/-- Vector linear-combination rearrangement for QTT substitution across binary rules:
`(α₂ + q_α • γ_a) + p • (β₂ + q_β • γ_a) = (α₂ + p • β₂) + (q_α + p · q_β) • γ_a`. -/
theorem usage_subst_comb_right (p q_α q_β : Grade) {α₂ β₂ γ_a : Usage}
    (hα : α₂.length = γ_a.length) (hβ : β₂.length = γ_a.length) :
    addVec (addVec α₂ (scaleVec q_α γ_a)) (scaleVec p (addVec β₂ (scaleVec q_β γ_a))) =
    addVec (addVec α₂ (scaleVec p β₂)) (scaleVec (Grade.add q_α (Grade.mul p q_β)) γ_a) := by
  induction γ_a generalizing α₂ β₂ with
  | nil =>
    cases α₂ <;> cases β₂ <;> first | rfl | cases hα | cases hβ
  | cons g gs ih =>
    cases α₂ with
    | nil => cases hα
    | cons a as =>
      cases β₂ with
      | nil => cases hβ
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hα hβ
        simp only [scaleVec, addVec]
        have hhead : Grade.add (Grade.add a (Grade.mul q_α g))
            (Grade.mul p (Grade.add b (Grade.mul q_β g))) =
            Grade.add (Grade.add a (Grade.mul p b))
              (Grade.mul (Grade.add q_α (Grade.mul p q_β)) g) := by
          cases p <;> cases q_α <;> cases q_β <;> cases a <;> cases b <;> cases g <;> rfl
        rw [hhead, ih hα hβ]

/-- Symmetric left-scaled variant:
`p • (α₂ + q_α • γ_a) + (β₂ + q_β • γ_a) = (p • α₂ + β₂) + (p · q_α + q_β) • γ_a`. -/
theorem usage_subst_comb_left (p q_α q_β : Grade) {α₂ β₂ γ_a : Usage}
    (hα : α₂.length = γ_a.length) (hβ : β₂.length = γ_a.length) :
    addVec (scaleVec p (addVec α₂ (scaleVec q_α γ_a))) (addVec β₂ (scaleVec q_β γ_a)) =
    addVec (addVec (scaleVec p α₂) β₂) (scaleVec (Grade.add (Grade.mul p q_α) q_β) γ_a) := by
  induction γ_a generalizing α₂ β₂ with
  | nil =>
    cases α₂ <;> cases β₂ <;> first | rfl | cases hα | cases hβ
  | cons g gs ih =>
    cases α₂ with
    | nil => cases hα
    | cons a as =>
      cases β₂ with
      | nil => cases hβ
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hα hβ
        simp only [scaleVec, addVec]
        have hhead : Grade.add (Grade.mul p (Grade.add a (Grade.mul q_α g)))
            (Grade.add b (Grade.mul q_β g)) =
            Grade.add (Grade.add (Grade.mul p a) b)
              (Grade.mul (Grade.add (Grade.mul p q_α) q_β) g) := by
          cases p <;> cases q_α <;> cases q_β <;> cases a <;> cases b <;> cases g <;> rfl
        rw [hhead, ih hα hβ]

/-- Ternary `natElim` usage rearrangement under QTT substitution. -/
theorem usage_subst_comb_natElim (p q_z q_s q_n : Grade) {ζ₂ σ₂ ν₂ γ_a : Usage}
    (hζ : ζ₂.length = γ_a.length) (hσ : σ₂.length = γ_a.length) (hν : ν₂.length = γ_a.length) :
    addVec (addVec (addVec ζ₂ (scaleVec q_z γ_a)) (scaleVec p (addVec σ₂ (scaleVec q_s γ_a))))
      (scaleVec p (addVec ν₂ (scaleVec q_n γ_a))) =
    addVec (addVec (addVec ζ₂ (scaleVec p σ₂)) (scaleVec p ν₂))
      (scaleVec (Grade.add (Grade.add q_z (Grade.mul p q_s)) (Grade.mul p q_n)) γ_a) := by
  induction γ_a generalizing ζ₂ σ₂ ν₂ with
  | nil =>
    cases ζ₂ <;> cases σ₂ <;> cases ν₂ <;> first | rfl | cases hζ | cases hσ | cases hν
  | cons g gs ih =>
    cases ζ₂ with
    | nil => cases hζ
    | cons z zs =>
      cases σ₂ with
      | nil => cases hσ
      | cons s ss =>
        cases ν₂ with
        | nil => cases hν
        | cons n ns =>
          simp only [List.length_cons, Nat.succ.injEq] at hζ hσ hν
          simp only [scaleVec, addVec]
          have hhead :
              Grade.add
                (Grade.add (Grade.add z (Grade.mul q_z g))
                  (Grade.mul p (Grade.add s (Grade.mul q_s g))))
                (Grade.mul p (Grade.add n (Grade.mul q_n g))) =
              Grade.add (Grade.add (Grade.add z (Grade.mul p s)) (Grade.mul p n))
                (Grade.mul (Grade.add (Grade.add q_z (Grade.mul p q_s)) (Grade.mul p q_n)) g) := by
            cases p <;> cases q_z <;> cases q_s <;> cases q_n <;>
              cases z <;> cases s <;> cases n <;> cases g <;> rfl
          rw [hhead, ih hζ hσ hν]

theorem zero_subst_tail {n₂ : Nat} {γ_a : Usage} (h : γ_a.length = n₂) :
    addVec (zeroVec n₂) (scaleVec .zero γ_a) = zeroVec n₂ := by
  subst h
  rw [scaleVec_zero, addVec_zeroVec]

theorem hasQTypeM_subst_aux {σ : Mode} {Γ : Ctx} {γ : Usage} {t B : Term}
    (ht : HasQTypeM σ Γ γ t B) :
    ∀ (Γ₁ Γ₂ : Ctx) (γ₁ γ₂ γ_a : Usage) (q_x : Grade) (A a : Term),
      Γ = Γ₁ ++ A :: Γ₂ →
      γ = γ₁ ++ q_x :: γ₂ →
      γ₁.length = Γ₁.length →
      γ_a.length = Γ₂.length →
      HasZeroType Γ₂ a A →
      (q_x ≠ .zero → HasQTypeM .one Γ₂ γ_a a A) →
      HasQTypeM σ (substCtx a Γ₁ ++ Γ₂)
        (γ₁ ++ addVec γ₂ (scaleVec q_x γ_a))
        (substAt Γ₁.length a t) (substAt Γ₁.length a B) := by
  induction ht with
  | @var σ' Δ idx A₀ l hlk hA ihA =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁
    subst hΓ
    have hlen_out : (substCtx a Γ₁ ++ Γ₂).length = Γ₁.length + Γ₂.length := by simp
    have hA_sub := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
      (by simp [zeroVec_append, zeroVec]) (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
    rw [zero_subst_tail hlen_a, ← zeroVec_append, ← hlen_out] at hA_sub
    by_cases hlt : idx < Γ₁.length
    · have hu : unitVec (Γ₁ ++ A :: Γ₂).length idx σ'.toGrade =
          unitVec Γ₁.length idx σ'.toGrade ++ .zero :: zeroVec Γ₂.length := by
        rw [List.length_append, List.length_cons]
        exact unitVec_insert_lt hlt σ'.toGrade
      have hsplit := append_inj_exact ((unitVec_length _ _ _).trans hlen₁.symm) (hu.symm.trans hγ)
      rcases hsplit with ⟨rfl, htail⟩
      simp only [List.cons.injEq] at htail
      rcases htail with ⟨rfl, rfl⟩
      have hlk' := lookupCtx_substCtx_lt (a := a) hlt hlk
      have hvar : substAt Γ₁.length a (.var idx) = .var idx := by
        simp [substAt, psubst, substAtSub, hlt]
      rw [hvar, zero_subst_tail hlen_a, ← substAt_rename_lt hlt a A₀]
      rw [← substAt_rename_lt hlt a A₀] at hA_sub
      have huv : unitVec Γ₁.length idx σ'.toGrade ++ zeroVec Γ₂.length =
          unitVec (substCtx a Γ₁ ++ Γ₂).length idx σ'.toGrade := by
        rw [hlen_out]
        exact (unitVec_append_lt hlt σ'.toGrade).symm
      rw [huv]
      exact HasQTypeM.var hlk' hA_sub
    · by_cases heq : idx = Γ₁.length
      · subst heq
        have hu : unitVec (Γ₁ ++ A :: Γ₂).length Γ₁.length σ'.toGrade =
            zeroVec Γ₁.length ++ σ'.toGrade :: zeroVec Γ₂.length := by
          rw [List.length_append, List.length_cons,
            unitVec_append_ge (Nat.le_refl Γ₁.length) σ'.toGrade, Nat.sub_self]
          rfl
        have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hu.symm.trans hγ)
        rcases hsplit with ⟨rfl, htail⟩
        simp only [List.cons.injEq] at htail
        rcases htail with ⟨rfl, rfl⟩
        have hlkA := lookupCtx_substCtx_eq Γ₁ Γ₂ A
        rw [hlkA] at hlk
        injection hlk with hAeq
        subst hAeq
        have hvar : substAt Γ₁.length a (.var Γ₁.length) = rename (· + Γ₁.length) a := by
          simp [substAt, psubst, substAtSub]
        rw [hvar, ← substAt_rename_eq Γ₁.length a A]
        cases σ' with
        | zero =>
          have hw := hasQTypeM_weaken_prefix (substCtx a Γ₁) ha₀
          simp only [substCtx_length] at hw
          dsimp only [Mode.toGrade]
          rw [zero_subst_tail hlen_a]
          exact hw
        | one =>
          have ha_one := ha₁ (by decide)
          have hw := hasQTypeM_weaken_prefix (substCtx a Γ₁) ha_one
          simp only [substCtx_length] at hw
          have hvec : addVec (zeroVec Γ₂.length) (scaleVec Mode.one.toGrade γ_a) = γ_a := by
            simp [Mode.toGrade, ← hlen_a, zero_addVec]
          rw [hvec]
          exact hw
      · have hgt : Γ₁.length < idx := by omega
        have hge1 : Γ₁.length ≤ idx - 1 := by omega
        have hidx : (idx - 1) + 1 = idx := by omega
        have hu : unitVec (Γ₁ ++ A :: Γ₂).length idx σ'.toGrade =
            zeroVec Γ₁.length ++ .zero :: unitVec Γ₂.length (idx - 1 - Γ₁.length) σ'.toGrade := by
          rw [List.length_append, List.length_cons, ← hidx]
          exact unitVec_insert_ge hge1 σ'.toGrade
        have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hu.symm.trans hγ)
        rcases hsplit with ⟨rfl, htail⟩
        simp only [List.cons.injEq] at htail
        rcases htail with ⟨rfl, rfl⟩
        have hlk' : lookupCtx (substCtx a Γ₁ ++ Γ₂) (idx - 1) = some A₀ :=
          (lookupCtx_substCtx_gt (A := A) (a := a) hgt).trans hlk
        have hvar : substAt Γ₁.length a (.var idx) = .var (idx - 1) := by
          simp [substAt, psubst, substAtSub, hlt, heq]
        have hren : rename (· + ((idx - 1) + 1)) A₀ = substAt Γ₁.length a (rename (· + (idx + 1)) A₀) := by
          rw [hidx]
          exact substAt_rename_gt hgt a A₀
        rw [hvar, ← hren]
        rw [← hren] at hA_sub
        have htail_vec : addVec (unitVec Γ₂.length (idx - 1 - Γ₁.length) σ'.toGrade)
            (scaleVec .zero γ_a) = unitVec Γ₂.length (idx - 1 - Γ₁.length) σ'.toGrade := by
          rw [scaleVec_zero, hlen_a]
          have hlen_u : Γ₂.length = (unitVec Γ₂.length (idx - 1 - Γ₁.length) σ'.toGrade).length :=
            (unitVec_length _ _ _).symm
          conv => lhs; arg 2; rw [hlen_u]
          exact addVec_zero
        rw [htail_vec]
        have huv : zeroVec Γ₁.length ++ unitVec Γ₂.length (idx - 1 - Γ₁.length) σ'.toGrade =
            unitVec (substCtx a Γ₁ ++ Γ₂).length (idx - 1) σ'.toGrade := by
          rw [hlen_out]
          exact (unitVec_append_ge hge1 σ'.toGrade).symm
        rw [huv]
        exact HasQTypeM.var hlk' hA_sub
  | univ0 =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a _ _
    subst hΓ
    have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
      simp [zeroVec_append, zeroVec]
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hz0.symm.trans hγ)
    rcases hsplit with ⟨rfl, htail⟩
    simp only [List.cons.injEq] at htail
    rcases htail with ⟨rfl, rfl⟩
    rw [zero_subst_tail hlen_a, ← zeroVec_append]
    have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
    rw [hlen_out]
    exact HasQTypeM.univ0
  | @pi σ' Δ q Dom Cod l₁ l₂ hDom hCod ihDom ihCod =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ _
    subst hΓ
    have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
      simp [zeroVec_append, zeroVec]
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hz0.symm.trans hγ)
    rcases hsplit with ⟨rfl, htail⟩
    simp only [List.cons.injEq] at htail
    rcases htail with ⟨rfl, rfl⟩
    have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
    have hDom' := ihDom Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
      hz0 (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
    rw [zero_subst_tail hlen_a, ← zeroVec_append, hlen_out] at hDom'
    have hCod' := ihCod (Dom :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
      (by simp [zeroVec_append, zeroVec]) (by simp) hlen_a ha₀ (fun h => absurd rfl h)
    simp only [substCtx, List.cons_append] at hCod'
    rw [zero_subst_tail hlen_a] at hCod'
    have hz1 : Grade.zero :: (zeroVec Γ₁.length ++ zeroVec Γ₂.length) =
        .zero :: zeroVec (substCtx a Γ₁ ++ Γ₂).length := by simp [zeroVec_append]
    rw [hz1] at hCod'
    have hsubCod : psubst (liftSub (substAtSub Γ₁.length a)) Cod = substAt (Γ₁.length + 1) a Cod :=
      psubst_ext Cod (liftSub_substAtSub Γ₁.length a)
    rw [zero_subst_tail hlen_a, ← zeroVec_append, hlen_out]
    simp only [substAt, psubst]
    rw [hsubCod]
    exact HasQTypeM.pi hDom' hCod'
  | @lam σ' Δ γ₀ q Dom Cod body l₁ l₂ hDom hCod hbody ihDom ihCod ihbody =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁
    subst hΓ; subst hγ
    have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
      simp [zeroVec_append, zeroVec]
    have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
    have hDom' := ihDom Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
      hz0 (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
    rw [zero_subst_tail hlen_a, ← zeroVec_append, hlen_out] at hDom'
    have hCod' := ihCod (Dom :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
      (by simp [zeroVec_append, zeroVec]) (by simp) hlen_a ha₀ (fun h => absurd rfl h)
    simp only [substCtx, List.cons_append] at hCod'
    rw [zero_subst_tail hlen_a] at hCod'
    have hz1 : Grade.zero :: (zeroVec Γ₁.length ++ zeroVec Γ₂.length) =
        .zero :: zeroVec (substCtx a Γ₁ ++ Γ₂).length := by simp [zeroVec_append]
    rw [hz1] at hCod'
    have hbody' := ihbody (Dom :: Γ₁) Γ₂ (Grade.mul σ'.toGrade q :: γ₁) γ₂ γ_a q_x A a rfl rfl
      (congrArg Nat.succ hlen₁) hlen_a ha₀ ha₁
    have hsubCod : psubst (liftSub (substAtSub Γ₁.length a)) Cod = substAt (Γ₁.length + 1) a Cod :=
      psubst_ext Cod (liftSub_substAtSub Γ₁.length a)
    have hsubBody : psubst (liftSub (substAtSub Γ₁.length a)) body = substAt (Γ₁.length + 1) a body :=
      psubst_ext body (liftSub_substAtSub Γ₁.length a)
    simp only [substAt, psubst]
    rw [hsubCod, hsubBody]
    exact HasQTypeM.lam hDom' hCod' hbody'
  | @app σ' Δ α β q Dom Cod f arg hf harg ihf iharg =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁
    subst hΓ
    have hαlen := hasQTypeM_length hf |>.trans (by simp : (Γ₁ ++ A :: Γ₂).length = Γ₁.length + (Γ₂.length + 1))
    have hβlen := hasQTypeM_length harg |>.trans (by simp : (Γ₁ ++ A :: Γ₂).length = Γ₁.length + (Γ₂.length + 1))
    obtain ⟨α₁, α_rest, rfl, hα₁, hαr⟩ := splitUsageAt hαlen
    obtain ⟨β₁, β_rest, rfl, hβ₁, hβr⟩ := splitUsageAt hβlen
    cases α_rest with
    | nil => simp at hαr
    | cons q_α α₂ =>
      cases β_rest with
      | nil => simp at hβr
      | cons q_β β₂ =>
        simp only [List.length_cons, Nat.succ.injEq] at hαr hβr
        let p := Grade.mul σ'.toGrade q
        have happ : addVec (α₁ ++ q_α :: α₂) (scaleVec p (β₁ ++ q_β :: β₂)) =
            addVec α₁ (scaleVec p β₁) ++ Grade.add q_α (Grade.mul p q_β) :: addVec α₂ (scaleVec p β₂) := by
          rw [scaleVec_append, addVec_append (hα₁.trans (by simp [hβ₁]))]
          rfl
        have hsplit := append_inj_exact
          ((addVec_length (hα₁.trans (by simp [hβ₁]))).trans (hα₁.trans hlen₁.symm))
          (happ.symm.trans hγ)
        rcases hsplit with ⟨rfl, htail⟩
        simp only [List.cons.injEq] at htail
        rcases htail with ⟨rfl, rfl⟩
        have hf' := ihf Γ₁ Γ₂ α₁ α₂ γ_a q_α A a rfl rfl hα₁ hlen_a ha₀ (fun hnz =>
          ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).1))
        have harg_imp : q_β ≠ .zero → HasQTypeM .one Γ₂ γ_a a A := by
          intro hqβ
          by_cases hp : p = .zero
          · have hm0 : σ'.mul (Mode.ofGrade q) = .zero :=
              (Mode.toGrade_mul_eq_zero_iff σ' q).mp hp
            rw [hm0] at harg
            have hzβ := zero_mode_usage harg
            have hsplitβ := append_inj_exact (hβ₁.trans (zeroVec_length Γ₁.length).symm)
              (hzβ.trans (by simp [zeroVec_append, zeroVec] :
                zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length))
            rcases hsplitβ with ⟨_, hcons⟩
            cases hcons
            exact absurd rfl hqβ
          · apply ha₁
            intro hz
            have hmul0 := (Grade.add_eq_zero_iff.mp hz).2
            exact hqβ (Grade.mul_eq_zero_of_ne_zero hp hmul0)
        have harg' := iharg Γ₁ Γ₂ β₁ β₂ γ_a q_β A a rfl rfl hβ₁ hlen_a ha₀ harg_imp
        have hsubPi : substAt Γ₁.length a (.pi q Dom Cod) =
            .pi q (substAt Γ₁.length a Dom) (substAt (Γ₁.length + 1) a Cod) := by
          simp only [substAt, psubst]
          exact congrArg (Term.pi q _) (psubst_ext Cod (liftSub_substAtSub Γ₁.length a))
        rw [hsubPi] at hf'
        have hex := HasQTypeM.app hf' harg'
        have hvec : addVec (α₁ ++ addVec α₂ (scaleVec q_α γ_a))
            (scaleVec p (β₁ ++ addVec β₂ (scaleVec q_β γ_a))) =
            addVec α₁ (scaleVec p β₁) ++
              addVec (addVec α₂ (scaleVec p β₂)) (scaleVec (Grade.add q_α (Grade.mul p q_β)) γ_a) := by
          rw [scaleVec_append, addVec_append (hα₁.trans (by simp [hβ₁]))]
          exact congrArg (addVec α₁ (scaleVec p β₁) ++ ·)
            (usage_subst_comb_right p q_α q_β (hαr.trans hlen_a.symm) (hβr.trans hlen_a.symm))
        rw [hvec] at hex
        rw [substAt_subst0_comm]
        exact hex
  | @sigma σ' Δ q Dom Cod l₁ l₂ hDom hCod ihDom ihCod =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ _
    subst hΓ
    have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
      simp [zeroVec_append, zeroVec]
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hz0.symm.trans hγ)
    rcases hsplit with ⟨rfl, htail⟩
    simp only [List.cons.injEq] at htail
    rcases htail with ⟨rfl, rfl⟩
    have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
    have hDom' := ihDom Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
      hz0 (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
    rw [zero_subst_tail hlen_a, ← zeroVec_append, hlen_out] at hDom'
    have hCod' := ihCod (Dom :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
      (by simp [zeroVec_append, zeroVec]) (by simp) hlen_a ha₀ (fun h => absurd rfl h)
    simp only [substCtx, List.cons_append] at hCod'
    rw [zero_subst_tail hlen_a] at hCod'
    have hz1 : Grade.zero :: (zeroVec Γ₁.length ++ zeroVec Γ₂.length) =
        .zero :: zeroVec (substCtx a Γ₁ ++ Γ₂).length := by simp [zeroVec_append]
    rw [hz1] at hCod'
    have hsubCod : psubst (liftSub (substAtSub Γ₁.length a)) Cod = substAt (Γ₁.length + 1) a Cod :=
      psubst_ext Cod (liftSub_substAtSub Γ₁.length a)
    rw [zero_subst_tail hlen_a, ← zeroVec_append, hlen_out]
    simp only [substAt, psubst]
    rw [hsubCod]
    exact HasQTypeM.sigma hDom' hCod'
  | @pair σ' Δ α β q Dom Cod fst snd l₁ l₂ hDom hCod hfst hsnd ihDom ihCod ihfst ihsnd =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁
    subst hΓ
    have hαlen := hasQTypeM_length hfst |>.trans (by simp : (Γ₁ ++ A :: Γ₂).length = Γ₁.length + (Γ₂.length + 1))
    have hβlen := hasQTypeM_length hsnd |>.trans (by simp : (Γ₁ ++ A :: Γ₂).length = Γ₁.length + (Γ₂.length + 1))
    obtain ⟨α₁, α_rest, rfl, hα₁, hαr⟩ := splitUsageAt hαlen
    obtain ⟨β₁, β_rest, rfl, hβ₁, hβr⟩ := splitUsageAt hβlen
    cases α_rest with
    | nil => simp at hαr
    | cons q_α α₂ =>
      cases β_rest with
      | nil => simp at hβr
      | cons q_β β₂ =>
        simp only [List.length_cons, Nat.succ.injEq] at hαr hβr
        let p := Grade.mul σ'.toGrade q
        have happ : addVec (scaleVec p (α₁ ++ q_α :: α₂)) (β₁ ++ q_β :: β₂) =
            addVec (scaleVec p α₁) β₁ ++ Grade.add (Grade.mul p q_α) q_β :: addVec (scaleVec p α₂) β₂ := by
          rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
          rfl
        have hsplit := append_inj_exact
          ((addVec_length (by simp [hα₁, hβ₁])).trans ((scaleVec_length _ _).trans (hα₁.trans hlen₁.symm)))
          (happ.symm.trans hγ)
        rcases hsplit with ⟨rfl, htail⟩
        simp only [List.cons.injEq] at htail
        rcases htail with ⟨rfl, rfl⟩
        have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
          simp [zeroVec_append, zeroVec]
        have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
        have hDom' := ihDom Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
          hz0 (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
        rw [zero_subst_tail hlen_a, ← zeroVec_append, hlen_out] at hDom'
        have hCod' := ihCod (Dom :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
          (by simp [zeroVec_append, zeroVec]) (by simp) hlen_a ha₀ (fun h => absurd rfl h)
        simp only [substCtx, List.cons_append] at hCod'
        rw [zero_subst_tail hlen_a] at hCod'
        have hz1 : Grade.zero :: (zeroVec Γ₁.length ++ zeroVec Γ₂.length) =
            .zero :: zeroVec (substCtx a Γ₁ ++ Γ₂).length := by simp [zeroVec_append]
        rw [hz1] at hCod'
        have hfst_imp : q_α ≠ .zero → HasQTypeM .one Γ₂ γ_a a A := by
          intro hqα
          by_cases hp : p = .zero
          · have hm0 : σ'.mul (Mode.ofGrade q) = .zero :=
              (Mode.toGrade_mul_eq_zero_iff σ' q).mp hp
            rw [hm0] at hfst
            have hzα := zero_mode_usage hfst
            have hsplitα := append_inj_exact (hα₁.trans (zeroVec_length Γ₁.length).symm)
              (hzα.trans hz0)
            rcases hsplitα with ⟨_, hcons⟩
            cases hcons
            exact absurd rfl hqα
          · apply ha₁
            intro hz
            have hmul0 := (Grade.add_eq_zero_iff.mp hz).1
            exact hqα (Grade.mul_eq_zero_of_ne_zero hp hmul0)
        have hfst' := ihfst Γ₁ Γ₂ α₁ α₂ γ_a q_α A a rfl rfl hα₁ hlen_a ha₀ hfst_imp
        have hsnd' := ihsnd Γ₁ Γ₂ β₁ β₂ γ_a q_β A a rfl rfl hβ₁ hlen_a ha₀ (fun hnz =>
          ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).2))
        rw [substAt_subst0_comm] at hsnd'
        have hex := HasQTypeM.pair hDom' hCod' hfst' hsnd'
        have hvec : addVec (scaleVec p (α₁ ++ addVec α₂ (scaleVec q_α γ_a)))
            (β₁ ++ addVec β₂ (scaleVec q_β γ_a)) =
            addVec (scaleVec p α₁) β₁ ++
              addVec (addVec (scaleVec p α₂) β₂) (scaleVec (Grade.add (Grade.mul p q_α) q_β) γ_a) := by
          rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
          exact congrArg (addVec (scaleVec p α₁) β₁ ++ ·)
            (usage_subst_comb_left p q_α q_β (hαr.trans hlen_a.symm) (hβr.trans hlen_a.symm))
        rw [hvec] at hex
        have hsubCod : psubst (liftSub (substAtSub Γ₁.length a)) Cod = substAt (Γ₁.length + 1) a Cod :=
          psubst_ext Cod (liftSub_substAtSub Γ₁.length a)
        simp only [substAt, psubst]
        rw [hsubCod]
        exact hex
  | @letPair σ' Δ α β q r Dom Cod C scrut body l₁ l₂ l₃ hr hDom hCod hC hs hbody ihDom ihCod ihC ihs ihbody =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁
    subst hΓ
    have hαlen := hasQTypeM_length hs |>.trans (by simp : (Γ₁ ++ A :: Γ₂).length = Γ₁.length + (Γ₂.length + 1))
    have hβlen : β.length = Γ₁.length + (Γ₂.length + 1) := by
      have := hasQTypeM_length hbody
      simp only [List.length_cons, Nat.succ.injEq] at this
      exact this.trans (by simp)
    obtain ⟨α₁, α_rest, rfl, hα₁, hαr⟩ := splitUsageAt hαlen
    obtain ⟨β₁, β_rest, rfl, hβ₁, hβr⟩ := splitUsageAt hβlen
    cases α_rest with
    | nil => simp at hαr
    | cons q_α α₂ =>
      cases β_rest with
      | nil => simp at hβr
      | cons q_β β₂ =>
        simp only [List.length_cons, Nat.succ.injEq] at hαr hβr
        let p := Grade.mul σ'.toGrade r
        have happ : addVec (scaleVec p (α₁ ++ q_α :: α₂)) (β₁ ++ q_β :: β₂) =
            addVec (scaleVec p α₁) β₁ ++ Grade.add (Grade.mul p q_α) q_β :: addVec (scaleVec p α₂) β₂ := by
          rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
          rfl
        have hsplit := append_inj_exact
          ((addVec_length (by simp [hα₁, hβ₁])).trans ((scaleVec_length _ _).trans (hα₁.trans hlen₁.symm)))
          (happ.symm.trans hγ)
        rcases hsplit with ⟨rfl, htail⟩
        simp only [List.cons.injEq] at htail
        rcases htail with ⟨rfl, rfl⟩
        have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
          simp [zeroVec_append, zeroVec]
        have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
        have hDom' := ihDom Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
          hz0 (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
        rw [zero_subst_tail hlen_a, ← zeroVec_append, hlen_out] at hDom'
        have hz1 : Grade.zero :: (zeroVec Γ₁.length ++ zeroVec Γ₂.length) =
            .zero :: zeroVec (substCtx a Γ₁ ++ Γ₂).length := by simp [zeroVec_append]
        have hCod' := ihCod (Dom :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
          (by simp [zeroVec_append, zeroVec]) (by simp) hlen_a ha₀ (fun h => absurd rfl h)
        simp only [substCtx, List.cons_append] at hCod'
        rw [zero_subst_tail hlen_a, hz1] at hCod'
        have hC' := ihC (.sigma q Dom Cod :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
          (by simp [zeroVec_append, zeroVec]) (by simp) hlen_a ha₀ (fun h => absurd rfl h)
        simp only [substCtx, List.cons_append] at hC'
        rw [zero_subst_tail hlen_a, hz1] at hC'
        have hs_imp : q_α ≠ .zero → HasQTypeM .one Γ₂ γ_a a A := by
          intro hqα
          by_cases hp : p = .zero
          · have hm0 : σ'.mul (Mode.ofGrade r) = .zero :=
              (Mode.toGrade_mul_eq_zero_iff σ' r).mp hp
            have hr1 : Mode.ofGrade r = .one := by cases r <;> first | exact absurd rfl hr | rfl
            rw [hr1] at hm0
            cases σ' with
            | zero =>
              have hzα := zero_mode_usage hs
              have hsplitα := append_inj_exact (hα₁.trans (zeroVec_length Γ₁.length).symm)
                (hzα.trans hz0)
              rcases hsplitα with ⟨_, hcons⟩
              cases hcons
              exact absurd rfl hqα
            | one => cases hm0
          · apply ha₁
            intro hz
            have hmul0 := (Grade.add_eq_zero_iff.mp hz).1
            exact hqα (Grade.mul_eq_zero_of_ne_zero hp hmul0)
        have hs' := ihs Γ₁ Γ₂ α₁ α₂ γ_a q_α A a rfl rfl hα₁ hlen_a ha₀ hs_imp
        have hbody' := ihbody (Cod :: Dom :: Γ₁) Γ₂
          (p :: Grade.mul p q :: β₁) β₂ γ_a q_β A a rfl rfl (by simp [hβ₁]) hlen_a ha₀
          (fun hnz => ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).2))
        have hsubCod : psubst (liftSub (substAtSub Γ₁.length a)) Cod = substAt (Γ₁.length + 1) a Cod :=
          psubst_ext Cod (liftSub_substAtSub Γ₁.length a)
        have hsubSig : substAt Γ₁.length a (.sigma q Dom Cod) =
            .sigma q (substAt Γ₁.length a Dom) (substAt (Γ₁.length + 1) a Cod) := by
          simp only [substAt, psubst, hsubCod]
        rw [hsubSig] at hs' hC'
        simp only [substCtx, List.length_cons, List.cons_append] at hbody'
        rw [substAt_pairMotive] at hbody'
        have hex := HasQTypeM.letPair hr hDom' hCod' hC' hs' hbody'
        have hvec : addVec (scaleVec p (α₁ ++ addVec α₂ (scaleVec q_α γ_a)))
            (β₁ ++ addVec β₂ (scaleVec q_β γ_a)) =
            addVec (scaleVec p α₁) β₁ ++
              addVec (addVec (scaleVec p α₂) β₂) (scaleVec (Grade.add (Grade.mul p q_α) q_β) γ_a) := by
          rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
          exact congrArg (addVec (scaleVec p α₁) β₁ ++ ·)
            (usage_subst_comb_left p q_α q_β (hαr.trans hlen_a.symm) (hβr.trans hlen_a.symm))
        rw [hvec] at hex
        have hsubC : psubst (liftSub (substAtSub Γ₁.length a)) C = substAt (Γ₁.length + 1) a C :=
          psubst_ext C (liftSub_substAtSub Γ₁.length a)
        have hsubBody : psubst (liftSub (liftSub (substAtSub Γ₁.length a))) body =
            substAt (Γ₁.length + 2) a body :=
          psubst_ext body (fun i =>
            (liftSub_ext (liftSub_substAtSub Γ₁.length a) i).trans
              (liftSub_substAtSub (Γ₁.length + 1) a i))
        rw [substAt_subst0_comm]
        simp only [substAt, psubst]
        rw [hsubC, hsubBody]
        exact hex
  | natTy =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a _ _
    subst hΓ
    have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
      simp [zeroVec_append, zeroVec]
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hz0.symm.trans hγ)
    rcases hsplit with ⟨rfl, htail⟩
    simp only [List.cons.injEq] at htail
    rcases htail with ⟨rfl, rfl⟩
    rw [zero_subst_tail hlen_a, ← zeroVec_append]
    have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
    rw [hlen_out]; exact HasQTypeM.natTy
  | zeroNat =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a _ _
    subst hΓ
    have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
      simp [zeroVec_append, zeroVec]
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hz0.symm.trans hγ)
    rcases hsplit with ⟨rfl, htail⟩
    simp only [List.cons.injEq] at htail
    rcases htail with ⟨rfl, rfl⟩
    rw [zero_subst_tail hlen_a, ← zeroVec_append]
    have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
    rw [hlen_out]; exact HasQTypeM.zeroNat
  | succNat _ ihn =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁
    exact HasQTypeM.succNat (ihn Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁)
  | @natElim σ' Δ γ_z γ_s γ_n C z s n l hlen_s hC hz hs hn ihC ihz ihs ihn =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁
    subst hΓ
    have hζlen := hasQTypeM_length hz |>.trans (by simp : (Γ₁ ++ A :: Γ₂).length = Γ₁.length + (Γ₂.length + 1))
    have hσlen := hlen_s.trans (by simp : (Γ₁ ++ A :: Γ₂).length = Γ₁.length + (Γ₂.length + 1))
    have hνlen := hasQTypeM_length hn |>.trans (by simp : (Γ₁ ++ A :: Γ₂).length = Γ₁.length + (Γ₂.length + 1))
    obtain ⟨ζ₁, ζ_rest, rfl, hζ₁, hζr⟩ := splitUsageAt hζlen
    obtain ⟨σ₁, σ_rest, rfl, hσ₁, hσr⟩ := splitUsageAt hσlen
    obtain ⟨ν₁, ν_rest, rfl, hν₁, hνr⟩ := splitUsageAt hνlen
    cases ζ_rest with
    | nil => simp at hζr
    | cons q_z ζ₂ =>
      cases σ_rest with
      | nil => simp at hσr
      | cons q_s σ₂ =>
        cases ν_rest with
        | nil => simp at hνr
        | cons q_n ν₂ =>
          simp only [List.length_cons, Nat.succ.injEq] at hζr hσr hνr
          let p := Grade.mul σ'.toGrade .omega
          have happ : addVec (addVec (ζ₁ ++ q_z :: ζ₂) (scaleVec p (σ₁ ++ q_s :: σ₂)))
              (scaleVec p (ν₁ ++ q_n :: ν₂)) =
              addVec (addVec ζ₁ (scaleVec p σ₁)) (scaleVec p ν₁) ++
                Grade.add (Grade.add q_z (Grade.mul p q_s)) (Grade.mul p q_n) ::
                  addVec (addVec ζ₂ (scaleVec p σ₂)) (scaleVec p ν₂) := by
            rw [scaleVec_append, scaleVec_append,
              addVec_append (hζ₁.trans (by simp [hσ₁])),
              addVec_append ((addVec_length (hζ₁.trans (by simp [hσ₁]))).trans (hζ₁.trans (by simp [hν₁])))]
            rfl
          have hl1 : (addVec (addVec ζ₁ (scaleVec p σ₁)) (scaleVec p ν₁)).length = Γ₁.length := by
            rw [addVec_length ((addVec_length (hζ₁.trans (by simp [hσ₁]))).trans (hζ₁.trans (by simp [hν₁]))),
              addVec_length (hζ₁.trans (by simp [hσ₁]))]
            exact hζ₁
          have hsplit := append_inj_exact (hl1.trans hlen₁.symm) (happ.symm.trans hγ)
          rcases hsplit with ⟨rfl, htail⟩
          simp only [List.cons.injEq] at htail
          rcases htail with ⟨rfl, rfl⟩
          have hz1 : Grade.zero :: (zeroVec Γ₁.length ++ zeroVec Γ₂.length) =
              .zero :: zeroVec (substCtx a Γ₁ ++ Γ₂).length := by simp [zeroVec_append]
          have hC' := ihC (.nat :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
            (by simp [zeroVec_append, zeroVec]) (by simp) hlen_a ha₀ (fun h => absurd rfl h)
          simp only [substCtx, List.cons_append, substAt, psubst] at hC'
          rw [zero_subst_tail hlen_a, hz1] at hC'
          have hz' := ihz Γ₁ Γ₂ ζ₁ ζ₂ γ_a q_z A a rfl rfl hζ₁ hlen_a ha₀ (fun hnz =>
            ha₁ (fun hz0 => hnz (Grade.add_eq_zero_iff.mp (Grade.add_eq_zero_iff.mp hz0).1).1))
          rw [substAt_subst0_comm] at hz'
          have hs' := ihs Γ₁ Γ₂ (scaleVec p σ₁) (scaleVec p σ₂) γ_a (Grade.mul p q_s) A a rfl
            (scaleVec_append p σ₁ (q_s :: σ₂)) (by simp [hσ₁]) hlen_a ha₀ (fun hnz =>
              ha₁ (fun hz0 => hnz (Grade.add_eq_zero_iff.mp (Grade.add_eq_zero_iff.mp hz0).1).2))
          have hs_vec : scaleVec p σ₁ ++ addVec (scaleVec p σ₂) (scaleVec (Grade.mul p q_s) γ_a) =
              scaleVec p (σ₁ ++ addVec σ₂ (scaleVec q_s γ_a)) := by
            rw [← scaleVec_mul p q_s γ_a,
              ← scaleVec_addVec p (hσr.trans (hlen_a.symm.trans (scaleVec_length q_s γ_a).symm)),
              ← scaleVec_append]
          rw [hs_vec] at hs'
          have hsubC : psubst (liftSub (substAtSub Γ₁.length a)) C = substAt (Γ₁.length + 1) a C :=
            psubst_ext C (liftSub_substAtSub Γ₁.length a)
          have hsubS : substAt Γ₁.length a (.pi .omega .nat (.pi .one C (succMotive C))) =
              .pi .omega .nat (.pi .one (substAt (Γ₁.length + 1) a C) (succMotive (substAt (Γ₁.length + 1) a C))) := by
            simp only [substAt, psubst]
            have h2 : psubst (liftSub (liftSub (substAtSub Γ₁.length a))) (succMotive C) =
                substAt (Γ₁.length + 2) a (succMotive C) :=
              psubst_ext (succMotive C) (fun i =>
                (liftSub_ext (liftSub_substAtSub Γ₁.length a) i).trans
                  (liftSub_substAtSub (Γ₁.length + 1) a i))
            rw [hsubC, h2, substAt_succMotive]
            rfl
          rw [hsubS] at hs'
          have hn_imp : q_n ≠ .zero → HasQTypeM .one Γ₂ γ_a a A := by
            intro hqn
            by_cases hp : p = .zero
            · cases σ' with
              | zero =>
                have hzν := zero_mode_usage hn
                have hsplitν := append_inj_exact (hν₁.trans (zeroVec_length Γ₁.length).symm)
                  (hzν.trans (by simp [zeroVec_append, zeroVec] :
                    zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length))
                rcases hsplitν with ⟨_, hcons⟩
                cases hcons
                exact absurd rfl hqn
              | one =>
                have hp_nz : p ≠ .zero := by decide
                exact absurd hp hp_nz
            · apply ha₁
              intro hz0
              have hmul0 := (Grade.add_eq_zero_iff.mp hz0).2
              exact hqn (Grade.mul_eq_zero_of_ne_zero hp hmul0)
          have hn' := ihn Γ₁ Γ₂ ν₁ ν₂ γ_a q_n A a rfl rfl hν₁ hlen_a ha₀ hn_imp
          have hlen_s' : (σ₁ ++ addVec σ₂ (scaleVec q_s γ_a)).length = (substCtx a Γ₁ ++ Γ₂).length := by
            rw [List.length_append, List.length_append, substCtx_length, hσ₁,
              addVec_length (hσr.trans (hlen_a.symm.trans (scaleVec_length q_s γ_a).symm)), hσr]
          have hex := HasQTypeM.natElim hlen_s' hC' hz' hs' hn'
          have hvec : addVec (addVec (ζ₁ ++ addVec ζ₂ (scaleVec q_z γ_a))
              (scaleVec p (σ₁ ++ addVec σ₂ (scaleVec q_s γ_a))))
              (scaleVec p (ν₁ ++ addVec ν₂ (scaleVec q_n γ_a))) =
              addVec (addVec ζ₁ (scaleVec p σ₁)) (scaleVec p ν₁) ++
                addVec (addVec (addVec ζ₂ (scaleVec p σ₂)) (scaleVec p ν₂))
                  (scaleVec (Grade.add (Grade.add q_z (Grade.mul p q_s)) (Grade.mul p q_n)) γ_a) := by
            rw [scaleVec_append, scaleVec_append,
              addVec_append (hζ₁.trans (by simp [hσ₁])),
              addVec_append ((addVec_length (hζ₁.trans (by simp [hσ₁]))).trans (hζ₁.trans (by simp [hν₁])))]
            exact congrArg (addVec (addVec ζ₁ (scaleVec p σ₁)) (scaleVec p ν₁) ++ ·)
              (usage_subst_comb_natElim p q_z q_s q_n
                (hζr.trans hlen_a.symm) (hσr.trans hlen_a.symm) (hνr.trans hlen_a.symm))
          rw [hvec] at hex
          rw [substAt_subst0_comm]
          simp only [substAt, psubst]
          rw [hsubC]
          exact hex
  | boolTy =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a _ _
    subst hΓ
    have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
      simp [zeroVec_append, zeroVec]
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hz0.symm.trans hγ)
    rcases hsplit with ⟨rfl, htail⟩
    simp only [List.cons.injEq] at htail
    rcases htail with ⟨rfl, rfl⟩
    rw [zero_subst_tail hlen_a, ← zeroVec_append]
    have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
    rw [hlen_out]; exact HasQTypeM.boolTy
  | trueB =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a _ _
    subst hΓ
    have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
      simp [zeroVec_append, zeroVec]
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hz0.symm.trans hγ)
    rcases hsplit with ⟨rfl, htail⟩
    simp only [List.cons.injEq] at htail
    rcases htail with ⟨rfl, rfl⟩
    rw [zero_subst_tail hlen_a, ← zeroVec_append]
    have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
    rw [hlen_out]; exact HasQTypeM.trueB
  | falseB =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a _ _
    subst hΓ
    have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
      simp [zeroVec_append, zeroVec]
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hz0.symm.trans hγ)
    rcases hsplit with ⟨rfl, htail⟩
    simp only [List.cons.injEq] at htail
    rcases htail with ⟨rfl, rfl⟩
    rw [zero_subst_tail hlen_a, ← zeroVec_append]
    have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
    rw [hlen_out]; exact HasQTypeM.falseB
  | @ifDep σ' Δ γ_c γ_br C cond t f l hC hc ht hf ihC ihc iht ihf =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁
    subst hΓ
    have hαlen := hasQTypeM_length hc |>.trans (by simp : (Γ₁ ++ A :: Γ₂).length = Γ₁.length + (Γ₂.length + 1))
    have hβlen := hasQTypeM_length ht |>.trans (by simp : (Γ₁ ++ A :: Γ₂).length = Γ₁.length + (Γ₂.length + 1))
    obtain ⟨α₁, α_rest, rfl, hα₁, hαr⟩ := splitUsageAt hαlen
    obtain ⟨β₁, β_rest, rfl, hβ₁, hβr⟩ := splitUsageAt hβlen
    cases α_rest with
    | nil => simp at hαr
    | cons q_α α₂ =>
      cases β_rest with
      | nil => simp at hβr
      | cons q_β β₂ =>
        simp only [List.length_cons, Nat.succ.injEq] at hαr hβr
        have happ : addVec (α₁ ++ q_α :: α₂) (β₁ ++ q_β :: β₂) =
            addVec α₁ β₁ ++ Grade.add q_α q_β :: addVec α₂ β₂ := by
          rw [addVec_append (hα₁.trans hβ₁.symm)]
          rfl
        have hsplit := append_inj_exact
          ((addVec_length (hα₁.trans hβ₁.symm)).trans (hα₁.trans hlen₁.symm))
          (happ.symm.trans hγ)
        rcases hsplit with ⟨rfl, htail⟩
        simp only [List.cons.injEq] at htail
        rcases htail with ⟨rfl, rfl⟩
        have hz1 : Grade.zero :: (zeroVec Γ₁.length ++ zeroVec Γ₂.length) =
            .zero :: zeroVec (substCtx a Γ₁ ++ Γ₂).length := by simp [zeroVec_append]
        have hC' := ihC (.bool :: Γ₁) Γ₂ (.zero :: zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl
          (by simp [zeroVec_append, zeroVec]) (by simp) hlen_a ha₀ (fun h => absurd rfl h)
        simp only [substCtx, List.cons_append, substAt, psubst] at hC'
        rw [zero_subst_tail hlen_a, hz1] at hC'
        have hc' := ihc Γ₁ Γ₂ α₁ α₂ γ_a q_α A a rfl rfl hα₁ hlen_a ha₀ (fun hnz =>
          ha₁ (fun hz0 => hnz (Grade.add_eq_zero_iff.mp hz0).1))
        have ht' := iht Γ₁ Γ₂ β₁ β₂ γ_a q_β A a rfl rfl hβ₁ hlen_a ha₀ (fun hnz =>
          ha₁ (fun hz0 => hnz (Grade.add_eq_zero_iff.mp hz0).2))
        have hf' := ihf Γ₁ Γ₂ β₁ β₂ γ_a q_β A a rfl rfl hβ₁ hlen_a ha₀ (fun hnz =>
          ha₁ (fun hz0 => hnz (Grade.add_eq_zero_iff.mp hz0).2))
        rw [substAt_subst0_comm] at ht' hf'
        have hex := HasQTypeM.ifDep hC' hc' ht' hf'
        have hvec : addVec (α₁ ++ addVec α₂ (scaleVec q_α γ_a))
            (β₁ ++ addVec β₂ (scaleVec q_β γ_a)) =
            addVec α₁ β₁ ++ addVec (addVec α₂ β₂) (scaleVec (Grade.add q_α q_β) γ_a) := by
          rw [addVec_append (hα₁.trans hβ₁.symm)]
          have hcomb := usage_subst_comb_right .one q_α q_β (hαr.trans hlen_a.symm) (hβr.trans hlen_a.symm)
          simp only [scaleVec_one, Grade.one_mul] at hcomb
          exact congrArg (addVec α₁ β₁ ++ ·) hcomb
        rw [hvec] at hex
        have hsubC : psubst (liftSub (substAtSub Γ₁.length a)) C = substAt (Γ₁.length + 1) a C :=
          psubst_ext C (liftSub_substAtSub Γ₁.length a)
        rw [substAt_subst0_comm]
        simp only [substAt, psubst]
        rw [hsubC]
        exact hex
  | emptyTy =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a _ _
    subst hΓ
    have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
      simp [zeroVec_append, zeroVec]
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hz0.symm.trans hγ)
    rcases hsplit with ⟨rfl, htail⟩
    simp only [List.cons.injEq] at htail
    rcases htail with ⟨rfl, rfl⟩
    rw [zero_subst_tail hlen_a, ← zeroVec_append]
    have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
    rw [hlen_out]; exact HasQTypeM.emptyTy
  | eqTy _ _ _ ihA ihx ihy =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ _
    subst hΓ
    have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
      simp [zeroVec_append, zeroVec]
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hz0.symm.trans hγ)
    rcases hsplit with ⟨rfl, htail⟩
    simp only [List.cons.injEq] at htail
    rcases htail with ⟨rfl, rfl⟩
    have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
    have hA' := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl hz0 (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
    have hx' := ihx Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl hz0 (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
    have hy' := ihy Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl hz0 (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
    rw [zero_subst_tail hlen_a, ← zeroVec_append, hlen_out] at hA' hx' hy' ⊢
    exact HasQTypeM.eqTy hA' hx' hy'
  | refl _ _ ihA ihx =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ _
    subst hΓ
    have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
      simp [zeroVec_append, zeroVec]
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hz0.symm.trans hγ)
    rcases hsplit with ⟨rfl, htail⟩
    simp only [List.cons.injEq] at htail
    rcases htail with ⟨rfl, rfl⟩
    have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
    have hA' := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl hz0 (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
    have hx' := ihx Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl hz0 (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
    rw [zero_subst_tail hlen_a, ← zeroVec_append, hlen_out] at hA' hx' ⊢
    exact HasQTypeM.refl hA' hx'
  | compTy _ ihA =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ _
    subst hΓ
    have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
      simp [zeroVec_append, zeroVec]
    have hsplit := append_inj_exact ((zeroVec_length _).trans hlen₁.symm) (hz0.symm.trans hγ)
    rcases hsplit with ⟨rfl, htail⟩
    simp only [List.cons.injEq] at htail
    rcases htail with ⟨rfl, rfl⟩
    have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
    have hA' := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl hz0 (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
    rw [zero_subst_tail hlen_a, ← zeroVec_append, hlen_out] at hA' ⊢
    exact HasQTypeM.compTy hA'
  | ret _ _ ihA ihe =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁
    subst hΓ
    have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
      simp [zeroVec_append, zeroVec]
    have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
    have hA' := ihA Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl hz0 (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
    rw [zero_subst_tail hlen_a, ← zeroVec_append, hlen_out] at hA'
    exact HasQTypeM.ret hA' (ihe Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a rfl hγ hlen₁ hlen_a ha₀ ha₁)
  | @bindComp σ' Δ γ_m γ_k q Dom Cod m k l₁ l₂ hq hDom hCod hm hk ihDom ihCod ihm ihk =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁
    subst hΓ
    have hαlen := hasQTypeM_length hm |>.trans (by simp : (Γ₁ ++ A :: Γ₂).length = Γ₁.length + (Γ₂.length + 1))
    have hβlen : γ_k.length = Γ₁.length + (Γ₂.length + 1) := by
      have := hasQTypeM_length hk
      simp only [List.length_cons, Nat.succ.injEq] at this
      exact this.trans (by simp)
    obtain ⟨α₁, α_rest, rfl, hα₁, hαr⟩ := splitUsageAt hαlen
    obtain ⟨β₁, β_rest, rfl, hβ₁, hβr⟩ := splitUsageAt hβlen
    cases α_rest with
    | nil => simp at hαr
    | cons q_α α₂ =>
      cases β_rest with
      | nil => simp at hβr
      | cons q_β β₂ =>
        simp only [List.length_cons, Nat.succ.injEq] at hαr hβr
        let p := Grade.mul σ'.toGrade q
        have happ : addVec (scaleVec p (α₁ ++ q_α :: α₂)) (β₁ ++ q_β :: β₂) =
            addVec (scaleVec p α₁) β₁ ++ Grade.add (Grade.mul p q_α) q_β :: addVec (scaleVec p α₂) β₂ := by
          rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
          rfl
        have hsplit := append_inj_exact
          ((addVec_length (by simp [hα₁, hβ₁])).trans ((scaleVec_length _ _).trans (hα₁.trans hlen₁.symm)))
          (happ.symm.trans hγ)
        rcases hsplit with ⟨rfl, htail⟩
        simp only [List.cons.injEq] at htail
        rcases htail with ⟨rfl, rfl⟩
        have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
          simp [zeroVec_append, zeroVec]
        have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
        have hDom' := ihDom Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl hz0 (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
        have hCod' := ihCod Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl hz0 (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
        rw [zero_subst_tail hlen_a, ← zeroVec_append, hlen_out] at hDom' hCod'
        have hm_imp : q_α ≠ .zero → HasQTypeM .one Γ₂ γ_a a A := by
          intro hqα
          by_cases hp : p = .zero
          · cases σ' with
            | zero =>
              have hzα := zero_mode_usage hm
              have hsplitα := append_inj_exact (hα₁.trans (zeroVec_length Γ₁.length).symm)
                (hzα.trans hz0)
              rcases hsplitα with ⟨_, hcons⟩
              cases hcons
              exact absurd rfl hqα
            | one =>
              have hp_nz : p ≠ .zero := by
                dsimp [p]
                cases q <;> first | exact absurd rfl hq | decide
              exact absurd hp hp_nz
          · apply ha₁
            intro hz
            have hmul0 := (Grade.add_eq_zero_iff.mp hz).1
            exact hqα (Grade.mul_eq_zero_of_ne_zero hp hmul0)
        have hm' := ihm Γ₁ Γ₂ α₁ α₂ γ_a q_α A a rfl rfl hα₁ hlen_a ha₀ hm_imp
        have hk' := ihk (Dom :: Γ₁) Γ₂ (p :: β₁) β₂ γ_a q_β A a rfl rfl (by simp [hβ₁]) hlen_a ha₀
          (fun hnz => ha₁ (fun hz => hnz (Grade.add_eq_zero_iff.mp hz).2))
        simp only [substCtx, List.length_cons, List.cons_append] at hk'
        have hsubComp : substAt (Γ₁.length + 1) a (.comp (rename (· + 1) Cod)) =
            .comp (rename (· + 1) (substAt Γ₁.length a Cod)) := by
          simp only [substAt, psubst]
          exact congrArg Term.comp (substAt_rename_one Γ₁.length a Cod)
        rw [hsubComp] at hk'
        have hex := HasQTypeM.bindComp hq hDom' hCod' hm' hk'
        have hvec : addVec (scaleVec p (α₁ ++ addVec α₂ (scaleVec q_α γ_a)))
            (β₁ ++ addVec β₂ (scaleVec q_β γ_a)) =
            addVec (scaleVec p α₁) β₁ ++
              addVec (addVec (scaleVec p α₂) β₂) (scaleVec (Grade.add (Grade.mul p q_α) q_β) γ_a) := by
          rw [scaleVec_append, addVec_append (by simp [hα₁, hβ₁])]
          exact congrArg (addVec (scaleVec p α₁) β₁ ++ ·)
            (usage_subst_comb_left p q_α q_β (hαr.trans hlen_a.symm) (hβr.trans hlen_a.symm))
        rw [hvec] at hex
        have hsubK : psubst (liftSub (substAtSub Γ₁.length a)) k = substAt (Γ₁.length + 1) a k :=
          psubst_ext k (liftSub_substAtSub Γ₁.length a)
        simp only [substAt, psubst]
        rw [hsubK]
        exact hex
  | @fixComp σ' Δ γ₀ Dom body l hlen hDom hbody ihDom ihb =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁
    subst hΓ
    have hδlen := hlen.trans (by simp : (Γ₁ ++ A :: Γ₂).length = Γ₁.length + (Γ₂.length + 1))
    obtain ⟨δ₁, δ_rest, rfl, hδ₁, hδr⟩ := splitUsageAt hδlen
    cases δ_rest with
    | nil => simp at hδr
    | cons q₀ δ₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hδr
      let p := Grade.mul σ'.toGrade .omega
      have hsc_eq : scaleVec p (δ₁ ++ q₀ :: δ₂) = scaleVec p δ₁ ++ Grade.mul p q₀ :: scaleVec p δ₂ := by
        rw [scaleVec_append]; rfl
      have hsplit := append_inj_exact ((scaleVec_length p δ₁).trans (hδ₁.trans hlen₁.symm))
        (hsc_eq.symm.trans hγ)
      rcases hsplit with ⟨rfl, htail⟩
      simp only [List.cons.injEq] at htail
      rcases htail with ⟨rfl, rfl⟩
      have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
        simp [zeroVec_append, zeroVec]
      have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
      have hDom' := ihDom Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl hz0 (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
      rw [zero_subst_tail hlen_a, ← zeroVec_append, hlen_out] at hDom'
      have hb' := ihb (.comp Dom :: Γ₁) Γ₂ (p :: scaleVec p δ₁) (scaleVec p δ₂) γ_a (Grade.mul p q₀) A a rfl
        (congrArg (p :: ·) hsc_eq) (by simp [hδ₁]) hlen_a ha₀ ha₁
      simp only [substCtx, List.length_cons, List.cons_append] at hb'
      have hsubComp : substAt (Γ₁.length + 1) a (.comp (rename (· + 1) Dom)) =
          .comp (rename (· + 1) (substAt Γ₁.length a Dom)) := by
        simp only [substAt, psubst]
        exact congrArg Term.comp (substAt_rename_one Γ₁.length a Dom)
      rw [hsubComp] at hb'
      have hsc_tail : addVec (scaleVec p δ₂) (scaleVec (Grade.mul p q₀) γ_a) =
          scaleVec p (addVec δ₂ (scaleVec q₀ γ_a)) := by
        rw [← scaleVec_mul p q₀ γ_a,
          ← scaleVec_addVec p (hδr.trans (hlen_a.symm.trans (scaleVec_length q₀ γ_a).symm))]
      have hsc_full : p :: (scaleVec p δ₁ ++ addVec (scaleVec p δ₂) (scaleVec (Grade.mul p q₀) γ_a)) =
          p :: scaleVec p (δ₁ ++ addVec δ₂ (scaleVec q₀ γ_a)) := by
        rw [hsc_tail, ← scaleVec_append]
      rw [hsc_full] at hb'
      have hlen_new : (δ₁ ++ addVec δ₂ (scaleVec q₀ γ_a)).length = (substCtx a Γ₁ ++ Γ₂).length := by
        rw [List.length_append, List.length_append, substCtx_length, hδ₁,
          addVec_length (hδr.trans (hlen_a.symm.trans (scaleVec_length q₀ γ_a).symm)), hδr]
      have hex := HasQTypeM.fixComp hlen_new hDom' hb'
      have hsc_out : scaleVec p (δ₁ ++ addVec δ₂ (scaleVec q₀ γ_a)) =
          scaleVec p δ₁ ++ addVec (scaleVec p δ₂) (scaleVec (Grade.mul p q₀) γ_a) := by
        rw [scaleVec_append, hsc_tail]
      rw [hsc_out] at hex
      have hsubBody : psubst (liftSub (substAtSub Γ₁.length a)) body = substAt (Γ₁.length + 1) a body :=
        psubst_ext body (liftSub_substAtSub Γ₁.length a)
      simp only [substAt, psubst]
      rw [hsubBody]
      exact hex
  | @subUsage Δ γ' γ₀ t₀ A₀ ht₀ hsub iht =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁
    subst hΓ; subst hγ
    obtain ⟨γ₁', γ_rest', rfl, hsub₁, hsub_rest⟩ := subUsage_split hsub
    cases γ_rest' with
    | nil => cases hsub_rest
    | cons q_x' γ₂' =>
      cases hsub_rest with
      | cons hq_sub hsub₂ =>
        have hlen₁' : γ₁'.length = Γ₁.length := (subUsage_length hsub₁).trans hlen₁
        have ha₁' : q_x' ≠ .zero → HasQTypeM .one Γ₂ γ_a a A := by
          intro hnz
          apply ha₁
          intro hz
          subst hz
          exact hnz (Grade.subGrade_zero_inv hq_sub)
        have ih_res := iht Γ₁ Γ₂ γ₁' γ₂' γ_a q_x' A a rfl rfl hlen₁' hlen_a ha₀ ha₁'
        have hmono : SubUsage (γ₁' ++ addVec γ₂' (scaleVec q_x' γ_a))
            (γ₁ ++ addVec γ₂ (scaleVec q_x γ_a)) :=
          subUsage_append hsub₁
            (addVec_mono hsub₂ (scaleVec_mono hq_sub (subUsage_refl γ_a)))
        exact HasQTypeM.subUsage ih_res hmono
  | conv _ _ hconv iht ihB =>
    intro Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a hΓ hγ hlen₁ hlen_a ha₀ ha₁
    subst hΓ
    have hz0 : zeroVec (Γ₁ ++ A :: Γ₂).length = zeroVec Γ₁.length ++ .zero :: zeroVec Γ₂.length := by
      simp [zeroVec_append, zeroVec]
    have hlen_out : Γ₁.length + Γ₂.length = (substCtx a Γ₁ ++ Γ₂).length := by simp
    have hB' := ihB Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length) γ_a .zero A a rfl hz0 (zeroVec_length _) hlen_a ha₀ (fun h => absurd rfl h)
    rw [zero_subst_tail hlen_a, ← zeroVec_append, hlen_out] at hB'
    exact HasQTypeM.conv (iht Γ₁ Γ₂ γ₁ γ₂ γ_a q_x A a rfl hγ hlen₁ hlen_a ha₀ ha₁) hB'
      (Conv.psubst_right (substAtSub Γ₁.length a) hconv)

/-- **QTT Runtime Substitution Theorem**:
If `Γ, x :^q A ; γ₁, q ⊢^1 t : B` and `Γ ; γ₂ ⊢^(ofGrade q) a : A`, then
`Γ ; γ₁ + q • γ₂ ⊢^1 t[x := a] : B[x := a]`. -/
theorem qtt_substitution {Γ : Ctx} {γ₁ γ₂ : Usage} {q : Grade} {A B t a : Term}
    (ht : HasQType (A :: Γ) (q :: γ₁) t B)
    (ha : HasQTypeM (Mode.ofGrade q) Γ γ₂ a A) :
    HasQType Γ (addVec γ₁ (scaleVec q γ₂)) (subst0 a t) (subst0 a B) := by
  have hlen₂ := hasQTypeM_length ha
  have ha₀ : HasZeroType Γ a A := demote_to_zero ha
  have ha₁ : q ≠ .zero → HasQTypeM .one Γ γ₂ a A := by
    intro hq
    have hm : Mode.ofGrade q = .one := by cases q <;> first | exact absurd rfl hq | rfl
    simpa [hm] using ha
  have h := hasQTypeM_subst_aux ht [] Γ [] γ₁ γ₂ q A a rfl rfl rfl hlen₂ ha₀ ha₁
  simp only [substCtx, List.nil_append, List.length_nil, substAt_zero] at h
  exact h

/-- **QTT Zero-Mode Type Substitution Theorem (Refuting the Zero-Grade Leakage Bug)**:
Whenever `0 • Γ, x :^0 A ⊢^0 B : U_l` and `Γ ; γ₂ ⊢^σ a : A` (at **any** mode `σ` and
**any** linear or unrestricted usage `γ₂`, and regardless of how many times `x` appears
in `B`), `0 • Γ ⊢^0 B[x := a] : U_l` holds with **zero** runtime usage! -/
theorem qtt_type_subst_zero {σ : Mode} {Γ : Ctx} {γ₂ : Usage} {A B a : Term} {l : Fin 2}
    (hB : HasZeroType (A :: Γ) B (.univ l))
    (ha : HasQTypeM σ Γ γ₂ a A) :
    HasZeroType Γ (subst0 a B) (.univ l) := by
  have ha₀ : HasZeroType Γ a A := demote_to_zero ha
  have h := hasQTypeM_subst_aux hB [] Γ [] (zeroVec Γ.length) (zeroVec Γ.length) .zero A a
    rfl rfl rfl (zeroVec_length _) ha₀ (fun h => absurd rfl h)
  simp only [substCtx, List.nil_append, List.length_nil, substAt_zero] at h
  rw [zero_subst_tail (zeroVec_length Γ.length)] at h
  exact h

/-! ## QTT Type Regularity (`qtt_type_regularity`) -/

theorem validType_univ (Γ : Ctx) (l : Fin 2) : ValidType Γ (.univ l) := by
  match l with
  | ⟨0, _⟩ => exact Or.inr ⟨1, HasQTypeM.univ0⟩
  | ⟨1, _⟩ => exact Or.inl rfl

theorem pi_type_inv {σ : Mode} {Γ : Ctx} {γ : Usage} {q : Grade} {A B T : Term}
    (h : HasQTypeM σ Γ γ (.pi q A B) T) :
    ∃ l₁ l₂ : Fin 2, HasZeroType Γ A (.univ l₁) ∧ HasZeroType (A :: Γ) B (.univ l₂) := by
  generalize hp : Term.pi q A B = p at h
  induction h with
  | pi hA hB =>
    cases hp
    exact ⟨_, _, hA, hB⟩
  | subUsage _ _ ih => exact ih hp
  | conv _ _ _ ih _ => exact ih hp
  | _ => cases hp

/-- **QTT Type Regularity (`qtt_type_regularity`)**:
Every well-typed judgement `Γ ; γ ⊢^σ t : A` has a valid type `A` formed at **zero**
runtime grade (`A = U₁` or `∃ l, 0 • Γ ⊢^0 A : U_l`).

Unlike naive graded MLTT—where substituting `a` into `B[x := a]` during `app .zero f a`
leaks `a`'s usage through `x`'s occurrences in `B`—`qtt_type_subst_zero` guarantees that
`B[x := a]` remains well-formed at `0 • Γ` even when `q = 0` and `x` occurs multiple
times in `B`. -/
theorem qtt_type_regularity {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (ht : HasQTypeM σ Γ γ t A) : ValidType Γ A := by
  induction ht with
  | var _ hA => exact Or.inr ⟨_, hA⟩
  | univ0 => exact Or.inl rfl
  | pi _ _ => exact validType_univ _ _
  | lam hA hB _ => exact Or.inr ⟨_, HasQTypeM.pi hA hB⟩
  | app _ ha ihf _ =>
    rcases ihf with h_u1 | ⟨_, hPi⟩
    · cases h_u1
    · obtain ⟨_, l₂, _, hB⟩ := pi_type_inv hPi
      exact Or.inr ⟨l₂, qtt_type_subst_zero hB ha⟩
  | sigma _ _ => exact validType_univ _ _
  | pair hA hB _ _ => exact Or.inr ⟨_, HasQTypeM.sigma hA hB⟩
  | letPair _ _ _ hC hs _ =>
    exact Or.inr ⟨_, qtt_type_subst_zero hC hs⟩
  | natTy => exact validType_univ _ _
  | zeroNat | succNat _ => exact Or.inr ⟨0, HasQTypeM.natTy⟩
  | natElim _ hC _ _ hn =>
    exact Or.inr ⟨_, qtt_type_subst_zero hC hn⟩
  | boolTy => exact validType_univ _ _
  | trueB | falseB => exact Or.inr ⟨0, HasQTypeM.boolTy⟩
  | ifDep hC hc _ _ =>
    exact Or.inr ⟨_, qtt_type_subst_zero hC hc⟩
  | emptyTy => exact validType_univ _ _
  | eqTy _ _ _ => exact validType_univ _ _
  | refl hA hx => exact Or.inr ⟨_, HasQTypeM.eqTy hA hx hx⟩
  | compTy _ => exact validType_univ _ _
  | ret hA _ => exact Or.inr ⟨_, HasQTypeM.compTy hA⟩
  | bindComp _ _ hB _ _ => exact Or.inr ⟨_, HasQTypeM.compTy hB⟩
  | fixComp _ hA _ => exact Or.inr ⟨_, HasQTypeM.compTy hA⟩
  | subUsage _ _ ih => exact ih
  | conv _ hB _ _ _ => exact Or.inr ⟨_, hB⟩

/-- Concrete witness closing the `graded_mltt.md` bug:
Let `f = λ (x :^0 Nat). refl x : Π (x :^0 Nat), Eq Nat x x`, where `x` is bound at
grade `0` yet occurs **twice** in the codomain `Eq Nat x x`. Applying `f` at grade `0`
to a variable `y : Nat` in context `[Nat]` checks at **zero** runtime usage `[.zero]`,
and its substituted result type `Eq Nat y y` is well-formed at **zero** runtime usage! -/
theorem zero_grade_double_occurrence_regular :
    let f       := Term.lam .zero .nat (.refl (.var 0))
    let appTerm := Term.app .zero f (.var 0)
    HasQType [.nat] [.zero] appTerm (.eqTy .nat (.var 0) (.var 0)) ∧
    HasZeroType [.nat] (.eqTy .nat (.var 0) (.var 0)) (.univ 0) := by
  dsimp only
  have hNat1 : HasZeroType [.nat] .nat (.univ 0) := HasQTypeM.natTy
  have hNat2 : HasZeroType [.nat, .nat] .nat (.univ 0) := HasQTypeM.natTy
  have hv0_2 : HasZeroType [.nat, .nat] (.var 0) .nat :=
    HasQTypeM.var (σ := .zero) (Γ := [.nat, .nat]) (i := 0) (A₀ := .nat) rfl hNat2
  have hCod : HasZeroType [.nat, .nat] (.eqTy .nat (.var 0) (.var 0)) (.univ 0) :=
    HasQTypeM.eqTy hNat2 hv0_2 hv0_2
  have hf : HasQType [.nat] [.zero] (.lam .zero .nat (.refl (.var 0)))
      (.pi .zero .nat (.eqTy .nat (.var 0) (.var 0))) := by
    have hrefl : HasQType [.nat, .nat] [.zero, .zero] (.refl (.var 0))
        (.eqTy .nat (.var 0) (.var 0)) :=
      HasQTypeM.refl hNat2 hv0_2
    exact HasQTypeM.lam hNat1 hCod hrefl
  have hy0 : HasZeroType [.nat] (.var 0) .nat :=
    HasQTypeM.var (σ := .zero) (Γ := [.nat]) (i := 0) (A₀ := .nat) rfl hNat1
  have happ := HasQTypeM.app hf hy0
  simp only [Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, List.length_cons,
    List.length_nil] at happ
  have hvec : addVec [Grade.zero] (zeroVec 1) = [Grade.zero] := rfl
  have hsub : subst0 (.var 0) (.eqTy .nat (.var 0) (.var 0)) = .eqTy .nat (.var 0) (.var 0) := rfl
  rw [hvec, hsub] at happ
  rcases qtt_type_regularity happ with h_u1 | ⟨_, _⟩
  · cases h_u1
  · exact ⟨happ, HasQTypeM.eqTy hNat1 hy0 hy0⟩

/-! ## Subject Reduction & Exact Linear Conservation (`subject_reduction`) -/

theorem Conv.pair_types {q : Grade} {A₁ A₂ B₁ B₂ a b : Term}
    (hA : Conv A₁ A₂) (hB : Conv B₁ B₂) :
    Conv (.pair q A₁ B₁ a b) (.pair q A₂ B₂ a b) := by
  have h₁ : Conv (.pair q A₁ B₁ a b) (.pair q A₂ B₁ a b) := by
    induction hA with
    | refl _ => exact Conv.refl _
    | par hp => exact Conv.par (ParRed.pair hp (ParRed.refl _) (ParRed.refl _) (ParRed.refl _))
    | symm _ ih => exact Conv.symm ih
    | trans _ _ ih₁ ih₂ => exact Conv.trans ih₁ ih₂
  have h₂ : Conv (.pair q A₂ B₁ a b) (.pair q A₂ B₂ a b) := by
    clear h₁ hA
    induction hB with
    | refl _ => exact Conv.refl _
    | par hp => exact Conv.par (ParRed.pair (ParRed.refl _) hp (ParRed.refl _) (ParRed.refl _))
    | symm _ ih => exact Conv.symm ih
    | trans _ _ ih₁ ih₂ => exact Conv.trans ih₁ ih₂
  exact Conv.trans h₁ h₂

theorem omega_natElim_idem {γ_z γ_s γ_m : Usage}
    (h1 : γ_s.length = γ_z.length) (h2 : γ_m.length = γ_z.length) :
    addVec (addVec (scaleVec .omega γ_s) (scaleVec .omega γ_m))
      (addVec (addVec γ_z (scaleVec .omega γ_s)) (scaleVec .omega γ_m)) =
    addVec (addVec γ_z (scaleVec .omega γ_s)) (scaleVec .omega γ_m) := by
  induction γ_z generalizing γ_s γ_m with
  | nil =>
    cases γ_s with
    | nil =>
      cases γ_m with
      | nil => rfl
      | cons _ _ => cases h2
    | cons _ _ => cases h1
  | cons gz gzs ih =>
    cases γ_s with
    | nil => cases h1
    | cons gs gss =>
      cases γ_m with
      | nil => cases h2
      | cons gm gms =>
        simp only [List.length_cons, Nat.succ.injEq] at h1 h2
        simp only [scaleVec, addVec]
        have hhd : Grade.add (Grade.add (Grade.mul .omega gs) (Grade.mul .omega gm))
            (Grade.add (Grade.add gz (Grade.mul .omega gs)) (Grade.mul .omega gm)) =
            Grade.add (Grade.add gz (Grade.mul .omega gs)) (Grade.mul .omega gm) := by
          cases gz <;> cases gs <;> cases gm <;> rfl
        rw [hhd, ih h1 h2]

theorem subst0_substAt1_eq_subst2 (a b t : Term) :
    subst0 b (substAt 1 a t) = subst2 a b t := by
  simp only [subst0, substAt, subst2]
  rw [psubst_psubst]
  apply psubst_ext
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero =>
      have h1 : substAtSub 1 a 1 = rename (· + 1) a := by simp [substAtSub]
      rw [h1]
      exact subst0_rename_one b a
    | succ j =>
      have h2 : substAtSub 1 a (j + 2) = .var (j + 1) := by simp [substAtSub]
      rw [h2]
      rfl

/-! ### Canonical Generation (Inversion) Lemmas for `HasQType` -/

theorem lam_typing_inv {Γ : Ctx} {γ : Usage} {q : Grade} {A₀ body T : Term}
    (h : HasQType Γ γ (.lam q A₀ body) T) :
    ∃ (γ' : Usage) (B₀ : Term) (l₁ l₂ : Fin 2),
      SubUsage γ' γ ∧
      HasZeroType Γ A₀ (.univ l₁) ∧
      HasZeroType (A₀ :: Γ) B₀ (.univ l₂) ∧
      HasQType (A₀ :: Γ) (q :: γ') body B₀ ∧
      Conv (.pi q A₀ B₀) T := by
  dsimp only [HasQType] at h
  generalize hm : Mode.one = m at h
  generalize ht : Term.lam q A₀ body = tm at h
  induction h with
  | @lam σ' Δ γ₀ q' Dom Cod bd l₁ l₂ hA hB hbody _ _ _ =>
    subst hm
    injection ht with hq hDom hbd
    subst hq; subst hDom; subst hbd
    simp only [Mode.toGrade, Grade.one_mul] at hbody
    exact ⟨γ₀, Cod, l₁, l₂, subUsage_refl γ₀, hA, hB, hbody, Conv.refl _⟩
  | subUsage _ hsub ih =>
    obtain ⟨γ', B₀, l₁, l₂, hsub', hA, hB, hbody, hconv⟩ := ih rfl ht
    exact ⟨γ', B₀, l₁, l₂, subUsage_trans hsub' hsub, hA, hB, hbody, hconv⟩
  | conv _ _ hc ih _ =>
    obtain ⟨γ', B₀, l₁, l₂, hsub', hA, hB, hbody, hconv⟩ := ih hm ht
    exact ⟨γ', B₀, l₁, l₂, hsub', hA, hB, hbody, Conv.trans hconv hc⟩
  | _ => cases ht

theorem pair_typing_inv {Γ : Ctx} {γ : Usage} {q : Grade} {A₀ B₀ a b T : Term}
    (h : HasQType Γ γ (.pair q A₀ B₀ a b) T) :
    ∃ (γ₁ γ₂ : Usage) (l₁ l₂ : Fin 2),
      SubUsage (addVec (scaleVec q γ₁) γ₂) γ ∧
      HasZeroType Γ A₀ (.univ l₁) ∧
      HasZeroType (A₀ :: Γ) B₀ (.univ l₂) ∧
      HasQTypeM (Mode.ofGrade q) Γ γ₁ a A₀ ∧
      HasQType Γ γ₂ b (subst0 a B₀) ∧
      Conv (.sigma q A₀ B₀) T := by
  dsimp only [HasQType] at h
  generalize hm : Mode.one = m at h
  generalize ht : Term.pair q A₀ B₀ a b = tm at h
  induction h with
  | @pair σ' Δ γ₁ γ₂ q' Dom Cod fst snd l₁ l₂ hA hB ha hb _ _ _ _ =>
    subst hm
    injection ht with hq hDom hCod hfst hsnd
    subst hq; subst hDom; subst hCod; subst hfst; subst hsnd
    simp only [Mode.toGrade, Grade.one_mul, Mode.mul_one_left] at ha ⊢
    exact ⟨γ₁, γ₂, l₁, l₂, subUsage_refl _, hA, hB, ha, hb, Conv.refl _⟩
  | subUsage _ hsub ih =>
    obtain ⟨γ₁, γ₂, l₁, l₂, hsub', hA, hB, ha, hb, hconv⟩ := ih rfl ht
    exact ⟨γ₁, γ₂, l₁, l₂, subUsage_trans hsub' hsub, hA, hB, ha, hb, hconv⟩
  | conv _ _ hc ih _ =>
    obtain ⟨γ₁, γ₂, l₁, l₂, hsub', hA, hB, ha, hb, hconv⟩ := ih hm ht
    exact ⟨γ₁, γ₂, l₁, l₂, hsub', hA, hB, ha, hb, Conv.trans hconv hc⟩
  | _ => cases ht

theorem succNat_typing_inv {Γ : Ctx} {γ : Usage} {m T : Term}
    (h : HasQType Γ γ (.succNat m) T) :
    ∃ γ_m : Usage, SubUsage γ_m γ ∧ HasQType Γ γ_m m .nat := by
  dsimp only [HasQType] at h
  generalize hm_eq : Mode.one = md at h
  generalize ht : Term.succNat m = tm at h
  induction h with
  | succNat hn _ =>
    subst hm_eq
    injection ht with hmeq
    subst hmeq
    exact ⟨_, subUsage_refl _, hn⟩
  | subUsage _ hsub ih =>
    obtain ⟨γ_m, hsub', hm'⟩ := ih rfl ht
    exact ⟨γ_m, subUsage_trans hsub' hsub, hm'⟩
  | conv _ _ _ ih _ => exact ih hm_eq ht
  | _ => cases ht

theorem trueB_typing_inv {Γ : Ctx} {γ : Usage} {T : Term}
    (h : HasQType Γ γ .trueB T) : SubUsage (zeroVec Γ.length) γ := by
  dsimp only [HasQType] at h
  generalize hm_eq : Mode.one = md at h
  generalize ht : Term.trueB = tm at h
  induction h with
  | trueB => exact subUsage_refl _
  | subUsage _ hsub ih => exact subUsage_trans (ih rfl ht) hsub
  | conv _ _ _ ih _ => exact ih hm_eq ht
  | _ => cases ht

theorem falseB_typing_inv {Γ : Ctx} {γ : Usage} {T : Term}
    (h : HasQType Γ γ .falseB T) : SubUsage (zeroVec Γ.length) γ := by
  dsimp only [HasQType] at h
  generalize hm_eq : Mode.one = md at h
  generalize ht : Term.falseB = tm at h
  induction h with
  | falseB => exact subUsage_refl _
  | subUsage _ hsub ih => exact subUsage_trans (ih rfl ht) hsub
  | conv _ _ _ ih _ => exact ih hm_eq ht
  | _ => cases ht

theorem ret_typing_inv {Γ : Ctx} {γ : Usage} {v T : Term}
    (h : HasQType Γ γ (.ret v) T) :
    ∃ (γ_v : Usage) (A₀ : Term),
      SubUsage γ_v γ ∧ HasQType Γ γ_v v A₀ ∧ Conv (.comp A₀) T := by
  dsimp only [HasQType] at h
  generalize hm_eq : Mode.one = md at h
  generalize ht : Term.ret v = tm at h
  induction h with
  | @ret _ _ γ_v A₀ _ _ _ he _ _ =>
    subst hm_eq
    injection ht with hveq
    subst hveq
    exact ⟨γ_v, A₀, subUsage_refl _, he, Conv.refl _⟩
  | subUsage _ hsub ih =>
    obtain ⟨γ_v, A₀, hsub', hv, hc⟩ := ih rfl ht
    exact ⟨γ_v, A₀, subUsage_trans hsub' hsub, hv, hc⟩
  | conv _ _ hc' ih _ =>
    obtain ⟨γ_v, A₀, hsub', hv, hc⟩ := ih hm_eq ht
    exact ⟨γ_v, A₀, hsub', hv, Conv.trans hc hc'⟩
  | _ => cases ht

theorem fixComp_typing_inv {Γ : Ctx} {γ : Usage} {A body T : Term}
    (h : HasQType Γ γ (.fixComp A body) T) :
    ∃ γ₀ : Usage, γ₀.length = Γ.length ∧ SubUsage (scaleVec .omega γ₀) γ := by
  dsimp only [HasQType] at h
  generalize hm_eq : Mode.one = md at h
  generalize ht : Term.fixComp A body = tm at h
  induction h with
  | @fixComp _ _ γ₀ _ _ _ hlen _ _ _ _ =>
    subst hm_eq
    simp only [Mode.toGrade, Grade.one_mul]
    exact ⟨γ₀, hlen, subUsage_refl _⟩
  | subUsage _ hsub ih =>
    obtain ⟨γ₀, hlen, hsub'⟩ := ih rfl ht
    exact ⟨γ₀, hlen, subUsage_trans hsub' hsub⟩
  | conv _ _ _ ih _ => exact ih hm_eq ht
  | _ => cases ht

/-- **Subject Reduction & Exact Linear Conservation (`subject_reduction`)**:
Operational reduction preserves **both** dependent types and exact QTT usage vectors:
`Γ ; γ ⊢^1 t : A → Step t t' → Γ ; γ ⊢^1 t' : A`.

Because `1`-graded entries in `γ` admit neither weakening (`¬ 0 ⊑ 1`) nor contraction
(`¬ ω ⊑ 1`), every linear custody assumption is conserved across pure β/ι steps,
monadic `bindComp`/`ret` sequencing, and `fixComp` open-recursion unfolding. -/
theorem subject_reduction {Γ : Ctx} {γ : Usage} {t t' A : Term}
    (ht : HasQType Γ γ t A) (hstep : Step t t') :
    HasQType Γ γ t' A := by
  dsimp only [HasQType] at ht ⊢
  generalize hm : Mode.one = m at ht
  induction ht generalizing t' with
  | var _ _ => cases hstep
  | univ0 | pi _ _ | lam _ _ _ | sigma _ _ | pair _ _ _ _
  | natTy | zeroNat | boolTy | trueB | falseB | emptyTy
  | eqTy _ _ _ | refl _ _ | compTy _ => cases hstep
  | @app _ Δ γ₁ γ₂ q Dom Cod f a hf ha ihf _ =>
    subst hm
    cases hstep with
    | appFun hfs =>
      exact HasQTypeM.app (ihf hfs rfl) ha
    | @appBeta _ A₀ body _ =>
      have hCod_wf : ∃ l : Fin 2, HasZeroType Δ (subst0 a Cod) (.univ l) := by
        rcases qtt_type_regularity hf with hu1 | ⟨_, hPi⟩
        · cases hu1
        · obtain ⟨_, l₂, _, hCod⟩ := pi_type_inv hPi
          exact ⟨l₂, qtt_type_subst_zero hCod ha⟩
      simp only [Mode.toGrade, Grade.one_mul, Mode.mul_one_left] at ha ⊢
      obtain ⟨γ₁', B₀, l₁, l₂, hsub₁, hA₀, hB₀, hbody, hconvPi⟩ := lam_typing_inv hf
      obtain ⟨_, hconvDom, hconvCod⟩ := pi_inj hconvPi
      have ha' : HasQTypeM (Mode.ofGrade q) Δ γ₂ a A₀ :=
        HasQTypeM.conv ha hA₀ (Conv.symm hconvDom)
      have hsub_res := qtt_substitution hbody ha'
      obtain ⟨l_cod, hCod_zero⟩ := hCod_wf
      have hconv_res : HasQType Δ (addVec γ₁' (scaleVec q γ₂)) (subst0 a body) (subst0 a Cod) :=
        HasQTypeM.conv hsub_res hCod_zero (Conv.subst0 (Conv.refl a) hconvCod)
      exact HasQTypeM.subUsage hconv_res (addVec_mono hsub₁ (subUsage_refl _))
  | @letPair _ Δ γ_s γ_b q r Dom Cod C scrut body l₁ l₂ l₃ hr hDom hCod hC hs hbody _ _ _ ihs _ =>
    subst hm
    simp only [Mode.toGrade, Grade.one_mul] at hbody ⊢
    cases hstep with
    | @letPairScrut _ _ _ _ s' _ hss =>
      have hs' := ihs hss rfl
      have hstep_res : HasQType Δ (addVec (scaleVec r γ_s) γ_b)
          (.letPair q r C s' body) (subst0 s' C) := by
        simpa [Mode.toGrade, Grade.one_mul] using
          HasQTypeM.letPair (σ := .one) hr hDom hCod hC hs' (by
            simpa [Mode.toGrade, Grade.one_mul] using hbody)
      have hC_s := qtt_type_subst_zero hC hs
      exact HasQTypeM.conv hstep_res hC_s
        (Conv.subst0 (Conv.symm (step_to_conv hss)) (Conv.refl C))
    | @letPairBeta _ _ _ A₀ B₀ a b _ =>
      obtain ⟨γ₁, γ₂, _, _, hsub_s, _, _, ha₀, hb₀, hconvSig⟩ := pair_typing_inv hs
      obtain ⟨_, hconvA, hconvB⟩ := sigma_inj hconvSig
      have ha : HasQTypeM (Mode.ofGrade q) Δ γ₁ a Dom :=
        HasQTypeM.conv ha₀ hDom hconvA
      have hCod_a : HasZeroType Δ (subst0 a Cod) (.univ l₂) :=
        qtt_type_subst_zero hCod ha
      have hb : HasQType Δ γ₂ b (subst0 a Cod) :=
        HasQTypeM.conv hb₀ hCod_a (Conv.subst0 (Conv.refl a) hconvB)
      have ha_one : Grade.mul r q ≠ .zero → HasQType Δ γ₁ a Dom := by
        intro hnz
        have hq_nz : q ≠ .zero := fun hqz => by simp [hqz] at hnz
        have hm1 : Mode.ofGrade q = .one := by cases q <;> first | exact absurd rfl hq_nz | rfl
        simpa [hm1] using ha
      have hstep1 := hasQTypeM_subst_aux hbody [Cod] Δ [r] γ_b γ₁ (Grade.mul r q) Dom a
        rfl rfl rfl (hasQTypeM_length ha) (demote_to_zero ha) ha_one
      simp only [substCtx, List.length_cons, List.length_nil, substAt_zero,
        List.cons_append, List.nil_append] at hstep1
      have hr_mode : Mode.ofGrade r = .one := by cases r <;> first | exact absurd rfl hr | rfl
      have hb_mode : HasQTypeM (Mode.ofGrade r) Δ γ₂ b (subst0 a Cod) := by
        simpa [hr_mode] using hb
      have hstep2 := qtt_substitution hstep1 hb_mode
      rw [subst0_substAt1_eq_subst2, subst0_substAt1_eq_subst2, subst2_pairMotive] at hstep2
      have hC_orig : HasZeroType Δ (subst0 (.pair q A₀ B₀ a b) C) (.univ l₃) :=
        qtt_type_subst_zero hC hs
      have hconvPair : Conv (.pair q Dom Cod a b) (.pair q A₀ B₀ a b) :=
        Conv.pair_types (Conv.symm hconvA) (Conv.symm hconvB)
      have htyped : HasQType Δ
          (addVec (addVec γ_b (scaleVec (Grade.mul r q) γ₁)) (scaleVec r γ₂))
          (subst2 a b body) (subst0 (.pair q A₀ B₀ a b) C) :=
        HasQTypeM.conv hstep2 hC_orig (Conv.subst0 hconvPair (Conv.refl C))
      have hlen₁ := hasQTypeM_length ha
      have hlen₂ := hasQTypeM_length hb
      have hlen_b : γ_b.length = Δ.length := by
        have := hasQTypeM_length hbody
        simp only [List.length_cons, Nat.succ.injEq] at this
        exact this
      have hrearr : addVec (addVec γ_b (scaleVec (Grade.mul r q) γ₁)) (scaleVec r γ₂) =
          addVec (scaleVec r (addVec (scaleVec q γ₁) γ₂)) γ_b := by
        have hl_q1 : (scaleVec q γ₁).length = γ₂.length := by simp [hlen₁, hlen₂]
        have hl_b_rq1 : γ_b.length = (scaleVec (Grade.mul r q) γ₁).length := by simp [hlen_b, hlen₁]
        have hl_rq1_r2 : (scaleVec (Grade.mul r q) γ₁).length = (scaleVec r γ₂).length := by
          simp [hlen₁, hlen₂]
        rw [addVec_assoc hl_b_rq1 hl_rq1_r2, ← scaleVec_mul r q γ₁,
          ← scaleVec_addVec r hl_q1]
        exact addVec_comm (by simp [addVec_length hl_q1, hlen_b, hlen₁])
      rw [hrearr] at htyped
      exact HasQTypeM.subUsage htyped
        (addVec_mono (scaleVec_mono (Grade.subGrade_refl r) hsub_s) (subUsage_refl γ_b))
  | succNat _ ihn =>
    subst hm
    cases hstep with
    | succCong hs => exact HasQTypeM.succNat (ihn hs rfl)
  | @natElim _ Δ γ_z γ_s γ_n C z s n l hlen_s hC hz hs hn _ ihz ihs ihn =>
    subst hm
    simp only [Mode.toGrade, Grade.one_mul] at hs ⊢
    cases hstep with
    | @natElimScrut _ _ _ _ n' hns =>
      have hn' := ihn hns rfl
      have hstep_res : HasQType Δ
          (addVec (addVec γ_z (scaleVec .omega γ_s)) (scaleVec .omega γ_n))
          (.natElim C z s n') (subst0 n' C) := by
        simpa [Mode.toGrade, Grade.one_mul] using
          HasQTypeM.natElim (σ := .one) hlen_s hC hz hs hn'
      have hC_n := qtt_type_subst_zero hC hn
      exact HasQTypeM.conv hstep_res hC_n
        (Conv.subst0 (Conv.symm (step_to_conv hns)) (Conv.refl C))
    | natElimZero =>
      have hlen_z := hasQTypeM_length hz
      have hlen_n := hasQTypeM_length hn
      have hsub1 : SubUsage γ_z (addVec γ_z (scaleVec .omega γ_s)) := by
        rw [addVec_comm (by simp [hlen_z, hlen_s])]
        have hz_om := zeroVec_subUsage_omega_scale γ_s
        rw [hlen_s, ← hlen_z] at hz_om
        exact subUsage_addVec_of_zero_sub hz_om
      have hsub2 : SubUsage (addVec γ_z (scaleVec .omega γ_s))
          (addVec (addVec γ_z (scaleVec .omega γ_s)) (scaleVec .omega γ_n)) := by
        have hl_zs : (addVec γ_z (scaleVec .omega γ_s)).length = Δ.length :=
          (addVec_length (by simp [hlen_z, hlen_s])).trans hlen_z
        have hl_eq : (addVec γ_z (scaleVec .omega γ_s)).length = (scaleVec .omega γ_n).length := by
          rw [hl_zs, scaleVec_length, hlen_n]
        rw [addVec_comm hl_eq]
        have hz_om := zeroVec_subUsage_omega_scale γ_n
        rw [hlen_n, ← hl_zs] at hz_om
        exact subUsage_addVec_of_zero_sub hz_om
      exact HasQTypeM.subUsage hz (subUsage_trans hsub1 hsub2)
    | @natElimSucc _ _ _ m_pred =>
      obtain ⟨γ_m, hsub_m, hm_ty⟩ := succNat_typing_inv hn
      have hrec : HasQType Δ
          (addVec (addVec γ_z (scaleVec .omega γ_s)) (scaleVec .omega γ_m))
          (.natElim C z s m_pred) (subst0 m_pred C) := by
        simpa [Mode.toGrade, Grade.one_mul] using
          HasQTypeM.natElim (σ := .one) hlen_s hC hz hs hm_ty
      have hs_m : HasQType Δ (addVec (scaleVec .omega γ_s) (scaleVec .omega γ_m))
          (.app .omega s m_pred)
          (.pi .one (subst0 m_pred C) (psubst (liftSub (consSub m_pred varSub)) (succMotive C))) := by
        simpa [Mode.toGrade, Grade.one_mul, Mode.mul_one_left, Mode.ofGrade, subst0, psubst] using
          HasQTypeM.app (σ := .one) hs hm_ty
      have happ2 : HasQType Δ
          (addVec (addVec (scaleVec .omega γ_s) (scaleVec .omega γ_m))
            (addVec (addVec γ_z (scaleVec .omega γ_s)) (scaleVec .omega γ_m)))
          (.app .one (.app .omega s m_pred) (.natElim C z s m_pred))
          (subst0 (.natElim C z s m_pred)
            (psubst (liftSub (consSub m_pred varSub)) (succMotive C))) := by
        simpa [Mode.toGrade, Grade.one_mul, Mode.mul_one_left, Mode.ofGrade, scaleVec_one] using
          HasQTypeM.app (σ := .one) hs_m hrec
      rw [subst_succMotive] at happ2
      have hlen_z := hasQTypeM_length hz
      have hlen_m := hasQTypeM_length hm_ty
      have hvec_idem := omega_natElim_idem (hlen_s.trans hlen_z.symm) (hlen_m.trans hlen_z.symm)
      rw [hvec_idem] at happ2
      exact HasQTypeM.subUsage happ2
        (addVec_mono (subUsage_refl _) (scaleVec_mono (Grade.subGrade_refl .omega) hsub_m))
  | @ifDep _ Δ γ_c γ_br C cond t f l hC hc ht hf _ ihc _ _ =>
    subst hm
    cases hstep with
    | @ifCond _ _ c' _ _ hcs =>
      have hc' := ihc hcs rfl
      have hstep_res := HasQTypeM.ifDep (σ := .one) hC hc' ht hf
      have hC_c := qtt_type_subst_zero hC hc
      exact HasQTypeM.conv hstep_res hC_c
        (Conv.subst0 (Conv.symm (step_to_conv hcs)) (Conv.refl C))
    | ifTrue =>
      have hc0 := trueB_typing_inv hc
      have hlen_br := hasQTypeM_length ht
      rw [← hlen_br] at hc0
      exact HasQTypeM.subUsage ht (subUsage_addVec_of_zero_sub hc0)
    | ifFalse =>
      have hc0 := falseB_typing_inv hc
      have hlen_br := hasQTypeM_length hf
      rw [← hlen_br] at hc0
      exact HasQTypeM.subUsage hf (subUsage_addVec_of_zero_sub hc0)
  | ret hA _ _ ihe =>
    subst hm
    cases hstep with
    | retCong hes => exact HasQTypeM.ret hA (ihe hes rfl)
  | @bindComp _ Δ γ_m γ_k q Dom Cod m k l₁ l₂ hq hDom hCod hm_ty hk _ _ ihm _ =>
    subst hm
    cases hstep with
    | bindLeft hms =>
      exact HasQTypeM.bindComp (σ := .one) hq hDom hCod (ihm hms rfl) hk
    | @bindRet _ v _ =>
      simp only [Mode.toGrade, Grade.one_mul] at hk ⊢
      obtain ⟨γ_v, A₀, hsub_v, hv₀, hconvComp⟩ := ret_typing_inv hm_ty
      have hconvA := comp_inj hconvComp
      have hv : HasQType Δ γ_v v Dom := HasQTypeM.conv hv₀ hDom hconvA
      have hq_mode : Mode.ofGrade q = .one := by cases q <;> first | exact absurd rfl hq | rfl
      have hv_mode : HasQTypeM (Mode.ofGrade q) Δ γ_v v Dom := by
        simpa [hq_mode] using hv
      have hsub_res := qtt_substitution hk hv_mode
      have hty_eq : subst0 v (.comp (rename (· + 1) Cod)) = .comp Cod := by
        simp only [subst0, psubst]
        exact congrArg Term.comp (subst0_rename_one v Cod)
      rw [hty_eq] at hsub_res
      have hlen_k : γ_k.length = Δ.length := by
        have := hasQTypeM_length hk
        simp only [List.length_cons, Nat.succ.injEq] at this
        exact this
      have hlen_v := hasQTypeM_length hv
      rw [addVec_comm (by simp [hlen_k, hlen_v])] at hsub_res
      exact HasQTypeM.subUsage hsub_res
        (addVec_mono (scaleVec_mono (Grade.subGrade_refl q) hsub_v) (subUsage_refl γ_k))
  | @fixComp _ Δ γ₀ Dom body l hlen hDom hbody _ _ =>
    subst hm
    simp only [Mode.toGrade, Grade.one_mul] at hbody ⊢
    cases hstep with
    | fixUnfold =>
      have hfix : HasQType Δ (scaleVec .omega γ₀) (.fixComp Dom body) (.comp Dom) := by
        simpa [Mode.toGrade, Grade.one_mul] using
          HasQTypeM.fixComp (σ := .one) hlen hDom hbody
      have hsub_res := qtt_substitution hbody hfix
      have hty_eq : subst0 (.fixComp Dom body) (.comp (rename (· + 1) Dom)) = .comp Dom := by
        simp only [subst0, psubst]
        exact congrArg Term.comp (subst0_rename_one (.fixComp Dom body) Dom)
      rw [hty_eq, omega_absorbVec] at hsub_res
      exact hsub_res
  | subUsage _ hsub ih =>
    exact HasQTypeM.subUsage (ih hstep rfl) hsub
  | conv _ hB hconv ih _ =>
    exact HasQTypeM.conv (ih hstep hm) hB hconv

/-- Multi-step operational reduction preserves types and exact linear usage vectors. -/
theorem subject_reduction_and_linear_conservation {Γ : Ctx} {γ : Usage} {t t' A : Term}
    (ht : HasQType Γ γ t A) (hsteps : Steps t t') :
    HasQType Γ γ t' A := by
  induction hsteps with
  | refl _ => exact ht
  | step hs _ ih => exact ih (subject_reduction ht hs)

/-- **Resource Safety of `fixComp` (`linear_capture_in_fixComp_rejected`)**:
No general-recursive `fixComp` loop can be typed in a context supplying a linear
`1`-custody resource (`[S]` at grade `[.one]`), preventing linear duplication or
discard across recursive iterations. -/
theorem linear_capture_in_fixComp_rejected (S A body T : Term) :
    ¬ HasQType [S] [.one] (.fixComp A body) T := by
  intro h
  obtain ⟨γ₀, hlen, hsub⟩ := fixComp_typing_inv h
  cases γ₀ with
  | nil => simp at hlen
  | cons g gs =>
    cases gs with
    | cons _ _ => simp at hlen
    | nil =>
      cases hsub with
      | cons hg _ =>
        exact Grade.not_omega_mul_sub_one g hg

/-! ## Runtime Erasure (`RTerm`, `erase`) & Simulation (`erasure_soundness`) -/

/-- Untyped runtime target expressions after erasing all types, proofs, and `0`-graded
lambda binders, applications, and pair components. -/
inductive RTerm where
  | rVar (ix : Nat)
  | rUnit
  | rLam (body : RTerm)
  | rApp (f a : RTerm)
  | rPair (a b : RTerm)
  | rLetPair (scrut body : RTerm)
  | rZero
  | rSucc (n : RTerm)
  | rNatElim (z s n : RTerm)
  | rTrue
  | rFalse
  | rIf (cond t f : RTerm)
  | rRet (e : RTerm)
  | rBind (m k : RTerm)
  | rFix (body : RTerm)
  deriving DecidableEq, Repr, Inhabited

/-- Runtime natural number literal. -/
def rNat : Nat → RTerm
  | 0     => .rZero
  | n + 1 => .rSucc (rNat n)

/-- Free-variable occurrence check in `RTerm`. -/
def rFreeIn (k : Nat) : RTerm → Bool
  | .rVar i          => decide (i = k)
  | .rUnit           => false
  | .rLam body       => rFreeIn (k + 1) body
  | .rApp f a        => rFreeIn k f || rFreeIn k a
  | .rPair a b       => rFreeIn k a || rFreeIn k b
  | .rLetPair s body => rFreeIn k s || rFreeIn (k + 2) body
  | .rZero           => false
  | .rSucc n         => rFreeIn k n
  | .rNatElim z s n  => rFreeIn k z || rFreeIn k s || rFreeIn k n
  | .rTrue | .rFalse => false
  | .rIf c t f       => rFreeIn k c || rFreeIn k t || rFreeIn k f
  | .rRet e          => rFreeIn k e
  | .rBind m body    => rFreeIn k m || rFreeIn (k + 1) body
  | .rFix body       => rFreeIn (k + 1) body

/-- Parallel variable renaming on `RTerm`. -/
def rRename (ξ : Nat → Nat) : RTerm → RTerm
  | .rVar i          => .rVar (ξ i)
  | .rUnit           => .rUnit
  | .rLam body       => .rLam (rRename (liftRen ξ) body)
  | .rApp f a        => .rApp (rRename ξ f) (rRename ξ a)
  | .rPair a b       => .rPair (rRename ξ a) (rRename ξ b)
  | .rLetPair s body => .rLetPair (rRename ξ s) (rRename (liftRen (liftRen ξ)) body)
  | .rZero           => .rZero
  | .rSucc n         => .rSucc (rRename ξ n)
  | .rNatElim z s n  => .rNatElim (rRename ξ z) (rRename ξ s) (rRename ξ n)
  | .rTrue           => .rTrue
  | .rFalse          => .rFalse
  | .rIf c t f       => .rIf (rRename ξ c) (rRename ξ t) (rRename ξ f)
  | .rRet e          => .rRet (rRename ξ e)
  | .rBind m body    => .rBind (rRename ξ m) (rRename (liftRen ξ) body)
  | .rFix body       => .rFix (rRename (liftRen ξ) body)

def rVarSub (i : Nat) : RTerm := .rVar i

def rConsSub (u : RTerm) (σ : Nat → RTerm) : Nat → RTerm
  | 0     => u
  | i + 1 => σ i

def rLiftSub (σ : Nat → RTerm) : Nat → RTerm
  | 0     => .rVar 0
  | i + 1 => rRename (· + 1) (σ i)

/-- Parallel substitution on `RTerm`. -/
def rPsubst (σ : Nat → RTerm) : RTerm → RTerm
  | .rVar i          => σ i
  | .rUnit           => .rUnit
  | .rLam body       => .rLam (rPsubst (rLiftSub σ) body)
  | .rApp f a        => .rApp (rPsubst σ f) (rPsubst σ a)
  | .rPair a b       => .rPair (rPsubst σ a) (rPsubst σ b)
  | .rLetPair s body => .rLetPair (rPsubst σ s) (rPsubst (rLiftSub (rLiftSub σ)) body)
  | .rZero           => .rZero
  | .rSucc n         => .rSucc (rPsubst σ n)
  | .rNatElim z s n  => .rNatElim (rPsubst σ z) (rPsubst σ s) (rPsubst σ n)
  | .rTrue           => .rTrue
  | .rFalse          => .rFalse
  | .rIf c t f       => .rIf (rPsubst σ c) (rPsubst σ t) (rPsubst σ f)
  | .rRet e          => .rRet (rPsubst σ e)
  | .rBind m body    => .rBind (rPsubst σ m) (rPsubst (rLiftSub σ) body)
  | .rFix body       => .rFix (rPsubst (rLiftSub σ) body)

def rSubst0 (u r : RTerm) : RTerm :=
  rPsubst (rConsSub u rVarSub) r

def rSubst2 (a b r : RTerm) : RTerm :=
  rPsubst (rConsSub b (rConsSub a rVarSub)) r

/-- **Runtime Erasure (`erase`)**:
Strips all compile-time types and equality proofs to `.rUnit`, removes `0`-graded
lambda binders via `rSubst0 .rUnit` and `0`-graded applications via direct pass-through,
and erases `0`-graded first components of dependent pairs to `.rUnit`. -/
def erase : Term → RTerm
  | .var i                => .rVar i
  | .univ _               => .rUnit
  | .pi _ _ _             => .rUnit
  | .lam .zero _ body     => rSubst0 .rUnit (erase body)
  | .lam _ _ body         => .rLam (erase body)
  | .app .zero f _        => erase f
  | .app _ f a            => .rApp (erase f) (erase a)
  | .sigma _ _ _          => .rUnit
  | .pair .zero _ _ _ b   => .rPair .rUnit (erase b)
  | .pair _ _ _ a b       => .rPair (erase a) (erase b)
  | .letPair _ _ _ s body => .rLetPair (erase s) (erase body)
  | .nat                  => .rUnit
  | .zeroNat              => .rZero
  | .succNat n            => .rSucc (erase n)
  | .natElim _ z s n      => .rNatElim (erase z) (erase s) (erase n)
  | .bool                 => .rUnit
  | .trueB                => .rTrue
  | .falseB               => .rFalse
  | .ifDep _ c t f        => .rIf (erase c) (erase t) (erase f)
  | .eqTy _ _ _           => .rUnit
  | .refl _               => .rUnit
  | .empty                => .rUnit
  | .comp _               => .rUnit
  | .ret e                => .rRet (erase e)
  | .bindComp _ m k       => .rBind (erase m) (erase k)
  | .fixComp _ body       => .rFix (erase body)

/-- Small-step operational semantics of erased runtime terms `RTerm`. -/
inductive RStep : RTerm → RTerm → Prop where
  | appFun {f f' a : RTerm} : RStep f f' → RStep (.rApp f a) (.rApp f' a)
  | appBeta {body a : RTerm} : RStep (.rApp (.rLam body) a) (rSubst0 a body)
  | letPairScrut {s s' body : RTerm} : RStep s s' → RStep (.rLetPair s body) (.rLetPair s' body)
  | letPairBeta {a b body : RTerm} : RStep (.rLetPair (.rPair a b) body) (rSubst2 a b body)
  | natElimScrut {z s n n' : RTerm} : RStep n n' → RStep (.rNatElim z s n) (.rNatElim z s n')
  | natElimZero {z s : RTerm} : RStep (.rNatElim z s .rZero) z
  | natElimSucc {z s m : RTerm} :
      RStep (.rNatElim z s (.rSucc m)) (.rApp (.rApp s m) (.rNatElim z s m))
  | ifCond {c c' t f : RTerm} : RStep c c' → RStep (.rIf c t f) (.rIf c' t f)
  | ifTrue {t f : RTerm} : RStep (.rIf .rTrue t f) t
  | ifFalse {t f : RTerm} : RStep (.rIf .rFalse t f) f
  | succCong {n n' : RTerm} : RStep n n' → RStep (.rSucc n) (.rSucc n')
  | retCong {e e' : RTerm} : RStep e e' → RStep (.rRet e) (.rRet e')
  | bindLeft {m m' k : RTerm} : RStep m m' → RStep (.rBind m k) (.rBind m' k)
  | bindRet {v k : RTerm} : RStep (.rBind (.rRet v) k) (rSubst0 v k)
  | fixUnfold {body : RTerm} : RStep (.rFix body) (rSubst0 (.rFix body) body)

/-- Reflexive-transitive closure of `RStep`. -/
inductive RSteps : RTerm → RTerm → Prop where
  | refl (r : RTerm) : RSteps r r
  | step {r₁ r₂ r₃ : RTerm} : RStep r₁ r₂ → RSteps r₂ r₃ → RSteps r₁ r₃

theorem RSteps.single {r₁ r₂ : RTerm} (h : RStep r₁ r₂) : RSteps r₁ r₂ :=
  RSteps.step h (RSteps.refl r₂)

theorem RSteps.trans {r₁ r₂ r₃ : RTerm} (h₁ : RSteps r₁ r₂) (h₂ : RSteps r₂ r₃) :
    RSteps r₁ r₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact RSteps.step hs (ih h₂)

/-! ### `RTerm` Substitution & Unused-Variable Lemmas -/

theorem rRename_ext {ξ₁ ξ₂ : Nat → Nat} (r : RTerm) (h : ∀ i, ξ₁ i = ξ₂ i) :
    rRename ξ₁ r = rRename ξ₂ r := by
  induction r generalizing ξ₁ ξ₂ with
  | rVar i => exact congrArg RTerm.rVar (h i)
  | rUnit | rZero | rTrue | rFalse => rfl
  | rLam _ ih => exact congrArg RTerm.rLam (ih (liftRen_ext h))
  | rApp _ _ ihf iha => simp [rRename, ihf h, iha h]
  | rPair _ _ iha ihb => simp [rRename, iha h, ihb h]
  | rLetPair _ _ ihs ihb => simp [rRename, ihs h, ihb (liftRen_ext (liftRen_ext h))]
  | rSucc _ ihn => exact congrArg RTerm.rSucc (ihn h)
  | rNatElim _ _ _ ihz ihs ihn => simp [rRename, ihz h, ihs h, ihn h]
  | rIf _ _ _ ihc iht ihf => simp [rRename, ihc h, iht h, ihf h]
  | rRet _ ihe => exact congrArg RTerm.rRet (ihe h)
  | rBind _ _ ihm ihk => simp [rRename, ihm h, ihk (liftRen_ext h)]
  | rFix _ ihb => exact congrArg RTerm.rFix (ihb (liftRen_ext h))

theorem rRename_rename (ξ₁ ξ₂ : Nat → Nat) (r : RTerm) :
    rRename ξ₁ (rRename ξ₂ r) = rRename (fun i => ξ₁ (ξ₂ i)) r := by
  induction r generalizing ξ₁ ξ₂ with
  | rVar _ | rUnit | rZero | rTrue | rFalse => rfl
  | rLam body ih =>
    have hl : ∀ i, liftRen ξ₁ (liftRen ξ₂ i) = liftRen (fun j => ξ₁ (ξ₂ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rRename, ih, rRename_ext body hl]
  | rApp _ _ ihf iha => simp [rRename, ihf, iha]
  | rPair _ _ iha ihb => simp [rRename, iha, ihb]
  | rLetPair _ body ihs ihb =>
    have hl2 : ∀ i, liftRen (liftRen ξ₁) (liftRen (liftRen ξ₂) i) =
        liftRen (liftRen (fun j => ξ₁ (ξ₂ j))) i :=
      fun | 0 => rfl | 1 => rfl | _ + 2 => rfl
    simp [rRename, ihs, ihb, rRename_ext body hl2]
  | rSucc _ ihn => simp [rRename, ihn]
  | rNatElim _ _ _ ihz ihs ihn => simp [rRename, ihz, ihs, ihn]
  | rIf _ _ _ ihc iht ihf => simp [rRename, ihc, iht, ihf]
  | rRet _ ihe => simp [rRename, ihe]
  | rBind _ body ihm ihk =>
    have hl : ∀ i, liftRen ξ₁ (liftRen ξ₂ i) = liftRen (fun j => ξ₁ (ξ₂ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rRename, ihm, ihk, rRename_ext body hl]
  | rFix body ihb =>
    have hl : ∀ i, liftRen ξ₁ (liftRen ξ₂ i) = liftRen (fun j => ξ₁ (ξ₂ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rRename, ihb, rRename_ext body hl]

theorem rLiftSub_ext {σ₁ σ₂ : Nat → RTerm} (h : ∀ i, σ₁ i = σ₂ i) :
    ∀ i, rLiftSub σ₁ i = rLiftSub σ₂ i
  | 0     => rfl
  | i + 1 => congrArg (rRename (· + 1)) (h i)

theorem rPsubst_ext {σ₁ σ₂ : Nat → RTerm} (r : RTerm) (h : ∀ i, σ₁ i = σ₂ i) :
    rPsubst σ₁ r = rPsubst σ₂ r := by
  induction r generalizing σ₁ σ₂ with
  | rVar i => exact h i
  | rUnit | rZero | rTrue | rFalse => rfl
  | rLam _ ih => exact congrArg RTerm.rLam (ih (rLiftSub_ext h))
  | rApp _ _ ihf iha => simp [rPsubst, ihf h, iha h]
  | rPair _ _ iha ihb => simp [rPsubst, iha h, ihb h]
  | rLetPair _ _ ihs ihb => simp [rPsubst, ihs h, ihb (rLiftSub_ext (rLiftSub_ext h))]
  | rSucc _ ihn => exact congrArg RTerm.rSucc (ihn h)
  | rNatElim _ _ _ ihz ihs ihn => simp [rPsubst, ihz h, ihs h, ihn h]
  | rIf _ _ _ ihc iht ihf => simp [rPsubst, ihc h, iht h, ihf h]
  | rRet _ ihe => exact congrArg RTerm.rRet (ihe h)
  | rBind _ _ ihm ihk => simp [rPsubst, ihm h, ihk (rLiftSub_ext h)]
  | rFix _ ihb => exact congrArg RTerm.rFix (ihb (rLiftSub_ext h))

theorem rPsubst_varSub (r : RTerm) : rPsubst rVarSub r = r := by
  have hl : ∀ i, rLiftSub rVarSub i = rVarSub i := fun | 0 => rfl | _ + 1 => rfl
  have hl2 : ∀ i, rLiftSub (rLiftSub rVarSub) i = rVarSub i :=
    fun i => (rLiftSub_ext hl i).trans (hl i)
  induction r with
  | rVar _ | rUnit | rZero | rTrue | rFalse => rfl
  | rLam body ih => simp [rPsubst, rPsubst_ext body hl, ih]
  | rApp _ _ ihf iha => simp [rPsubst, ihf, iha]
  | rPair _ _ iha ihb => simp [rPsubst, iha, ihb]
  | rLetPair _ body ihs ihb => simp [rPsubst, ihs, rPsubst_ext body hl2, ihb]
  | rSucc _ ihn => simp [rPsubst, ihn]
  | rNatElim _ _ _ ihz ihs ihn => simp [rPsubst, ihz, ihs, ihn]
  | rIf _ _ _ ihc iht ihf => simp [rPsubst, ihc, iht, ihf]
  | rRet _ ihe => simp [rPsubst, ihe]
  | rBind _ body ihm ihk => simp [rPsubst, ihm, rPsubst_ext body hl, ihk]
  | rFix body ihb => simp [rPsubst, rPsubst_ext body hl, ihb]

theorem rPsubst_rename (σ : Nat → RTerm) (ξ : Nat → Nat) (r : RTerm) :
    rPsubst σ (rRename ξ r) = rPsubst (fun i => σ (ξ i)) r := by
  induction r generalizing σ ξ with
  | rVar _ | rUnit | rZero | rTrue | rFalse => rfl
  | rLam body ih =>
    have hl : ∀ i, rLiftSub σ (liftRen ξ i) = rLiftSub (fun j => σ (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rRename, rPsubst, ih, rPsubst_ext body hl]
  | rApp _ _ ihf iha => simp [rRename, rPsubst, ihf, iha]
  | rPair _ _ iha ihb => simp [rRename, rPsubst, iha, ihb]
  | rLetPair _ body ihs ihb =>
    have hl2 : ∀ i, rLiftSub (rLiftSub σ) (liftRen (liftRen ξ) i) =
        rLiftSub (rLiftSub (fun j => σ (ξ j))) i :=
      fun | 0 => rfl | 1 => rfl | _ + 2 => rfl
    simp [rRename, rPsubst, ihs, ihb, rPsubst_ext body hl2]
  | rSucc _ ihn => simp [rRename, rPsubst, ihn]
  | rNatElim _ _ _ ihz ihs ihn => simp [rRename, rPsubst, ihz, ihs, ihn]
  | rIf _ _ _ ihc iht ihf => simp [rRename, rPsubst, ihc, iht, ihf]
  | rRet _ ihe => simp [rRename, rPsubst, ihe]
  | rBind _ body ihm ihk =>
    have hl : ∀ i, rLiftSub σ (liftRen ξ i) = rLiftSub (fun j => σ (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rRename, rPsubst, ihm, ihk, rPsubst_ext body hl]
  | rFix body ihb =>
    have hl : ∀ i, rLiftSub σ (liftRen ξ i) = rLiftSub (fun j => σ (ξ j)) i :=
      fun | 0 => rfl | _ + 1 => rfl
    simp [rRename, rPsubst, ihb, rPsubst_ext body hl]

theorem rRename_psubst (ξ : Nat → Nat) (σ : Nat → RTerm) (r : RTerm) :
    rRename ξ (rPsubst σ r) = rPsubst (fun i => rRename ξ (σ i)) r := by
  have hcomm : ∀ (ζ : Nat → Nat) (τ : Nat → RTerm) (i : Nat),
      rRename (liftRen ζ) (rLiftSub τ i) = rLiftSub (fun j => rRename ζ (τ j)) i := by
    intro ζ τ i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [rLiftSub]
      rw [rRename_rename, rRename_rename]
      exact rRename_ext (τ i) (fun _ => rfl)
  induction r generalizing ξ σ with
  | rVar _ | rUnit | rZero | rTrue | rFalse => rfl
  | rLam body ih => simp [rPsubst, rRename, ih, rPsubst_ext body (hcomm ξ σ)]
  | rApp _ _ ihf iha => simp [rPsubst, rRename, ihf, iha]
  | rPair _ _ iha ihb => simp [rPsubst, rRename, iha, ihb]
  | rLetPair _ body ihs ihb =>
    have h2 : ∀ i, rRename (liftRen (liftRen ξ)) (rLiftSub (rLiftSub σ) i) =
        rLiftSub (rLiftSub (fun j => rRename ξ (σ j))) i := fun i =>
      (hcomm (liftRen ξ) (rLiftSub σ) i).trans (rLiftSub_ext (hcomm ξ σ) i)
    simp [rPsubst, rRename, ihs, ihb, rPsubst_ext body h2]
  | rSucc _ ihn => simp [rPsubst, rRename, ihn]
  | rNatElim _ _ _ ihz ihs ihn => simp [rPsubst, rRename, ihz, ihs, ihn]
  | rIf _ _ _ ihc iht ihf => simp [rPsubst, rRename, ihc, iht, ihf]
  | rRet _ ihe => simp [rPsubst, rRename, ihe]
  | rBind _ body ihm ihk => simp [rPsubst, rRename, ihm, ihk, rPsubst_ext body (hcomm ξ σ)]
  | rFix body ihb => simp [rPsubst, rRename, ihb, rPsubst_ext body (hcomm ξ σ)]

theorem rPsubst_psubst (σ₁ σ₂ : Nat → RTerm) (r : RTerm) :
    rPsubst σ₁ (rPsubst σ₂ r) = rPsubst (fun i => rPsubst σ₁ (σ₂ i)) r := by
  have hcomm : ∀ (τ₁ τ₂ : Nat → RTerm) (i : Nat),
      rPsubst (rLiftSub τ₁) (rLiftSub τ₂ i) = rLiftSub (fun j => rPsubst τ₁ (τ₂ j)) i := by
    intro τ₁ τ₂ i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [rLiftSub]
      rw [rPsubst_rename, rRename_psubst]
      exact rPsubst_ext (τ₂ i) (fun _ => rfl)
  induction r generalizing σ₁ σ₂ with
  | rVar _ | rUnit | rZero | rTrue | rFalse => rfl
  | rLam body ih => simp [rPsubst, ih, rPsubst_ext body (hcomm σ₁ σ₂)]
  | rApp _ _ ihf iha => simp [rPsubst, ihf, iha]
  | rPair _ _ iha ihb => simp [rPsubst, iha, ihb]
  | rLetPair _ body ihs ihb =>
    have h2 : ∀ i, rPsubst (rLiftSub (rLiftSub σ₁)) (rLiftSub (rLiftSub σ₂) i) =
        rLiftSub (rLiftSub (fun j => rPsubst σ₁ (σ₂ j))) i := fun i =>
      (hcomm (rLiftSub σ₁) (rLiftSub σ₂) i).trans (rLiftSub_ext (hcomm σ₁ σ₂) i)
    simp [rPsubst, ihs, ihb, rPsubst_ext body h2]
  | rSucc _ ihn => simp [rPsubst, ihn]
  | rNatElim _ _ _ ihz ihs ihn => simp [rPsubst, ihz, ihs, ihn]
  | rIf _ _ _ ihc iht ihf => simp [rPsubst, ihc, iht, ihf]
  | rRet _ ihe => simp [rPsubst, ihe]
  | rBind _ body ihm ihk => simp [rPsubst, ihm, ihk, rPsubst_ext body (hcomm σ₁ σ₂)]
  | rFix body ihb => simp [rPsubst, ihb, rPsubst_ext body (hcomm σ₁ σ₂)]

theorem rPsubst_agree_of_freeIn {σ₁ σ₂ : Nat → RTerm} (r : RTerm)
    (h : ∀ i, rFreeIn i r = true → σ₁ i = σ₂ i) :
    rPsubst σ₁ r = rPsubst σ₂ r := by
  have hlift : ∀ {τ₁ τ₂ : Nat → RTerm} {body : RTerm},
      (∀ i, rFreeIn (i + 1) body = true → τ₁ i = τ₂ i) →
      ∀ j, rFreeIn j body = true → rLiftSub τ₁ j = rLiftSub τ₂ j := by
    intro τ₁ τ₂ body hb j hj
    cases j with
    | zero => rfl
    | succ j => exact congrArg (rRename (· + 1)) (hb j hj)
  induction r generalizing σ₁ σ₂ with
  | rVar i => exact h i (by simp [rFreeIn])
  | rUnit | rZero | rTrue | rFalse => rfl
  | rLam body ih =>
    exact congrArg RTerm.rLam (ih (hlift (fun i hi => h i hi)))
  | rApp f a ihf iha =>
    simp only [rPsubst]
    rw [ihf (fun i hi => h i (by simp [rFreeIn, hi])),
      iha (fun i hi => h i (by simp [rFreeIn, hi]))]
  | rPair a b iha ihb =>
    simp only [rPsubst]
    rw [iha (fun i hi => h i (by simp [rFreeIn, hi])),
      ihb (fun i hi => h i (by simp [rFreeIn, hi]))]
  | rLetPair s body ihs ihb =>
    simp only [rPsubst]
    have hs_eq := ihs (fun i hi => h i (by simp [rFreeIn, hi]))
    have hb_eq := @ihb (rLiftSub (rLiftSub σ₁)) (rLiftSub (rLiftSub σ₂)) (by
      intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          exact congrArg (rRename (· + 1)) (congrArg (rRename (· + 1))
            (h j (by simp [rFreeIn, hj]))))
    rw [hs_eq, hb_eq]
  | rSucc n ihn => exact congrArg RTerm.rSucc (ihn h)
  | rNatElim z s n ihz ihs ihn =>
    simp only [rPsubst]
    rw [ihz (fun i hi => h i (by simp [rFreeIn, hi])),
      ihs (fun i hi => h i (by simp [rFreeIn, hi])),
      ihn (fun i hi => h i (by simp [rFreeIn, hi]))]
  | rIf c t f ihc iht ihf =>
    simp only [rPsubst]
    rw [ihc (fun i hi => h i (by simp [rFreeIn, hi])),
      iht (fun i hi => h i (by simp [rFreeIn, hi])),
      ihf (fun i hi => h i (by simp [rFreeIn, hi]))]
  | rRet e ihe => exact congrArg RTerm.rRet (ihe h)
  | rBind m body ihm ihk =>
    simp only [rPsubst]
    rw [ihm (fun i hi => h i (by simp [rFreeIn, hi])),
      ihk (hlift (fun i hi => h i (by simp [rFreeIn, hi])))]
  | rFix body ihb =>
    exact congrArg RTerm.rFix (ihb (hlift (fun i hi => h i hi)))

theorem rSubst0_unused {r : RTerm} (h0 : rFreeIn 0 r = false) (u₁ u₂ : RTerm) :
    rSubst0 u₁ r = rSubst0 u₂ r := by
  apply rPsubst_agree_of_freeIn
  intro i hi
  cases i with
  | zero => rw [h0] at hi; cases hi
  | succ _ => rfl

theorem rSubst2_unused_fst {r : RTerm} (h1 : rFreeIn 1 r = false) (a₁ a₂ b : RTerm) :
    rSubst2 a₁ b r = rSubst2 a₂ b r := by
  apply rPsubst_agree_of_freeIn
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rw [h1] at hi; cases hi
    | succ _ => rfl

theorem rFreeIn_rRename (ξ : Nat → Nat) (r : RTerm) (k : Nat)
    (hno : ∀ i, rFreeIn i r = true → ξ i ≠ k) :
    rFreeIn k (rRename ξ r) = false := by
  have hlift : ∀ {ζ : Nat → Nat} {body : RTerm} {m : Nat},
      (∀ i, rFreeIn i body = true → liftRen ζ i ≠ m) ↔
      (∀ i, rFreeIn i body = true → liftRen ζ i ≠ m) := fun {_ _ _} => Iff.rfl
  clear hlift
  induction r generalizing ξ k with
  | rVar i =>
    simp only [rRename, rFreeIn]
    by_cases heq : ξ i = k
    · exact absurd heq (hno i (by simp [rFreeIn]))
    · simp [heq]
  | rUnit | rZero | rTrue | rFalse => rfl
  | rLam body ih =>
    apply ih
    intro i hi heq
    cases i with
    | zero => cases heq
    | succ i =>
      simp only [liftRen, Nat.succ.injEq] at heq
      exact hno i hi heq
  | rApp f a ihf iha =>
    simp only [rRename, rFreeIn]
    rw [ihf ξ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      iha ξ k (fun i hi => hno i (by simp [rFreeIn, hi]))]
    rfl
  | rPair a b iha ihb =>
    simp only [rRename, rFreeIn]
    rw [iha ξ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihb ξ k (fun i hi => hno i (by simp [rFreeIn, hi]))]
    rfl
  | rLetPair s body ihs ihb =>
    simp only [rRename, rFreeIn]
    have hs0 := ihs ξ k (fun i hi => hno i (by simp [rFreeIn, hi]))
    have hb0 := ihb (liftRen (liftRen ξ)) (k + 2) (by
      intro i hi heq
      cases i with
      | zero => cases heq
      | succ i =>
        cases i with
        | zero => cases heq
        | succ i =>
          simp only [liftRen, Nat.succ.injEq] at heq
          exact hno i (by simp [rFreeIn, hi]) heq)
    rw [hs0, hb0]; rfl
  | rSucc n ihn => exact ihn ξ k hno
  | rNatElim z s n ihz ihs ihn =>
    simp only [rRename, rFreeIn]
    rw [ihz ξ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihs ξ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihn ξ k (fun i hi => hno i (by simp [rFreeIn, hi]))]
    rfl
  | rIf c t f ihc iht ihf =>
    simp only [rRename, rFreeIn]
    rw [ihc ξ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      iht ξ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihf ξ k (fun i hi => hno i (by simp [rFreeIn, hi]))]
    rfl
  | rRet e ihe => exact ihe ξ k hno
  | rBind m body ihm ihk =>
    simp only [rRename, rFreeIn]
    have hm0 := ihm ξ k (fun i hi => hno i (by simp [rFreeIn, hi]))
    have hk0 := ihk (liftRen ξ) (k + 1) (by
      intro i hi heq
      cases i with
      | zero => cases heq
      | succ i =>
        simp only [liftRen, Nat.succ.injEq] at heq
        exact hno i (by simp [rFreeIn, hi]) heq)
    rw [hm0, hk0]; rfl
  | rFix body ihb =>
    apply ihb
    intro i hi heq
    cases i with
    | zero => cases heq
    | succ i =>
      simp only [liftRen, Nat.succ.injEq] at heq
      exact hno i hi heq

theorem rFreeIn_rPsubst (σ : Nat → RTerm) (r : RTerm) (k : Nat)
    (hno : ∀ i, rFreeIn i r = true → rFreeIn k (σ i) = false) :
    rFreeIn k (rPsubst σ r) = false := by
  have hlift : ∀ (τ : Nat → RTerm) (body : RTerm) (m : Nat),
      (∀ i, rFreeIn (i + 1) body = true → rFreeIn m (τ i) = false) →
      ∀ j, rFreeIn j body = true → rFreeIn (m + 1) (rLiftSub τ j) = false := by
    intro τ body m hb j hj
    cases j with
    | zero => rfl
    | succ j =>
      simp only [rLiftSub]
      apply rFreeIn_rRename
      intro n hn heq
      have hfn := hb j hj
      have hn' : m = n := by omega
      subst hn'
      rw [hfn] at hn
      cases hn
  induction r generalizing σ k with
  | rVar i => exact hno i (by simp [rFreeIn])
  | rUnit | rZero | rTrue | rFalse => rfl
  | rLam body ih => exact ih (rLiftSub σ) (k + 1) (hlift σ body k (fun i hi => hno i hi))
  | rApp f a ihf iha =>
    simp only [rPsubst, rFreeIn]
    rw [ihf σ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      iha σ k (fun i hi => hno i (by simp [rFreeIn, hi]))]
    rfl
  | rPair a b iha ihb =>
    simp only [rPsubst, rFreeIn]
    rw [iha σ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihb σ k (fun i hi => hno i (by simp [rFreeIn, hi]))]
    rfl
  | rLetPair s body ihs ihb =>
    simp only [rPsubst, rFreeIn]
    have hs0 := ihs σ k (fun i hi => hno i (by simp [rFreeIn, hi]))
    have hb0 := ihb (rLiftSub (rLiftSub σ)) (k + 2) (by
      intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          simp only [rLiftSub]
          apply rFreeIn_rRename
          intro n hn heq
          have hn1 : k + 1 = n := by omega
          subst hn1
          have hinner : rFreeIn (k + 1) (rRename (· + 1) (σ j)) = false := by
            apply rFreeIn_rRename
            intro m hm heq2
            have hm1 : k = m := by omega
            subst hm1
            rw [hno j (by simp [rFreeIn, hj])] at hm
            cases hm
          rw [hinner] at hn
          cases hn)
    rw [hs0, hb0]; rfl
  | rSucc n ihn => exact ihn σ k hno
  | rNatElim z s n ihz ihs ihn =>
    simp only [rPsubst, rFreeIn]
    rw [ihz σ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihs σ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihn σ k (fun i hi => hno i (by simp [rFreeIn, hi]))]
    rfl
  | rIf c t f ihc iht ihf =>
    simp only [rPsubst, rFreeIn]
    rw [ihc σ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      iht σ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihf σ k (fun i hi => hno i (by simp [rFreeIn, hi]))]
    rfl
  | rRet e ihe => exact ihe σ k hno
  | rBind m body ihm ihk =>
    simp only [rPsubst, rFreeIn]
    rw [ihm σ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihk (rLiftSub σ) (k + 1) (hlift σ body k (fun i hi => hno i (by simp [rFreeIn, hi])))]
    rfl
  | rFix body ihb => exact ihb (rLiftSub σ) (k + 1) (hlift σ body k (fun i hi => hno i hi))

theorem rFreeIn_rSubst0_unit {r : RTerm} {i : Nat} (h : rFreeIn (i + 1) r = false) :
    rFreeIn i (rSubst0 .rUnit r) = false := by
  apply rFreeIn_rPsubst
  intro j hj
  cases j with
  | zero => rfl
  | succ j =>
    simp only [rConsSub, rVarSub, rFreeIn]
    by_cases heq : j = i
    · subst heq; rw [h] at hj; cases hj
    · simp [heq]

/-! ### Commutation of `erase` with `rename` and `psubst` -/

theorem erase_natLit (n : Nat) : erase (natLit n) = rNat n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natLit, erase, rNat, ih]

theorem erase_rename (ξ : Nat → Nat) (t : Term) :
    erase (rename ξ t) = rRename ξ (erase t) := by
  induction t generalizing ξ with
  | var _ | univ _ | pi _ _ _ | sigma _ _ _ | nat | zeroNat | bool
  | trueB | falseB | eqTy _ _ _ | refl _ | empty | comp _ => rfl
  | lam q _ body _ ihb =>
    cases q with
    | zero =>
      simp only [rename, erase, ihb, rSubst0]
      rw [rPsubst_rename, rRename_psubst]
      exact rPsubst_ext (erase body) (fun | 0 => rfl | _ + 1 => rfl)
    | one | omega => simp [rename, erase, rRename, ihb]
  | app q _ _ ihf iha =>
    cases q <;> simp [rename, erase, rRename, ihf, iha]
  | pair q _ _ _ _ _ _ iha ihb =>
    cases q <;> simp [rename, erase, rRename, iha, ihb]
  | letPair _ _ _ _ _ _ ihs ihb => simp [rename, erase, rRename, ihs, ihb]
  | succNat _ ihn => simp [rename, erase, rRename, ihn]
  | natElim _ _ _ _ _ ihz ihs ihn => simp [rename, erase, rRename, ihz, ihs, ihn]
  | ifDep _ _ _ _ _ ihc iht ihf => simp [rename, erase, rRename, ihc, iht, ihf]
  | ret _ ihe => simp [rename, erase, rRename, ihe]
  | bindComp _ _ _ ihm ihk => simp [rename, erase, rRename, ihm, ihk]
  | fixComp _ _ _ ihb => simp [rename, erase, rRename, ihb]

theorem erase_psubst (σ : Nat → Term) (t : Term) :
    erase (psubst σ t) = rPsubst (fun i => erase (σ i)) (erase t) := by
  have hlift : ∀ (τ : Nat → Term) (i : Nat),
      erase (liftSub τ i) = rLiftSub (fun j => erase (τ j)) i := by
    intro τ i
    cases i with
    | zero => rfl
    | succ i => exact erase_rename (· + 1) (τ i)
  induction t generalizing σ with
  | var _ | univ _ | pi _ _ _ | sigma _ _ _ | nat | zeroNat | bool
  | trueB | falseB | eqTy _ _ _ | refl _ | empty | comp _ => rfl
  | lam q _ body _ ihb =>
    cases q with
    | zero =>
      simp only [psubst, erase, ihb, rSubst0]
      rw [rPsubst_ext (erase body) (hlift σ), rPsubst_psubst, rPsubst_psubst]
      apply rPsubst_ext
      intro i
      cases i with
      | zero => rfl
      | succ i =>
        simp only [rLiftSub, rConsSub]
        rw [rPsubst_rename]
        exact (rPsubst_ext (erase (σ i)) (fun _ => rfl)).trans (rPsubst_varSub (erase (σ i)))
    | one | omega =>
      simp only [psubst, erase, rPsubst, ihb]
      exact congrArg RTerm.rLam (rPsubst_ext (erase body) (hlift σ))
  | app q _ _ ihf iha =>
    cases q <;> simp [psubst, erase, rPsubst, ihf, iha]
  | pair q _ _ _ _ _ _ iha ihb =>
    cases q <;> simp [psubst, erase, rPsubst, iha, ihb]
  | letPair _ _ _ _ body _ ihs ihb =>
    simp only [psubst, erase, rPsubst, ihs, ihb]
    have hl2 : ∀ i, erase (liftSub (liftSub σ) i) =
        rLiftSub (rLiftSub (fun j => erase (σ j))) i :=
      fun i => (hlift (liftSub σ) i).trans (rLiftSub_ext (hlift σ) i)
    exact congrArg (RTerm.rLetPair _) (rPsubst_ext (erase body) hl2)
  | succNat _ ihn => simp [psubst, erase, rPsubst, ihn]
  | natElim _ _ _ _ _ ihz ihs ihn => simp [psubst, erase, rPsubst, ihz, ihs, ihn]
  | ifDep _ _ _ _ _ ihc iht ihf => simp [psubst, erase, rPsubst, ihc, iht, ihf]
  | ret _ ihe => simp [psubst, erase, rPsubst, ihe]
  | bindComp _ _ body ihm ihk =>
    simp only [psubst, erase, rPsubst, ihm, ihk]
    exact congrArg (RTerm.rBind _) (rPsubst_ext (erase body) (hlift σ))
  | fixComp _ body _ ihb =>
    simp only [psubst, erase, rPsubst, ihb]
    exact congrArg RTerm.rFix (rPsubst_ext (erase body) (hlift σ))

theorem erase_subst0 (u t : Term) :
    erase (subst0 u t) = rSubst0 (erase u) (erase t) := by
  simp only [subst0, rSubst0]
  rw [erase_psubst]
  exact rPsubst_ext (erase t) (fun | 0 => rfl | _ + 1 => rfl)

theorem erase_subst2 (a b t : Term) :
    erase (subst2 a b t) = rSubst2 (erase a) (erase b) (erase t) := by
  simp only [subst2, rSubst2]
  rw [erase_psubst]
  exact rPsubst_ext (erase t) (fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)

/-! ### Non-Occurrence of `0`-Graded Variables & Lockstep Erasure Simulation -/

theorem lookupCtx_some_lt {α : Type} {xs : List α} {i : Nat} {v : α}
    (h : lookupCtx xs i = some v) : i < xs.length := by
  induction xs generalizing i with
  | nil => cases h
  | cons _ tl ih =>
    cases i with
    | zero => simp
    | succ i => exact Nat.succ_lt_succ (ih h)

/-- **Zero-Grade Erasure Absence (`erase_unused_of_zero_grade`)**:
In any runtime-typed term `Γ ; γ ⊢^1 t : A`, if variable `i` has grade `0` in `γ`,
then `rVar i` **never** occurs free in `erase t`. -/
theorem erase_unused_of_zero_grade {Γ : Ctx} {γ : Usage} {t A : Term}
    (ht : HasQType Γ γ t A) :
    ∀ i : Nat, lookupGrade γ i = .zero → rFreeIn i (erase t) = false := by
  dsimp only [HasQType] at ht
  generalize hm : Mode.one = m at ht
  induction ht with
  | @var _ Δ idx _ _ hlk _ _ =>
    subst hm
    intro i hi
    have hlt := lookupCtx_some_lt hlk
    simp only [erase, rFreeIn]
    by_cases heq : idx = i
    · subst heq
      rw [lookupGrade_unitVec_self hlt Mode.one.toGrade] at hi
      cases hi
    · simp [heq]
  | univ0 | pi _ _ | sigma _ _ | natTy | zeroNat | boolTy | trueB | falseB
  | emptyTy | eqTy _ _ _ | refl _ _ | compTy _ =>
    intro _ _; rfl
  | @lam _ Δ γ₀ q _ _ body _ _ _ _ hbody _ _ ihb =>
    subst hm
    intro i hi
    cases q with
    | zero =>
      simp only [erase]
      exact rFreeIn_rSubst0_unit (ihb rfl (i + 1) hi)
    | one | omega =>
      exact ihb rfl (i + 1) hi
  | @app _ Δ γ₁ γ₂ q _ _ f a hf ha ihf iha =>
    subst hm
    intro i hi
    have hl : γ₁.length = (scaleVec (Grade.mul Mode.one.toGrade q) γ₂).length := by
      simp [hasQTypeM_length hf, hasQTypeM_length ha]
    rw [lookupGrade_addVec _ _ hl i] at hi
    obtain ⟨hi₁, hi₂⟩ := Grade.add_eq_zero_iff.mp hi
    cases q with
    | zero => exact ihf rfl i hi₁
    | one =>
      simp only [Mode.toGrade, Grade.one_mul, scaleVec_one] at hi₂
      simp only [erase, rFreeIn]
      rw [ihf rfl i hi₁, iha rfl i hi₂]; rfl
    | omega =>
      simp only [Mode.toGrade, Grade.one_mul, lookupGrade_scaleVec] at hi₂
      have hi₂' := Grade.mul_eq_zero_of_ne_zero (by decide) hi₂
      simp only [erase, rFreeIn]
      rw [ihf rfl i hi₁, iha rfl i hi₂']; rfl
  | @pair _ Δ γ₁ γ₂ q _ _ a b _ _ _ _ ha hb _ _ iha ihb =>
    subst hm
    intro i hi
    have hl : (scaleVec (Grade.mul Mode.one.toGrade q) γ₁).length = γ₂.length := by
      simp [hasQTypeM_length ha, hasQTypeM_length hb]
    rw [lookupGrade_addVec _ _ hl i] at hi
    obtain ⟨hi₁, hi₂⟩ := Grade.add_eq_zero_iff.mp hi
    cases q with
    | zero =>
      simp only [erase, rFreeIn]
      rw [ihb rfl i hi₂]; rfl
    | one =>
      simp only [Mode.toGrade, Grade.one_mul, scaleVec_one] at hi₁
      simp only [erase, rFreeIn]
      rw [iha rfl i hi₁, ihb rfl i hi₂]; rfl
    | omega =>
      simp only [Mode.toGrade, Grade.one_mul, lookupGrade_scaleVec] at hi₁
      have hi₁' := Grade.mul_eq_zero_of_ne_zero (by decide) hi₁
      simp only [erase, rFreeIn]
      rw [iha rfl i hi₁', ihb rfl i hi₂]; rfl
  | @letPair _ Δ γ_s γ_b q r _ _ _ scrut body _ _ _ hr _ _ _ hs hbody _ _ _ ihs ihb =>
    subst hm
    intro i hi
    have hl_b : γ_b.length = Δ.length := by
      have := hasQTypeM_length hbody
      simp only [List.length_cons, Nat.succ.injEq] at this
      exact this
    have hl : (scaleVec (Grade.mul Mode.one.toGrade r) γ_s).length = γ_b.length := by
      simp [hasQTypeM_length hs, hl_b]
    rw [lookupGrade_addVec _ _ hl i, lookupGrade_scaleVec] at hi
    obtain ⟨hi_s, hi_b⟩ := Grade.add_eq_zero_iff.mp hi
    have hr_nz : Grade.mul Mode.one.toGrade r ≠ .zero := by
      simpa [Mode.toGrade, Grade.one_mul] using hr
    have hi_s' := Grade.mul_eq_zero_of_ne_zero hr_nz hi_s
    simp only [erase, rFreeIn]
    rw [ihs rfl i hi_s', ihb rfl (i + 2) hi_b]; rfl
  | succNat _ ihn =>
    subst hm; intro i hi; exact ihn rfl i hi
  | @natElim _ Δ γ_z γ_s γ_n _ z s n _ hlen_s _ hz _ hn _ ihz ihs ihn =>
    subst hm
    intro i hi
    have hl1 : γ_z.length = (scaleVec (Grade.mul Mode.one.toGrade .omega) γ_s).length := by
      simp [hasQTypeM_length hz, hlen_s]
    have hl2 : (addVec γ_z (scaleVec (Grade.mul Mode.one.toGrade .omega) γ_s)).length =
        (scaleVec (Grade.mul Mode.one.toGrade .omega) γ_n).length := by
      rw [addVec_length hl1]; simp [hasQTypeM_length hz, hasQTypeM_length hn]
    rw [lookupGrade_addVec _ _ hl2 i, lookupGrade_addVec _ _ hl1 i] at hi
    obtain ⟨hzs, hi_n⟩ := Grade.add_eq_zero_iff.mp hi
    obtain ⟨hi_z, hi_s⟩ := Grade.add_eq_zero_iff.mp hzs
    rw [lookupGrade_scaleVec] at hi_n
    have hi_n' := Grade.mul_eq_zero_of_ne_zero (by decide) hi_n
    simp only [erase, rFreeIn]
    rw [ihz rfl i hi_z, ihs rfl i hi_s, ihn rfl i hi_n']; rfl
  | @ifDep _ Δ γ_c γ_br _ _ _ _ _ _ hc ht _ _ ihc iht ihf =>
    subst hm
    intro i hi
    have hl : γ_c.length = γ_br.length := (hasQTypeM_length hc).trans (hasQTypeM_length ht).symm
    rw [lookupGrade_addVec _ _ hl i] at hi
    obtain ⟨hi_c, hi_br⟩ := Grade.add_eq_zero_iff.mp hi
    simp only [erase, rFreeIn]
    rw [ihc rfl i hi_c, iht rfl i hi_br, ihf rfl i hi_br]; rfl
  | ret _ _ _ ihe =>
    subst hm; intro i hi; exact ihe rfl i hi
  | @bindComp _ Δ γ_m γ_k q _ _ m k _ _ hq _ _ hm_ty hk _ _ ihm ihk =>
    subst hm
    intro i hi
    have hl_k : γ_k.length = Δ.length := by
      have := hasQTypeM_length hk
      simp only [List.length_cons, Nat.succ.injEq] at this
      exact this
    have hl : (scaleVec (Grade.mul Mode.one.toGrade q) γ_m).length = γ_k.length := by
      simp [hasQTypeM_length hm_ty, hl_k]
    rw [lookupGrade_addVec _ _ hl i, lookupGrade_scaleVec] at hi
    obtain ⟨hi_m, hi_k⟩ := Grade.add_eq_zero_iff.mp hi
    have hq_nz : Grade.mul Mode.one.toGrade q ≠ .zero := by
      simpa [Mode.toGrade, Grade.one_mul] using hq
    have hi_m' := Grade.mul_eq_zero_of_ne_zero hq_nz hi_m
    simp only [erase, rFreeIn]
    rw [ihm rfl i hi_m', ihk rfl (i + 1) hi_k]; rfl
  | @fixComp _ _ _ _ _ _ _ _ _ _ ihb =>
    subst hm
    intro i hi
    exact ihb rfl (i + 1) hi
  | subUsage _ hsub ih =>
    intro i hi
    have hle := lookupGrade_subUsage hsub i
    rw [hi] at hle
    exact ih rfl i (Grade.subGrade_zero_inv hle)
  | conv _ _ _ ih _ =>
    intro i hi
    exact ih hm i hi

theorem RSteps.appFun {f f' a : RTerm} (h : RSteps f f') :
    RSteps (.rApp f a) (.rApp f' a) := by
  induction h with
  | refl _ => exact RSteps.refl _
  | step hs _ ih => exact RSteps.step (RStep.appFun hs) ih

theorem RSteps.letPairScrut {s s' body : RTerm} (h : RSteps s s') :
    RSteps (.rLetPair s body) (.rLetPair s' body) := by
  induction h with
  | refl _ => exact RSteps.refl _
  | step hs _ ih => exact RSteps.step (RStep.letPairScrut hs) ih

theorem RSteps.natElimScrut {z s n n' : RTerm} (h : RSteps n n') :
    RSteps (.rNatElim z s n) (.rNatElim z s n') := by
  induction h with
  | refl _ => exact RSteps.refl _
  | step hs _ ih => exact RSteps.step (RStep.natElimScrut hs) ih

theorem RSteps.ifCond {c c' t f : RTerm} (h : RSteps c c') :
    RSteps (.rIf c t f) (.rIf c' t f) := by
  induction h with
  | refl _ => exact RSteps.refl _
  | step hs _ ih => exact RSteps.step (RStep.ifCond hs) ih

theorem RSteps.succCong {n n' : RTerm} (h : RSteps n n') :
    RSteps (.rSucc n) (.rSucc n') := by
  induction h with
  | refl _ => exact RSteps.refl _
  | step hs _ ih => exact RSteps.step (RStep.succCong hs) ih

theorem RSteps.retCong {e e' : RTerm} (h : RSteps e e') :
    RSteps (.rRet e) (.rRet e') := by
  induction h with
  | refl _ => exact RSteps.refl _
  | step hs _ ih => exact RSteps.step (RStep.retCong hs) ih

theorem RSteps.bindLeft {m m' k : RTerm} (h : RSteps m m') :
    RSteps (.rBind m k) (.rBind m' k) := by
  induction h with
  | refl _ => exact RSteps.refl _
  | step hs _ ih => exact RSteps.step (RStep.bindLeft hs) ih

/-- **Single-Step Erasure Simulation (`erase_step_simulation`)**:
Every operational step on a runtime-typed `λ_QComp` term is simulated in zero or one
runtime `RTerm` steps (`0` steps on `0`-graded β-redexes, `1` step on all runtime
β/ι/monadic/`fixComp` redexes). -/
theorem erase_step_simulation {Γ : Ctx} {γ : Usage} {t t' A : Term}
    (ht : HasQType Γ γ t A) (hstep : Step t t') :
    RSteps (erase t) (erase t') := by
  dsimp only [HasQType] at ht
  generalize hm : Mode.one = m at ht
  induction ht generalizing t' with
  | var _ _ => cases hstep
  | univ0 | pi _ _ | lam _ _ _ | sigma _ _ | pair _ _ _ _
  | natTy | zeroNat | boolTy | trueB | falseB | emptyTy
  | eqTy _ _ _ | refl _ _ | compTy _ => cases hstep
  | @app _ Δ γ₁ γ₂ q _ _ f a hf _ ihf _ =>
    subst hm
    cases hstep with
    | appFun hfs =>
      have ih_res := ihf hfs rfl
      cases q with
      | zero => exact ih_res
      | one | omega => exact RSteps.appFun ih_res
    | @appBeta _ A₀ body _ =>
      cases q with
      | zero =>
        obtain ⟨_, _, _, _, _, _, _, hbody, _⟩ := lam_typing_inv hf
        have hunused := erase_unused_of_zero_grade hbody 0 rfl
        simp only [erase]
        rw [erase_subst0, rSubst0_unused hunused .rUnit (erase a)]
        exact RSteps.refl _
      | one | omega =>
        simp only [erase]
        rw [erase_subst0]
        exact RSteps.single RStep.appBeta
  | @letPair _ Δ γ_s γ_b q r _ _ _ scrut body _ _ _ hr _ _ _ _ hbody _ _ _ ihs _ =>
    subst hm
    cases hstep with
    | letPairScrut hss =>
      exact RSteps.letPairScrut (ihs hss rfl)
    | @letPairBeta _ _ _ _ _ a b _ =>
      cases q with
      | zero =>
        simp only [Mode.toGrade, Grade.one_mul, Grade.mul_zero] at hbody
        have hunused1 := erase_unused_of_zero_grade hbody 1 rfl
        simp only [erase]
        rw [erase_subst2, ← rSubst2_unused_fst hunused1 .rUnit (erase a) (erase b)]
        exact RSteps.single RStep.letPairBeta
      | one | omega =>
        simp only [erase]
        rw [erase_subst2]
        exact RSteps.single RStep.letPairBeta
  | succNat _ ihn =>
    subst hm
    cases hstep with
    | succCong hs => exact RSteps.succCong (ihn hs rfl)
  | natElim _ _ _ _ _ _ _ _ ihn =>
    subst hm
    cases hstep with
    | natElimScrut hns => exact RSteps.natElimScrut (ihn hns rfl)
    | natElimZero => exact RSteps.single RStep.natElimZero
    | natElimSucc => exact RSteps.single RStep.natElimSucc
  | ifDep _ _ _ _ _ ihc _ _ =>
    subst hm
    cases hstep with
    | ifCond hcs => exact RSteps.ifCond (ihc hcs rfl)
    | ifTrue => exact RSteps.single RStep.ifTrue
    | ifFalse => exact RSteps.single RStep.ifFalse
  | ret _ _ _ ihe =>
    subst hm
    cases hstep with
    | retCong hes => exact RSteps.retCong (ihe hes rfl)
  | bindComp _ _ _ _ _ _ _ ihm _ =>
    subst hm
    cases hstep with
    | bindLeft hms => exact RSteps.bindLeft (ihm hms rfl)
    | bindRet =>
      simp only [erase]
      rw [erase_subst0]
      exact RSteps.single RStep.bindRet
  | fixComp _ _ _ _ _ =>
    subst hm
    cases hstep with
    | fixUnfold =>
      simp only [erase]
      rw [erase_subst0]
      exact RSteps.single RStep.fixUnfold
  | subUsage _ _ ih => exact ih hstep rfl
  | conv _ _ _ ih _ => exact ih hstep hm

/-- **Multi-Step Erasure Simulation (`erase_simulation`)**:
Composes `erase_step_simulation` with `subject_reduction` across arbitrary reduction
sequences of typed `λ_QComp` programs. -/
theorem erase_simulation {Γ : Ctx} {γ : Usage} {t t' A : Term}
    (ht : HasQType Γ γ t A) (hsteps : Steps t t') :
    RSteps (erase t) (erase t') := by
  induction hsteps with
  | refl _ => exact RSteps.refl _
  | step hs _ ih =>
    exact RSteps.trans (erase_step_simulation ht hs) (ih (subject_reduction ht hs))

/-- **Erasure Soundness for Pure `Nat` Programs (`erasure_soundness`)**:
Every closed `λ_QComp` program `t : Nat` evaluating to `natLit n` evaluates after
erasure to `rNat n`. -/
theorem erasure_soundness {t : Term} {n : Nat}
    (ht : HasQType [] [] t .nat) (hsteps : Steps t (natLit n)) :
    RSteps (erase t) (rNat n) := by
  rw [← erase_natLit n]
  exact erase_simulation ht hsteps

/-- **Erasure Soundness for Partial `Comp Nat` Computations (`erasure_soundness_comp`)**:
Every closed `Comp Nat` computation (including open-recursive `fixComp` loops) halting
at `ret (natLit n)` halts after erasure at `rRet (rNat n)`. -/
theorem erasure_soundness_comp {t : Term} {n : Nat}
    (ht : HasQType [] [] t (.comp .nat)) (hsteps : Steps t (.ret (natLit n))) :
    RSteps (erase t) (.rRet (rNat n)) := by
  have heq : RTerm.rRet (rNat n) = erase (.ret (natLit n)) := by
    simp [erase, erase_natLit]
  rw [heq]
  exact erase_simulation ht hsteps

/-! ## Concrete Closed Witness Exercising Polymorphism, Erasure, & `fixComp` -/

/-- Closed polymorphic linear identity `polyId = λ (X :^0 U₀). λ (x :^1 X). x` applied
to `Nat` and `natLit 7`, erasing directly to `(λ x. x) 7` (with **zero** type-lambda or
type-application overhead!) and evaluating to `7`. -/
def polyIdAppSeven : Term :=
  let polyId := Term.lam .zero (.univ 0) (.lam .one (.var 0) (.var 0))
  .app .one (.app .zero polyId .nat) (natLit 7)

theorem polyIdAppSeven_erases_without_type_abstraction :
    erase polyIdAppSeven = .rApp (.rLam (.rVar 0)) (rNat 7) := rfl

theorem polyIdAppSeven_typed_and_simulated :
    HasQType [] [] polyIdAppSeven .nat ∧
    Steps polyIdAppSeven (natLit 7) ∧
    RSteps (erase polyIdAppSeven) (rNat 7) := by
  have hU0 : HasZeroType [] (.univ 0) (.univ 1) := HasQTypeM.univ0
  have hX : HasZeroType [.univ 0] (.var 0) (.univ 0) :=
    HasQTypeM.var (σ := .zero) (Γ := [.univ 0]) (i := 0) (A₀ := .univ 0) rfl HasQTypeM.univ0
  have hX2 : HasZeroType [.var 0, .univ 0] (.var 1) (.univ 0) :=
    HasQTypeM.var (σ := .zero) (Γ := [.var 0, .univ 0]) (i := 1) (A₀ := .univ 0) rfl HasQTypeM.univ0
  have hx1 : HasQType [.var 0, .univ 0] [.one, .zero] (.var 0) (.var 1) :=
    HasQTypeM.var (σ := .one) (Γ := [.var 0, .univ 0]) (i := 0) (A₀ := .var 0) rfl hX2
  have hinner : HasQType [.univ 0] [.zero] (.lam .one (.var 0) (.var 0))
      (.pi .one (.var 0) (.var 1)) :=
    HasQTypeM.lam hX hX2 hx1
  have hinnerTy : HasZeroType [.univ 0] (.pi .one (.var 0) (.var 1)) (.univ 0) :=
    HasQTypeM.pi hX hX2
  have hpoly : HasQType [] [] (.lam .zero (.univ 0) (.lam .one (.var 0) (.var 0)))
      (.pi .zero (.univ 0) (.pi .one (.var 0) (.var 1))) :=
    HasQTypeM.lam hU0 hinnerTy hinner
  have hNat0 : HasZeroType [] .nat (.univ 0) := HasQTypeM.natTy
  have happ0 : HasQType [] []
      (.app .zero (.lam .zero (.univ 0) (.lam .one (.var 0) (.var 0))) .nat)
      (.pi .one .nat .nat) :=
    HasQTypeM.app hpoly hNat0
  have h7 : HasQType [] [] (natLit 7) .nat := by
    dsimp [natLit]
    repeat apply HasQTypeM.succNat
    exact HasQTypeM.zeroNat
  have hfull : HasQType [] [] polyIdAppSeven .nat :=
    HasQTypeM.app happ0 h7
  have hsteps : Steps polyIdAppSeven (natLit 7) :=
    Steps.step (Step.appFun Step.appBeta)
      (Steps.step Step.appBeta (Steps.refl _))
  exact ⟨hfull, hsteps, erasure_soundness hfull hsteps⟩

end DisplayedSelf.Mixin.Core
