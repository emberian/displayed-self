/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Grades
import DisplayedSelf.Functorial.Dilemma

/-!
# Unified Graded Dependent Syntax & Substitution Algebra (`DisplayedSelf.Core.Syntax`)

This module defines the de Bruijn syntax, Autosubst-style parallel renaming/substitution algebra,
polynomial functor carrier interpretation (`interpPoly`), displayed-algebra predicate lifting
(`allPoly`, `liftAllPoly`), derived polynomial `Bool`/`Nat` encodings over `box polyBool` and
`box polyNat`, and untyped erasure target (`RTerm`, `erase`) for the unified Graded Dependent
Calculus (`λ_GDS`).

By sharing `PolyDesc` directly with `DisplayedSelf.Functorial.Dilemma`, the strictly positive
functorial initial algebras `box P` of `λ_GDS` are indexed by the exact same polynomial codes used
in the cardinality and trie-isomorphism theorems of Part II.
-/

namespace DisplayedSelf.Core

open DisplayedSelf.Core.Grades
open DisplayedSelf.Functorial.Dilemma (PolyDesc polyUnit polyBool polyNat polyListBool polyBinTree)

/-! ## Countable Universe Levels & Core Term Syntax -/

/-- Universe maximum over the countable cumulative hierarchy `U₀ : U₁ : U₂ : ⋯`. -/
def uMax (l₁ l₂ : Nat) : Nat :=
  Nat.max l₁ l₂

/-- Core expressions of unified `λ_GDS` (de Bruijn indexed). -/
inductive Term where
  /-- De Bruijn variable `ix`. -/
  | var (ix : Nat)
  /-- Countable cumulative universe `U_l` (`l : Nat`, with `U_l : U_{l+1}`). -/
  | univ (l : Nat)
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
  /-- Intensional identity type `Eq A x y : U_l`. -/
  | eqTy (A x y : Term)
  /-- Reflexivity proof `refl x : Eq A x x`. -/
  | refl (x : Term)
  /-- Zero-grade identity eliminator `eqElim A C reflCase x y p` (proof `p` erased at grade `0`). -/
  | eqElim (A C reflCase x y p : Term)
  /-- Empty type `Empty : U₀`. -/
  | empty
  /-- Ex falso / empty eliminator `absurd A e`. -/
  | absurd (A e : Term)
  /-- Unit type `Unit : U₀`. -/
  | unitTy
  /-- Canonical unit value `star : Unit`. -/
  | star
  /-- Dependent linear unit eliminator `let () = u in body` with motive `C`. -/
  | unitElim (C u body : Term)
  /-- Disjoint sum / coproduct type `A + B : U_l`. -/
  | sumTy (A B : Term)
  /-- Left sum injection `inl A B a : A + B`. -/
  | inl (A B a : Term)
  /-- Right sum injection `inr A B b : A + B`. -/
  | inr (A B b : Term)
  /-- Dependent sum case analysis `case^r scrut of inl x => l | inr y => b` with motive `C`. -/
  | caseSum (r : Grade) (C A B scrut leftBody rightBody : Term)
  /-- Strictly positive polynomial initial algebra `box P : U₀` (`μ X. F_P(X)`). -/
  | box (P : PolyDesc)
  /-- Initial-algebra constructor `roll P arg : box P`. -/
  | roll (P : PolyDesc) (arg : Term)
  /-- Dependent displayed-algebra induction `indBox P M step scrut : M[scrut]`
  (`scrut` consumed at linear grade `1`). -/
  | indBox (P : PolyDesc) (M step scrut : Term)
  /-- Kopylov–Stump dependent intersection `ι (x : A), B(x)`. -/
  | isect (A B : Term)
  /-- Dependent intersection introduction `[w | p] : ι (x : A), B(x)` (`erase w = erase p`). -/
  | isectIntro (A B w p : Term)
  /-- First (base) projection `m.base : A` from `m : ι (x : A), B(x)`. -/
  | isectBase (m : Term)
  /-- Second (self-fiber) projection `m.fiber : B[m.base]` from `m : ι (x : A), B(x)`. -/
  | isectFiber (m : Term)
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
  | [], _          => none
  | x :: _, 0      => some x
  | _ :: xs, i + 1 => lookupCtx xs i

/-- Syntactic boolean test for whether de Bruijn index `k` occurs free in `t`. -/
def freeIn (k : Nat) : Term → Bool
  | .var i                     => decide (i = k)
  | .univ _                    => false
  | .pi _ A B                  => freeIn k A || freeIn (k + 1) B
  | .lam _ A body              => freeIn k A || freeIn (k + 1) body
  | .app _ f a                 => freeIn k f || freeIn k a
  | .sigma _ A B               => freeIn k A || freeIn (k + 1) B
  | .pair _ A B a b            => freeIn k A || freeIn (k + 1) B || freeIn k a || freeIn k b
  | .letPair _ _ C s body      => freeIn (k + 1) C || freeIn k s || freeIn (k + 2) body
  | .eqTy A x y                => freeIn k A || freeIn k x || freeIn k y
  | .refl x                    => freeIn k x
  | .eqElim A C r x y p        =>
      freeIn k A || freeIn (k + 1) C || freeIn k r || freeIn k x || freeIn k y || freeIn k p
  | .empty | .unitTy | .star   => false
  | .absurd A e                => freeIn k A || freeIn k e
  | .unitElim C u body         => freeIn (k + 1) C || freeIn k u || freeIn k body
  | .sumTy A B                 => freeIn k A || freeIn k B
  | .inl A B a                 => freeIn k A || freeIn k B || freeIn k a
  | .inr A B b                 => freeIn k A || freeIn k B || freeIn k b
  | .caseSum _ C A B s l b     =>
      freeIn (k + 1) C || freeIn k A || freeIn k B || freeIn k s ||
      freeIn (k + 1) l || freeIn (k + 1) b
  | .box _                     => false
  | .roll _ arg                => freeIn k arg
  | .indBox _ M step scrut     => freeIn (k + 1) M || freeIn k step || freeIn k scrut
  | .isect A B                 => freeIn k A || freeIn (k + 1) B
  | .isectIntro A B w p        => freeIn k A || freeIn (k + 1) B || freeIn k w || freeIn k p
  | .isectBase m               => freeIn k m
  | .isectFiber m              => freeIn k m
  | .comp A                    => freeIn k A
  | .ret e                     => freeIn k e
  | .bindComp _ m body         => freeIn k m || freeIn (k + 1) body
  | .fixComp A body            => freeIn k A || freeIn (k + 1) body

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
  | .var i                     => .var (ξ i)
  | .univ l                    => .univ l
  | .pi q A B                  => .pi q (rename ξ A) (rename (liftRen ξ) B)
  | .lam q A body              => .lam q (rename ξ A) (rename (liftRen ξ) body)
  | .app q f a                 => .app q (rename ξ f) (rename ξ a)
  | .sigma q A B               => .sigma q (rename ξ A) (rename (liftRen ξ) B)
  | .pair q A B a b            => .pair q (rename ξ A) (rename (liftRen ξ) B) (rename ξ a) (rename ξ b)
  | .letPair q r C s body      =>
      .letPair q r (rename (liftRen ξ) C) (rename ξ s) (rename (liftRen (liftRen ξ)) body)
  | .eqTy A x y                => .eqTy (rename ξ A) (rename ξ x) (rename ξ y)
  | .refl x                    => .refl (rename ξ x)
  | .eqElim A C r x y p        =>
      .eqElim (rename ξ A) (rename (liftRen ξ) C) (rename ξ r) (rename ξ x) (rename ξ y) (rename ξ p)
  | .empty                     => .empty
  | .absurd A e                => .absurd (rename ξ A) (rename ξ e)
  | .unitTy                    => .unitTy
  | .star                      => .star
  | .unitElim C u body         => .unitElim (rename (liftRen ξ) C) (rename ξ u) (rename ξ body)
  | .sumTy A B                 => .sumTy (rename ξ A) (rename ξ B)
  | .inl A B a                 => .inl (rename ξ A) (rename ξ B) (rename ξ a)
  | .inr A B b                 => .inr (rename ξ A) (rename ξ B) (rename ξ b)
  | .caseSum r C A B s l b     =>
      .caseSum r (rename (liftRen ξ) C) (rename ξ A) (rename ξ B) (rename ξ s)
        (rename (liftRen ξ) l) (rename (liftRen ξ) b)
  | .box P                     => .box P
  | .roll P arg                => .roll P (rename ξ arg)
  | .indBox P M step scrut     =>
      .indBox P (rename (liftRen ξ) M) (rename ξ step) (rename ξ scrut)
  | .isect A B                 => .isect (rename ξ A) (rename (liftRen ξ) B)
  | .isectIntro A B w p        => .isectIntro (rename ξ A) (rename (liftRen ξ) B) (rename ξ w) (rename ξ p)
  | .isectBase m               => .isectBase (rename ξ m)
  | .isectFiber m              => .isectFiber (rename ξ m)
  | .comp A                    => .comp (rename ξ A)
  | .ret e                     => .ret (rename ξ e)
  | .bindComp q m body         => .bindComp q (rename ξ m) (rename (liftRen ξ) body)
  | .fixComp A body            => .fixComp (rename ξ A) (rename (liftRen ξ) body)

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
  | .var i                     => σ i
  | .univ l                    => .univ l
  | .pi q A B                  => .pi q (psubst σ A) (psubst (liftSub σ) B)
  | .lam q A body              => .lam q (psubst σ A) (psubst (liftSub σ) body)
  | .app q f a                 => .app q (psubst σ f) (psubst σ a)
  | .sigma q A B               => .sigma q (psubst σ A) (psubst (liftSub σ) B)
  | .pair q A B a b            => .pair q (psubst σ A) (psubst (liftSub σ) B) (psubst σ a) (psubst σ b)
  | .letPair q r C s body      =>
      .letPair q r (psubst (liftSub σ) C) (psubst σ s) (psubst (liftSub (liftSub σ)) body)
  | .eqTy A x y                => .eqTy (psubst σ A) (psubst σ x) (psubst σ y)
  | .refl x                    => .refl (psubst σ x)
  | .eqElim A C r x y p        =>
      .eqElim (psubst σ A) (psubst (liftSub σ) C) (psubst σ r) (psubst σ x) (psubst σ y) (psubst σ p)
  | .empty                     => .empty
  | .absurd A e                => .absurd (psubst σ A) (psubst σ e)
  | .unitTy                    => .unitTy
  | .star                      => .star
  | .unitElim C u body         => .unitElim (psubst (liftSub σ) C) (psubst σ u) (psubst σ body)
  | .sumTy A B                 => .sumTy (psubst σ A) (psubst σ B)
  | .inl A B a                 => .inl (psubst σ A) (psubst σ B) (psubst σ a)
  | .inr A B b                 => .inr (psubst σ A) (psubst σ B) (psubst σ b)
  | .caseSum r C A B s l b     =>
      .caseSum r (psubst (liftSub σ) C) (psubst σ A) (psubst σ B) (psubst σ s)
        (psubst (liftSub σ) l) (psubst (liftSub σ) b)
  | .box P                     => .box P
  | .roll P arg                => .roll P (psubst σ arg)
  | .indBox P M step scrut     =>
      .indBox P (psubst (liftSub σ) M) (psubst σ step) (psubst σ scrut)
  | .isect A B                 => .isect (psubst σ A) (psubst (liftSub σ) B)
  | .isectIntro A B w p        => .isectIntro (psubst σ A) (psubst (liftSub σ) B) (psubst σ w) (psubst σ p)
  | .isectBase m               => .isectBase (psubst σ m)
  | .isectFiber m              => .isectFiber (psubst σ m)
  | .comp A                    => .comp (psubst σ A)
  | .ret e                     => .ret (psubst σ e)
  | .bindComp q m body         => .bindComp q (psubst σ m) (psubst (liftSub σ) body)
  | .fixComp A body            => .fixComp (psubst σ A) (psubst (liftSub σ) body)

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

/-! ## Polynomial Endofunctor Carrier, Displayed Predicate Lifting, & Motives -/

/-- Interprets a polynomial functor code `P : PolyDesc` applied to carrier type `X`.
Non-dependent linear products `.sigma .one T₁ (rename (· + 1) T₂)` encode `F_{P₁}(X) ⊗^1 F_{P₂}(X)`. -/
def interpPoly : PolyDesc → Term → Term
  | .void,       _ => .empty
  | .unit,       _ => .unitTy
  | .recVar,     X => X
  | .sum P₁ P₂,  X => .sumTy (interpPoly P₁ X) (interpPoly P₂ X)
  | .prod P₁ P₂, X => .sigma .one (interpPoly P₁ X) (rename (· + 1) (interpPoly P₂ X))

/-- Syntactic displayed-algebra predicate lifting `allPoly Q X M v` over `v : interpPoly Q X`,
where `M` is a type family in `X :: Γ`. Zero-graded equality witnesses link each shape branch back
to `v` so dependent induction steps can dispatch linearly on constructors and transport `M` at zero
runtime cost. -/
def allPoly : PolyDesc → (X M v : Term) → Term
  | .void,       _, _, _ => .empty
  | .unit,       _, _, v => .sigma .zero (.eqTy .unitTy .star v) .unitTy
  | .recVar,     _, M, v => subst0 v M
  | .sum Q₁ Q₂,  X, M, v =>
      let A₁ := interpPoly Q₁ X
      let A₂ := interpPoly Q₂ X
      let S  := Term.sumTy A₁ A₂
      let X₂ := rename (· + 2) X
      let M₂ := rename (liftRen (· + 2)) M
      .sumTy
        (.sigma .zero A₁
          (.sigma .zero
            (.eqTy (rename (· + 1) S)
              (.inl (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0))
              (rename (· + 1) v))
            (allPoly Q₁ X₂ M₂ (.var 1))))
        (.sigma .zero A₂
          (.sigma .zero
            (.eqTy (rename (· + 1) S)
              (.inr (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0))
              (rename (· + 1) v))
            (allPoly Q₂ X₂ M₂ (.var 1))))
  | .prod Q₁ Q₂, X, M, v =>
      let A₁ := interpPoly Q₁ X
      let A₂ := interpPoly Q₂ X
      let Pr := Term.sigma .one A₁ (rename (· + 1) A₂)
      let X₃ := rename (· + 3) X
      let M₃ := rename (liftRen (· + 3)) M
      .sigma .zero A₁
        (.sigma .zero (rename (· + 1) A₂)
          (.sigma .zero
            (.eqTy (rename (· + 2) Pr)
              (.pair .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) (rename (· + 1) A₂))
                (.var 1) (.var 0))
              (rename (· + 2) v))
            (.sigma .one
              (allPoly Q₁ X₃ M₃ (.var 2))
              (rename (· + 1) (allPoly Q₂ X₃ M₃ (.var 1))))))

/-- Dependent lifting action `liftAllPoly Q X M f v : allPoly Q X M v` applying a dependent
section `f : Π (x :^1 X), M` across all recursive positions of `v : interpPoly Q X` linearly. -/
def liftAllPoly : PolyDesc → (X M f v : Term) → Term
  | .void,       _, _, _, v => v
  | .unit,       X, M, _, v =>
      .unitElim
        (allPoly .unit (rename (· + 1) X) (rename (liftRen (· + 1)) M) (.var 0))
        v
        (.pair .zero (.eqTy .unitTy .star .star) .unitTy (.refl .star) .star)
  | .recVar,     _, _, f, v => .app .one f v
  | .sum Q₁ Q₂,  X, M, f, v =>
      let A₁  := interpPoly Q₁ X
      let A₂  := interpPoly Q₂ X
      let X₁  := rename (· + 1) X
      let M₁  := rename (liftRen (· + 1)) M
      let A₁₁ := interpPoly Q₁ X₁
      let A₂₁ := interpPoly Q₂ X₁
      let S₁  := Term.sumTy A₁₁ A₂₁
      let vL  := Term.inl A₁₁ A₂₁ (.var 0)
      let vR  := Term.inr A₁₁ A₂₁ (.var 0)
      let L_cod (tgt : Term) :=
        Term.sigma .zero
          (.eqTy (rename (· + 1) S₁)
            (.inl (rename (· + 1) A₁₁) (rename (· + 1) A₂₁) (.var 0))
            (rename (· + 1) tgt))
          (allPoly Q₁ (rename (· + 2) X₁) (rename (liftRen (· + 2)) M₁) (.var 1))
      let R_cod (tgt : Term) :=
        Term.sigma .zero
          (.eqTy (rename (· + 1) S₁)
            (.inr (rename (· + 1) A₁₁) (rename (· + 1) A₂₁) (.var 0))
            (rename (· + 1) tgt))
          (allPoly Q₂ (rename (· + 2) X₁) (rename (liftRen (· + 2)) M₁) (.var 1))
      .caseSum .one
        (allPoly (.sum Q₁ Q₂) X₁ M₁ (.var 0)) A₁ A₂ v
        (.inl (.sigma .zero A₁₁ (L_cod vL)) (.sigma .zero A₂₁ (R_cod vL))
          (.pair .zero A₁₁ (L_cod vL) (.var 0)
            (.pair .zero (.eqTy S₁ vL vL)
              (allPoly Q₁ (rename (· + 1) X₁) (rename (liftRen (· + 1)) M₁) (.var 1))
              (.refl vL)
              (liftAllPoly Q₁ X₁ M₁ (rename (· + 1) f) (.var 0)))))
        (.inr (.sigma .zero A₁₁ (L_cod vR)) (.sigma .zero A₂₁ (R_cod vR))
          (.pair .zero A₂₁ (R_cod vR) (.var 0)
            (.pair .zero (.eqTy S₁ vR vR)
              (allPoly Q₂ (rename (· + 1) X₁) (rename (liftRen (· + 1)) M₁) (.var 1))
              (.refl vR)
              (liftAllPoly Q₂ X₁ M₁ (rename (· + 1) f) (.var 0)))))
  | .prod Q₁ Q₂, X, M, f, v =>
      let X₁  := rename (· + 1) X
      let M₁  := rename (liftRen (· + 1)) M
      let X₂  := rename (· + 2) X
      let M₂  := rename (liftRen (· + 2)) M
      let A₁₂ := interpPoly Q₁ X₂
      let A₂₂ := interpPoly Q₂ X₂
      let Pr₂ := Term.sigma .one A₁₂ (rename (· + 1) A₂₂)
      let vP  := Term.pair .one A₁₂ (rename (· + 1) A₂₂) (.var 1) (.var 0)
      let Cod1 :=
        Term.sigma .zero (rename (· + 1) A₂₂)
          (.sigma .zero
            (.eqTy (rename (· + 2) Pr₂)
              (.pair .one (rename (· + 2) A₁₂) (rename (liftRen (· + 2)) (rename (· + 1) A₂₂))
                (.var 1) (.var 0))
              (rename (· + 2) vP))
            (.sigma .one
              (allPoly Q₁ (rename (· + 3) X₂) (rename (liftRen (· + 3)) M₂) (.var 2))
              (rename (· + 1) (allPoly Q₂ (rename (· + 3) X₂) (rename (liftRen (· + 3)) M₂) (.var 1)))))
      let Cod2 :=
        Term.sigma .zero
          (.eqTy (rename (· + 1) Pr₂)
            (.pair .one (rename (· + 1) A₁₂) (rename (liftRen (· + 1)) (rename (· + 1) A₂₂))
              (.var 2) (.var 0))
            (rename (· + 1) vP))
          (.sigma .one
            (allPoly Q₁ (rename (· + 2) X₂) (rename (liftRen (· + 2)) M₂) (.var 3))
            (rename (· + 1) (allPoly Q₂ (rename (· + 2) X₂) (rename (liftRen (· + 2)) M₂) (.var 1))))
      let Cod3 :=
        Term.sigma .one
          (allPoly Q₁ (rename (· + 1) X₂) (rename (liftRen (· + 1)) M₂) (.var 2))
          (rename (· + 1) (allPoly Q₂ (rename (· + 1) X₂) (rename (liftRen (· + 1)) M₂) (.var 1)))
      .letPair .one .one
        (allPoly (.prod Q₁ Q₂) X₁ M₁ (.var 0)) v
        (.pair .zero A₁₂ Cod1 (.var 1)
          (.pair .zero A₂₂ Cod2 (.var 0)
            (.pair .zero (.eqTy Pr₂ vP vP) Cod3 (.refl vP)
              (.pair .one
                (allPoly Q₁ X₂ M₂ (.var 1))
                (rename (· + 1) (allPoly Q₂ X₂ M₂ (.var 0)))
                (liftAllPoly Q₁ X₂ M₂ (rename (· + 2) f) (.var 1))
                (liftAllPoly Q₂ X₂ M₂ (rename (· + 2) f) (.var 0))))))

/-- Displayed-algebra induction step type for `indBox P M`:
`Π (v :^0 interpPoly P (box P)), Π (ih :^1 allPoly P (box P) M↑ v), M[roll P v]`. -/
def indBoxStepTy (P : PolyDesc) (M : Term) : Term :=
  .pi .zero (interpPoly P (.box P))
    (.pi .one (allPoly P (.box P) (rename (liftRen (· + 1)) M) (.var 0))
      (subst0 (.roll P (.var 1)) (rename (liftRen (· + 2)) M)))

/-- Motive of `letPair` specialized to `pair q A B (var 1) (var 0)` in `B :: A :: Γ`. -/
def pairMotive (q : Grade) (A B C : Term) : Term :=
  let p := Term.pair q (rename (· + 2) A) (rename (liftRen (· + 2)) B) (.var 1) (.var 0)
  psubst (consSub p (fun j => .var (j + 2))) C

/-- Motive of `caseSum` left branch specialized to `inl A B (var 0)` in `A :: Γ`. -/
def inlMotive (A B C : Term) : Term :=
  psubst (consSub (.inl (rename (· + 1) A) (rename (· + 1) B) (.var 0)) (fun j => .var (j + 1))) C

/-- Motive of `caseSum` right branch specialized to `inr A B (var 0)` in `B :: Γ`. -/
def inrMotive (A B C : Term) : Term :=
  psubst (consSub (.inr (rename (· + 1) A) (rename (· + 1) B) (.var 0)) (fun j => .var (j + 1))) C

/-! ## Derived Polynomial `Bool` & `Nat` Encodings over `box polyBool` and `box polyNat` -/

/-- Booleans defined as the strictly positive polynomial initial algebra `box polyBool` (`Unit + Unit`). -/
abbrev boolTy : Term := .box polyBool

/-- Canonical boolean `true : boolTy`. -/
def trueB : Term := .roll polyBool (.inl .unitTy .unitTy .star)

/-- Canonical boolean `false : boolTy`. -/
def falseB : Term := .roll polyBool (.inr .unitTy .unitTy .star)

/-- Natural numbers defined as the strictly positive polynomial initial algebra `box polyNat`
(`μ X. Unit + X`). -/
abbrev natTy : Term := .box polyNat

/-- Canonical zero `0 : natTy`. -/
def zeroNat : Term := .roll polyNat (.inl .unitTy natTy .star)

/-- Canonical successor `succ n : natTy`. -/
def succNat (n : Term) : Term := .roll polyNat (.inr .unitTy natTy n)

/-- Encodes a meta-level `Nat` literal as iterated `succNat` over `zeroNat` in `box polyNat`. -/
def natLit : Nat → Term
  | 0     => zeroNat
  | n + 1 => succNat (natLit n)

/-! ## Extensionality & Composition Laws for `rename` and `psubst` -/

theorem liftRen_ext {ξ₁ ξ₂ : Nat → Nat} (h : ∀ i, ξ₁ i = ξ₂ i) :
    ∀ i, liftRen ξ₁ i = liftRen ξ₂ i
  | 0     => rfl
  | i + 1 => congrArg (· + 1) (h i)

@[simp] theorem liftRen_id : liftRen (fun i => i) = fun i => i :=
  funext fun | 0 => rfl | _ + 1 => rfl

theorem liftRen_comp (ξ₁ ξ₂ : Nat → Nat) :
    (fun i => liftRen ξ₁ (liftRen ξ₂ i)) = liftRen (fun i => ξ₁ (ξ₂ i)) :=
  funext fun | 0 => rfl | _ + 1 => rfl

theorem rename_ext {ξ₁ ξ₂ : Nat → Nat} (t : Term) (h : ∀ i, ξ₁ i = ξ₂ i) :
    rename ξ₁ t = rename ξ₂ t := by
  have hfun : ξ₁ = ξ₂ := funext h
  rw [hfun]

@[simp] theorem rename_id (t : Term) : rename (fun i => i) t = t := by
  induction t <;> simp [rename, *]

theorem rename_rename (ξ₁ ξ₂ : Nat → Nat) (t : Term) :
    rename ξ₁ (rename ξ₂ t) = rename (fun i => ξ₁ (ξ₂ i)) t := by
  induction t generalizing ξ₁ ξ₂ <;> simp [rename, ← liftRen_comp, *]

theorem liftSub_ext {σ₁ σ₂ : Nat → Term} (h : ∀ i, σ₁ i = σ₂ i) :
    ∀ i, liftSub σ₁ i = liftSub σ₂ i
  | 0     => rfl
  | i + 1 => congrArg (rename (· + 1)) (h i)

@[simp] theorem liftSub_varSub : liftSub varSub = varSub :=
  funext fun | 0 => rfl | _ + 1 => rfl

theorem psubst_ext {σ₁ σ₂ : Nat → Term} (t : Term) (h : ∀ i, σ₁ i = σ₂ i) :
    psubst σ₁ t = psubst σ₂ t := by
  have hfun : σ₁ = σ₂ := funext h
  rw [hfun]

@[simp] theorem psubst_varSub (t : Term) : psubst varSub t = t := by
  induction t <;> simp [psubst, varSub, *]

theorem liftSub_comp_liftRen (σ : Nat → Term) (ξ : Nat → Nat) :
    (fun i => liftSub σ (liftRen ξ i)) = liftSub (fun i => σ (ξ i)) :=
  funext fun | 0 => rfl | _ + 1 => rfl

theorem psubst_rename (σ : Nat → Term) (ξ : Nat → Nat) (t : Term) :
    psubst σ (rename ξ t) = psubst (fun i => σ (ξ i)) t := by
  induction t generalizing σ ξ <;> simp [rename, psubst, ← liftSub_comp_liftRen, *]

theorem rename_comp_liftSub (ξ : Nat → Nat) (σ : Nat → Term) :
    (fun i => rename (liftRen ξ) (liftSub σ i)) = liftSub (fun i => rename ξ (σ i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [liftSub]
    rw [rename_rename, rename_rename]
    rfl

theorem rename_psubst (ξ : Nat → Nat) (σ : Nat → Term) (t : Term) :
    rename ξ (psubst σ t) = psubst (fun i => rename ξ (σ i)) t := by
  induction t generalizing ξ σ <;> simp [rename, psubst, ← rename_comp_liftSub, *]

theorem psubst_comp_liftSub (σ₁ σ₂ : Nat → Term) :
    (fun i => psubst (liftSub σ₁) (liftSub σ₂ i)) = liftSub (fun i => psubst σ₁ (σ₂ i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [liftSub]
    rw [psubst_rename, rename_psubst]
    rfl

theorem psubst_psubst (σ₁ σ₂ : Nat → Term) (t : Term) :
    psubst σ₁ (psubst σ₂ t) = psubst (fun i => psubst σ₁ (σ₂ i)) t := by
  induction t generalizing σ₁ σ₂ <;> simp [psubst, ← psubst_comp_liftSub, *]

theorem liftSub_of_ren (ξ : Nat → Nat) :
    liftSub (fun i => .var (ξ i)) = fun i => .var (liftRen ξ i) :=
  funext fun | 0 => rfl | _ + 1 => rfl

theorem rename_eq_psubst (ξ : Nat → Nat) (t : Term) :
    rename ξ t = psubst (fun i => .var (ξ i)) t := by
  induction t generalizing ξ <;> simp [rename, psubst, liftSub_of_ren, *]

/-! ## Scoping Predicates & Substitution Locality -/

/-- Decidable check that all free de Bruijn indices in `t` are strictly below `n`. -/
def scopedBelow (n : Nat) : Term → Bool
  | .var i                    => decide (i < n)
  | .univ _                   => true
  | .pi _ A B                 => scopedBelow n A && scopedBelow (n + 1) B
  | .lam _ A body             => scopedBelow n A && scopedBelow (n + 1) body
  | .app _ f a                => scopedBelow n f && scopedBelow n a
  | .sigma _ A B              => scopedBelow n A && scopedBelow (n + 1) B
  | .pair _ A B a b           =>
      scopedBelow n A && scopedBelow (n + 1) B && scopedBelow n a && scopedBelow n b
  | .letPair _ _ C s body     =>
      scopedBelow (n + 1) C && scopedBelow n s && scopedBelow (n + 2) body
  | .eqTy A x y               => scopedBelow n A && scopedBelow n x && scopedBelow n y
  | .refl x                   => scopedBelow n x
  | .eqElim A C r x y p       =>
      scopedBelow n A && scopedBelow (n + 1) C && scopedBelow n r &&
      scopedBelow n x && scopedBelow n y && scopedBelow n p
  | .empty | .unitTy | .star  => true
  | .absurd A e               => scopedBelow n A && scopedBelow n e
  | .unitElim C u body        => scopedBelow (n + 1) C && scopedBelow n u && scopedBelow n body
  | .sumTy A B                => scopedBelow n A && scopedBelow n B
  | .inl A B a                => scopedBelow n A && scopedBelow n B && scopedBelow n a
  | .inr A B b                => scopedBelow n A && scopedBelow n B && scopedBelow n b
  | .caseSum _ C A B s l b    =>
      scopedBelow (n + 1) C && scopedBelow n A && scopedBelow n B &&
      scopedBelow n s && scopedBelow (n + 1) l && scopedBelow (n + 1) b
  | .box _                    => true
  | .roll _ arg               => scopedBelow n arg
  | .indBox _ M step scrut    => scopedBelow (n + 1) M && scopedBelow n step && scopedBelow n scrut
  | .isect A B                => scopedBelow n A && scopedBelow (n + 1) B
  | .isectIntro A B w p       =>
      scopedBelow n A && scopedBelow (n + 1) B && scopedBelow n w && scopedBelow n p
  | .isectBase m              => scopedBelow n m
  | .isectFiber m             => scopedBelow n m
  | .comp A                   => scopedBelow n A
  | .ret e                    => scopedBelow n e
  | .bindComp _ m body        => scopedBelow n m && scopedBelow (n + 1) body
  | .fixComp A body           => scopedBelow n A && scopedBelow (n + 1) body

/-- Proof-automation macro decomposing boolean `&&`/`||` scoping and
free-variable trees into atomic branch hypotheses. -/
macro "split_bool_hyps" h_and:ident h_or:ident : tactic =>
  `(tactic| (
    simp only [scopedBelow, freeIn, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, Bool.false_eq_true] at *
    try contradiction
    try rcases $h_and:ident with ⟨$h_and:ident, h_b1⟩
    try rcases $h_and:ident with ⟨$h_and:ident, h_b2⟩
    try rcases $h_and:ident with ⟨$h_and:ident, h_b3⟩
    try rcases $h_and:ident with ⟨$h_and:ident, h_b4⟩
    try rcases $h_and:ident with ⟨$h_and:ident, h_b5⟩
    repeat rcases $h_or:ident with $h_or:ident | $h_or:ident))

/-- Term macro routing subterm free-variable witnesses into parent `freeIn` trees. -/
macro "freeIn_sub" h:ident : term =>
  `(fun i hf => $h i (by simp [freeIn, hf]))

theorem lt_of_freeIn_of_scopedBelow {n i : Nat} {t : Term}
    (hsc : scopedBelow n t = true) (hfree : freeIn i t = true) : i < n := by
  induction t generalizing n i with
  | var _ =>
    simp only [scopedBelow, freeIn, decide_eq_true_eq] at hsc hfree
    subst hfree
    exact hsc
  | univ _ | empty | unitTy | star | box _ =>
    split_bool_hyps hsc hfree
  | refl _ ihm | roll _ _ ihm | isectBase _ ihm | isectFiber _ ihm
  | comp _ ihm | ret _ ihm =>
    exact ihm hsc hfree
  | app _ _ _ ih1 ih2 | absurd _ _ ih1 ih2 | sumTy _ _ ih1 ih2 =>
    split_bool_hyps hsc hfree
    · exact ih1 ‹_› hfree
    · exact ih2 ‹_› hfree
  | pi _ _ _ ihA ihB | lam _ _ _ ihA ihB | sigma _ _ _ ihA ihB | isect _ _ ihA ihB
  | bindComp _ _ _ ihA ihB | fixComp _ _ ihA ihB =>
    split_bool_hyps hsc hfree
    · exact ihA ‹_› hfree
    · exact Nat.lt_of_succ_lt_succ (ihB ‹_› hfree)
  | eqTy _ _ _ ih1 ih2 ih3 | inl _ _ _ ih1 ih2 ih3 | inr _ _ _ ih1 ih2 ih3 =>
    split_bool_hyps hsc hfree
    · exact ih1 ‹_› hfree
    · exact ih2 ‹_› hfree
    · exact ih3 ‹_› hfree
  | unitElim _ _ _ ihC ihu ihb | indBox _ _ _ _ ihC ihu ihb =>
    split_bool_hyps hsc hfree
    · exact Nat.lt_of_succ_lt_succ (ihC ‹_› hfree)
    · exact ihu ‹_› hfree
    · exact ihb ‹_› hfree
  | letPair _ _ _ _ _ ihC ihs ihb =>
    split_bool_hyps hsc hfree
    · exact Nat.lt_of_succ_lt_succ (ihC ‹_› hfree)
    · exact ihs ‹_› hfree
    · exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (ihb ‹_› hfree))
  | pair _ _ _ _ _ ihA ihB iha ihb | isectIntro _ _ _ _ ihA ihB iha ihb =>
    split_bool_hyps hsc hfree
    · exact ihA ‹_› hfree
    · exact Nat.lt_of_succ_lt_succ (ihB ‹_› hfree)
    · exact iha ‹_› hfree
    · exact ihb ‹_› hfree
  | eqElim _ _ _ _ _ _ ihA ihC ihr ihx ihy ihp =>
    split_bool_hyps hsc hfree
    · exact ihA ‹_› hfree
    · exact Nat.lt_of_succ_lt_succ (ihC ‹_› hfree)
    · exact ihr ‹_› hfree
    · exact ihx ‹_› hfree
    · exact ihy ‹_› hfree
    · exact ihp ‹_› hfree
  | caseSum _ _ _ _ _ _ _ ihC ihA ihB ihs ihl ihb =>
    split_bool_hyps hsc hfree
    · exact Nat.lt_of_succ_lt_succ (ihC ‹_› hfree)
    · exact ihA ‹_› hfree
    · exact ihB ‹_› hfree
    · exact ihs ‹_› hfree
    · exact Nat.lt_of_succ_lt_succ (ihl ‹_› hfree)
    · exact Nat.lt_of_succ_lt_succ (ihb ‹_› hfree)

/-- Parallel substitution depends only on indices occurring free in `t`. -/
theorem psubst_agree_of_freeIn {σ₁ σ₂ : Nat → Term} (t : Term)
    (h : ∀ i, freeIn i t = true → σ₁ i = σ₂ i) :
    psubst σ₁ t = psubst σ₂ t := by
  have hlift : ∀ {d : Nat} {τ₁ τ₂ : Nat → Term} {body : Term},
      (∀ i, freeIn (i + (d + 1)) body = true → τ₁ i = τ₂ i) →
      ∀ i, freeIn (i + d) body = true → liftSub τ₁ i = liftSub τ₂ i := by
    intro d τ₁ τ₂ _ hbody i hfi
    cases i with
    | zero => rfl
    | succ j =>
      exact congrArg (rename (· + 1))
        (hbody j (by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hfi))
  induction t generalizing σ₁ σ₂ with
  | var i => exact h i (by simp [freeIn])
  | univ _ | empty | unitTy | star | box _ => rfl
  | refl _ ihm | roll _ _ ihm | isectBase _ ihm | isectFiber _ ihm
  | comp _ ihm | ret _ ihm =>
    simp [psubst, ihm h]
  | app _ _ _ ih1 ih2 | absurd _ _ ih1 ih2 | sumTy _ _ ih1 ih2 =>
    simp [psubst, ih1 (freeIn_sub h), ih2 (freeIn_sub h)]
  | pi _ _ _ ihA ihB | lam _ _ _ ihA ihB | sigma _ _ _ ihA ihB | isect _ _ ihA ihB
  | bindComp _ _ _ ihA ihB | fixComp _ _ ihA ihB =>
    simp [psubst, ihA (freeIn_sub h), ihB (hlift (d := 0) (freeIn_sub h))]
  | eqTy _ _ _ ih1 ih2 ih3 | inl _ _ _ ih1 ih2 ih3 | inr _ _ _ ih1 ih2 ih3 =>
    simp [psubst, ih1 (freeIn_sub h), ih2 (freeIn_sub h), ih3 (freeIn_sub h)]
  | unitElim _ _ _ ihC ihu ihb | indBox _ _ _ _ ihC ihu ihb =>
    simp [psubst, ihC (hlift (d := 0) (freeIn_sub h)), ihu (freeIn_sub h), ihb (freeIn_sub h)]
  | letPair _ _ _ _ _ ihC ihs ihb =>
    simp [psubst, ihC (hlift (d := 0) (freeIn_sub h)), ihs (freeIn_sub h),
      ihb (hlift (d := 0) (hlift (d := 1) (freeIn_sub h)))]
  | pair _ _ _ _ _ ihA ihB iha ihb | isectIntro _ _ _ _ ihA ihB iha ihb =>
    simp [psubst, ihA (freeIn_sub h), ihB (hlift (d := 0) (freeIn_sub h)),
      iha (freeIn_sub h), ihb (freeIn_sub h)]
  | eqElim _ _ _ _ _ _ ihA ihC ihr ihx ihy ihp =>
    simp [psubst, ihA (freeIn_sub h), ihC (hlift (d := 0) (freeIn_sub h)),
      ihr (freeIn_sub h), ihx (freeIn_sub h), ihy (freeIn_sub h), ihp (freeIn_sub h)]
  | caseSum _ _ _ _ _ _ _ ihC ihA ihB ihs ihl ihb =>
    simp [psubst, ihC (hlift (d := 0) (freeIn_sub h)), ihA (freeIn_sub h),
      ihB (freeIn_sub h), ihs (freeIn_sub h),
      ihl (hlift (d := 0) (freeIn_sub h)), ihb (hlift (d := 0) (freeIn_sub h))]

/-- Closed terms (`scopedBelow 0 t = true`) are invariant under any substitution. -/
theorem psubst_closed (σ : Nat → Term) {t : Term}
    (hc : scopedBelow 0 t = true) : psubst σ t = t := by
  apply (psubst_agree_of_freeIn t (fun i hf => ?_)).trans (psubst_varSub t)
  exact absurd (lt_of_freeIn_of_scopedBelow hc hf) (Nat.not_lt_zero i)

/-- Closed terms (`scopedBelow 0 t = true`) are invariant under any variable renaming. -/
theorem rename_closed (ξ : Nat → Nat) {t : Term}
    (hc : scopedBelow 0 t = true) : rename ξ t = t := by
  rw [rename_eq_psubst]
  exact psubst_closed _ hc

@[simp] theorem scopedBelow_trueB (m : Nat) : scopedBelow m trueB = true := rfl
@[simp] theorem scopedBelow_falseB (m : Nat) : scopedBelow m falseB = true := rfl
@[simp] theorem scopedBelow_zeroNat (m : Nat) : scopedBelow m zeroNat = true := rfl

@[simp] theorem scopedBelow_natLit (m n : Nat) : scopedBelow m (natLit n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

@[simp] theorem freeIn_natLit (k n : Nat) : freeIn k (natLit n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

@[simp] theorem psubst_trueB (σ : Nat → Term) : psubst σ trueB = trueB := rfl
@[simp] theorem rename_trueB (ξ : Nat → Nat) : rename ξ trueB = trueB := rfl
@[simp] theorem psubst_falseB (σ : Nat → Term) : psubst σ falseB = falseB := rfl
@[simp] theorem rename_falseB (ξ : Nat → Nat) : rename ξ falseB = falseB := rfl
@[simp] theorem psubst_zeroNat (σ : Nat → Term) : psubst σ zeroNat = zeroNat := rfl
@[simp] theorem rename_zeroNat (ξ : Nat → Nat) : rename ξ zeroNat = zeroNat := rfl

@[simp] theorem psubst_succNat (σ : Nat → Term) (n : Term) :
    psubst σ (succNat n) = succNat (psubst σ n) := rfl

@[simp] theorem rename_succNat (ξ : Nat → Nat) (n : Term) :
    rename ξ (succNat n) = succNat (rename ξ n) := rfl

@[simp] theorem psubst_natLit (σ : Nat → Term) (n : Nat) :
    psubst σ (natLit n) = natLit n :=
  psubst_closed σ (scopedBelow_natLit 0 n)

@[simp] theorem rename_natLit (ξ : Nat → Nat) (n : Nat) :
    rename ξ (natLit n) = natLit n :=
  rename_closed ξ (scopedBelow_natLit 0 n)

@[simp] theorem consSub_zero (u : Term) (σ : Nat → Term) : consSub u σ 0 = u := rfl

@[simp] theorem consSub_succ (u : Term) (σ : Nat → Term) (i : Nat) :
    consSub u σ (i + 1) = σ i := rfl

@[simp] theorem varSub_apply (i : Nat) : varSub i = .var i := rfl

/-! ## Custom Tactic & Commutation Lemmas for Binder Substitutions -/

/-- Discharges Autosubst commutation goals by normalizing nested `psubst`/`rename` compositions
and applying pointwise substitution extensionality. -/
macro "subst_comm" idx:ident : tactic =>
  `(tactic| (
    simp only [subst0, subst2, shiftAt, substAt, pairMotive, inlMotive, inrMotive]
    repeat first
      | rw [psubst_psubst]
      | rw [psubst_rename]
      | rw [rename_psubst]
      | rw [rename_rename]
    apply psubst_ext
    intro $idx:ident))

theorem subst0_rename_one (u t : Term) :
    subst0 u (rename (· + 1) t) = t := by
  simp only [subst0]
  rw [psubst_rename]
  exact (psubst_ext t (fun _ => rfl)).trans (psubst_varSub t)

theorem rename_subst0_comm (ξ : Nat → Nat) (u t : Term) :
    rename ξ (subst0 u t) = subst0 (rename ξ u) (rename (liftRen ξ) t) := by
  subst_comm i
  cases i <;> rfl

theorem psubst_subst0_comm (σ : Nat → Term) (u t : Term) :
    psubst σ (subst0 u t) = subst0 (psubst σ u) (psubst (liftSub σ) t) := by
  subst_comm i
  cases i with
  | zero => rfl
  | succ j =>
    dsimp only [consSub, varSub, liftSub, psubst]
    exact (subst0_rename_one (psubst σ u) (σ j)).symm

theorem psubst_subst2_comm (σ : Nat → Term) (a b body : Term) :
    psubst σ (subst2 a b body) = subst2 (psubst σ a) (psubst σ b) (psubst (liftSub (liftSub σ)) body) := by
  subst_comm i
  match i with
  | 0 | 1 => rfl
  | j + 2 =>
    change σ j = psubst _ (rename (· + 1) (rename (· + 1) (σ j)))
    rw [psubst_rename, psubst_rename]
    exact (psubst_varSub (σ j)).symm

theorem psubst_cons_rename_one (u t : Term) :
    psubst (consSub u varSub) (rename (· + 1) t) = t :=
  subst0_rename_one u t

theorem psubst_cons2_rename_two (a b t : Term) :
    psubst (consSub b (consSub a varSub)) (rename (· + 2) t) = t := by
  rw [psubst_rename]
  exact (psubst_ext t (fun _ => rfl)).trans (psubst_varSub t)

theorem psubst_lift_cons_rename_one (u M : Term) :
    psubst (liftSub (consSub u varSub)) (rename (liftRen (· + 1)) M) = M := by
  rw [psubst_rename]
  have h : psubst (fun i => liftSub (consSub u varSub) (liftRen (· + 1) i)) M = psubst varSub M :=
    psubst_ext M (fun | 0 => rfl | _ + 1 => rfl)
  exact h.trans (psubst_varSub M)

theorem rename_interpPoly (ξ : Nat → Nat) (P : PolyDesc) (X : Term) :
    rename ξ (interpPoly P X) = interpPoly P (rename ξ X) := by
  induction P with
  | void | unit => rfl
  | recVar => rfl
  | sum P₁ P₂ ih₁ ih₂ => simp [interpPoly, rename, ih₁, ih₂]
  | prod P₁ P₂ ih₁ ih₂ =>
    simp only [interpPoly, rename, ih₁]
    congr 1
    rw [rename_rename, ← ih₂, rename_rename]
    rfl

theorem psubst_interpPoly (σ : Nat → Term) (P : PolyDesc) (X : Term) :
    psubst σ (interpPoly P X) = interpPoly P (psubst σ X) := by
  induction P with
  | void | unit => rfl
  | recVar => rfl
  | sum P₁ P₂ ih₁ ih₂ => simp [interpPoly, psubst, ih₁, ih₂]
  | prod P₁ P₂ ih₁ ih₂ =>
    simp only [interpPoly, psubst, ih₁]
    congr 1
    rw [psubst_rename]
    dsimp only [liftSub]
    rw [← rename_psubst, ← ih₂]

theorem liftRenN_add (d : Nat) (ξ : Nat → Nat) (t : Term) :
    rename (liftRenN d ξ) (rename (· + d) t) = rename (· + d) (rename ξ t) := by
  induction d generalizing t with
  | zero => simp [liftRenN]
  | succ d ih =>
    rw [rename_rename, rename_rename]
    apply rename_ext; intro i
    have h0 : liftRenN d ξ (i + d) = ξ i + d := by
      have := congrArg (fun u => match u with | .var k => k | _ => 0) (ih (.var i))
      simpa [rename] using this
    simp [liftRenN, liftRen, ← Nat.add_assoc, h0]

theorem liftRenN_lift_add (d : Nat) (ξ : Nat → Nat) (t : Term) :
    rename (liftRen (liftRenN d ξ)) (rename (liftRen (· + d)) t) =
      rename (liftRen (· + d)) (rename (liftRen ξ) t) := by
  rw [rename_rename, rename_rename]
  apply rename_ext; intro i
  cases i with
  | zero => rfl
  | succ i =>
    have h0 : liftRenN d ξ (i + d) = ξ i + d := by
      have := congrArg (fun u => match u with | .var k => k | _ => 0) (liftRenN_add d ξ (.var i))
      simpa [rename] using this
    simp [liftRen, h0]

/-- Iterated parallel substitution lift under `d` binders. -/
def liftSubN : Nat → (Nat → Term) → Nat → Term
  | 0, σ     => σ
  | d + 1, σ => liftSub (liftSubN d σ)

theorem liftSubN_add (d : Nat) (σ : Nat → Term) (t : Term) :
    psubst (liftSubN d σ) (rename (· + d) t) = rename (· + d) (psubst σ t) := by
  induction d generalizing t with
  | zero => simp [liftSubN]
  | succ d ih =>
    rw [psubst_rename, rename_psubst]
    apply psubst_ext; intro i
    have h0 : liftSubN d σ (i + d) = rename (· + d) (σ i) := by
      have := ih (.var i)
      simpa [rename, psubst] using this
    change rename (· + 1) (liftSubN d σ (i + d)) = rename (· + (d + 1)) (σ i)
    rw [h0, rename_rename]
    exact rename_ext _ (fun _ => Nat.add_assoc _ _ _)

theorem liftSubN_lift_add (d : Nat) (σ : Nat → Term) (t : Term) :
    psubst (liftSub (liftSubN d σ)) (rename (liftRen (· + d)) t) =
      rename (liftRen (· + d)) (psubst (liftSub σ) t) := by
  rw [psubst_rename, rename_psubst]
  apply psubst_ext; intro i
  cases i with
  | zero => rfl
  | succ i =>
    have h0 : liftSubN d σ (i + d) = rename (· + d) (σ i) := by
      have := liftSubN_add d σ (.var i)
      simpa [rename, psubst] using this
    simp only [liftRen, liftSub, h0, rename_rename]

theorem rename_allPoly (ξ : Nat → Nat) (Q : PolyDesc) (X M v : Term) :
    rename ξ (allPoly Q X M v) =
      allPoly Q (rename ξ X) (rename (liftRen ξ) M) (rename ξ v) := by
  induction Q generalizing ξ X M v with
  | void => rfl
  | unit => rfl
  | recVar => exact rename_subst0_comm ξ v M
  | sum Q₁ Q₂ ih₁ ih₂ =>
    have h1 := fun t => liftRenN_add 1 ξ t
    have h2 := fun t => liftRenN_add 2 ξ t
    have hM2 := liftRenN_lift_add 2 ξ M
    simp only [liftRenN] at h1 h2 hM2
    simp only [allPoly, rename, liftRen, h1, h2, hM2, rename_interpPoly, ih₁, ih₂]
  | prod Q₁ Q₂ ih₁ ih₂ =>
    have h1 := fun t => liftRenN_add 1 ξ t
    have h2 := fun t => liftRenN_add 2 ξ t
    have h3 := fun t => liftRenN_add 3 ξ t
    have hM3 := liftRenN_lift_add 3 ξ M
    have hpair : ∀ t,
        rename (liftRen (liftRen (liftRen ξ))) (rename (liftRen (· + 2)) (rename (· + 1) t)) =
        rename (liftRen (· + 2)) (rename (· + 1) (rename ξ t)) := by
      intro t
      rw [rename_rename, rename_rename, rename_rename, rename_rename]
      exact rename_ext t (fun | 0 => rfl | _ + 1 => rfl)
    have hsig : ∀ t,
        rename (liftRen (liftRen (liftRen (liftRen ξ)))) (rename (· + 1) t) =
        rename (· + 1) (rename (liftRen (liftRen (liftRen ξ))) t) := by
      intro t; rw [rename_rename, rename_rename]; rfl
    simp only [liftRenN] at h1 h2 h3 hM3
    dsimp only [allPoly, rename]
    rw [hsig, ih₁, ih₂]
    simp only [rename, liftRen, h1, h2, h3, hM3, hpair, rename_interpPoly]

theorem psubst_allPoly (σ : Nat → Term) (Q : PolyDesc) (X M v : Term) :
    psubst σ (allPoly Q X M v) =
      allPoly Q (psubst σ X) (psubst (liftSub σ) M) (psubst σ v) := by
  induction Q generalizing σ X M v with
  | void => rfl
  | unit => rfl
  | recVar => exact psubst_subst0_comm σ v M
  | sum Q₁ Q₂ ih₁ ih₂ =>
    have h1 := fun t => liftSubN_add 1 σ t
    have h2 := fun t => liftSubN_add 2 σ t
    have hM2 := liftSubN_lift_add 2 σ M
    simp only [liftSubN] at h1 h2 hM2
    simp only [allPoly, psubst, liftSub, rename, h1, h2, hM2, psubst_interpPoly, ih₁, ih₂]
  | prod Q₁ Q₂ ih₁ ih₂ =>
    have h1 := fun t => liftSubN_add 1 σ t
    have h2 := fun t => liftSubN_add 2 σ t
    have h3 := fun t => liftSubN_add 3 σ t
    have hM3 := liftSubN_lift_add 3 σ M
    have hpair : ∀ t,
        psubst (liftSub (liftSub (liftSub σ))) (rename (liftRen (· + 2)) (rename (· + 1) t)) =
        rename (liftRen (· + 2)) (rename (· + 1) (psubst σ t)) := by
      intro t
      rw [psubst_rename, psubst_rename, rename_rename, rename_psubst]
      apply psubst_ext; intro i
      dsimp only [liftRen, liftSub]; rw [rename_rename, rename_rename]
    have hsig : ∀ t,
        psubst (liftSub (liftSub (liftSub (liftSub σ)))) (rename (· + 1) t) =
        rename (· + 1) (psubst (liftSub (liftSub (liftSub σ))) t) := fun t => by
      have := liftSubN_add 1 (liftSub (liftSub (liftSub σ))) t
      simpa [liftSubN] using this
    simp only [liftSubN] at h1 h2 h3 hM3
    dsimp only [allPoly, psubst]
    rw [hsig, ih₁, ih₂]
    simp only [psubst, liftSub, rename, h1, h2, h3, hM3, hpair, psubst_interpPoly]

theorem rename_liftAllPoly (ξ : Nat → Nat) (Q : PolyDesc) (X M f v : Term) :
    rename ξ (liftAllPoly Q X M f v) =
      liftAllPoly Q (rename ξ X) (rename (liftRen ξ) M) (rename ξ f) (rename ξ v) := by
  induction Q generalizing ξ X M f v with
  | void => rfl
  | unit =>
    have h1 := liftRenN_add 1 ξ X
    have hM1 := liftRenN_lift_add 1 ξ M
    simp only [liftRenN] at h1 hM1
    simp only [liftAllPoly, rename, liftRen, rename_allPoly, h1, hM1]
  | recVar => rfl
  | sum Q₁ Q₂ ih₁ ih₂ =>
    have hr1 : ∀ (η : Nat → Nat) (t : Term),
        rename (liftRen η) (rename (· + 1) t) = rename (· + 1) (rename η t) := fun η t => by
      have := liftRenN_add 1 η t; simpa [liftRenN] using this
    have hr2 : ∀ (η : Nat → Nat) (t : Term),
        rename (liftRen (liftRen η)) (rename (· + 2) t) = rename (· + 2) (rename η t) := fun η t => by
      have := liftRenN_add 2 η t; simpa [liftRenN] using this
    have hM1 : ∀ (η : Nat → Nat) (t : Term),
        rename (liftRen (liftRen η)) (rename (liftRen (· + 1)) t) =
        rename (liftRen (· + 1)) (rename (liftRen η) t) := fun η t => by
      have := liftRenN_lift_add 1 η t; simpa [liftRenN] using this
    have hM2 : ∀ (η : Nat → Nat) (t : Term),
        rename (liftRen (liftRen (liftRen η))) (rename (liftRen (· + 2)) t) =
        rename (liftRen (· + 2)) (rename (liftRen η) t) := fun η t => by
      have := liftRenN_lift_add 2 η t; simpa [liftRenN] using this
    simp only [liftAllPoly, rename, liftRen, rename_allPoly, rename_interpPoly,
      hr1, hr2, hM1, hM2, ih₁, ih₂]
  | prod Q₁ Q₂ ih₁ ih₂ =>
    have hr1 : ∀ (η : Nat → Nat) (t : Term),
        rename (liftRen η) (rename (· + 1) t) = rename (· + 1) (rename η t) := fun η t => by
      have := liftRenN_add 1 η t; simpa [liftRenN] using this
    have hr2 : ∀ (η : Nat → Nat) (t : Term),
        rename (liftRen (liftRen η)) (rename (· + 2) t) = rename (· + 2) (rename η t) := fun η t => by
      have := liftRenN_add 2 η t; simpa [liftRenN] using this
    have hr3 : ∀ (η : Nat → Nat) (t : Term),
        rename (liftRen (liftRen (liftRen η))) (rename (· + 3) t) =
        rename (· + 3) (rename η t) := fun η t => by
      have := liftRenN_add 3 η t; simpa [liftRenN] using this
    have hM1 : ∀ (η : Nat → Nat) (t : Term),
        rename (liftRen (liftRen η)) (rename (liftRen (· + 1)) t) =
        rename (liftRen (· + 1)) (rename (liftRen η) t) := fun η t => by
      have := liftRenN_lift_add 1 η t; simpa [liftRenN] using this
    have hM2 : ∀ (η : Nat → Nat) (t : Term),
        rename (liftRen (liftRen (liftRen η))) (rename (liftRen (· + 2)) t) =
        rename (liftRen (· + 2)) (rename (liftRen η) t) := fun η t => by
      have := liftRenN_lift_add 2 η t; simpa [liftRenN] using this
    have hM3 : ∀ (η : Nat → Nat) (t : Term),
        rename (liftRen (liftRen (liftRen (liftRen η)))) (rename (liftRen (· + 3)) t) =
        rename (liftRen (· + 3)) (rename (liftRen η) t) := fun η t => by
      have := liftRenN_lift_add 3 η t; simpa [liftRenN] using this
    simp only [liftAllPoly, rename, liftRen, rename_allPoly, rename_interpPoly,
      hr1, hr2, hr3, hM1, hM2, hM3, ih₁, ih₂]

theorem psubst_liftAllPoly (σ : Nat → Term) (Q : PolyDesc) (X M f v : Term) :
    psubst σ (liftAllPoly Q X M f v) =
      liftAllPoly Q (psubst σ X) (psubst (liftSub σ) M) (psubst σ f) (psubst σ v) := by
  induction Q generalizing σ X M f v with
  | void => rfl
  | unit =>
    have h1 := liftSubN_add 1 σ X
    have hM1 := liftSubN_lift_add 1 σ M
    simp only [liftSubN] at h1 hM1
    simp only [liftAllPoly, psubst, liftSub, psubst_allPoly, h1, hM1]
  | recVar => rfl
  | sum Q₁ Q₂ ih₁ ih₂ =>
    have hs1 : ∀ (τ : Nat → Term) (t : Term),
        psubst (liftSub τ) (rename (· + 1) t) = rename (· + 1) (psubst τ t) := fun τ t => by
      have := liftSubN_add 1 τ t; simpa [liftSubN] using this
    have hs2 : ∀ (τ : Nat → Term) (t : Term),
        psubst (liftSub (liftSub τ)) (rename (· + 2) t) = rename (· + 2) (psubst τ t) := fun τ t => by
      have := liftSubN_add 2 τ t; simpa [liftSubN] using this
    have hM1 : ∀ (τ : Nat → Term) (t : Term),
        psubst (liftSub (liftSub τ)) (rename (liftRen (· + 1)) t) =
        rename (liftRen (· + 1)) (psubst (liftSub τ) t) := fun τ t => by
      have := liftSubN_lift_add 1 τ t; simpa [liftSubN] using this
    have hM2 : ∀ (τ : Nat → Term) (t : Term),
        psubst (liftSub (liftSub (liftSub τ))) (rename (liftRen (· + 2)) t) =
        rename (liftRen (· + 2)) (psubst (liftSub τ) t) := fun τ t => by
      have := liftSubN_lift_add 2 τ t; simpa [liftSubN] using this
    simp only [liftAllPoly, psubst, liftSub, rename, psubst_allPoly, psubst_interpPoly,
      hs1, hs2, hM1, hM2, ih₁, ih₂]
  | prod Q₁ Q₂ ih₁ ih₂ =>
    have hs1 : ∀ (τ : Nat → Term) (t : Term),
        psubst (liftSub τ) (rename (· + 1) t) = rename (· + 1) (psubst τ t) := fun τ t => by
      have := liftSubN_add 1 τ t; simpa [liftSubN] using this
    have hs2 : ∀ (τ : Nat → Term) (t : Term),
        psubst (liftSub (liftSub τ)) (rename (· + 2) t) = rename (· + 2) (psubst τ t) := fun τ t => by
      have := liftSubN_add 2 τ t; simpa [liftSubN] using this
    have hs3 : ∀ (τ : Nat → Term) (t : Term),
        psubst (liftSub (liftSub (liftSub τ))) (rename (· + 3) t) =
        rename (· + 3) (psubst τ t) := fun τ t => by
      have := liftSubN_add 3 τ t; simpa [liftSubN] using this
    have hM1 : ∀ (τ : Nat → Term) (t : Term),
        psubst (liftSub (liftSub τ)) (rename (liftRen (· + 1)) t) =
        rename (liftRen (· + 1)) (psubst (liftSub τ) t) := fun τ t => by
      have := liftSubN_lift_add 1 τ t; simpa [liftSubN] using this
    have hM2 : ∀ (τ : Nat → Term) (t : Term),
        psubst (liftSub (liftSub (liftSub τ))) (rename (liftRen (· + 2)) t) =
        rename (liftRen (· + 2)) (psubst (liftSub τ) t) := fun τ t => by
      have := liftSubN_lift_add 2 τ t; simpa [liftSubN] using this
    have hM3 : ∀ (τ : Nat → Term) (t : Term),
        psubst (liftSub (liftSub (liftSub (liftSub τ)))) (rename (liftRen (· + 3)) t) =
        rename (liftRen (· + 3)) (psubst (liftSub τ) t) := fun τ t => by
      have := liftSubN_lift_add 3 τ t; simpa [liftSubN] using this
    simp only [liftAllPoly, psubst, liftSub, rename, psubst_allPoly, psubst_interpPoly,
      hs1, hs2, hs3, hM1, hM2, hM3, ih₁, ih₂]

theorem rename_indBoxStepTy (ξ : Nat → Nat) (P : PolyDesc) (M : Term) :
    rename ξ (indBoxStepTy P M) = indBoxStepTy P (rename (liftRen ξ) M) := by
  have hM1 : rename (liftRen (liftRen ξ)) (rename (liftRen (· + 1)) M) =
      rename (liftRen (· + 1)) (rename (liftRen ξ) M) := by
    have := liftRenN_lift_add 1 ξ M; simpa [liftRenN] using this
  have hM2 : rename (liftRen (liftRen (liftRen ξ))) (rename (liftRen (· + 2)) M) =
      rename (liftRen (· + 2)) (rename (liftRen ξ) M) := by
    have := liftRenN_lift_add 2 ξ M; simpa [liftRenN] using this
  dsimp only [indBoxStepTy]
  simp only [rename, rename_interpPoly, rename_allPoly, rename_subst0_comm, liftRen, hM1, hM2]

theorem psubst_indBoxStepTy (σ : Nat → Term) (P : PolyDesc) (M : Term) :
    psubst σ (indBoxStepTy P M) = indBoxStepTy P (psubst (liftSub σ) M) := by
  have hM1 : psubst (liftSub (liftSub σ)) (rename (liftRen (· + 1)) M) =
      rename (liftRen (· + 1)) (psubst (liftSub σ) M) := by
    have := liftSubN_lift_add 1 σ M; simpa [liftSubN] using this
  have hM2 : psubst (liftSub (liftSub (liftSub σ))) (rename (liftRen (· + 2)) M) =
      rename (liftRen (· + 2)) (psubst (liftSub σ) M) := by
    have := liftSubN_lift_add 2 σ M; simpa [liftSubN] using this
  dsimp only [indBoxStepTy]
  simp only [psubst, psubst_interpPoly, psubst_allPoly, psubst_subst0_comm, liftSub, rename, hM1, hM2]

theorem subst2_eq_iterated (a b t : Term) :
    subst2 a b t = subst0 a (psubst (consSub (rename (· + 1) b) (liftSub varSub)) t) := by
  subst_comm i
  cases i with
  | zero => exact (subst0_rename_one a b).symm
  | succ i => cases i <;> rfl

theorem subst2_pairMotive (q : Grade) (A B C a b : Term) :
    subst2 a b (pairMotive q A B C) = subst0 (.pair q A B a b) C := by
  subst_comm i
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
  | succ _ => rfl

theorem subst0_inlMotive (A B C a : Term) :
    subst0 a (inlMotive A B C) = subst0 (.inl A B a) C := by
  subst_comm i
  cases i with
  | zero =>
    simp only [consSub, psubst]
    rw [← subst0, subst0_rename_one a A, ← subst0, subst0_rename_one a B]
  | succ _ => rfl

theorem subst0_inrMotive (A B C b : Term) :
    subst0 b (inrMotive A B C) = subst0 (.inr A B b) C := by
  subst_comm i
  cases i with
  | zero =>
    simp only [consSub, psubst]
    rw [← subst0, subst0_rename_one b A, ← subst0, subst0_rename_one b B]
  | succ _ => rfl

theorem substAt_zero (a t : Term) : substAt 0 a t = subst0 a t := by
  subst_comm i
  cases i with
  | zero => simp [substAtSub, consSub]
  | succ _ => simp [substAtSub, consSub, varSub]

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
  subst_comm i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [consSub, varSub, psubst]
    by_cases hlt : i < k
    · have h1' : i + 1 < k + 1 := Nat.succ_lt_succ hlt
      simp [substAtSub, hlt, h1', psubst, consSub, varSub]
    · by_cases heq : i = k
      · subst heq
        simp only [substAtSub, Nat.lt_irrefl, ite_false, ite_true]
        rw [psubst_rename]
        exact (rename_eq_psubst (· + i) a).trans (psubst_ext a (fun _ => rfl))
      · have h1' : ¬ (i + 1 < k + 1) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
        have heq' : ¬ (i + 1 = k + 1) := fun h => heq (Nat.succ.inj h)
        simp only [substAtSub, hlt, heq, h1', heq', ite_false, psubst]
        have hidx : i + 1 - 1 = (i - 1) + 1 := by omega
        rw [hidx]
        rfl

theorem substAt_subst2_comm (k : Nat) (v a b t : Term) :
    substAt k v (subst2 a b t) =
      subst2 (substAt k v a) (substAt k v b) (substAt (k + 2) v t) := by
  subst_comm i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [consSub, varSub, psubst]
      by_cases hlt : i < k
      · have h2' : i + 2 < k + 2 := Nat.succ_lt_succ (Nat.succ_lt_succ hlt)
        simp [substAtSub, hlt, h2', psubst, consSub, varSub]
      · by_cases heq : i = k
        · subst heq
          have hlt2 : ¬ (i + 2 < i + 2) := Nat.lt_irrefl _
          simp only [substAtSub, Nat.lt_irrefl, hlt2, ite_false, ite_true]
          rw [psubst_rename]
          exact (rename_eq_psubst (· + i) v).trans (psubst_ext v (fun _ => rfl))
        · have h2' : ¬ (i + 2 < k + 2) :=
            fun h => hlt (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))
          have heq2 : ¬ (i + 2 = k + 2) := fun h => heq (Nat.succ.inj (Nat.succ.inj h))
          simp only [substAtSub, hlt, heq, h2', heq2, ite_false, psubst]
          have hidx : i + 2 - 1 = (i - 1) + 2 := by omega
          rw [hidx]
          rfl

theorem shiftAt_subst0_comm (c : Nat) (u t : Term) :
    shiftAt c (subst0 u t) = subst0 (shiftAt c u) (shiftAt (c + 1) t) := by
  subst_comm i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [consSub, varSub, rename]
    by_cases hlt : i < c
    · have h1' : i + 1 < c + 1 := Nat.succ_lt_succ hlt
      simp [shiftRen, hlt, h1']
    · have h1' : ¬ (i + 1 < c + 1) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
      simp [shiftRen, hlt, h1']

theorem subst0_substAt1_eq_subst2 (a b t : Term) :
    subst0 b (substAt 1 a t) = subst2 a b t := by
  subst_comm i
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

/-! ## Untyped Runtime Syntax (`RTerm`), Erasure (`erase`), & Commutation -/

/-- Untyped runtime λ-calculus target of `0`-grade erasure. -/
inductive RTerm where
  | rVar (ix : Nat)
  | rUnit
  | rLetUnit (u body : RTerm)
  | rLam (body : RTerm)
  | rApp (f a : RTerm)
  | rPair (a b : RTerm)
  | rLetPair (s body : RTerm)
  | rLet (s body : RTerm)
  | rInl (a : RTerm)
  | rInr (b : RTerm)
  | rCaseSum (s l b : RTerm)
  | rIndBox (P : PolyDesc) (step scrut : RTerm)
  | rRet (e : RTerm)
  | rBind (m k : RTerm)
  | rFix (body : RTerm)
  deriving DecidableEq, Repr, Inhabited

/-- Runtime boolean `true` (`erase trueB`). -/
def rTrue : RTerm := .rInl .rUnit

/-- Runtime boolean `false` (`erase falseB`). -/
def rFalse : RTerm := .rInr .rUnit

/-- Runtime zero (`erase zeroNat`). -/
def rZero : RTerm := .rInl .rUnit

/-- Runtime successor (`erase (succNat n)`). -/
def rSucc (n : RTerm) : RTerm := .rInr n

/-- Runtime natural number literal (`erase (natLit n)`). -/
def rNat : Nat → RTerm
  | 0     => rZero
  | n + 1 => rSucc (rNat n)

/-- Free-variable test on `RTerm`. -/
def rFreeIn (k : Nat) : RTerm → Bool
  | .rVar i              => decide (i = k)
  | .rUnit               => false
  | .rLetUnit u body     => rFreeIn k u || rFreeIn k body
  | .rLam body           => rFreeIn (k + 1) body
  | .rApp f a            => rFreeIn k f || rFreeIn k a
  | .rPair a b           => rFreeIn k a || rFreeIn k b
  | .rLetPair s body     => rFreeIn k s || rFreeIn (k + 2) body
  | .rLet s body         => rFreeIn k s || rFreeIn (k + 1) body
  | .rInl a              => rFreeIn k a
  | .rInr b              => rFreeIn k b
  | .rCaseSum s l b      => rFreeIn k s || rFreeIn (k + 1) l || rFreeIn (k + 1) b
  | .rIndBox _ step s    => rFreeIn k step || rFreeIn k s
  | .rRet e              => rFreeIn k e
  | .rBind m body        => rFreeIn k m || rFreeIn (k + 1) body
  | .rFix body           => rFreeIn (k + 1) body

/-- Parallel variable renaming on `RTerm`. -/
def rRename (ξ : Nat → Nat) : RTerm → RTerm
  | .rVar i              => .rVar (ξ i)
  | .rUnit               => .rUnit
  | .rLetUnit u body     => .rLetUnit (rRename ξ u) (rRename ξ body)
  | .rLam body           => .rLam (rRename (liftRen ξ) body)
  | .rApp f a            => .rApp (rRename ξ f) (rRename ξ a)
  | .rPair a b           => .rPair (rRename ξ a) (rRename ξ b)
  | .rLetPair s body     => .rLetPair (rRename ξ s) (rRename (liftRen (liftRen ξ)) body)
  | .rLet s body         => .rLet (rRename ξ s) (rRename (liftRen ξ) body)
  | .rInl a              => .rInl (rRename ξ a)
  | .rInr b              => .rInr (rRename ξ b)
  | .rCaseSum s l b      => .rCaseSum (rRename ξ s) (rRename (liftRen ξ) l) (rRename (liftRen ξ) b)
  | .rIndBox P step s    => .rIndBox P (rRename ξ step) (rRename ξ s)
  | .rRet e              => .rRet (rRename ξ e)
  | .rBind m body        => .rBind (rRename ξ m) (rRename (liftRen ξ) body)
  | .rFix body           => .rFix (rRename (liftRen ξ) body)

def rVarSub (i : Nat) : RTerm := .rVar i

def rConsSub (u : RTerm) (σ : Nat → RTerm) : Nat → RTerm
  | 0     => u
  | i + 1 => σ i

def rLiftSub (σ : Nat → RTerm) : Nat → RTerm
  | 0     => .rVar 0
  | i + 1 => rRename (· + 1) (σ i)

/-- Parallel substitution on `RTerm`. -/
def rPsubst (σ : Nat → RTerm) : RTerm → RTerm
  | .rVar i              => σ i
  | .rUnit               => .rUnit
  | .rLetUnit u body     => .rLetUnit (rPsubst σ u) (rPsubst σ body)
  | .rLam body           => .rLam (rPsubst (rLiftSub σ) body)
  | .rApp f a            => .rApp (rPsubst σ f) (rPsubst σ a)
  | .rPair a b           => .rPair (rPsubst σ a) (rPsubst σ b)
  | .rLetPair s body     => .rLetPair (rPsubst σ s) (rPsubst (rLiftSub (rLiftSub σ)) body)
  | .rLet s body         => .rLet (rPsubst σ s) (rPsubst (rLiftSub σ) body)
  | .rInl a              => .rInl (rPsubst σ a)
  | .rInr b              => .rInr (rPsubst σ b)
  | .rCaseSum s l b      => .rCaseSum (rPsubst σ s) (rPsubst (rLiftSub σ) l) (rPsubst (rLiftSub σ) b)
  | .rIndBox P step s    => .rIndBox P (rPsubst σ step) (rPsubst σ s)
  | .rRet e              => .rRet (rPsubst σ e)
  | .rBind m body        => .rBind (rPsubst σ m) (rPsubst (rLiftSub σ) body)
  | .rFix body           => .rFix (rPsubst (rLiftSub σ) body)

def rSubst0 (u r : RTerm) : RTerm :=
  rPsubst (rConsSub u rVarSub) r

def rSubst2 (a b r : RTerm) : RTerm :=
  rPsubst (rConsSub b (rConsSub a rVarSub)) r

/-- Substitutes away binder index `1` (an erased `0`-graded first component under `letPair .zero`),
keeping index `0` (the unboxed runtime second component) and decrementing outer indices `i + 2 ↦ i + 1`. -/
def rDropFst (r : RTerm) : RTerm :=
  rPsubst (rConsSub (.rVar 0) (rConsSub .rUnit (fun i => .rVar (i + 1)))) r

/-- Untyped dependent-lifting map matching `erase (liftAllPoly P X M f v)`. -/
def rLiftAllPoly : PolyDesc → (f v : RTerm) → RTerm
  | .void,       _, v => v
  | .unit,       _, v => .rLetUnit v .rUnit
  | .recVar,     f, v => .rApp f v
  | .sum P₁ P₂,  f, v =>
      .rCaseSum v
        (.rInl (rLiftAllPoly P₁ (rRename (· + 1) f) (.rVar 0)))
        (.rInr (rLiftAllPoly P₂ (rRename (· + 1) f) (.rVar 0)))
  | .prod P₁ P₂, f, v =>
      .rLetPair v
        (.rPair
          (rLiftAllPoly P₁ (rRename (· + 2) f) (.rVar 1))
          (rLiftAllPoly P₂ (rRename (· + 2) f) (.rVar 0)))

/-- Grade-directed erasure stripping types, `0`-graded abstractions/applications/pairs (unboxed),
`eqElim` proofs, `roll` wrappers, and dependent intersection proofs/projections. -/
def erase : Term → RTerm
  | .var i                     => .rVar i
  | .univ _ | .pi _ _ _ | .sigma _ _ _
  | .eqTy _ _ _ | .refl _ | .empty | .unitTy | .star
  | .sumTy _ _ | .box _ | .isect _ _ | .comp _ => .rUnit
  | .lam .zero _ body          => rSubst0 .rUnit (erase body)
  | .lam _ _ body              => .rLam (erase body)
  | .app .zero f _             => erase f
  | .app _ f a                 => .rApp (erase f) (erase a)
  | .pair .zero _ _ _ b        => erase b
  | .pair _ _ _ a b            => .rPair (erase a) (erase b)
  | .letPair .zero _ _ s body  => .rLet (erase s) (rDropFst (erase body))
  | .letPair _ _ _ s body      => .rLetPair (erase s) (erase body)
  | .eqElim _ _ r _ _ _        => erase r
  | .absurd _ e                => erase e
  | .unitElim _ u body         => .rLetUnit (erase u) (erase body)
  | .inl _ _ a                 => .rInl (erase a)
  | .inr _ _ b                 => .rInr (erase b)
  | .caseSum _ _ _ _ s l b     => .rCaseSum (erase s) (erase l) (erase b)
  | .roll _ arg                => erase arg
  | .indBox P _ step scrut     => .rIndBox P (erase step) (erase scrut)
  | .isectIntro _ _ w _        => erase w
  | .isectBase m               => erase m
  | .isectFiber m              => erase m
  | .ret e                     => .rRet (erase e)
  | .bindComp _ m body         => .rBind (erase m) (erase body)
  | .fixComp _ body            => .rFix (erase body)

theorem rRename_ext {ξ₁ ξ₂ : Nat → Nat} (r : RTerm) (h : ∀ i, ξ₁ i = ξ₂ i) :
    rRename ξ₁ r = rRename ξ₂ r := by
  have hfun : ξ₁ = ξ₂ := funext h
  rw [hfun]

theorem rRename_rename (ξ₁ ξ₂ : Nat → Nat) (r : RTerm) :
    rRename ξ₁ (rRename ξ₂ r) = rRename (fun i => ξ₁ (ξ₂ i)) r := by
  induction r generalizing ξ₁ ξ₂ <;> simp [rRename, ← liftRen_comp, *]

theorem rLiftSub_ext {σ₁ σ₂ : Nat → RTerm} (h : ∀ i, σ₁ i = σ₂ i) :
    ∀ i, rLiftSub σ₁ i = rLiftSub σ₂ i
  | 0     => rfl
  | i + 1 => congrArg (rRename (· + 1)) (h i)

@[simp] theorem rLiftSub_varSub : rLiftSub rVarSub = rVarSub :=
  funext fun | 0 => rfl | _ + 1 => rfl

theorem rPsubst_ext {σ₁ σ₂ : Nat → RTerm} (r : RTerm) (h : ∀ i, σ₁ i = σ₂ i) :
    rPsubst σ₁ r = rPsubst σ₂ r := by
  have hfun : σ₁ = σ₂ := funext h
  rw [hfun]

@[simp] theorem rPsubst_varSub (r : RTerm) : rPsubst rVarSub r = r := by
  induction r <;> simp [rPsubst, rVarSub, *]

theorem rLiftSub_comp_liftRen (σ : Nat → RTerm) (ξ : Nat → Nat) :
    (fun i => rLiftSub σ (liftRen ξ i)) = rLiftSub (fun i => σ (ξ i)) :=
  funext fun | 0 => rfl | _ + 1 => rfl

theorem rPsubst_rename (σ : Nat → RTerm) (ξ : Nat → Nat) (r : RTerm) :
    rPsubst σ (rRename ξ r) = rPsubst (fun i => σ (ξ i)) r := by
  induction r generalizing σ ξ <;> simp [rRename, rPsubst, ← rLiftSub_comp_liftRen, *]

theorem rRename_comp_liftSub (ξ : Nat → Nat) (σ : Nat → RTerm) :
    (fun i => rRename (liftRen ξ) (rLiftSub σ i)) = rLiftSub (fun i => rRename ξ (σ i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [rLiftSub]
    rw [rRename_rename, rRename_rename]
    rfl

theorem rRename_psubst (ξ : Nat → Nat) (σ : Nat → RTerm) (r : RTerm) :
    rRename ξ (rPsubst σ r) = rPsubst (fun i => rRename ξ (σ i)) r := by
  induction r generalizing ξ σ <;> simp [rRename, rPsubst, ← rRename_comp_liftSub, *]

theorem rPsubst_comp_liftSub (σ₁ σ₂ : Nat → RTerm) :
    (fun i => rPsubst (rLiftSub σ₁) (rLiftSub σ₂ i)) = rLiftSub (fun i => rPsubst σ₁ (σ₂ i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [rLiftSub]
    rw [rPsubst_rename, rRename_psubst]
    rfl

theorem rPsubst_psubst (σ₁ σ₂ : Nat → RTerm) (r : RTerm) :
    rPsubst σ₁ (rPsubst σ₂ r) = rPsubst (fun i => rPsubst σ₁ (σ₂ i)) r := by
  induction r generalizing σ₁ σ₂ <;> simp [rPsubst, ← rPsubst_comp_liftSub, *]

theorem rLiftSub_of_ren (ξ : Nat → Nat) :
    rLiftSub (fun i => .rVar (ξ i)) = fun i => .rVar (liftRen ξ i) :=
  funext fun | 0 => rfl | _ + 1 => rfl

theorem rRename_eq_rPsubst (ξ : Nat → Nat) (r : RTerm) :
    rRename ξ r = rPsubst (fun i => .rVar (ξ i)) r := by
  induction r generalizing ξ <;> simp [rRename, rPsubst, rLiftSub_of_ren, *]

theorem rRename_rDropFst (ξ : Nat → Nat) (r : RTerm) :
    rRename (liftRen ξ) (rDropFst r) = rDropFst (rRename (liftRen (liftRen ξ)) r) := by
  simp only [rDropFst]
  rw [rRename_psubst, rPsubst_rename]
  apply rPsubst_ext
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i => rfl

theorem rPsubst_rDropFst (σ : Nat → RTerm) (r : RTerm) :
    rPsubst (rLiftSub σ) (rDropFst r) = rDropFst (rPsubst (rLiftSub (rLiftSub σ)) r) := by
  simp only [rDropFst]
  rw [rPsubst_psubst, rPsubst_psubst]
  apply rPsubst_ext
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      dsimp only [rConsSub, rLiftSub, rPsubst]
      rw [rPsubst_rename, rPsubst_rename, rRename_eq_rPsubst]
      exact rPsubst_ext (σ i) (fun _ => rfl)

theorem rSubst0_rDropFst (b r : RTerm) :
    rSubst0 b (rDropFst r) = rSubst2 .rUnit b r := by
  simp only [rSubst0, rSubst2, rDropFst]
  rw [rPsubst_psubst]
  apply rPsubst_ext
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i => rfl

@[simp] theorem erase_trueB : erase trueB = rTrue := rfl
@[simp] theorem erase_falseB : erase falseB = rFalse := rfl
@[simp] theorem erase_zeroNat : erase zeroNat = rZero := rfl
@[simp] theorem erase_succNat (n : Term) : erase (succNat n) = rSucc (erase n) := rfl

theorem erase_natLit (n : Nat) : erase (natLit n) = rNat n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natLit, erase_succNat, rNat, ih]

theorem erase_rename (ξ : Nat → Nat) (t : Term) :
    erase (rename ξ t) = rRename ξ (erase t) := by
  induction t generalizing ξ with
  | var _ | univ _ | pi _ _ _ | sigma _ _ _
  | eqTy _ _ _ | refl _ | empty | unitTy | star
  | sumTy _ _ | box _ | isect _ _ | comp _ => rfl
  | lam q _ body _ ihb =>
    cases q with
    | zero =>
      simp only [rename, erase, ihb, rSubst0]
      rw [rPsubst_rename, rRename_psubst]
      exact rPsubst_ext (erase body) (fun | 0 => rfl | _ + 1 => rfl)
    | one | omega => simp [rename, erase, rRename, ihb]
  | app q _ _ ihf iha => cases q <;> simp [rename, erase, rRename, ihf, iha]
  | pair q _ _ _ _ _ _ iha ihb => cases q <;> simp [rename, erase, rRename, iha, ihb]
  | letPair q _ _ _ _ _ ihs ihb =>
    cases q with
    | zero => simp [rename, erase, rRename, ihs, ihb, rRename_rDropFst]
    | one | omega => simp [rename, erase, rRename, ihs, ihb]
  | eqElim _ _ _ _ _ _ _ _ ihr _ _ _ => exact ihr ξ
  | absurd _ _ _ ihe => exact ihe ξ
  | unitElim _ _ _ _ ihu ihb => simp [rename, erase, rRename, ihu, ihb]
  | inl _ _ _ _ _ iha => simp [rename, erase, rRename, iha]
  | inr _ _ _ _ _ ihb => simp [rename, erase, rRename, ihb]
  | caseSum _ _ _ _ _ _ _ _ _ _ ihs ihl ihb => simp [rename, erase, rRename, ihs, ihl, ihb]
  | roll _ _ iha => exact iha ξ
  | indBox _ _ _ _ _ ihstep ihs => simp [rename, erase, rRename, ihstep, ihs]
  | isectIntro _ _ _ _ _ _ ihw _ => exact ihw ξ
  | isectBase _ ihm => exact ihm ξ
  | isectFiber _ ihm => exact ihm ξ
  | ret _ ihe => simp [rename, erase, rRename, ihe]
  | bindComp _ _ _ ihm ihk => simp [rename, erase, rRename, ihm, ihk]
  | fixComp _ _ _ ihb => simp [rename, erase, rRename, ihb]

theorem erase_psubst (σ : Nat → Term) (t : Term) :
    erase (psubst σ t) = rPsubst (fun i => erase (σ i)) (erase t) := by
  have hlift : ∀ (τ : Nat → Term),
      (fun i => erase (liftSub τ i)) = rLiftSub (fun j => erase (τ j)) := by
    intro τ
    funext i
    cases i with
    | zero => rfl
    | succ i => exact erase_rename (· + 1) (τ i)
  induction t generalizing σ with
  | var _ | univ _ | pi _ _ _ | sigma _ _ _
  | eqTy _ _ _ | refl _ | empty | unitTy | star
  | sumTy _ _ | box _ | isect _ _ | comp _ => rfl
  | lam q _ body _ ihb =>
    cases q with
    | zero =>
      simp only [psubst, erase, ihb, hlift, rSubst0]
      rw [rPsubst_psubst, rPsubst_psubst]
      apply rPsubst_ext
      intro i
      cases i with
      | zero => rfl
      | succ i =>
        dsimp only [rLiftSub, rConsSub, rVarSub, rPsubst]
        rw [rPsubst_rename]
        exact rPsubst_varSub (erase (σ i))
    | one | omega => simp [psubst, erase, rPsubst, ihb, hlift]
  | app q _ _ ihf iha => cases q <;> simp [psubst, erase, rPsubst, ihf, iha]
  | pair q _ _ _ _ _ _ iha ihb => cases q <;> simp [psubst, erase, rPsubst, iha, ihb]
  | letPair q _ _ _ _ _ ihs ihb =>
    have hlift2 : (fun i => erase (liftSub (liftSub σ) i)) =
        rLiftSub (rLiftSub (fun j => erase (σ j))) := by
      rw [hlift, hlift]
    cases q with
    | zero => simp [psubst, erase, rPsubst, ihs, ihb, hlift2, rPsubst_rDropFst]
    | one | omega => simp [psubst, erase, rPsubst, ihs, ihb, hlift2]
  | eqElim _ _ _ _ _ _ _ _ ihr _ _ _ => exact ihr σ
  | absurd _ _ _ ihe => exact ihe σ
  | unitElim _ _ _ _ ihu ihb => simp [psubst, erase, rPsubst, ihu, ihb]
  | inl _ _ _ _ _ iha => simp [psubst, erase, rPsubst, iha]
  | inr _ _ _ _ _ ihb => simp [psubst, erase, rPsubst, ihb]
  | caseSum _ _ _ _ _ _ _ _ _ _ ihs ihl ihb =>
    simp [psubst, erase, rPsubst, ihs, ihl, ihb, hlift]
  | roll _ _ iha => exact iha σ
  | indBox _ _ _ _ _ ihstep ihs => simp [psubst, erase, rPsubst, ihstep, ihs]
  | isectIntro _ _ _ _ _ _ ihw _ => exact ihw σ
  | isectBase _ ihm => exact ihm σ
  | isectFiber _ ihm => exact ihm σ
  | ret _ ihe => simp [psubst, erase, rPsubst, ihe]
  | bindComp _ _ _ ihm ihk => simp [psubst, erase, rPsubst, ihm, ihk, hlift]
  | fixComp _ _ _ ihb => simp [psubst, erase, rPsubst, ihb, hlift]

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

theorem erase_liftAllPoly (P : PolyDesc) (X M f v : Term) :
    erase (liftAllPoly P X M f v) = rLiftAllPoly P (erase f) (erase v) := by
  induction P generalizing X M f v with
  | void | unit | recVar => rfl
  | sum P₁ P₂ ih₁ ih₂ =>
    simp [liftAllPoly, rLiftAllPoly, erase, ih₁, ih₂, erase_rename]
  | prod P₁ P₂ ih₁ ih₂ =>
    simp [liftAllPoly, rLiftAllPoly, erase, ih₁, ih₂, erase_rename]

end DisplayedSelf.Core
