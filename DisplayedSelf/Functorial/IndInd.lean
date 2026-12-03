/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Functorial.IDesc

/-!
# Finitary induction-induction: an intrinsic dependent object calculus

The signature has four mutually dependent sorts: contexts, substitutions between contexts,
types in a context, and terms of a type. It is a quotient-free fragment of the syntax of
Altenkirch and Kaposi, *Type Theory in Type Theory* (POPL 2016): substitution is a
constructor, and no equations are imposed on it. Every constructor index is a constructor
expression, so the signature is a finitary inductive-inductive definition.

Without equations the object theory has no conversion: the type of an application is a formal
substitution, so a function returned by `app` cannot be applied again.

Two constructors stand in for equations of the full theory. `oneSub` is single-variable
substitution, which cannot be written as `extSub (idSub Γ) A a` because `tySub A (idSub Γ)`
and `A` are different types here. `uSub` reads a term of a substituted universe as a code;
without it a variable of type `u0` could not be passed to `el`.

The syntax is constructed following Kaposi, Kovács and Lafont, *For Finitary
Induction-Induction, Induction Is Enough* (LMCS 2020): fully annotated raw syntax, which
is an ordinary strictly positive mutual family, together with well-formedness predicates in
`Prop`. The eliminator is obtained from the graph of the section on raw syntax: the graph is
defined by recursion on raw terms, proved functional, and then shown total. Its computation
rules hold by `rfl`.

Sections of displayed algebras are compared pointwise without axioms. Equality of sections
as structures uses function extensionality.
-/

namespace DisplayedSelf.Functorial.IndInd

open DisplayedSelf.Functorial.Desc (BaseCode evalBase Desc Equiv)
open DisplayedSelf.Functorial.IDesc (IDesc IFam IMu IInterp foldIMu foldIMu_beta foldIMu_unique
  erase ifmap)

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

/-! ## 1. Algebras, displayed algebras, sections -/

/-- Algebras of the four-sort inductive-inductive signature. -/
structure IIAlg : Type (max (u₁+1) (u₂+1) (u₃+1) (u₄+1)) where
  Ctx : Type u₁
  Sub : Ctx → Ctx → Type u₂
  Ty : Ctx → Type u₃
  Tm : (Γ : Ctx) → Ty Γ → Type u₄
  nil : Ctx
  snoc : (Γ : Ctx) → Ty Γ → Ctx
  idSub : (Γ : Ctx) → Sub Γ Γ
  compSub : {Θ Δ Γ : Ctx} → Sub Δ Γ → Sub Θ Δ → Sub Θ Γ
  empSub : (Γ : Ctx) → Sub Γ nil
  tySub : {Δ Γ : Ctx} → Ty Γ → Sub Δ Γ → Ty Δ
  extSub : {Δ Γ : Ctx} → (σ : Sub Δ Γ) → (A : Ty Γ) → Tm Δ (tySub A σ) → Sub Δ (snoc Γ A)
  wkSub : {Γ : Ctx} → (A : Ty Γ) → Sub (snoc Γ A) Γ
  oneSub : {Γ : Ctx} → (A : Ty Γ) → Tm Γ A → Sub Γ (snoc Γ A)
  u0 : (Γ : Ctx) → Ty Γ
  el : {Γ : Ctx} → Tm Γ (u0 Γ) → Ty Γ
  empty : (Γ : Ctx) → Ty Γ
  unit : (Γ : Ctx) → Ty Γ
  pi : {Γ : Ctx} → (A : Ty Γ) → Ty (snoc Γ A) → Ty Γ
  tmSub : {Δ Γ : Ctx} → {A : Ty Γ} → Tm Γ A → (σ : Sub Δ Γ) → Tm Δ (tySub A σ)
  q : {Γ : Ctx} → (A : Ty Γ) → Tm (snoc Γ A) (tySub A (wkSub A))
  lam : {Γ : Ctx} → {A : Ty Γ} → {B : Ty (snoc Γ A)} → Tm (snoc Γ A) B → Tm Γ (pi A B)
  app : {Γ : Ctx} → {A : Ty Γ} → {B : Ty (snoc Γ A)} → Tm Γ (pi A B) → (a : Tm Γ A) →
    Tm Γ (tySub B (oneSub A a))
  star : (Γ : Ctx) → Tm Γ (unit Γ)
  codeEmpty : (Γ : Ctx) → Tm Γ (u0 Γ)
  codeUnit : (Γ : Ctx) → Tm Γ (u0 Γ)
  codePi : {Γ : Ctx} → (a : Tm Γ (u0 Γ)) →
    Tm (snoc Γ (el a)) (u0 (snoc Γ (el a))) → Tm Γ (u0 Γ)
  uSub : {Δ Γ : Ctx} → (σ : Sub Δ Γ) → Tm Δ (tySub (u0 Γ) σ) → Tm Δ (u0 Δ)

/-- Displayed algebras over `S`, with motives in arbitrary sorts. -/
structure IIDispAlg (S : IIAlg.{u₁, u₂, u₃, u₄}) :
    Sort (max (u₁+1) (u₂+1) (u₃+1) (u₄+1) (v₁+1) (v₂+1) (v₃+1) (v₄+1)) where
  Ctx : S.Ctx → Sort v₁
  Sub : {Δ Γ : S.Ctx} → Ctx Δ → Ctx Γ → S.Sub Δ Γ → Sort v₂
  Ty : {Γ : S.Ctx} → Ctx Γ → S.Ty Γ → Sort v₃
  Tm : {Γ : S.Ctx} → {A : S.Ty Γ} → (g : Ctx Γ) → Ty g A → S.Tm Γ A → Sort v₄
  nil : Ctx S.nil
  snoc : {Γ : S.Ctx} → {A : S.Ty Γ} → (g : Ctx Γ) → Ty g A → Ctx (S.snoc Γ A)
  idSub : {Γ : S.Ctx} → (g : Ctx Γ) → Sub g g (S.idSub Γ)
  compSub : {Θ Δ Γ : S.Ctx} → {σ : S.Sub Δ Γ} → {τ : S.Sub Θ Δ} →
    {t : Ctx Θ} → {d : Ctx Δ} → {g : Ctx Γ} → Sub d g σ → Sub t d τ → Sub t g (S.compSub σ τ)
  empSub : {Γ : S.Ctx} → (g : Ctx Γ) → Sub g nil (S.empSub Γ)
  tySub : {Δ Γ : S.Ctx} → {A : S.Ty Γ} → {σ : S.Sub Δ Γ} → {d : Ctx Δ} → {g : Ctx Γ} →
    Ty g A → Sub d g σ → Ty d (S.tySub A σ)
  extSub : {Δ Γ : S.Ctx} → {σ : S.Sub Δ Γ} → {A : S.Ty Γ} → {t : S.Tm Δ (S.tySub A σ)} →
    {d : Ctx Δ} → {g : Ctx Γ} → (s : Sub d g σ) → (a : Ty g A) → Tm d (tySub a s) t →
    Sub d (snoc g a) (S.extSub σ A t)
  wkSub : {Γ : S.Ctx} → {A : S.Ty Γ} → {g : Ctx Γ} → (a : Ty g A) → Sub (snoc g a) g (S.wkSub A)
  oneSub : {Γ : S.Ctx} → {A : S.Ty Γ} → {t : S.Tm Γ A} → {g : Ctx Γ} → (a : Ty g A) →
    Tm g a t → Sub g (snoc g a) (S.oneSub A t)
  u0 : {Γ : S.Ctx} → (g : Ctx Γ) → Ty g (S.u0 Γ)
  el : {Γ : S.Ctx} → {c : S.Tm Γ (S.u0 Γ)} → {g : Ctx Γ} → Tm g (u0 g) c → Ty g (S.el c)
  empty : {Γ : S.Ctx} → (g : Ctx Γ) → Ty g (S.empty Γ)
  unit : {Γ : S.Ctx} → (g : Ctx Γ) → Ty g (S.unit Γ)
  pi : {Γ : S.Ctx} → {A : S.Ty Γ} → {B : S.Ty (S.snoc Γ A)} → {g : Ctx Γ} → (a : Ty g A) →
    Ty (snoc g a) B → Ty g (S.pi A B)
  tmSub : {Δ Γ : S.Ctx} → {A : S.Ty Γ} → {t : S.Tm Γ A} → {σ : S.Sub Δ Γ} → {d : Ctx Δ} →
    {g : Ctx Γ} → {a : Ty g A} → Tm g a t → (s : Sub d g σ) → Tm d (tySub a s) (S.tmSub t σ)
  q : {Γ : S.Ctx} → {A : S.Ty Γ} → {g : Ctx Γ} → (a : Ty g A) →
    Tm (snoc g a) (tySub a (wkSub a)) (S.q A)
  lam : {Γ : S.Ctx} → {A : S.Ty Γ} → {B : S.Ty (S.snoc Γ A)} → {t : S.Tm (S.snoc Γ A) B} →
    {g : Ctx Γ} → {a : Ty g A} → {b : Ty (snoc g a) B} → Tm (snoc g a) b t →
    Tm g (pi a b) (S.lam t)
  app : {Γ : S.Ctx} → {A : S.Ty Γ} → {B : S.Ty (S.snoc Γ A)} → {f : S.Tm Γ (S.pi A B)} →
    {t : S.Tm Γ A} → {g : Ctx Γ} → {a : Ty g A} → {b : Ty (snoc g a) B} → Tm g (pi a b) f →
    (x : Tm g a t) → Tm g (tySub b (oneSub a x)) (S.app f t)
  star : {Γ : S.Ctx} → (g : Ctx Γ) → Tm g (unit g) (S.star Γ)
  codeEmpty : {Γ : S.Ctx} → (g : Ctx Γ) → Tm g (u0 g) (S.codeEmpty Γ)
  codeUnit : {Γ : S.Ctx} → (g : Ctx Γ) → Tm g (u0 g) (S.codeUnit Γ)
  codePi : {Γ : S.Ctx} → {c : S.Tm Γ (S.u0 Γ)} →
    {e : S.Tm (S.snoc Γ (S.el c)) (S.u0 (S.snoc Γ (S.el c)))} → {g : Ctx Γ} →
    (x : Tm g (u0 g) c) → Tm (snoc g (el x)) (u0 (snoc g (el x))) e →
    Tm g (u0 g) (S.codePi c e)
  uSub : {Δ Γ : S.Ctx} → {σ : S.Sub Δ Γ} → {t : S.Tm Δ (S.tySub (S.u0 Γ) σ)} → {d : Ctx Δ} →
    {g : Ctx Γ} → (s : Sub d g σ) → Tm d (tySub (u0 g) s) t → Tm d (u0 d) (S.uSub σ t)

/-- A section of a displayed algebra. A computation rule whose arguments live over a
constructor-formed index is stated for every representative of the section's value at that
index, so that no transport appears in the statement. -/
structure IISection {S : IIAlg.{u₁, u₂, u₃, u₄}} (D : IIDispAlg.{u₁, u₂, u₃, u₄, v₁, v₂, v₃, v₄} S) where
  ctx : (Γ : S.Ctx) → D.Ctx Γ
  sub : {Δ Γ : S.Ctx} → (σ : S.Sub Δ Γ) → D.Sub (ctx Δ) (ctx Γ) σ
  ty : {Γ : S.Ctx} → (A : S.Ty Γ) → D.Ty (ctx Γ) A
  tm : {Γ : S.Ctx} → {A : S.Ty Γ} → (t : S.Tm Γ A) → D.Tm (ctx Γ) (ty A) t
  nil : ctx S.nil = D.nil
  snoc : ∀ (Γ : S.Ctx) (A : S.Ty Γ), ctx (S.snoc Γ A) = D.snoc (ctx Γ) (ty A)
  idSub : ∀ Γ : S.Ctx, sub (S.idSub Γ) ≍ D.idSub (ctx Γ)
  compSub : ∀ {Θ Δ Γ : S.Ctx} (σ : S.Sub Δ Γ) (τ : S.Sub Θ Δ),
    sub (S.compSub σ τ) ≍ D.compSub (sub σ) (sub τ)
  empSub : ∀ Γ : S.Ctx, sub (S.empSub Γ) ≍ D.empSub (ctx Γ)
  tySub : ∀ {Δ Γ : S.Ctx} (A : S.Ty Γ) (σ : S.Sub Δ Γ), ty (S.tySub A σ) ≍ D.tySub (ty A) (sub σ)
  extSub : ∀ {Δ Γ : S.Ctx} (σ : S.Sub Δ Γ) (A : S.Ty Γ) (t : S.Tm Δ (S.tySub A σ))
    (t' : D.Tm (ctx Δ) (D.tySub (ty A) (sub σ)) t), tm t ≍ t' →
    sub (S.extSub σ A t) ≍ D.extSub (sub σ) (ty A) t'
  wkSub : ∀ {Γ : S.Ctx} (A : S.Ty Γ), sub (S.wkSub A) ≍ D.wkSub (ty A)
  oneSub : ∀ {Γ : S.Ctx} (A : S.Ty Γ) (t : S.Tm Γ A), sub (S.oneSub A t) ≍ D.oneSub (ty A) (tm t)
  u0 : ∀ Γ : S.Ctx, ty (S.u0 Γ) ≍ D.u0 (ctx Γ)
  el : ∀ {Γ : S.Ctx} (c : S.Tm Γ (S.u0 Γ)) (c' : D.Tm (ctx Γ) (D.u0 (ctx Γ)) c), tm c ≍ c' →
    ty (S.el c) ≍ D.el c'
  empty : ∀ Γ : S.Ctx, ty (S.empty Γ) ≍ D.empty (ctx Γ)
  unit : ∀ Γ : S.Ctx, ty (S.unit Γ) ≍ D.unit (ctx Γ)
  pi : ∀ {Γ : S.Ctx} (A : S.Ty Γ) (B : S.Ty (S.snoc Γ A))
    (B' : D.Ty (D.snoc (ctx Γ) (ty A)) B), ty B ≍ B' → ty (S.pi A B) ≍ D.pi (ty A) B'
  tmSub : ∀ {Δ Γ : S.Ctx} {A : S.Ty Γ} (t : S.Tm Γ A) (σ : S.Sub Δ Γ),
    tm (S.tmSub t σ) ≍ D.tmSub (tm t) (sub σ)
  q : ∀ {Γ : S.Ctx} (A : S.Ty Γ), tm (S.q A) ≍ D.q (ty A)
  lam : ∀ {Γ : S.Ctx} {A : S.Ty Γ} {B : S.Ty (S.snoc Γ A)} (t : S.Tm (S.snoc Γ A) B)
    (B' : D.Ty (D.snoc (ctx Γ) (ty A)) B) (t' : D.Tm (D.snoc (ctx Γ) (ty A)) B' t),
    ty B ≍ B' → tm t ≍ t' → tm (S.lam t) ≍ D.lam t'
  app : ∀ {Γ : S.Ctx} {A : S.Ty Γ} {B : S.Ty (S.snoc Γ A)} (f : S.Tm Γ (S.pi A B)) (t : S.Tm Γ A)
    (B' : D.Ty (D.snoc (ctx Γ) (ty A)) B) (f' : D.Tm (ctx Γ) (D.pi (ty A) B') f),
    ty B ≍ B' → tm f ≍ f' → tm (S.app f t) ≍ D.app f' (tm t)
  star : ∀ Γ : S.Ctx, tm (S.star Γ) ≍ D.star (ctx Γ)
  codeEmpty : ∀ Γ : S.Ctx, tm (S.codeEmpty Γ) ≍ D.codeEmpty (ctx Γ)
  codeUnit : ∀ Γ : S.Ctx, tm (S.codeUnit Γ) ≍ D.codeUnit (ctx Γ)
  codePi : ∀ {Γ : S.Ctx} (c : S.Tm Γ (S.u0 Γ))
    (e : S.Tm (S.snoc Γ (S.el c)) (S.u0 (S.snoc Γ (S.el c))))
    (c' : D.Tm (ctx Γ) (D.u0 (ctx Γ)) c)
    (e' : D.Tm (D.snoc (ctx Γ) (D.el c')) (D.u0 (D.snoc (ctx Γ) (D.el c'))) e),
    tm c ≍ c' → tm e ≍ e' → tm (S.codePi c e) ≍ D.codePi c' e'
  uSub : ∀ {Δ Γ : S.Ctx} (σ : S.Sub Δ Γ) (t : S.Tm Δ (S.tySub (S.u0 Γ) σ))
    (t' : D.Tm (ctx Δ) (D.tySub (D.u0 (ctx Γ)) (sub σ)) t), tm t ≍ t' →
    tm (S.uSub σ t) ≍ D.uSub (sub σ) t'

theorem IISection.ext {S : IIAlg.{u₁, u₂, u₃, u₄}} {D : IIDispAlg.{u₁, u₂, u₃, u₄, v₁, v₂, v₃, v₄} S}
    {s t : IISection D} (hctx : ∀ Γ, s.ctx Γ = t.ctx Γ)
    (hsub : ∀ {Δ Γ} (σ : S.Sub Δ Γ), s.sub σ ≍ t.sub σ)
    (hty : ∀ {Γ} (A : S.Ty Γ), s.ty A ≍ t.ty A)
    (htm : ∀ {Γ A} (x : S.Tm Γ A), s.tm x ≍ t.tm x) : s = t := by
  cases s with
  | mk c₁ s₁ a₁ m₁ =>
    cases t with
    | mk c₂ s₂ a₂ m₂ =>
      dsimp only at hctx hsub hty htm
      cases (funext hctx : c₁ = c₂)
      have es : @s₁ = @s₂ := by funext Δ Γ σ; exact eq_of_heq (hsub σ)
      cases es
      have ea : @a₁ = @a₂ := by funext Γ A; exact eq_of_heq (hty A)
      cases ea
      have em : @m₁ = @m₂ := by funext Γ A x; exact eq_of_heq (htm x)
      cases em
      rfl

/-- The displayed algebra with constant fibers. -/
def constDisp (S : IIAlg.{u₁, u₂, u₃, u₄}) (B : IIAlg.{v₁, v₂, v₃, v₄}) : IIDispAlg S where
  Ctx _ := B.Ctx
  Sub d g _ := B.Sub d g
  Ty g _ := B.Ty g
  Tm g a _ := B.Tm g a
  nil := B.nil
  snoc := B.snoc
  idSub := B.idSub
  compSub := B.compSub
  empSub := B.empSub
  tySub := B.tySub
  extSub := B.extSub
  wkSub := B.wkSub
  oneSub := B.oneSub
  u0 := B.u0
  el := B.el
  empty := B.empty
  unit := B.unit
  pi := B.pi
  tmSub := B.tmSub
  q := B.q
  lam := B.lam
  app := B.app
  star := B.star
  codeEmpty := B.codeEmpty
  codeUnit := B.codeUnit
  codePi := B.codePi
  uSub := B.uSub

/-! ### Representatives and homomorphisms -/

section Representatives

variable {S : IIAlg.{u₁, u₂, u₃, u₄}} {D : IIDispAlg.{u₁, u₂, u₃, u₄, v₁, v₂, v₃, v₄} S}

/-- A section's value on a type, moved to an equal context. -/
theorem IISection.tyAt (s : IISection D) {Γ : S.Ctx} (A : S.Ty Γ) (g : D.Ctx Γ) (e : s.ctx Γ = g) :
    ∃ a : D.Ty g A, s.ty A ≍ a := by
  cases e; exact ⟨_, .rfl⟩

theorem IISection.tmAt (s : IISection D) {Γ : S.Ctx} {A : S.Ty Γ} (t : S.Tm Γ A) (g : D.Ctx Γ)
    (a : D.Ty g A) (e : s.ctx Γ = g) (f : s.ty A ≍ a) : ∃ u : D.Tm g a t, s.tm t ≍ u := by
  cases e; cases f; exact ⟨_, .rfl⟩

end Representatives

/-- Homomorphisms are sections of the constant displayed algebra. -/
abbrev IIHom (S : IIAlg.{u₁, u₂, u₃, u₄}) (B : IIAlg.{v₁, v₂, v₃, v₄}) :=
  IISection (constDisp S B)

namespace IIHom

variable {S : IIAlg.{u₁, u₂, u₃, u₄}} {B : IIAlg.{v₁, v₂, v₃, v₄}}

abbrev onCtx (h : IIHom S B) (Γ : S.Ctx) : B.Ctx := h.ctx Γ
abbrev onSub (h : IIHom S B) {Δ Γ : S.Ctx} (σ : S.Sub Δ Γ) : B.Sub (h.onCtx Δ) (h.onCtx Γ) := h.sub σ
abbrev onTy (h : IIHom S B) {Γ : S.Ctx} (A : S.Ty Γ) : B.Ty (h.onCtx Γ) := h.ty A
abbrev onTm (h : IIHom S B) {Γ : S.Ctx} {A : S.Ty Γ} (t : S.Tm Γ A) : B.Tm (h.onCtx Γ) (h.onTy A) :=
  h.tm t

protected def id (S : IIAlg.{u₁, u₂, u₃, u₄}) : IIHom S S where
  ctx Γ := Γ
  sub σ := σ
  ty A := A
  tm t := t
  nil := rfl
  snoc _ _ := rfl
  idSub _ := .rfl
  compSub _ _ := .rfl
  empSub _ := .rfl
  tySub _ _ := .rfl
  extSub _ _ _ _ e := by cases e; exact .rfl
  wkSub _ := .rfl
  oneSub _ _ := .rfl
  u0 _ := .rfl
  el _ _ e := by cases e; exact .rfl
  empty _ := .rfl
  unit _ := .rfl
  pi _ _ _ e := by cases e; exact .rfl
  tmSub _ _ := .rfl
  q _ := .rfl
  lam _ _ _ e f := by cases e; cases f; exact .rfl
  app _ _ _ _ e f := by cases e; cases f; exact .rfl
  star _ := .rfl
  codeEmpty _ := .rfl
  codeUnit _ := .rfl
  codePi _ _ _ _ e f := by cases e; cases f; exact .rfl
  uSub _ _ _ e := by cases e; exact .rfl

section Comp

universe w₁ w₂ w₃ w₄ x₁ x₂ x₃ x₄

variable {C : IIAlg.{w₁, w₂, w₃, w₄}}

private theorem subH (g : IIHom B C) {Δ Δ' Γ Γ' : B.Ctx} {σ : B.Sub Δ Γ} {σ' : B.Sub Δ' Γ'}
    (e : Δ = Δ') (f : Γ = Γ') (h : σ ≍ σ') : g.sub σ ≍ g.sub σ' := by
  cases e; cases f; cases h; exact .rfl

private theorem tyH (g : IIHom B C) {Γ Γ' : B.Ctx} {A : B.Ty Γ} {A' : B.Ty Γ'} (e : Γ = Γ')
    (h : A ≍ A') : g.ty A ≍ g.ty A' := by
  cases e; cases h; exact .rfl

private theorem tmH (g : IIHom B C) {Γ Γ' : B.Ctx} {A : B.Ty Γ} {A' : B.Ty Γ'} {t : B.Tm Γ A}
    {t' : B.Tm Γ' A'} (e : Γ = Γ') (f : A ≍ A') (h : t ≍ t') : g.tm t ≍ g.tm t' := by
  cases e; cases f; cases h; exact .rfl

private theorem tySubH {Δ Δ' Γ Γ' : B.Ctx} {A : B.Ty Γ} {A' : B.Ty Γ'} {σ : B.Sub Δ Γ}
    {σ' : B.Sub Δ' Γ'} (e : Δ = Δ') (f : Γ = Γ') (h : A ≍ A') (k : σ ≍ σ') :
    B.tySub A σ ≍ B.tySub A' σ' := by
  cases e; cases f; cases h; cases k; exact .rfl

variable {S : IIAlg.{x₁, x₂, x₃, x₄}}

protected def comp (g : IIHom B C) (f : IIHom S B) : IIHom S C where
  ctx Γ := g.ctx (f.ctx Γ)
  sub σ := g.sub (f.sub σ)
  ty A := g.ty (f.ty A)
  tm t := g.tm (f.tm t)
  nil := (congrArg g.ctx f.nil).trans g.nil
  snoc Γ A := (congrArg g.ctx (f.snoc Γ A)).trans (g.snoc _ _)
  idSub Γ := (subH g rfl rfl (f.idSub Γ)).trans (g.idSub _)
  compSub σ τ := (subH g rfl rfl (f.compSub σ τ)).trans (g.compSub _ _)
  empSub Γ := (subH g rfl f.nil (f.empSub Γ)).trans (g.empSub _)
  tySub A σ := (tyH g rfl (f.tySub A σ)).trans (g.tySub _ _)
  extSub {Δ Γ} σ A t t' e := by
    obtain ⟨u, eu⟩ := f.tmAt t _ (B.tySub (f.ty A) (f.sub σ)) rfl (f.tySub A σ)
    exact (subH g rfl (f.snoc Γ A) (f.extSub σ A t u eu)).trans
      (g.extSub _ _ u t' ((tmH g rfl (f.tySub A σ) eu).symm.trans e))
  wkSub {Γ} A := (subH g (f.snoc Γ A) rfl (f.wkSub A)).trans (g.wkSub _)
  oneSub {Γ} A t := (subH g rfl (f.snoc Γ A) (f.oneSub A t)).trans (g.oneSub _ _)
  u0 Γ := (tyH g rfl (f.u0 Γ)).trans (g.u0 _)
  el {Γ} c c' e := by
    obtain ⟨u, eu⟩ := f.tmAt c _ (B.u0 (f.ctx Γ)) rfl (f.u0 Γ)
    exact (tyH g rfl (f.el c u eu)).trans (g.el u c' ((tmH g rfl (f.u0 Γ) eu).symm.trans e))
  empty Γ := (tyH g rfl (f.empty Γ)).trans (g.empty _)
  unit Γ := (tyH g rfl (f.unit Γ)).trans (g.unit _)
  pi {Γ} A D D' e := by
    obtain ⟨b, eb⟩ := f.tyAt D _ (f.snoc Γ A)
    exact (tyH g rfl (f.pi A D b eb)).trans
      (g.pi _ b D' ((tyH g (f.snoc Γ A) eb).symm.trans e))
  tmSub t σ := (tmH g rfl (f.tySub _ σ) (f.tmSub t σ)).trans (g.tmSub _ _)
  q {Γ} A := (tmH g (f.snoc Γ A)
    ((f.tySub A _).trans (tySubH (f.snoc Γ A) rfl .rfl (f.wkSub A))) (f.q A)).trans (g.q _)
  lam {Γ A D} t D' t' eD et := by
    obtain ⟨b, eb⟩ := f.tyAt D _ (f.snoc Γ A)
    obtain ⟨u, eu⟩ := f.tmAt t _ b (f.snoc Γ A) eb
    exact (tmH g rfl (f.pi A D b eb) (f.lam t b u eb eu)).trans
      (g.lam u D' t' ((tyH g (f.snoc Γ A) eb).symm.trans eD)
        ((tmH g (f.snoc Γ A) eb eu).symm.trans et))
  app {Γ A D} h t D' h' eD eh := by
    obtain ⟨b, eb⟩ := f.tyAt D _ (f.snoc Γ A)
    obtain ⟨v, ev⟩ := f.tmAt h _ (B.pi (f.ty A) b) rfl (f.pi A D b eb)
    exact (tmH g rfl ((f.tySub D _).trans (tySubH rfl (f.snoc Γ A) eb (f.oneSub A t)))
        (f.app h t b v eb ev)).trans
      (g.app v (f.tm t) D' h' ((tyH g (f.snoc Γ A) eb).symm.trans eD)
        ((tmH g rfl (f.pi A D b eb) ev).symm.trans eh))
  star Γ := (tmH g rfl (f.unit Γ) (f.star Γ)).trans (g.star _)
  codeEmpty Γ := (tmH g rfl (f.u0 Γ) (f.codeEmpty Γ)).trans (g.codeEmpty _)
  codeUnit Γ := (tmH g rfl (f.u0 Γ) (f.codeUnit Γ)).trans (g.codeUnit _)
  codePi {Γ} c e c' e' ec ee := by
    obtain ⟨v, ev⟩ := f.tmAt c _ (B.u0 (f.ctx Γ)) rfl (f.u0 Γ)
    have eΔ : f.ctx (S.snoc Γ (S.el c)) = B.snoc (f.ctx Γ) (B.el v) :=
      (f.snoc Γ (S.el c)).trans (congrArg (B.snoc (f.ctx Γ)) (eq_of_heq (f.el c v ev)))
    have eU : f.ty (S.u0 (S.snoc Γ (S.el c))) ≍ B.u0 (B.snoc (f.ctx Γ) (B.el v)) :=
      (f.u0 _).trans (by rw [eΔ]; exact .rfl)
    obtain ⟨z, ez⟩ := f.tmAt e _ _ eΔ eU
    exact (tmH g rfl (f.u0 Γ) (f.codePi c e v z ev ez)).trans
      (g.codePi v z c' e' ((tmH g rfl (f.u0 Γ) ev).symm.trans ec)
        ((tmH g eΔ eU ez).symm.trans ee))
  uSub {Δ Γ} σ t t' e := by
    have eC : f.ty (S.tySub (S.u0 Γ) σ) ≍ B.tySub (B.u0 (f.ctx Γ)) (f.sub σ) :=
      (f.tySub _ σ).trans (tySubH rfl rfl (f.u0 Γ) .rfl)
    obtain ⟨u, eu⟩ := f.tmAt t _ _ rfl eC
    exact (tmH g rfl (f.u0 Δ) (f.uSub σ t u eu)).trans
      (g.uSub _ u t' ((tmH g rfl eC eu).symm.trans e))

end Comp

section Laws

universe w₁ w₂ w₃ w₄ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄

variable {A : IIAlg.{w₁, w₂, w₃, w₄}} {C : IIAlg.{x₁, x₂, x₃, x₄}} {E : IIAlg.{y₁, y₂, y₃, y₄}}

theorem id_comp (f : IIHom A B) : (IIHom.id B).comp f = f := rfl

theorem comp_id (f : IIHom A B) : f.comp (IIHom.id A) = f := rfl

theorem comp_assoc (h : IIHom C E) (g : IIHom B C) (f : IIHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end Laws

end IIHom

/-! ## 2. Raw syntax -/

mutual
/-- Raw contexts. Every raw constructor records the indices of its typing rule. -/
inductive PreCtx : Type where
  | nil
  | snoc (Γ : PreCtx) (A : PreTy)
inductive PreSub : Type where
  | idS (Γ : PreCtx)
  | comp (Θ Δ Γ : PreCtx) (σ τ : PreSub)
  | emp (Γ : PreCtx)
  | ext (Δ Γ : PreCtx) (σ : PreSub) (A : PreTy) (t : PreTm)
  | wk (Γ : PreCtx) (A : PreTy)
  | one (Γ : PreCtx) (A : PreTy) (t : PreTm)
inductive PreTy : Type where
  | sub (Δ Γ : PreCtx) (A : PreTy) (σ : PreSub)
  | u0 (Γ : PreCtx)
  | el (Γ : PreCtx) (c : PreTm)
  | empty (Γ : PreCtx)
  | unit (Γ : PreCtx)
  | pi (Γ : PreCtx) (A B : PreTy)
inductive PreTm : Type where
  | sub (Δ Γ : PreCtx) (A : PreTy) (t : PreTm) (σ : PreSub)
  | q (Γ : PreCtx) (A : PreTy)
  | lam (Γ : PreCtx) (A B : PreTy) (t : PreTm)
  | app (Γ : PreCtx) (A B : PreTy) (f t : PreTm)
  | star (Γ : PreCtx)
  | codeEmpty (Γ : PreCtx)
  | codeUnit (Γ : PreCtx)
  | codePi (Γ : PreCtx) (c e : PreTm)
  | uSub (Δ Γ : PreCtx) (σ : PreSub) (t : PreTm)
end

deriving instance DecidableEq for PreCtx, PreSub, PreTy, PreTm

/-! ### Encoding in the description universe -/

inductive PreSort : Type where
  | ctx
  | sub
  | ty
  | tm

abbrev PreOf : PreSort → Type
  | .ctx => PreCtx
  | .sub => PreSub
  | .ty => PreTy
  | .tm => PreTm

private abbrev rc : IDesc PreSort := .recVar .ctx
private abbrev rs : IDesc PreSort := .recVar .sub
private abbrev ra : IDesc PreSort := .recVar .ty
private abbrev rt : IDesc PreSort := .recVar .tm

/-- The raw syntax as an indexed strictly positive description. Summands follow the
constructor order. -/
def preFam : IFam PreSort
  | .ctx => .sum .unit (.prod rc ra)
  | .sub =>
      .sum rc <| .sum (.prod rc (.prod rc (.prod rc (.prod rs rs)))) <| .sum rc <|
      .sum (.prod rc (.prod rc (.prod rs (.prod ra rt)))) <|
      .sum (.prod rc ra) (.prod rc (.prod ra rt))
  | .ty =>
      .sum (.prod rc (.prod rc (.prod ra rs))) <| .sum rc <| .sum (.prod rc rt) <|
      .sum rc <| .sum rc (.prod rc (.prod ra ra))
  | .tm =>
      .sum (.prod rc (.prod rc (.prod ra (.prod rt rs)))) <| .sum (.prod rc ra) <|
      .sum (.prod rc (.prod ra (.prod ra rt))) <|
      .sum (.prod rc (.prod ra (.prod ra (.prod rt rt)))) <| .sum rc <| .sum rc <| .sum rc <|
      .sum (.prod rc (.prod rt rt)) (.prod rc (.prod rc (.prod rs rt)))

mutual
def encCtx : PreCtx → IMu preFam .ctx
  | .nil => IMu.mk (F := preFam) (i := .ctx) (.inl ⟨⟩)
  | .snoc Γ A => IMu.mk (F := preFam) (i := .ctx) (.inr (encCtx Γ, encTy A))
def encSub : PreSub → IMu preFam .sub
  | .idS Γ => IMu.mk (F := preFam) (i := .sub) (.inl (encCtx Γ))
  | .comp Θ Δ Γ σ τ => IMu.mk (F := preFam) (i := .sub)
      (.inr (.inl (encCtx Θ, encCtx Δ, encCtx Γ, encSub σ, encSub τ)))
  | .emp Γ => IMu.mk (F := preFam) (i := .sub) (.inr (.inr (.inl (encCtx Γ))))
  | .ext Δ Γ σ A t => IMu.mk (F := preFam) (i := .sub)
      (.inr (.inr (.inr (.inl (encCtx Δ, encCtx Γ, encSub σ, encTy A, encTm t)))))
  | .wk Γ A => IMu.mk (F := preFam) (i := .sub) (.inr (.inr (.inr (.inr (.inl (encCtx Γ, encTy A))))))
  | .one Γ A t => IMu.mk (F := preFam) (i := .sub)
      (.inr (.inr (.inr (.inr (.inr (encCtx Γ, encTy A, encTm t))))))
def encTy : PreTy → IMu preFam .ty
  | .sub Δ Γ A σ => IMu.mk (F := preFam) (i := .ty) (.inl (encCtx Δ, encCtx Γ, encTy A, encSub σ))
  | .u0 Γ => IMu.mk (F := preFam) (i := .ty) (.inr (.inl (encCtx Γ)))
  | .el Γ c => IMu.mk (F := preFam) (i := .ty) (.inr (.inr (.inl (encCtx Γ, encTm c))))
  | .empty Γ => IMu.mk (F := preFam) (i := .ty) (.inr (.inr (.inr (.inl (encCtx Γ)))))
  | .unit Γ => IMu.mk (F := preFam) (i := .ty) (.inr (.inr (.inr (.inr (.inl (encCtx Γ))))))
  | .pi Γ A B => IMu.mk (F := preFam) (i := .ty)
      (.inr (.inr (.inr (.inr (.inr (encCtx Γ, encTy A, encTy B))))))
def encTm : PreTm → IMu preFam .tm
  | .sub Δ Γ A t σ => IMu.mk (F := preFam) (i := .tm)
      (.inl (encCtx Δ, encCtx Γ, encTy A, encTm t, encSub σ))
  | .q Γ A => IMu.mk (F := preFam) (i := .tm) (.inr (.inl (encCtx Γ, encTy A)))
  | .lam Γ A B t => IMu.mk (F := preFam) (i := .tm)
      (.inr (.inr (.inl (encCtx Γ, encTy A, encTy B, encTm t))))
  | .app Γ A B f t => IMu.mk (F := preFam) (i := .tm)
      (.inr (.inr (.inr (.inl (encCtx Γ, encTy A, encTy B, encTm f, encTm t)))))
  | .star Γ => IMu.mk (F := preFam) (i := .tm) (.inr (.inr (.inr (.inr (.inl (encCtx Γ))))))
  | .codeEmpty Γ => IMu.mk (F := preFam) (i := .tm)
      (.inr (.inr (.inr (.inr (.inr (.inl (encCtx Γ)))))))
  | .codeUnit Γ => IMu.mk (F := preFam) (i := .tm)
      (.inr (.inr (.inr (.inr (.inr (.inr (.inl (encCtx Γ))))))))
  | .codePi Γ c e => IMu.mk (F := preFam) (i := .tm)
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (encCtx Γ, encTm c, encTm e)))))))))
  | .uSub Δ Γ σ t => IMu.mk (F := preFam) (i := .tm)
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (encCtx Δ, encCtx Γ, encSub σ, encTm t)))))))))
end

def enc : (i : PreSort) → PreOf i → IMu preFam i
  | .ctx => encCtx
  | .sub => encSub
  | .ty => encTy
  | .tm => encTm

def decLayer : (i : PreSort) → IInterp (preFam i) PreOf → PreOf i
  | .ctx, .inl _ => .nil
  | .ctx, .inr (Γ, A) => .snoc Γ A
  | .sub, .inl Γ => .idS Γ
  | .sub, .inr (.inl (Θ, Δ, Γ, σ, τ)) => .comp Θ Δ Γ σ τ
  | .sub, .inr (.inr (.inl Γ)) => .emp Γ
  | .sub, .inr (.inr (.inr (.inl (Δ, Γ, σ, A, t)))) => .ext Δ Γ σ A t
  | .sub, .inr (.inr (.inr (.inr (.inl (Γ, A))))) => .wk Γ A
  | .sub, .inr (.inr (.inr (.inr (.inr (Γ, A, t))))) => .one Γ A t
  | .ty, .inl (Δ, Γ, A, σ) => .sub Δ Γ A σ
  | .ty, .inr (.inl Γ) => .u0 Γ
  | .ty, .inr (.inr (.inl (Γ, c))) => .el Γ c
  | .ty, .inr (.inr (.inr (.inl Γ))) => .empty Γ
  | .ty, .inr (.inr (.inr (.inr (.inl Γ)))) => .unit Γ
  | .ty, .inr (.inr (.inr (.inr (.inr (Γ, A, B))))) => .pi Γ A B
  | .tm, .inl (Δ, Γ, A, t, σ) => .sub Δ Γ A t σ
  | .tm, .inr (.inl (Γ, A)) => .q Γ A
  | .tm, .inr (.inr (.inl (Γ, A, B, t))) => .lam Γ A B t
  | .tm, .inr (.inr (.inr (.inl (Γ, A, B, f, t)))) => .app Γ A B f t
  | .tm, .inr (.inr (.inr (.inr (.inl Γ)))) => .star Γ
  | .tm, .inr (.inr (.inr (.inr (.inr (.inl Γ))))) => .codeEmpty Γ
  | .tm, .inr (.inr (.inr (.inr (.inr (.inr (.inl Γ)))))) => .codeUnit Γ
  | .tm, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (Γ, c, e)))))))) => .codePi Γ c e
  | .tm, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (Δ, Γ, σ, t)))))))) => .uSub Δ Γ σ t

def dec (i : PreSort) : IMu preFam i → PreOf i :=
  foldIMu preFam decLayer

theorem dec_mk (i : PreSort) (xs : IInterp (preFam i) (IMu preFam)) :
    dec i (IMu.mk xs) = decLayer i (ifmap (preFam i) dec xs) :=
  foldIMu_beta preFam decLayer xs

private theorem ap1 {α0 β : Type} (f : α0 → β) {a0 b0 : α0}
    (h0 : a0 = b0) : f a0 = f b0 := by
  cases h0; rfl

private theorem ap2 {α0 α1 β : Type} (f : α0 → α1 → β) {a0 b0 : α0} {a1 b1 : α1}
    (h0 : a0 = b0) (h1 : a1 = b1) : f a0 a1 = f b0 b1 := by
  cases h0; cases h1; rfl

private theorem ap3 {α0 α1 α2 β : Type} (f : α0 → α1 → α2 → β) {a0 b0 : α0} {a1 b1 : α1} {a2 b2 : α2}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) : f a0 a1 a2 = f b0 b1 b2 := by
  cases h0; cases h1; cases h2; rfl

private theorem ap4 {α0 α1 α2 α3 β : Type} (f : α0 → α1 → α2 → α3 → β) {a0 b0 : α0} {a1 b1 : α1} {a2 b2 : α2} {a3 b3 : α3}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) : f a0 a1 a2 a3 = f b0 b1 b2 b3 := by
  cases h0; cases h1; cases h2; cases h3; rfl

private theorem ap5 {α0 α1 α2 α3 α4 β : Type} (f : α0 → α1 → α2 → α3 → α4 → β) {a0 b0 : α0} {a1 b1 : α1} {a2 b2 : α2} {a3 b3 : α3} {a4 b4 : α4}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) : f a0 a1 a2 a3 a4 = f b0 b1 b2 b3 b4 := by
  cases h0; cases h1; cases h2; cases h3; cases h4; rfl

mutual
theorem dec_encCtx : (Γ : PreCtx) → dec .ctx (encCtx Γ) = Γ
  | .nil => dec_mk _ _
  | .snoc Γ A => (dec_mk _ _).trans
      (ap2 PreCtx.snoc (dec_encCtx Γ) (dec_encTy A))
theorem dec_encSub : (σ : PreSub) → dec .sub (encSub σ) = σ
  | .idS Γ => (dec_mk _ _).trans
      (ap1 PreSub.idS (dec_encCtx Γ))
  | .comp Θ Δ Γ σ τ => (dec_mk _ _).trans
      (ap5 PreSub.comp (dec_encCtx Θ) (dec_encCtx Δ) (dec_encCtx Γ) (dec_encSub σ) (dec_encSub τ))
  | .emp Γ => (dec_mk _ _).trans
      (ap1 PreSub.emp (dec_encCtx Γ))
  | .ext Δ Γ σ A t => (dec_mk _ _).trans
      (ap5 PreSub.ext (dec_encCtx Δ) (dec_encCtx Γ) (dec_encSub σ) (dec_encTy A) (dec_encTm t))
  | .wk Γ A => (dec_mk _ _).trans
      (ap2 PreSub.wk (dec_encCtx Γ) (dec_encTy A))
  | .one Γ A t => (dec_mk _ _).trans
      (ap3 PreSub.one (dec_encCtx Γ) (dec_encTy A) (dec_encTm t))
theorem dec_encTy : (A : PreTy) → dec .ty (encTy A) = A
  | .sub Δ Γ A σ => (dec_mk _ _).trans
      (ap4 PreTy.sub (dec_encCtx Δ) (dec_encCtx Γ) (dec_encTy A) (dec_encSub σ))
  | .u0 Γ => (dec_mk _ _).trans
      (ap1 PreTy.u0 (dec_encCtx Γ))
  | .el Γ c => (dec_mk _ _).trans
      (ap2 PreTy.el (dec_encCtx Γ) (dec_encTm c))
  | .empty Γ => (dec_mk _ _).trans
      (ap1 PreTy.empty (dec_encCtx Γ))
  | .unit Γ => (dec_mk _ _).trans
      (ap1 PreTy.unit (dec_encCtx Γ))
  | .pi Γ A B => (dec_mk _ _).trans
      (ap3 PreTy.pi (dec_encCtx Γ) (dec_encTy A) (dec_encTy B))
theorem dec_encTm : (t : PreTm) → dec .tm (encTm t) = t
  | .sub Δ Γ A t σ => (dec_mk _ _).trans
      (ap5 PreTm.sub (dec_encCtx Δ) (dec_encCtx Γ) (dec_encTy A) (dec_encTm t) (dec_encSub σ))
  | .q Γ A => (dec_mk _ _).trans
      (ap2 PreTm.q (dec_encCtx Γ) (dec_encTy A))
  | .lam Γ A B t => (dec_mk _ _).trans
      (ap4 PreTm.lam (dec_encCtx Γ) (dec_encTy A) (dec_encTy B) (dec_encTm t))
  | .app Γ A B f t => (dec_mk _ _).trans
      (ap5 PreTm.app (dec_encCtx Γ) (dec_encTy A) (dec_encTy B) (dec_encTm f) (dec_encTm t))
  | .star Γ => (dec_mk _ _).trans
      (ap1 PreTm.star (dec_encCtx Γ))
  | .codeEmpty Γ => (dec_mk _ _).trans
      (ap1 PreTm.codeEmpty (dec_encCtx Γ))
  | .codeUnit Γ => (dec_mk _ _).trans
      (ap1 PreTm.codeUnit (dec_encCtx Γ))
  | .codePi Γ c e => (dec_mk _ _).trans
      (ap3 PreTm.codePi (dec_encCtx Γ) (dec_encTm c) (dec_encTm e))
  | .uSub Δ Γ σ t => (dec_mk _ _).trans
      (ap4 PreTm.uSub (dec_encCtx Δ) (dec_encCtx Γ) (dec_encSub σ) (dec_encTm t))
end

theorem dec_enc : (i : PreSort) → (x : PreOf i) → dec i (enc i x) = x
  | .ctx => dec_encCtx
  | .sub => dec_encSub
  | .ty => dec_encTy
  | .tm => dec_encTm

theorem enc_decLayer : (i : PreSort) → (xs : IInterp (preFam i) PreOf) →
    enc i (decLayer i xs) = IMu.mk (ifmap (preFam i) enc xs)
  | .ctx, .inl _ => rfl
  | .ctx, .inr _ => rfl
  | .sub, .inl _ => rfl
  | .sub, .inr (.inl _) => rfl
  | .sub, .inr (.inr (.inl _)) => rfl
  | .sub, .inr (.inr (.inr (.inl _))) => rfl
  | .sub, .inr (.inr (.inr (.inr (.inl _)))) => rfl
  | .sub, .inr (.inr (.inr (.inr (.inr _)))) => rfl
  | .ty, .inl _ => rfl
  | .ty, .inr (.inl _) => rfl
  | .ty, .inr (.inr (.inl _)) => rfl
  | .ty, .inr (.inr (.inr (.inl _))) => rfl
  | .ty, .inr (.inr (.inr (.inr (.inl _)))) => rfl
  | .ty, .inr (.inr (.inr (.inr (.inr _)))) => rfl
  | .tm, .inl _ => rfl
  | .tm, .inr (.inl _) => rfl
  | .tm, .inr (.inr (.inl _)) => rfl
  | .tm, .inr (.inr (.inr (.inl _))) => rfl
  | .tm, .inr (.inr (.inr (.inr (.inl _)))) => rfl
  | .tm, .inr (.inr (.inr (.inr (.inr (.inl _))))) => rfl
  | .tm, .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => rfl
  | .tm, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))) => rfl
  | .tm, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _))))))) => rfl

theorem enc_dec (i : PreSort) (m : IMu preFam i) : enc i (dec i m) = m := by
  have h₁ : foldIMu preFam (fun _ => IMu.mk) m = enc i (dec i m) :=
    foldIMu_unique preFam _ (fun j x => enc j (dec j x)) (fun j xs => by
      rw [dec_mk, enc_decLayer, ← IDesc.ifmap_comp]) m
  have h₂ : foldIMu preFam (fun _ => IMu.mk) m = m :=
    foldIMu_unique preFam _ (fun _ x => x) (fun j xs => by
      exact (congrArg IMu.mk (IDesc.ifmap_id (preFam j) xs)).symm) m
  exact h₁.symm.trans h₂

/-- Raw syntax of each sort is the corresponding fiber of the indexed initial algebra. -/
def preEquiv (i : PreSort) : Equiv (PreOf i) (IMu preFam i) :=
  ⟨enc i, dec i, dec_enc i, enc_dec i⟩

/-- A single unindexed description whose root summand records the sort. -/
def preDesc : Desc :=
  .sum (erase (preFam .ctx)) <| .sum (erase (preFam .sub)) <|
    .sum (erase (preFam .ty)) (erase (preFam .tm))

def forgetSort : {i : PreSort} → IMu preFam i → Desc.Mu preDesc
  | .ctx, .sup s k => .sup (.inl s) fun p => forgetSort (k p)
  | .sub, .sup s k => .sup (.inr (.inl s)) fun p => forgetSort (k p)
  | .ty, .sup s k => .sup (.inr (.inr (.inl s))) fun p => forgetSort (k p)
  | .tm, .sup s k => .sup (.inr (.inr (.inr s))) fun p => forgetSort (k p)

private theorem w_sup_inj {S : Type} {P : S → Type} {s t : S} {k : P s → Desc.W S P}
    {l : P t → Desc.W S P} (h : Desc.W.sup s k = Desc.W.sup t l) : s = t ∧ k ≍ l := by
  cases h; exact ⟨rfl, .rfl⟩

theorem forgetSort_injective {i : PreSort} (x : IMu preFam i) :
    ∀ y : IMu preFam i, forgetSort x = forgetSort y → x = y := by
  induction x with
  | @sup i s k ih =>
    intro y h
    cases y with
    | sup t l =>
      cases i <;>
      · obtain ⟨hs, hk⟩ := w_sup_inj h
        cases hs
        exact congrArg (IDesc.IW.sup s) (funext fun p => ih p (l p) (congrFun (eq_of_heq hk) p))

/-- Embedding of raw syntax into `Desc.Mu`. -/
def embedPre (i : PreSort) (x : PreOf i) : Desc.Mu preDesc :=
  forgetSort (enc i x)

theorem embedPre_injective (i : PreSort) (x y : PreOf i) (h : embedPre i x = embedPre i y) : x = y :=
  (dec_enc i x).symm.trans ((congrArg (dec i) (forgetSort_injective _ _ h)).trans (dec_enc i y))

/-! ## 3. Well-formedness and the intrinsic syntax -/

mutual
def WfCtx : PreCtx → Prop
  | .nil => True
  | .snoc Γ A => WfCtx Γ ∧ WfTy Γ A
termination_by structural Γ => Γ
/-- `WfSub Δ Γ σ`: the raw substitution `σ` goes from `Δ` to `Γ`. -/
def WfSub (Δ' Γ' : PreCtx) : PreSub → Prop
  | .idS Γ => Δ' = Γ ∧ Γ' = Γ ∧ WfCtx Γ
  | .comp Θ Δ Γ σ τ => Δ' = Θ ∧ Γ' = Γ ∧ WfCtx Θ ∧ WfCtx Δ ∧ WfCtx Γ ∧ WfSub Δ Γ σ ∧ WfSub Θ Δ τ
  | .emp Γ => Δ' = Γ ∧ Γ' = .nil ∧ WfCtx Γ
  | .ext Δ Γ σ A t => Δ' = Δ ∧ Γ' = .snoc Γ A ∧ WfCtx Δ ∧ WfCtx Γ ∧ WfSub Δ Γ σ ∧ WfTy Γ A ∧
      WfTm Δ (.sub Δ Γ A σ) t
  | .wk Γ A => Δ' = .snoc Γ A ∧ Γ' = Γ ∧ WfCtx Γ ∧ WfTy Γ A
  | .one Γ A t => Δ' = Γ ∧ Γ' = .snoc Γ A ∧ WfCtx Γ ∧ WfTy Γ A ∧ WfTm Γ A t
termination_by structural σ => σ
def WfTy (Γ' : PreCtx) : PreTy → Prop
  | .sub Δ Γ A σ => Γ' = Δ ∧ WfCtx Δ ∧ WfCtx Γ ∧ WfTy Γ A ∧ WfSub Δ Γ σ
  | .u0 Γ => Γ' = Γ ∧ WfCtx Γ
  | .el Γ c => Γ' = Γ ∧ WfCtx Γ ∧ WfTm Γ (.u0 Γ) c
  | .empty Γ => Γ' = Γ ∧ WfCtx Γ
  | .unit Γ => Γ' = Γ ∧ WfCtx Γ
  | .pi Γ A B => Γ' = Γ ∧ WfCtx Γ ∧ WfTy Γ A ∧ WfTy (.snoc Γ A) B
termination_by structural A => A
/-- `WfTm Γ C t`: the raw term `t` has type `C` in `Γ`. -/
def WfTm (Γ' : PreCtx) (C : PreTy) : PreTm → Prop
  | .sub Δ Γ A t σ => Γ' = Δ ∧ C = .sub Δ Γ A σ ∧ WfCtx Δ ∧ WfCtx Γ ∧ WfTy Γ A ∧ WfTm Γ A t ∧
      WfSub Δ Γ σ
  | .q Γ A => Γ' = .snoc Γ A ∧ C = .sub (.snoc Γ A) Γ A (.wk Γ A) ∧ WfCtx Γ ∧ WfTy Γ A
  | .lam Γ A B t => Γ' = Γ ∧ C = .pi Γ A B ∧ WfCtx Γ ∧ WfTy Γ A ∧ WfTy (.snoc Γ A) B ∧
      WfTm (.snoc Γ A) B t
  | .app Γ A B f t => Γ' = Γ ∧ C = .sub Γ (.snoc Γ A) B (.one Γ A t) ∧ WfCtx Γ ∧ WfTy Γ A ∧
      WfTy (.snoc Γ A) B ∧ WfTm Γ (.pi Γ A B) f ∧ WfTm Γ A t
  | .star Γ => Γ' = Γ ∧ C = .unit Γ ∧ WfCtx Γ
  | .codeEmpty Γ => Γ' = Γ ∧ C = .u0 Γ ∧ WfCtx Γ
  | .codeUnit Γ => Γ' = Γ ∧ C = .u0 Γ ∧ WfCtx Γ
  | .codePi Γ c e => Γ' = Γ ∧ C = .u0 Γ ∧ WfCtx Γ ∧ WfTm Γ (.u0 Γ) c ∧
      WfTm (.snoc Γ (.el Γ c)) (.u0 (.snoc Γ (.el Γ c))) e
  | .uSub Δ Γ σ t => Γ' = Δ ∧ C = .u0 Δ ∧ WfCtx Δ ∧ WfCtx Γ ∧ WfSub Δ Γ σ ∧
      WfTm Δ (.sub Δ Γ (.u0 Γ) σ) t
termination_by structural t => t
end

private abbrev dand {a b : Prop} (x : Decidable a) (y : Decidable b) : Decidable (a ∧ b) :=
  @instDecidableAnd a b x y

mutual
def decWfCtx : (Γ : PreCtx) → Decidable (WfCtx Γ)
  | .nil => instDecidableTrue
  | .snoc Γ A => dand (decWfCtx Γ) (decWfTy Γ A)
termination_by structural Γ => Γ
def decWfSub (Δ' Γ' : PreCtx) : (σ : PreSub) → Decidable (WfSub Δ' Γ' σ)
  | .idS Γ => dand (decEq Δ' Γ) (dand (decEq Γ' Γ) (decWfCtx Γ))
  | .comp Θ Δ Γ σ τ => dand (decEq Δ' Θ) (dand (decEq Γ' Γ) (dand (decWfCtx Θ) (dand (decWfCtx Δ)
      (dand (decWfCtx Γ) (dand (decWfSub Δ Γ σ) (decWfSub Θ Δ τ))))))
  | .emp Γ => dand (decEq Δ' Γ) (dand (decEq Γ' .nil) (decWfCtx Γ))
  | .ext Δ Γ σ A t => dand (decEq Δ' Δ) (dand (decEq Γ' (.snoc Γ A)) (dand (decWfCtx Δ)
      (dand (decWfCtx Γ) (dand (decWfSub Δ Γ σ) (dand (decWfTy Γ A)
      (decWfTm Δ (.sub Δ Γ A σ) t))))))
  | .wk Γ A => dand (decEq Δ' (.snoc Γ A)) (dand (decEq Γ' Γ) (dand (decWfCtx Γ) (decWfTy Γ A)))
  | .one Γ A t => dand (decEq Δ' Γ) (dand (decEq Γ' (.snoc Γ A)) (dand (decWfCtx Γ)
      (dand (decWfTy Γ A) (decWfTm Γ A t))))
termination_by structural σ => σ
def decWfTy (Γ' : PreCtx) : (A : PreTy) → Decidable (WfTy Γ' A)
  | .sub Δ Γ A σ => dand (decEq Γ' Δ) (dand (decWfCtx Δ) (dand (decWfCtx Γ)
      (dand (decWfTy Γ A) (decWfSub Δ Γ σ))))
  | .u0 Γ => dand (decEq Γ' Γ) (decWfCtx Γ)
  | .el Γ c => dand (decEq Γ' Γ) (dand (decWfCtx Γ) (decWfTm Γ (.u0 Γ) c))
  | .empty Γ => dand (decEq Γ' Γ) (decWfCtx Γ)
  | .unit Γ => dand (decEq Γ' Γ) (decWfCtx Γ)
  | .pi Γ A B => dand (decEq Γ' Γ) (dand (decWfCtx Γ) (dand (decWfTy Γ A) (decWfTy (.snoc Γ A) B)))
termination_by structural A => A
def decWfTm (Γ' : PreCtx) (C : PreTy) : (t : PreTm) → Decidable (WfTm Γ' C t)
  | .sub Δ Γ A t σ => dand (decEq Γ' Δ) (dand (decEq C (.sub Δ Γ A σ)) (dand (decWfCtx Δ)
      (dand (decWfCtx Γ) (dand (decWfTy Γ A) (dand (decWfTm Γ A t) (decWfSub Δ Γ σ))))))
  | .q Γ A => dand (decEq Γ' (.snoc Γ A)) (dand (decEq C (.sub (.snoc Γ A) Γ A (.wk Γ A)))
      (dand (decWfCtx Γ) (decWfTy Γ A)))
  | .lam Γ A B t => dand (decEq Γ' Γ) (dand (decEq C (.pi Γ A B)) (dand (decWfCtx Γ)
      (dand (decWfTy Γ A) (dand (decWfTy (.snoc Γ A) B) (decWfTm (.snoc Γ A) B t)))))
  | .app Γ A B f t => dand (decEq Γ' Γ) (dand (decEq C (.sub Γ (.snoc Γ A) B (.one Γ A t)))
      (dand (decWfCtx Γ) (dand (decWfTy Γ A) (dand (decWfTy (.snoc Γ A) B)
      (dand (decWfTm Γ (.pi Γ A B) f) (decWfTm Γ A t))))))
  | .star Γ => dand (decEq Γ' Γ) (dand (decEq C (.unit Γ)) (decWfCtx Γ))
  | .codeEmpty Γ => dand (decEq Γ' Γ) (dand (decEq C (.u0 Γ)) (decWfCtx Γ))
  | .codeUnit Γ => dand (decEq Γ' Γ) (dand (decEq C (.u0 Γ)) (decWfCtx Γ))
  | .codePi Γ c e => dand (decEq Γ' Γ) (dand (decEq C (.u0 Γ)) (dand (decWfCtx Γ)
      (dand (decWfTm Γ (.u0 Γ) c)
        (decWfTm (.snoc Γ (.el Γ c)) (.u0 (.snoc Γ (.el Γ c))) e))))
  | .uSub Δ Γ σ t => dand (decEq Γ' Δ) (dand (decEq C (.u0 Δ)) (dand (decWfCtx Δ)
      (dand (decWfCtx Γ) (dand (decWfSub Δ Γ σ) (decWfTm Δ (.sub Δ Γ (.u0 Γ) σ) t)))))
termination_by structural t => t
end

instance : DecidablePred WfCtx := decWfCtx
instance (Δ Γ : PreCtx) : DecidablePred (WfSub Δ Γ) := decWfSub Δ Γ
instance (Γ : PreCtx) : DecidablePred (WfTy Γ) := decWfTy Γ
instance (Γ : PreCtx) (C : PreTy) : DecidablePred (WfTm Γ C) := decWfTm Γ C

/-- The intrinsic syntax: well-formed raw syntax. -/
def TermII : IIAlg.{0, 0, 0, 0} where
  Ctx := { Γ : PreCtx // WfCtx Γ }
  Sub Δ Γ := { σ : PreSub // WfSub Δ.1 Γ.1 σ }
  Ty Γ := { A : PreTy // WfTy Γ.1 A }
  Tm Γ C := { t : PreTm // WfTm Γ.1 C.1 t }
  nil := ⟨.nil, by unfold WfCtx; trivial⟩
  snoc Γ A := ⟨.snoc Γ.1 A.1, by unfold WfCtx; exact ⟨Γ.2, A.2⟩⟩
  idSub Γ := ⟨.idS Γ.1, by unfold WfSub; exact ⟨rfl, rfl, Γ.2⟩⟩
  compSub {Θ Δ Γ} σ τ := ⟨.comp Θ.1 Δ.1 Γ.1 σ.1 τ.1, by
    unfold WfSub; exact ⟨rfl, rfl, Θ.2, Δ.2, Γ.2, σ.2, τ.2⟩⟩
  empSub Γ := ⟨.emp Γ.1, by unfold WfSub; exact ⟨rfl, rfl, Γ.2⟩⟩
  tySub {Δ Γ} A σ := ⟨.sub Δ.1 Γ.1 A.1 σ.1, by unfold WfTy; exact ⟨rfl, Δ.2, Γ.2, A.2, σ.2⟩⟩
  extSub {Δ Γ} σ A t := ⟨.ext Δ.1 Γ.1 σ.1 A.1 t.1, by
    unfold WfSub; exact ⟨rfl, rfl, Δ.2, Γ.2, σ.2, A.2, t.2⟩⟩
  wkSub {Γ} A := ⟨.wk Γ.1 A.1, by unfold WfSub; exact ⟨rfl, rfl, Γ.2, A.2⟩⟩
  oneSub {Γ} A t := ⟨.one Γ.1 A.1 t.1, by unfold WfSub; exact ⟨rfl, rfl, Γ.2, A.2, t.2⟩⟩
  u0 Γ := ⟨.u0 Γ.1, by unfold WfTy; exact ⟨rfl, Γ.2⟩⟩
  el {Γ} c := ⟨.el Γ.1 c.1, by
    unfold WfTy; exact ⟨rfl, Γ.2, c.2⟩⟩
  empty Γ := ⟨.empty Γ.1, by unfold WfTy; exact ⟨rfl, Γ.2⟩⟩
  unit Γ := ⟨.unit Γ.1, by unfold WfTy; exact ⟨rfl, Γ.2⟩⟩
  pi {Γ} A B := ⟨.pi Γ.1 A.1 B.1, by unfold WfTy; exact ⟨rfl, Γ.2, A.2, B.2⟩⟩
  tmSub {Δ Γ A} t σ := ⟨.sub Δ.1 Γ.1 A.1 t.1 σ.1, by
    unfold WfTm; exact ⟨rfl, rfl, Δ.2, Γ.2, A.2, t.2, σ.2⟩⟩
  q {Γ} A := ⟨.q Γ.1 A.1, by unfold WfTm; exact ⟨rfl, rfl, Γ.2, A.2⟩⟩
  lam {Γ A B} t := ⟨.lam Γ.1 A.1 B.1 t.1, by
    unfold WfTm; exact ⟨rfl, rfl, Γ.2, A.2, B.2, t.2⟩⟩
  app {Γ A B} f t := ⟨.app Γ.1 A.1 B.1 f.1 t.1, by
    unfold WfTm; exact ⟨rfl, rfl, Γ.2, A.2, B.2, f.2, t.2⟩⟩
  star Γ := ⟨.star Γ.1, by unfold WfTm; exact ⟨rfl, rfl, Γ.2⟩⟩
  codeEmpty Γ := ⟨.codeEmpty Γ.1, by unfold WfTm; exact ⟨rfl, rfl, Γ.2⟩⟩
  codeUnit Γ := ⟨.codeUnit Γ.1, by unfold WfTm; exact ⟨rfl, rfl, Γ.2⟩⟩
  codePi {Γ} c e := ⟨.codePi Γ.1 c.1 e.1, by
    unfold WfTm; exact ⟨rfl, rfl, Γ.2, c.2, e.2⟩⟩
  uSub {Δ Γ} σ t := ⟨.uSub Δ.1 Γ.1 σ.1 t.1, by
    unfold WfTm; exact ⟨rfl, rfl, Δ.2, Γ.2, σ.2, t.2⟩⟩

abbrev IICtx := TermII.Ctx
abbrev IISub (Δ Γ : IICtx) := TermII.Sub Δ Γ
abbrev IITy (Γ : IICtx) := TermII.Ty Γ
abbrev IITm (Γ : IICtx) (A : IITy Γ) := TermII.Tm Γ A

/-! ## 4. Elimination: the graph of the section -/

/-- A copy of `α` in a higher sort. Mutual structural recursion needs all four motives in one
universe, so the displayed algebra is first raised to a common sort. -/
structure Raise.{u, w} (α : Sort u) : Sort (max 1 u w) where
  up ::
  down : α

private theorem upH.{u, w} {α β : Sort u} {a : α} {b : β} (h : a ≍ b) :
    (Raise.up.{u, w} a) ≍ (Raise.up.{u, w} b) := by
  cases h; exact .rfl

def raiseDisp {S : IIAlg.{u₁, u₂, u₃, u₄}} (D : IIDispAlg.{u₁, u₂, u₃, u₄, v₁, v₂, v₃, v₄} S) :
    IIDispAlg.{u₁, u₂, u₃, u₄, max 1 v₁ v₂ v₃ v₄, max 1 v₁ v₂ v₃ v₄, max 1 v₁ v₂ v₃ v₄,
      max 1 v₁ v₂ v₃ v₄} S where
  Ctx Γ := Raise.{v₁, max 1 v₁ v₂ v₃ v₄} (D.Ctx Γ)
  Sub d g σ := Raise.{v₂, max 1 v₁ v₂ v₃ v₄} (D.Sub d.down g.down σ)
  Ty g A := Raise.{v₃, max 1 v₁ v₂ v₃ v₄} (D.Ty g.down A)
  Tm g a t := Raise.{v₄, max 1 v₁ v₂ v₃ v₄} (D.Tm g.down a.down t)
  nil := ⟨D.nil⟩
  snoc g a := ⟨D.snoc g.down a.down⟩
  idSub g := ⟨D.idSub g.down⟩
  compSub s t := ⟨D.compSub s.down t.down⟩
  empSub g := ⟨D.empSub g.down⟩
  tySub a s := ⟨D.tySub a.down s.down⟩
  extSub s a t := ⟨D.extSub s.down a.down t.down⟩
  wkSub a := ⟨D.wkSub a.down⟩
  oneSub a t := ⟨D.oneSub a.down t.down⟩
  u0 g := ⟨D.u0 g.down⟩
  el c := ⟨D.el c.down⟩
  empty g := ⟨D.empty g.down⟩
  unit g := ⟨D.unit g.down⟩
  pi a b := ⟨D.pi a.down b.down⟩
  tmSub t s := ⟨D.tmSub t.down s.down⟩
  q a := ⟨D.q a.down⟩
  lam t := ⟨D.lam t.down⟩
  app f t := ⟨D.app f.down t.down⟩
  star g := ⟨D.star g.down⟩
  codeEmpty g := ⟨D.codeEmpty g.down⟩
  codeUnit g := ⟨D.codeUnit g.down⟩
  codePi c e := ⟨D.codePi c.down e.down⟩
  uSub s t := ⟨D.uSub s.down t.down⟩

section Elim

universe w

variable (D : IIDispAlg.{0, 0, 0, 0, w, w, w, w} TermII)

mutual
/-- `GCtx D Γ h x`: the section sends the context `Γ` to `x`. -/
def GCtx : (Γ : PreCtx) → (h : WfCtx Γ) → D.Ctx ⟨Γ, h⟩ → Prop
  | .nil, _, x => x ≍ D.nil
  | .snoc Γ A, h, x =>
      have h' : WfCtx Γ ∧ WfTy Γ A := by unfold WfCtx at h; exact h
      ∃ (g : D.Ctx ⟨Γ, h'.1⟩) (a : D.Ty g ⟨A, h'.2⟩),
        GCtx Γ h'.1 g ∧ GTy A ⟨Γ, h'.1⟩ h'.2 g a ∧ x ≍ D.snoc g a
termination_by structural Γ => Γ
def GSub : (σ : PreSub) → (Δ' Γ' : IICtx) → (h : WfSub Δ'.1 Γ'.1 σ) → (d : D.Ctx Δ') →
    (g : D.Ctx Γ') → D.Sub d g ⟨σ, h⟩ → Prop
  | .idS _, _, _, _, d, _, x => x ≍ D.idSub d
  | .comp Θ Δ Γ σ τ, ⟨Δr, _⟩, ⟨Γr, _⟩, h, d, g, x => by
      unfold WfSub at h
      obtain ⟨e₁, e₂, hΘ, hΔ, hΓ, hσ, hτ⟩ := h
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      exact ∃ (m : D.Ctx ⟨Δ, hΔ⟩) (s : D.Sub m g ⟨σ, hσ⟩) (t : D.Sub d m ⟨τ, hτ⟩),
        GCtx Δ hΔ m ∧ GSub σ ⟨Δ, hΔ⟩ ⟨Γ, _⟩ hσ m g s ∧ GSub τ ⟨Θ, _⟩ ⟨Δ, hΔ⟩ hτ d m t ∧
          x ≍ D.compSub s t
  | .emp _, _, _, _, d, _, x => x ≍ D.empSub d
  | .ext Δ Γ σ A t, ⟨Δr, _⟩, ⟨Γr, _⟩, h, d, _, x => by
      unfold WfSub at h
      obtain ⟨e₁, e₂, hΔ, hΓ, hσ, hA, ht⟩ := h
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      exact ∃ (m : D.Ctx ⟨Γ, hΓ⟩) (s : D.Sub d m ⟨σ, hσ⟩) (a : D.Ty m ⟨A, hA⟩)
        (u : D.Tm (A := TermII.tySub (Γ := ⟨Γ, hΓ⟩) ⟨A, hA⟩ ⟨σ, hσ⟩) d (D.tySub a s) ⟨t, ht⟩),
        GCtx Γ hΓ m ∧ GSub σ ⟨Δ, _⟩ ⟨Γ, hΓ⟩ hσ d m s ∧ GTy A ⟨Γ, hΓ⟩ hA m a ∧
          GTm t ⟨Δ, _⟩ (TermII.tySub (Γ := ⟨Γ, hΓ⟩) ⟨A, hA⟩ ⟨σ, hσ⟩) ht d (D.tySub a s) u ∧
          x ≍ D.extSub s a u
  | .wk Γ A, ⟨Δr, _⟩, ⟨Γr, _⟩, h, _, g, x => by
      unfold WfSub at h
      obtain ⟨e₁, e₂, hΓ, hA⟩ := h
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      exact ∃ a : D.Ty g ⟨A, hA⟩, GTy A ⟨Γ, _⟩ hA g a ∧ x ≍ D.wkSub a
  | .one Γ A t, ⟨Δr, _⟩, ⟨Γr, _⟩, h, d, _, x => by
      unfold WfSub at h
      obtain ⟨e₁, e₂, hΓ, hA, ht⟩ := h
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      exact ∃ (a : D.Ty d ⟨A, hA⟩) (u : D.Tm d a ⟨t, ht⟩),
        GTy A ⟨Γ, _⟩ hA d a ∧ GTm t ⟨Γ, _⟩ ⟨A, hA⟩ ht d a u ∧ x ≍ D.oneSub a u
termination_by structural σ => σ
def GTy : (A : PreTy) → (Γ' : IICtx) → (h : WfTy Γ'.1 A) → (g : D.Ctx Γ') → D.Ty g ⟨A, h⟩ → Prop
  | .sub Δ Γ A σ, ⟨Γr, _⟩, h, d, x => by
      unfold WfTy at h
      obtain ⟨e₁, hΔ, hΓ, hA, hσ⟩ := h
      change Γr = _ at e₁; subst Γr
      exact ∃ (g : D.Ctx ⟨Γ, hΓ⟩) (a : D.Ty g ⟨A, hA⟩) (s : D.Sub d g ⟨σ, hσ⟩),
        GCtx Γ hΓ g ∧ GTy A ⟨Γ, hΓ⟩ hA g a ∧ GSub σ ⟨Δ, _⟩ ⟨Γ, hΓ⟩ hσ d g s ∧ x ≍ D.tySub a s
  | .u0 _, _, _, g, x => x ≍ D.u0 g
  | .el Γ c, ⟨Γr, _⟩, h, g, x => by
      unfold WfTy at h
      obtain ⟨e₁, hΓ, hc⟩ := h
      change Γr = _ at e₁; subst Γr
      exact ∃ u : D.Tm g (D.u0 g) ⟨c, hc⟩,
        GTm c ⟨Γ, _⟩ (TermII.u0 ⟨Γ, hΓ⟩) hc g (D.u0 g) u ∧ x ≍ D.el u
  | .empty _, _, _, g, x => x ≍ D.empty g
  | .unit _, _, _, g, x => x ≍ D.unit g
  | .pi Γ A B, ⟨Γr, _⟩, h, g, x => by
      unfold WfTy at h
      obtain ⟨e₁, hΓ, hA, hB⟩ := h
      change Γr = _ at e₁; subst Γr
      exact ∃ (a : D.Ty g ⟨A, hA⟩)
        (b : D.Ty (D.snoc g a) (Γ := TermII.snoc ⟨Γ, hΓ⟩ ⟨A, hA⟩) ⟨B, hB⟩),
        GTy A ⟨Γ, _⟩ hA g a ∧ GTy B (TermII.snoc ⟨Γ, hΓ⟩ ⟨A, hA⟩) hB (D.snoc g a) b ∧
          x ≍ D.pi a b
termination_by structural A => A
def GTm : (t : PreTm) → (Γ' : IICtx) → (C : IITy Γ') → (h : WfTm Γ'.1 C.1 t) → (g : D.Ctx Γ') →
    (c : D.Ty g C) → D.Tm g c ⟨t, h⟩ → Prop
  | .sub Δ Γ A t σ, ⟨Γr, _⟩, ⟨Cr, _⟩, h, d, _, x => by
      unfold WfTm at h
      obtain ⟨e₁, e₂, hΔ, hΓ, hA, ht, hσ⟩ := h
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      exact ∃ (g : D.Ctx ⟨Γ, hΓ⟩) (a : D.Ty g ⟨A, hA⟩) (u : D.Tm g a ⟨t, ht⟩)
        (s : D.Sub d g ⟨σ, hσ⟩), GCtx Γ hΓ g ∧ GTy A ⟨Γ, hΓ⟩ hA g a ∧
          GTm t ⟨Γ, hΓ⟩ ⟨A, hA⟩ ht g a u ∧ GSub σ ⟨Δ, _⟩ ⟨Γ, hΓ⟩ hσ d g s ∧ x ≍ D.tmSub u s
  | .q Γ A, ⟨Γr, _⟩, ⟨Cr, _⟩, h, _, _, x => by
      unfold WfTm at h
      obtain ⟨e₁, e₂, hΓ, hA⟩ := h
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      exact ∃ (g : D.Ctx ⟨Γ, hΓ⟩) (a : D.Ty g ⟨A, hA⟩),
        GCtx Γ hΓ g ∧ GTy A ⟨Γ, hΓ⟩ hA g a ∧ x ≍ D.q a
  | .lam Γ A B t, ⟨Γr, _⟩, ⟨Cr, _⟩, h, g, _, x => by
      unfold WfTm at h
      obtain ⟨e₁, e₂, hΓ, hA, hB, ht⟩ := h
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      exact ∃ (a : D.Ty g ⟨A, hA⟩)
        (b : D.Ty (D.snoc g a) (Γ := TermII.snoc ⟨Γ, hΓ⟩ ⟨A, hA⟩) ⟨B, hB⟩)
        (u : D.Tm (D.snoc g a) b ⟨t, ht⟩),
        GTy A ⟨Γ, _⟩ hA g a ∧ GTy B (TermII.snoc ⟨Γ, hΓ⟩ ⟨A, hA⟩) hB (D.snoc g a) b ∧
          GTm t (TermII.snoc ⟨Γ, hΓ⟩ ⟨A, hA⟩) ⟨B, hB⟩ ht (D.snoc g a) b u ∧ x ≍ D.lam u
  | .app Γ A B f t, ⟨Γr, _⟩, ⟨Cr, _⟩, h, g, _, x => by
      unfold WfTm at h
      obtain ⟨e₁, e₂, hΓ, hA, hB, hf, ht⟩ := h
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      exact ∃ (a : D.Ty g ⟨A, hA⟩)
        (b : D.Ty (D.snoc g a) (Γ := TermII.snoc ⟨Γ, hΓ⟩ ⟨A, hA⟩) ⟨B, hB⟩)
        (v : D.Tm (A := TermII.pi (Γ := ⟨Γ, hΓ⟩) ⟨A, hA⟩ ⟨B, hB⟩) g (D.pi a b) ⟨f, hf⟩)
        (u : D.Tm g a ⟨t, ht⟩),
        GTy A ⟨Γ, _⟩ hA g a ∧ GTy B (TermII.snoc ⟨Γ, hΓ⟩ ⟨A, hA⟩) hB (D.snoc g a) b ∧
          GTm f ⟨Γ, _⟩ (TermII.pi (Γ := ⟨Γ, hΓ⟩) ⟨A, hA⟩ ⟨B, hB⟩) hf g (D.pi a b) v ∧
          GTm t ⟨Γ, _⟩ ⟨A, hA⟩ ht g a u ∧ x ≍ D.app v u
  | .star _, _, _, _, g, _, x => x ≍ D.star g
  | .codeEmpty _, _, _, _, g, _, x => x ≍ D.codeEmpty g
  | .codeUnit _, _, _, _, g, _, x => x ≍ D.codeUnit g
  | .codePi Γ c e, ⟨Γr, _⟩, ⟨Cr, _⟩, h, g, _, x => by
      unfold WfTm at h
      obtain ⟨e₁, e₂, hΓ, hc, he⟩ := h
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      let Γs : IICtx := ⟨Γ, hΓ⟩
      let cs : IITm Γs (TermII.u0 Γs) := ⟨c, hc⟩
      let Δs : IICtx := TermII.snoc Γs (TermII.el cs)
      exact ∃ (v : D.Tm g (D.u0 g) cs)
        (w : D.Tm (A := TermII.u0 Δs) (D.snoc g (D.el v)) (D.u0 (D.snoc g (D.el v))) ⟨e, he⟩),
        GTm c Γs (TermII.u0 Γs) hc g (D.u0 g) v ∧
          GTm e Δs (TermII.u0 Δs) he (D.snoc g (D.el v)) (D.u0 (D.snoc g (D.el v))) w ∧
          x ≍ D.codePi v w
  | .uSub Δ Γ σ t, ⟨Γr, _⟩, ⟨Cr, _⟩, h, d, _, x => by
      unfold WfTm at h
      obtain ⟨e₁, e₂, hΔ, hΓ, hσ, ht⟩ := h
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      let Γs : IICtx := ⟨Γ, hΓ⟩
      let Δs : IICtx := ⟨Δ, hΔ⟩
      let σs : IISub Δs Γs := ⟨σ, hσ⟩
      exact ∃ (g : D.Ctx Γs) (s : D.Sub d g σs)
        (u : D.Tm (A := TermII.tySub (TermII.u0 Γs) σs) d (D.tySub (D.u0 g) s) ⟨t, ht⟩),
        GCtx Γ hΓ g ∧ GSub σ Δs Γs hσ d g s ∧
          GTm t Δs (TermII.tySub (TermII.u0 Γs) σs) ht d (D.tySub (D.u0 g) s) u ∧ x ≍ D.uSub s u
termination_by structural t => t
end

/-! ### The graph is functional -/

mutual
theorem uctx : (Γ : PreCtx) → (h : WfCtx Γ) → (x y : D.Ctx ⟨Γ, h⟩) →
    GCtx D Γ h x → GCtx D Γ h y → x = y
  | .nil, _, _, _, p, p' => by
      exact eq_of_heq (HEq.trans p (HEq.symm p'))
  | .snoc Γ A, h, _, _, p, p' => by
      obtain ⟨g, a, pg, pa, e⟩ := p
      obtain ⟨g', a', pg', pa', e'⟩ := p'
      cases uctx Γ _ g g' pg pg'
      cases uty A _ _ g a a' pa pa'
      exact eq_of_heq (e.trans e'.symm)
termination_by structural Γ => Γ
theorem usub : (σ : PreSub) → (Δ' Γ' : IICtx) → (h : WfSub Δ'.1 Γ'.1 σ) → (d : D.Ctx Δ') →
    (g : D.Ctx Γ') → (x y : D.Sub d g ⟨σ, h⟩) →
    GSub D σ Δ' Γ' h d g x → GSub D σ Δ' Γ' h d g y → x = y
  | .idS _, _, _, _, _, _, _, _, p, p' => by
      exact eq_of_heq (HEq.trans p (HEq.symm p'))
  | .comp Θ Δ Γ σ τ, ⟨Δr, _⟩, ⟨Γr, _⟩, h, d, g, x, y, p, p' => by
      have w := h
      unfold WfSub at w
      obtain ⟨e₁, e₂, hΘ, hΔ, hΓ, hσ, hτ⟩ := w
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      obtain ⟨m, s, t, pm, ps, pt, e⟩ := p
      obtain ⟨m', s', t', pm', ps', pt', e'⟩ := p'
      cases uctx Δ _ m m' pm pm'
      cases usub σ _ _ _ _ _ s s' ps ps'
      cases usub τ _ _ _ _ _ t t' pt pt'
      exact eq_of_heq (e.trans e'.symm)
  | .emp _, _, _, _, _, _, _, _, p, p' => by
      exact eq_of_heq (HEq.trans p (HEq.symm p'))
  | .ext Δ Γ σ A t, ⟨Δr, _⟩, ⟨Γr, _⟩, h, d, g, x, y, p, p' => by
      have w := h
      unfold WfSub at w
      obtain ⟨e₁, e₂, hΔ, hΓ, hσ, hA, ht⟩ := w
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      obtain ⟨m, s, a, u, pm, ps, pa, pu, e⟩ := p
      obtain ⟨m', s', a', u', pm', ps', pa', pu', e'⟩ := p'
      cases uctx Γ _ m m' pm pm'
      cases usub σ _ _ _ _ _ s s' ps ps'
      cases uty A _ _ _ a a' pa pa'
      cases utm t _ _ _ _ _ u u' pu pu'
      exact eq_of_heq (e.trans e'.symm)
  | .wk Γ A, ⟨Δr, _⟩, ⟨Γr, _⟩, h, d, g, x, y, p, p' => by
      have w := h
      unfold WfSub at w
      obtain ⟨e₁, e₂, hΓ, hA⟩ := w
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      obtain ⟨a, pa, e⟩ := p
      obtain ⟨a', pa', e'⟩ := p'
      cases uty A _ _ _ a a' pa pa'
      exact eq_of_heq (e.trans e'.symm)
  | .one Γ A t, ⟨Δr, _⟩, ⟨Γr, _⟩, h, d, g, x, y, p, p' => by
      have w := h
      unfold WfSub at w
      obtain ⟨e₁, e₂, hΓ, hA, ht⟩ := w
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      obtain ⟨a, u, pa, pu, e⟩ := p
      obtain ⟨a', u', pa', pu', e'⟩ := p'
      cases uty A _ _ _ a a' pa pa'
      cases utm t _ _ _ _ _ u u' pu pu'
      exact eq_of_heq (e.trans e'.symm)
termination_by structural σ => σ
theorem uty : (A : PreTy) → (Γ' : IICtx) → (h : WfTy Γ'.1 A) → (g : D.Ctx Γ') →
    (x y : D.Ty g ⟨A, h⟩) → GTy D A Γ' h g x → GTy D A Γ' h g y → x = y
  | .sub Δ Γ A σ, ⟨Γr, _⟩, h, d, x, y, p, p' => by
      have w := h
      unfold WfTy at w
      obtain ⟨e₁, hΔ, hΓ, hA, hσ⟩ := w
      change Γr = _ at e₁; subst Γr
      obtain ⟨g, a, s, pg, pa, ps, e⟩ := p
      obtain ⟨g', a', s', pg', pa', ps', e'⟩ := p'
      cases uctx Γ _ g g' pg pg'
      cases uty A _ _ _ a a' pa pa'
      cases usub σ _ _ _ _ _ s s' ps ps'
      exact eq_of_heq (e.trans e'.symm)
  | .u0 _, _, _, _, _, _, p, p' => by
      exact eq_of_heq (HEq.trans p (HEq.symm p'))
  | .el Γ c, ⟨Γr, _⟩, h, g, x, y, p, p' => by
      have w := h
      unfold WfTy at w
      obtain ⟨e₁, hΓ, hc⟩ := w
      change Γr = _ at e₁; subst Γr
      obtain ⟨u, pu, e⟩ := p
      obtain ⟨u', pu', e'⟩ := p'
      cases utm c _ _ _ _ _ u u' pu pu'
      exact eq_of_heq (e.trans e'.symm)
  | .empty _, _, _, _, _, _, p, p' => by
      exact eq_of_heq (HEq.trans p (HEq.symm p'))
  | .unit _, _, _, _, _, _, p, p' => by
      exact eq_of_heq (HEq.trans p (HEq.symm p'))
  | .pi Γ A B, ⟨Γr, _⟩, h, g, x, y, p, p' => by
      have w := h
      unfold WfTy at w
      obtain ⟨e₁, hΓ, hA, hB⟩ := w
      change Γr = _ at e₁; subst Γr
      obtain ⟨a, b, pa, pb, e⟩ := p
      obtain ⟨a', b', pa', pb', e'⟩ := p'
      cases uty A _ _ _ a a' pa pa'
      cases uty B _ _ _ b b' pb pb'
      exact eq_of_heq (e.trans e'.symm)
termination_by structural A => A
theorem utm : (t : PreTm) → (Γ' : IICtx) → (C : IITy Γ') → (h : WfTm Γ'.1 C.1 t) →
    (g : D.Ctx Γ') → (c : D.Ty g C) → (x y : D.Tm g c ⟨t, h⟩) →
    GTm D t Γ' C h g c x → GTm D t Γ' C h g c y → x = y
  | .sub Δ Γ A t σ, ⟨Γr, _⟩, ⟨Cr, _⟩, h, d, c, x, y, p, p' => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΔ, hΓ, hA, ht, hσ⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      obtain ⟨g, a, u, s, pg, pa, pu, ps, e⟩ := p
      obtain ⟨g', a', u', s', pg', pa', pu', ps', e'⟩ := p'
      cases uctx Γ _ g g' pg pg'
      cases uty A _ _ _ a a' pa pa'
      cases utm t _ _ _ _ _ u u' pu pu'
      cases usub σ _ _ _ _ _ s s' ps ps'
      exact eq_of_heq (e.trans e'.symm)
  | .q Γ A, ⟨Γr, _⟩, ⟨Cr, _⟩, h, d, c, x, y, p, p' => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΓ, hA⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      obtain ⟨g, a, pg, pa, e⟩ := p
      obtain ⟨g', a', pg', pa', e'⟩ := p'
      cases uctx Γ _ g g' pg pg'
      cases uty A _ _ _ a a' pa pa'
      exact eq_of_heq (e.trans e'.symm)
  | .lam Γ A B t, ⟨Γr, _⟩, ⟨Cr, _⟩, h, g, c, x, y, p, p' => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΓ, hA, hB, ht⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      obtain ⟨a, b, u, pa, pb, pu, e⟩ := p
      obtain ⟨a', b', u', pa', pb', pu', e'⟩ := p'
      cases uty A _ _ _ a a' pa pa'
      cases uty B _ _ _ b b' pb pb'
      cases utm t _ _ _ _ _ u u' pu pu'
      exact eq_of_heq (e.trans e'.symm)
  | .app Γ A B f t, ⟨Γr, _⟩, ⟨Cr, _⟩, h, g, c, x, y, p, p' => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΓ, hA, hB, hf, ht⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      obtain ⟨a, b, v, u, pa, pb, pv, pu, e⟩ := p
      obtain ⟨a', b', v', u', pa', pb', pv', pu', e'⟩ := p'
      cases uty A _ _ _ a a' pa pa'
      cases uty B _ _ _ b b' pb pb'
      cases utm f _ _ _ _ _ v v' pv pv'
      cases utm t _ _ _ _ _ u u' pu pu'
      exact eq_of_heq (e.trans e'.symm)
  | .star _, _, _, _, _, _, _, _, p, p' => by
      exact eq_of_heq (HEq.trans p (HEq.symm p'))
  | .codeEmpty _, _, _, _, _, _, _, _, p, p' => by
      exact eq_of_heq (HEq.trans p (HEq.symm p'))
  | .codeUnit _, _, _, _, _, _, _, _, p, p' => by
      exact eq_of_heq (HEq.trans p (HEq.symm p'))
  | .codePi Γ c e, ⟨Γr, _⟩, ⟨Cr, _⟩, h, g, k, x, y, p, p' => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΓ, hc, he⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      obtain ⟨v, z, pv, pz, q⟩ := p
      obtain ⟨v', z', pv', pz', q'⟩ := p'
      cases utm c _ _ _ _ _ v v' pv pv'
      cases utm e _ _ _ _ _ z z' pz pz'
      exact eq_of_heq (q.trans q'.symm)
  | .uSub Δ Γ σ t, ⟨Γr, _⟩, ⟨Cr, _⟩, h, d, c, x, y, p, p' => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΔ, hΓ, hσ, ht⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      obtain ⟨g, s, u, pg, ps, pu, e⟩ := p
      obtain ⟨g', s', u', pg', ps', pu', e'⟩ := p'
      cases uctx Γ _ g g' pg pg'
      cases usub σ _ _ _ _ _ s s' ps ps'
      cases utm t _ _ _ _ _ u u' pu pu'
      exact eq_of_heq (e.trans e'.symm)
termination_by structural t => t
end

/-! ### The graph is total -/

mutual
def vctx : (Γ : PreCtx) → (h : WfCtx Γ) → { x : D.Ctx ⟨Γ, h⟩ // GCtx D Γ h x }
  | .nil, _ => ⟨D.nil, HEq.rfl⟩
  | .snoc Γ A, h =>
      have h' : WfCtx Γ ∧ WfTy Γ A := by unfold WfCtx at h; exact h
      let g := vctx Γ h'.1
      let a := vty A ⟨Γ, h'.1⟩ h'.2 g.1 g.2
      ⟨D.snoc g.1 a.1, by
        exact ⟨g.1, a.1, g.2, a.2, .rfl⟩⟩
termination_by structural Γ => Γ
def vsub : (σ : PreSub) → (Δ' Γ' : IICtx) → (h : WfSub Δ'.1 Γ'.1 σ) → (d : D.Ctx Δ') →
    (g : D.Ctx Γ') → GCtx D Δ'.1 Δ'.2 d → GCtx D Γ'.1 Γ'.2 g →
    { x : D.Sub d g ⟨σ, h⟩ // GSub D σ Δ' Γ' h d g x }
  | .idS Γ, ⟨Δr, hΔr⟩, ⟨Γr, hΓr⟩, h, d, g, pd, pg => by
      have w := h
      unfold WfSub at w
      obtain ⟨e₁, e₂, _⟩ := w
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      cases uctx D _ _ d g pd pg
      exact ⟨D.idSub d, HEq.rfl⟩
  | .comp Θ Δ Γ σ τ, ⟨Δr, _⟩, ⟨Γr, _⟩, h, d, g, pd, pg => by
      have w := h
      unfold WfSub at w
      obtain ⟨e₁, e₂, hΘ, hΔ, hΓ, hσ, hτ⟩ := w
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      let m := vctx Δ hΔ
      let s := vsub σ ⟨Δ, hΔ⟩ ⟨Γ, _⟩ hσ m.1 g m.2 pg
      let t := vsub τ ⟨Θ, _⟩ ⟨Δ, hΔ⟩ hτ d m.1 pd m.2
      exact ⟨D.compSub s.1 t.1, by
        exact ⟨m.1, s.1, t.1, m.2, s.2, t.2, .rfl⟩⟩
  | .emp Γ, ⟨Δr, _⟩, ⟨Γr, _⟩, h, d, g, _, pg => by
      have w := h
      unfold WfSub at w
      obtain ⟨e₁, e₂, _⟩ := w
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      have pg : g ≍ D.nil := pg
      cases eq_of_heq pg
      exact ⟨D.empSub d, HEq.rfl⟩
  | .ext Δ Γ σ A t, ⟨Δr, _⟩, ⟨Γr, hs⟩, h, d, g, pd, pg => by
      have w := h
      unfold WfSub at w
      obtain ⟨e₁, e₂, hΔ, hΓ, hσ, hA, ht⟩ := w
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      let m := vctx Γ hΓ
      let s := vsub σ ⟨Δ, _⟩ ⟨Γ, hΓ⟩ hσ d m.1 pd m.2
      let a := vty A ⟨Γ, hΓ⟩ hA m.1 m.2
      let c : D.Ty d (TermII.tySub (Γ := ⟨Γ, hΓ⟩) ⟨A, hA⟩ ⟨σ, hσ⟩) := D.tySub a.1 s.1
      have pc : GTy D (.sub Δ Γ A σ) ⟨Δ, _⟩
          (TermII.tySub (Δ := ⟨Δ, hΔ⟩) (Γ := ⟨Γ, hΓ⟩) ⟨A, hA⟩ ⟨σ, hσ⟩).2 d c := by
        exact ⟨m.1, a.1, s.1, m.2, a.2, s.2, .rfl⟩
      let u := vtm t ⟨Δ, _⟩ (TermII.tySub (Γ := ⟨Γ, hΓ⟩) ⟨A, hA⟩ ⟨σ, hσ⟩) ht d c pd pc
      have eg : g = D.snoc m.1 a.1 :=
        uctx D _ hs g (D.snoc m.1 a.1) pg (by
        exact ⟨m.1, a.1, m.2, a.2, .rfl⟩)
      cases eg
      exact ⟨D.extSub s.1 a.1 u.1, by
        exact ⟨m.1, s.1, a.1, u.1, m.2, s.2, a.2, u.2, .rfl⟩⟩
  | .wk Γ A, ⟨Δr, hs⟩, ⟨Γr, _⟩, h, d, g, pd, pg => by
      have w := h
      unfold WfSub at w
      obtain ⟨e₁, e₂, hΓ, hA⟩ := w
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      let a := vty A ⟨Γ, _⟩ hA g pg
      have ed : d = D.snoc g a.1 :=
        uctx D _ hs d (D.snoc g a.1) pd (by
        exact ⟨g, a.1, pg, a.2, .rfl⟩)
      cases ed
      exact ⟨D.wkSub a.1, by
        exact ⟨a.1, a.2, .rfl⟩⟩
  | .one Γ A t, ⟨Δr, _⟩, ⟨Γr, hs⟩, h, d, g, pd, pg => by
      have w := h
      unfold WfSub at w
      obtain ⟨e₁, e₂, hΓ, hA, ht⟩ := w
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      let a := vty A ⟨Γ, _⟩ hA d pd
      let u := vtm t ⟨Γ, _⟩ ⟨A, hA⟩ ht d a.1 pd a.2
      have eg : g = D.snoc d a.1 :=
        uctx D _ hs g (D.snoc d a.1) pg (by
        exact ⟨d, a.1, pd, a.2, .rfl⟩)
      cases eg
      exact ⟨D.oneSub a.1 u.1, by
        exact ⟨a.1, u.1, a.2, u.2, .rfl⟩⟩
termination_by structural σ => σ
def vty : (A : PreTy) → (Γ' : IICtx) → (h : WfTy Γ'.1 A) → (g : D.Ctx Γ') →
    GCtx D Γ'.1 Γ'.2 g → { x : D.Ty g ⟨A, h⟩ // GTy D A Γ' h g x }
  | .sub Δ Γ A σ, ⟨Γr, _⟩, h, d, pd => by
      have w := h
      unfold WfTy at w
      obtain ⟨e₁, hΔ, hΓ, hA, hσ⟩ := w
      change Γr = _ at e₁; subst Γr
      let g := vctx Γ hΓ
      let a := vty A ⟨Γ, hΓ⟩ hA g.1 g.2
      let s := vsub σ ⟨Δ, _⟩ ⟨Γ, hΓ⟩ hσ d g.1 pd g.2
      exact ⟨D.tySub a.1 s.1, by
        exact ⟨g.1, a.1, s.1, g.2, a.2, s.2, .rfl⟩⟩
  | .u0 Γ, ⟨Γr, _⟩, h, g, _ => by
      have w := h
      unfold WfTy at w
      obtain ⟨e₁, _⟩ := w
      change Γr = _ at e₁; subst Γr
      exact ⟨D.u0 g, HEq.rfl⟩
  | .el Γ c, ⟨Γr, _⟩, h, g, pg => by
      have w := h
      unfold WfTy at w
      obtain ⟨e₁, hΓ, hc⟩ := w
      change Γr = _ at e₁; subst Γr
      let u := vtm c ⟨Γ, _⟩ (TermII.u0 ⟨Γ, hΓ⟩) hc g (D.u0 g) pg
        (HEq.rfl)
      exact ⟨D.el u.1, by
        exact ⟨u.1, u.2, .rfl⟩⟩
  | .empty Γ, ⟨Γr, _⟩, h, g, _ => by
      have w := h
      unfold WfTy at w
      obtain ⟨e₁, _⟩ := w
      change Γr = _ at e₁; subst Γr
      exact ⟨D.empty g, HEq.rfl⟩
  | .unit Γ, ⟨Γr, _⟩, h, g, _ => by
      have w := h
      unfold WfTy at w
      obtain ⟨e₁, _⟩ := w
      change Γr = _ at e₁; subst Γr
      exact ⟨D.unit g, HEq.rfl⟩
  | .pi Γ A B, ⟨Γr, _⟩, h, g, pg => by
      have w := h
      unfold WfTy at w
      obtain ⟨e₁, hΓ, hA, hB⟩ := w
      change Γr = _ at e₁; subst Γr
      let a := vty A ⟨Γ, _⟩ hA g pg
      let b := vty B (TermII.snoc ⟨Γ, hΓ⟩ ⟨A, hA⟩) hB (D.snoc g a.1)
        ⟨g, a.1, pg, a.2, .rfl⟩
      exact ⟨D.pi a.1 b.1, by
        exact ⟨a.1, b.1, a.2, b.2, .rfl⟩⟩
termination_by structural A => A
def vtm : (t : PreTm) → (Γ' : IICtx) → (C : IITy Γ') → (h : WfTm Γ'.1 C.1 t) → (g : D.Ctx Γ') →
    (c : D.Ty g C) → GCtx D Γ'.1 Γ'.2 g → GTy D C.1 Γ' C.2 g c →
    { x : D.Tm g c ⟨t, h⟩ // GTm D t Γ' C h g c x }
  | .sub Δ Γ A t σ, ⟨Γr, _⟩, ⟨Cr, hC⟩, h, d, c, pd, pc => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΔ, hΓ, hA, ht, hσ⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      let g := vctx Γ hΓ
      let a := vty A ⟨Γ, hΓ⟩ hA g.1 g.2
      let u := vtm t ⟨Γ, hΓ⟩ ⟨A, hA⟩ ht g.1 a.1 g.2 a.2
      let s := vsub σ ⟨Δ, _⟩ ⟨Γ, hΓ⟩ hσ d g.1 pd g.2
      have ec : c = D.tySub a.1 s.1 :=
        uty D _ _ hC d c (D.tySub a.1 s.1) pc
          (by
        exact ⟨g.1, a.1, s.1, g.2, a.2, s.2, .rfl⟩)
      cases ec
      exact ⟨D.tmSub u.1 s.1, by
        exact ⟨g.1, a.1, u.1, s.1, g.2, a.2, u.2, s.2, .rfl⟩⟩
  | .q Γ A, ⟨Γr, hs⟩, ⟨Cr, hC⟩, h, d, c, pd, pc => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΓ, hA⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      let g := vctx Γ hΓ
      let a := vty A ⟨Γ, hΓ⟩ hA g.1 g.2
      have ed : d = D.snoc g.1 a.1 :=
        uctx D _ hs d (D.snoc g.1 a.1) pd (by
        exact ⟨g.1, a.1, g.2, a.2, .rfl⟩)
      cases ed
      have ec : c = D.tySub a.1 (D.wkSub a.1) :=
        uty D _ _ hC _ c (D.tySub a.1 (D.wkSub a.1)) pc (by
          exact ⟨g.1, a.1, D.wkSub a.1, g.2, a.2, by
        exact ⟨a.1, a.2, .rfl⟩, .rfl⟩)
      cases ec
      exact ⟨D.q a.1, by
        exact ⟨g.1, a.1, g.2, a.2, .rfl⟩⟩
  | .lam Γ A B t, ⟨Γr, _⟩, ⟨Cr, hC⟩, h, g, c, pg, pc => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΓ, hA, hB, ht⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      let a := vty A ⟨Γ, _⟩ hA g pg
      have pga : GCtx D (.snoc Γ A) (TermII.snoc ⟨Γ, hΓ⟩ ⟨A, hA⟩).2 (D.snoc g a.1) := by
        exact ⟨g, a.1, pg, a.2, .rfl⟩
      let b := vty B (TermII.snoc ⟨Γ, hΓ⟩ ⟨A, hA⟩) hB (D.snoc g a.1) pga
      let u := vtm t (TermII.snoc ⟨Γ, hΓ⟩ ⟨A, hA⟩) ⟨B, hB⟩ ht (D.snoc g a.1) b.1 pga b.2
      have ec : c = D.pi a.1 b.1 :=
        uty D _ _ hC g c (D.pi a.1 b.1) pc (by
        exact ⟨a.1, b.1, a.2, b.2, .rfl⟩)
      cases ec
      exact ⟨D.lam u.1, by
        exact ⟨a.1, b.1, u.1, a.2, b.2, u.2, .rfl⟩⟩
  | .app Γ A B f t, ⟨Γr, _⟩, ⟨Cr, hC⟩, h, g, c, pg, pc => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΓ, hA, hB, hf, ht⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      let a := vty A ⟨Γ, _⟩ hA g pg
      have pga : GCtx D (.snoc Γ A) (TermII.snoc ⟨Γ, hΓ⟩ ⟨A, hA⟩).2 (D.snoc g a.1) := by
        exact ⟨g, a.1, pg, a.2, .rfl⟩
      let b := vty B (TermII.snoc ⟨Γ, hΓ⟩ ⟨A, hA⟩) hB (D.snoc g a.1) pga
      have pp : GTy D (.pi Γ A B) ⟨Γ, _⟩ (TermII.pi (Γ := ⟨Γ, hΓ⟩) ⟨A, hA⟩ ⟨B, hB⟩).2 g
          (D.pi a.1 b.1) := by
        exact ⟨a.1, b.1, a.2, b.2, .rfl⟩
      let v := vtm f ⟨Γ, _⟩ (TermII.pi (Γ := ⟨Γ, hΓ⟩) ⟨A, hA⟩ ⟨B, hB⟩) hf g (D.pi a.1 b.1) pg pp
      let u := vtm t ⟨Γ, _⟩ ⟨A, hA⟩ ht g a.1 pg a.2
      have ec : c = D.tySub b.1 (D.oneSub a.1 u.1) :=
        uty D _ _ hC g c (D.tySub b.1 (D.oneSub a.1 u.1)) pc (by
          exact ⟨D.snoc g a.1, b.1, D.oneSub a.1 u.1, pga, b.2,
            by
        exact ⟨a.1, u.1, a.2, u.2, .rfl⟩, .rfl⟩)
      cases ec
      exact ⟨D.app v.1 u.1, by
        exact ⟨a.1, b.1, v.1, u.1, a.2, b.2, v.2, u.2, .rfl⟩⟩
  | .star Γ, ⟨Γr, _⟩, ⟨Cr, hC⟩, h, g, c, _, pc => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, _⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      have pc : c ≍ D.unit g := pc
      cases eq_of_heq pc
      exact ⟨D.star g, HEq.rfl⟩
  | .codeEmpty Γ, ⟨Γr, _⟩, ⟨Cr, hC⟩, h, g, c, _, pc => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, _⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      have pc : c ≍ D.u0 g := pc
      cases eq_of_heq pc
      exact ⟨D.codeEmpty g, HEq.rfl⟩
  | .codeUnit Γ, ⟨Γr, _⟩, ⟨Cr, hC⟩, h, g, c, _, pc => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, _⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      have pc : c ≍ D.u0 g := pc
      cases eq_of_heq pc
      exact ⟨D.codeUnit g, HEq.rfl⟩
  | .codePi Γ z e, ⟨Γr, _⟩, ⟨Cr, hC⟩, h, g, c, pg, pc => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΓ, hz, he⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      let Γs : IICtx := ⟨Γ, hΓ⟩
      let zs : IITm Γs (TermII.u0 Γs) := ⟨z, hz⟩
      let Δs : IICtx := TermII.snoc Γs (TermII.el zs)
      have pu : GTy D (.u0 Γ) Γs (TermII.u0 Γs).2 g (D.u0 g) := by
        exact HEq.rfl
      let v := vtm z Γs (TermII.u0 Γs) hz g (D.u0 g) pg pu
      have pge : GCtx D (.snoc Γ (.el Γ z)) Δs.2 (D.snoc g (D.el v.1)) := by
        exact ⟨g, D.el v.1, pg, ⟨v.1, v.2, .rfl⟩, .rfl⟩
      let y := vtm e Δs (TermII.u0 Δs) he (D.snoc g (D.el v.1)) (D.u0 (D.snoc g (D.el v.1))) pge
        (HEq.rfl)
      have pc : c ≍ D.u0 g := pc
      cases eq_of_heq pc
      exact ⟨D.codePi v.1 y.1, by
        exact ⟨v.1, y.1, v.2, y.2, .rfl⟩⟩
  | .uSub Δ Γ σ t, ⟨Γr, _⟩, ⟨Cr, hC⟩, h, d, c, pd, pc => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΔ, hΓ, hσ, ht⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      let Γs : IICtx := ⟨Γ, hΓ⟩
      let Δs : IICtx := ⟨Δ, hΔ⟩
      let σs : IISub Δs Γs := ⟨σ, hσ⟩
      let g := vctx Γ hΓ
      let s := vsub σ Δs Γs hσ d g.1 pd g.2
      have pu : GTy D (.sub Δ Γ (.u0 Γ) σ) Δs (TermII.tySub (TermII.u0 Γs) σs).2 d
          (D.tySub (D.u0 g.1) s.1) := by
        exact ⟨g.1, D.u0 g.1, s.1, g.2, HEq.rfl, s.2, .rfl⟩
      let u := vtm t Δs (TermII.tySub (TermII.u0 Γs) σs) ht d (D.tySub (D.u0 g.1) s.1) pd pu
      have pc : c ≍ D.u0 d := pc
      cases eq_of_heq pc
      exact ⟨D.uSub s.1 u.1, by
        exact ⟨g.1, s.1, u.1, g.2, s.2, u.2, .rfl⟩⟩
termination_by structural t => t
end

end Elim

/-- The eliminator of the intrinsic syntax, into motives of any sort. -/
def elimII (D : IIDispAlg.{0, 0, 0, 0, v₁, v₂, v₃, v₄} TermII) : IISection D where
  ctx Γ := (vctx (raiseDisp D) Γ.1 Γ.2).1.down
  sub {Δ Γ} σ := (vsub (raiseDisp D) σ.1 Δ Γ σ.2 _ _ (vctx (raiseDisp D) Δ.1 Δ.2).2
    (vctx (raiseDisp D) Γ.1 Γ.2).2).1.down
  ty {Γ} A := (vty (raiseDisp D) A.1 Γ A.2 _ (vctx (raiseDisp D) Γ.1 Γ.2).2).1.down
  tm {Γ A} t := (vtm (raiseDisp D) t.1 Γ A t.2 _ _ (vctx (raiseDisp D) Γ.1 Γ.2).2
    (vty (raiseDisp D) A.1 Γ A.2 _ (vctx (raiseDisp D) Γ.1 Γ.2).2).2).1.down
  nil := rfl
  snoc _ _ := rfl
  idSub _ := .rfl
  compSub _ _ := .rfl
  empSub _ := .rfl
  tySub _ _ := .rfl
  extSub _ _ _ _ e := by cases e; exact .rfl
  wkSub _ := .rfl
  oneSub _ _ := .rfl
  u0 _ := .rfl
  el _ _ e := by cases e; exact .rfl
  empty _ := .rfl
  unit _ := .rfl
  pi _ _ _ e := by cases e; exact .rfl
  tmSub _ _ := .rfl
  q _ := .rfl
  lam _ _ _ e f := by cases e; cases f; exact .rfl
  app _ _ _ _ e f := by cases e; cases f; exact .rfl
  star _ := .rfl
  codeEmpty _ := .rfl
  codeUnit _ := .rfl
  codePi _ _ _ _ e f := by cases e; cases f; exact .rfl
  uSub _ _ _ e := by cases e; exact .rfl

/-! ### Computation rules -/

section Computation

variable (D : IIDispAlg.{0, 0, 0, 0, v₁, v₂, v₃, v₄} TermII)

theorem elim_nil : (elimII D).ctx TermII.nil = D.nil := rfl

theorem elim_snoc (Γ : IICtx) (A : IITy Γ) :
    (elimII D).ctx (TermII.snoc Γ A) = D.snoc ((elimII D).ctx Γ) ((elimII D).ty A) := rfl

theorem elim_idSub (Γ : IICtx) :
    (elimII D).sub (TermII.idSub Γ) = D.idSub ((elimII D).ctx Γ) := rfl

theorem elim_compSub {Θ Δ Γ : IICtx} (σ : IISub Δ Γ) (τ : IISub Θ Δ) :
    (elimII D).sub (TermII.compSub σ τ) = D.compSub ((elimII D).sub σ) ((elimII D).sub τ) := rfl

theorem elim_empSub (Γ : IICtx) :
    (elimII D).sub (TermII.empSub Γ) = D.empSub ((elimII D).ctx Γ) := rfl

theorem elim_extSub {Δ Γ : IICtx} (σ : IISub Δ Γ) (A : IITy Γ) (t : IITm Δ (TermII.tySub A σ)) :
    (elimII D).sub (TermII.extSub σ A t) =
      D.extSub ((elimII D).sub σ) ((elimII D).ty A) ((elimII D).tm t) := rfl

theorem elim_wkSub {Γ : IICtx} (A : IITy Γ) :
    (elimII D).sub (TermII.wkSub A) = D.wkSub ((elimII D).ty A) := rfl

theorem elim_oneSub {Γ : IICtx} (A : IITy Γ) (t : IITm Γ A) :
    (elimII D).sub (TermII.oneSub A t) = D.oneSub ((elimII D).ty A) ((elimII D).tm t) := rfl

theorem elim_tySub {Δ Γ : IICtx} (A : IITy Γ) (σ : IISub Δ Γ) :
    (elimII D).ty (TermII.tySub A σ) = D.tySub ((elimII D).ty A) ((elimII D).sub σ) := rfl

theorem elim_u0 (Γ : IICtx) : (elimII D).ty (TermII.u0 Γ) = D.u0 ((elimII D).ctx Γ) := rfl

theorem elim_el {Γ : IICtx} (c : IITm Γ (TermII.u0 Γ)) :
    (elimII D).ty (TermII.el c) = D.el ((elimII D).tm c) := rfl

theorem elim_empty (Γ : IICtx) : (elimII D).ty (TermII.empty Γ) = D.empty ((elimII D).ctx Γ) := rfl

theorem elim_unit (Γ : IICtx) : (elimII D).ty (TermII.unit Γ) = D.unit ((elimII D).ctx Γ) := rfl

theorem elim_pi {Γ : IICtx} (A : IITy Γ) (B : IITy (TermII.snoc Γ A)) :
    (elimII D).ty (TermII.pi A B) = D.pi ((elimII D).ty A) ((elimII D).ty B) := rfl

theorem elim_tmSub {Δ Γ : IICtx} {A : IITy Γ} (t : IITm Γ A) (σ : IISub Δ Γ) :
    (elimII D).tm (TermII.tmSub t σ) = D.tmSub ((elimII D).tm t) ((elimII D).sub σ) := rfl

theorem elim_q {Γ : IICtx} (A : IITy Γ) :
    (elimII D).tm (TermII.q A) = D.q ((elimII D).ty A) := rfl

theorem elim_lam {Γ : IICtx} {A : IITy Γ} {B : IITy (TermII.snoc Γ A)}
    (t : IITm (TermII.snoc Γ A) B) :
    (elimII D).tm (TermII.lam t) = D.lam ((elimII D).tm t) := rfl

theorem elim_app {Γ : IICtx} {A : IITy Γ} {B : IITy (TermII.snoc Γ A)}
    (f : IITm Γ (TermII.pi A B)) (t : IITm Γ A) :
    (elimII D).tm (TermII.app f t) = D.app ((elimII D).tm f) ((elimII D).tm t) := rfl

theorem elim_star (Γ : IICtx) : (elimII D).tm (TermII.star Γ) = D.star ((elimII D).ctx Γ) := rfl

theorem elim_codeEmpty (Γ : IICtx) :
    (elimII D).tm (TermII.codeEmpty Γ) = D.codeEmpty ((elimII D).ctx Γ) := rfl

theorem elim_codeUnit (Γ : IICtx) :
    (elimII D).tm (TermII.codeUnit Γ) = D.codeUnit ((elimII D).ctx Γ) := rfl

theorem elim_codePi {Γ : IICtx} (c : IITm Γ (TermII.u0 Γ))
    (e : IITm (TermII.snoc Γ (TermII.el c)) (TermII.u0 (TermII.snoc Γ (TermII.el c)))) :
    (elimII D).tm (TermII.codePi c e) = D.codePi ((elimII D).tm c) ((elimII D).tm e) := rfl

theorem elim_uSub {Δ Γ : IICtx} (σ : IISub Δ Γ) (t : IITm Δ (TermII.tySub (TermII.u0 Γ) σ)) :
    (elimII D).tm (TermII.uSub σ t) = D.uSub ((elimII D).sub σ) ((elimII D).tm t) := rfl

end Computation

/-! ### Every section lies on the graph -/

section Graph

variable {D : IIDispAlg.{0, 0, 0, 0, v₁, v₂, v₃, v₄} TermII} (s : IISection D)

local notation "R" => raiseDisp D

private theorem moveTy {A : PreTy} {Γ : IICtx} {h : WfTy Γ.1 A} {g : D.Ctx Γ} {a : D.Ty g ⟨A, h⟩}
    (p : GTy R A Γ h ⟨s.ctx Γ⟩ ⟨s.ty ⟨A, h⟩⟩) (e : s.ctx Γ = g) (f : s.ty ⟨A, h⟩ ≍ a) :
    GTy R A Γ h ⟨g⟩ ⟨a⟩ := by
  cases e; cases f; exact p

private theorem moveTm {t : PreTm} {Γ : IICtx} {C : IITy Γ} {h : WfTm Γ.1 C.1 t} {g : D.Ctx Γ}
    {c : D.Ty g C} {x : D.Tm g c ⟨t, h⟩}
    (p : GTm R t Γ C h ⟨s.ctx Γ⟩ ⟨s.ty C⟩ ⟨s.tm ⟨t, h⟩⟩) (e : s.ctx Γ = g) (f : s.ty C ≍ c)
    (k : s.tm ⟨t, h⟩ ≍ x) : GTm R t Γ C h ⟨g⟩ ⟨c⟩ ⟨x⟩ := by
  cases e; cases f; cases k; exact p

mutual
theorem sctx : (Γ : PreCtx) → (h : WfCtx Γ) → GCtx R Γ h ⟨s.ctx ⟨Γ, h⟩⟩
  | .nil, _ => upH (heq_of_eq s.nil)
  | .snoc Γ A, h => by
      have h' : WfCtx Γ ∧ WfTy Γ A := by unfold WfCtx at h; exact h
      exact ⟨_, _, sctx Γ h'.1, sty A ⟨Γ, h'.1⟩ h'.2, upH (heq_of_eq (s.snoc ⟨Γ, h'.1⟩ ⟨A, h'.2⟩))⟩
termination_by structural Γ => Γ
theorem ssub : (σ : PreSub) → (Δ' Γ' : IICtx) → (h : WfSub Δ'.1 Γ'.1 σ) →
    GSub R σ Δ' Γ' h ⟨s.ctx Δ'⟩ ⟨s.ctx Γ'⟩ ⟨s.sub ⟨σ, h⟩⟩
  | .idS Γ, ⟨Δr, _⟩, ⟨Γr, _⟩, h => by
      have w := h
      unfold WfSub at w
      obtain ⟨e₁, e₂, hΓ⟩ := w
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      exact upH (s.idSub ⟨_, hΓ⟩)
  | .comp Θ Δ Γ σ τ, ⟨Δr, _⟩, ⟨Γr, _⟩, h => by
      have w := h
      unfold WfSub at w
      obtain ⟨e₁, e₂, hΘ, hΔ, hΓ, hσ, hτ⟩ := w
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      exact ⟨_, _, _, sctx Δ hΔ, ssub σ ⟨Δ, hΔ⟩ ⟨Γ, hΓ⟩ hσ, ssub τ ⟨Θ, hΘ⟩ ⟨Δ, hΔ⟩ hτ,
        upH (s.compSub (Θ := ⟨Θ, hΘ⟩) (Δ := ⟨Δ, hΔ⟩) (Γ := ⟨Γ, hΓ⟩) ⟨σ, hσ⟩ ⟨τ, hτ⟩)⟩
  | .emp Γ, ⟨Δr, _⟩, ⟨Γr, _⟩, h => by
      have w := h
      unfold WfSub at w
      obtain ⟨e₁, e₂, hΓ⟩ := w
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      exact upH (s.empSub ⟨_, hΓ⟩)
  | .ext Δ Γ σ A t, ⟨Δr, _⟩, ⟨Γr, _⟩, h => by
      have w := h
      unfold WfSub at w
      obtain ⟨e₁, e₂, hΔ, hΓ, hσ, hA, ht⟩ := w
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      let Γs : IICtx := ⟨Γ, hΓ⟩
      let Δs : IICtx := ⟨Δ, hΔ⟩
      let σs : IISub Δs Γs := ⟨σ, hσ⟩
      let As : IITy Γs := ⟨A, hA⟩
      let ts : IITm Δs (TermII.tySub As σs) := ⟨t, ht⟩
      obtain ⟨u, eu⟩ := s.tmAt ts _ (D.tySub (s.ty As) (s.sub σs)) rfl (s.tySub As σs)
      exact ⟨_, _, _, ⟨u⟩, sctx Γ hΓ, ssub σ Δs Γs hσ, sty A Γs hA,
        moveTm s (stm t Δs (TermII.tySub As σs) ht) rfl (s.tySub As σs) eu,
        upH (s.extSub σs As ts u eu)⟩
  | .wk Γ A, ⟨Δr, _⟩, ⟨Γr, _⟩, h => by
      have w := h
      unfold WfSub at w
      obtain ⟨e₁, e₂, hΓ, hA⟩ := w
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      exact ⟨_, sty A ⟨_, hΓ⟩ hA, upH (s.wkSub (Γ := ⟨_, hΓ⟩) ⟨A, hA⟩)⟩
  | .one Γ A t, ⟨Δr, _⟩, ⟨Γr, _⟩, h => by
      have w := h
      unfold WfSub at w
      obtain ⟨e₁, e₂, hΓ, hA, ht⟩ := w
      change Δr = _ at e₁; change Γr = _ at e₂; subst Δr; subst Γr
      exact ⟨_, _, sty A ⟨_, hΓ⟩ hA, stm t ⟨_, hΓ⟩ ⟨A, hA⟩ ht,
        upH (s.oneSub (Γ := ⟨_, hΓ⟩) ⟨A, hA⟩ ⟨t, ht⟩)⟩
termination_by structural σ => σ
theorem sty : (A : PreTy) → (Γ' : IICtx) → (h : WfTy Γ'.1 A) →
    GTy R A Γ' h ⟨s.ctx Γ'⟩ ⟨s.ty ⟨A, h⟩⟩
  | .sub Δ Γ A σ, ⟨Γr, _⟩, h => by
      have w := h
      unfold WfTy at w
      obtain ⟨e₁, hΔ, hΓ, hA, hσ⟩ := w
      change Γr = _ at e₁; subst Γr
      exact ⟨_, _, _, sctx Γ hΓ, sty A ⟨Γ, hΓ⟩ hA, ssub σ ⟨Δ, hΔ⟩ ⟨Γ, hΓ⟩ hσ,
        upH (s.tySub (Δ := ⟨Δ, hΔ⟩) (Γ := ⟨Γ, hΓ⟩) ⟨A, hA⟩ ⟨σ, hσ⟩)⟩
  | .u0 Γ, ⟨Γr, _⟩, h => by
      have w := h
      unfold WfTy at w
      obtain ⟨e₁, hΓ⟩ := w
      change Γr = _ at e₁; subst Γr
      exact upH (s.u0 ⟨_, hΓ⟩)
  | .el Γ c, ⟨Γr, _⟩, h => by
      have w := h
      unfold WfTy at w
      obtain ⟨e₁, hΓ, hc⟩ := w
      change Γr = _ at e₁; subst Γr
      let Γs : IICtx := ⟨_, hΓ⟩
      let cs : IITm Γs (TermII.u0 Γs) := ⟨c, hc⟩
      obtain ⟨u, eu⟩ := s.tmAt cs _ (D.u0 (s.ctx Γs)) rfl (s.u0 Γs)
      exact ⟨⟨u⟩, moveTm s (stm c Γs (TermII.u0 Γs) hc) rfl (s.u0 Γs) eu, upH (s.el cs u eu)⟩
  | .empty Γ, ⟨Γr, _⟩, h => by
      have w := h
      unfold WfTy at w
      obtain ⟨e₁, hΓ⟩ := w
      change Γr = _ at e₁; subst Γr
      exact upH (s.empty ⟨_, hΓ⟩)
  | .unit Γ, ⟨Γr, _⟩, h => by
      have w := h
      unfold WfTy at w
      obtain ⟨e₁, hΓ⟩ := w
      change Γr = _ at e₁; subst Γr
      exact upH (s.unit ⟨_, hΓ⟩)
  | .pi Γ A B, ⟨Γr, _⟩, h => by
      have w := h
      unfold WfTy at w
      obtain ⟨e₁, hΓ, hA, hB⟩ := w
      change Γr = _ at e₁; subst Γr
      let Γs : IICtx := ⟨_, hΓ⟩
      let As : IITy Γs := ⟨A, hA⟩
      let Bs : IITy (TermII.snoc Γs As) := ⟨B, hB⟩
      obtain ⟨b, eb⟩ := s.tyAt Bs _ (s.snoc Γs As)
      exact ⟨_, ⟨b⟩, sty A Γs hA, moveTy s (sty B (TermII.snoc Γs As) hB) (s.snoc Γs As) eb,
        upH (s.pi As Bs b eb)⟩
termination_by structural A => A
theorem stm : (t : PreTm) → (Γ' : IICtx) → (C : IITy Γ') → (h : WfTm Γ'.1 C.1 t) →
    GTm R t Γ' C h ⟨s.ctx Γ'⟩ ⟨s.ty C⟩ ⟨s.tm ⟨t, h⟩⟩
  | .sub Δ Γ A t σ, ⟨Γr, _⟩, ⟨Cr, _⟩, h => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΔ, hΓ, hA, ht, hσ⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      exact ⟨_, _, _, _, sctx Γ hΓ, sty A ⟨Γ, hΓ⟩ hA, stm t ⟨Γ, hΓ⟩ ⟨A, hA⟩ ht,
        ssub σ ⟨Δ, hΔ⟩ ⟨Γ, hΓ⟩ hσ,
        upH (s.tmSub (Δ := ⟨Δ, hΔ⟩) (Γ := ⟨Γ, hΓ⟩) (A := ⟨A, hA⟩) ⟨t, ht⟩ ⟨σ, hσ⟩)⟩
  | .q Γ A, ⟨Γr, _⟩, ⟨Cr, _⟩, h => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΓ, hA⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      exact ⟨_, _, sctx Γ hΓ, sty A ⟨Γ, hΓ⟩ hA, upH (s.q (Γ := ⟨Γ, hΓ⟩) ⟨A, hA⟩)⟩
  | .lam Γ A B t, ⟨Γr, _⟩, ⟨Cr, _⟩, h => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΓ, hA, hB, ht⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      let Γs : IICtx := ⟨_, hΓ⟩
      let As : IITy Γs := ⟨A, hA⟩
      let Bs : IITy (TermII.snoc Γs As) := ⟨B, hB⟩
      let ts : IITm (TermII.snoc Γs As) Bs := ⟨t, ht⟩
      obtain ⟨b, eb⟩ := s.tyAt Bs _ (s.snoc Γs As)
      obtain ⟨u, eu⟩ := s.tmAt ts _ b (s.snoc Γs As) eb
      exact ⟨_, ⟨b⟩, ⟨u⟩, sty A Γs hA, moveTy s (sty B (TermII.snoc Γs As) hB) (s.snoc Γs As) eb,
        moveTm s (stm t (TermII.snoc Γs As) Bs ht) (s.snoc Γs As) eb eu,
        upH (s.lam ts b u eb eu)⟩
  | .app Γ A B f t, ⟨Γr, _⟩, ⟨Cr, _⟩, h => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΓ, hA, hB, hf, ht⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      let Γs : IICtx := ⟨_, hΓ⟩
      let As : IITy Γs := ⟨A, hA⟩
      let Bs : IITy (TermII.snoc Γs As) := ⟨B, hB⟩
      let fs : IITm Γs (TermII.pi As Bs) := ⟨f, hf⟩
      obtain ⟨b, eb⟩ := s.tyAt Bs _ (s.snoc Γs As)
      obtain ⟨v, ev⟩ := s.tmAt fs _ (D.pi (s.ty As) b) rfl (s.pi As Bs b eb)
      exact ⟨_, ⟨b⟩, ⟨v⟩, _, sty A Γs hA, moveTy s (sty B (TermII.snoc Γs As) hB) (s.snoc Γs As) eb,
        moveTm s (stm f Γs (TermII.pi As Bs) hf) rfl (s.pi As Bs b eb) ev,
        stm t Γs As ht, upH (s.app fs ⟨t, ht⟩ b v eb ev)⟩
  | .star Γ, ⟨Γr, _⟩, ⟨Cr, _⟩, h => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΓ⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      exact upH (s.star ⟨_, hΓ⟩)
  | .codeEmpty Γ, ⟨Γr, _⟩, ⟨Cr, _⟩, h => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΓ⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      exact upH (s.codeEmpty ⟨_, hΓ⟩)
  | .codeUnit Γ, ⟨Γr, _⟩, ⟨Cr, _⟩, h => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΓ⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      exact upH (s.codeUnit ⟨_, hΓ⟩)
  | .codePi Γ c e, ⟨Γr, _⟩, ⟨Cr, _⟩, h => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΓ, hc, he⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      let Γs : IICtx := ⟨_, hΓ⟩
      let cs : IITm Γs (TermII.u0 Γs) := ⟨c, hc⟩
      let Δs : IICtx := TermII.snoc Γs (TermII.el cs)
      let es : IITm Δs (TermII.u0 Δs) := ⟨e, he⟩
      obtain ⟨v, ev⟩ := s.tmAt cs _ (D.u0 (s.ctx Γs)) rfl (s.u0 Γs)
      have eΔ : s.ctx Δs = D.snoc (s.ctx Γs) (D.el v) :=
        (s.snoc Γs (TermII.el cs)).trans (congrArg (D.snoc (s.ctx Γs)) (eq_of_heq (s.el cs v ev)))
      have eU : s.ty (TermII.u0 Δs) ≍ D.u0 (D.snoc (s.ctx Γs) (D.el v)) := by
        rw [← eΔ]; exact s.u0 Δs
      obtain ⟨z, ez⟩ := s.tmAt es _ _ eΔ eU
      exact ⟨⟨v⟩, ⟨z⟩, moveTm s (stm c Γs (TermII.u0 Γs) hc) rfl (s.u0 Γs) ev,
        moveTm s (stm e Δs (TermII.u0 Δs) he) eΔ eU ez, upH (s.codePi cs es v z ev ez)⟩
  | .uSub Δ Γ σ t, ⟨Γr, _⟩, ⟨Cr, _⟩, h => by
      have w := h
      unfold WfTm at w
      obtain ⟨e₁, e₂, hΔ, hΓ, hσ, ht⟩ := w
      change Γr = _ at e₁; change Cr = _ at e₂; subst Γr; subst Cr
      let Γs : IICtx := ⟨Γ, hΓ⟩
      let Δs : IICtx := ⟨_, hΔ⟩
      let σs : IISub Δs Γs := ⟨σ, hσ⟩
      let ts : IITm Δs (TermII.tySub (TermII.u0 Γs) σs) := ⟨t, ht⟩
      have eC : s.ty (TermII.tySub (TermII.u0 Γs) σs) ≍ D.tySub (D.u0 (s.ctx Γs)) (s.sub σs) :=
        (s.tySub (TermII.u0 Γs) σs).trans
          (heq_of_eq (congrArg (fun a => D.tySub a (s.sub σs)) (eq_of_heq (s.u0 Γs))))
      obtain ⟨u, eu⟩ := s.tmAt ts _ _ rfl eC
      exact ⟨_, _, ⟨u⟩, sctx Γ hΓ, ssub σ Δs Γs hσ,
        moveTm s (stm t Δs (TermII.tySub (TermII.u0 Γs) σs) ht) rfl eC eu, upH (s.uSub σs ts u eu)⟩
termination_by structural t => t
end

/-! ### Uniqueness of sections -/

theorem section_ctx (Γ : IICtx) : s.ctx Γ = (elimII D).ctx Γ :=
  congrArg Raise.down (uctx R Γ.1 Γ.2 _ _ (sctx s Γ.1 Γ.2) (vctx R Γ.1 Γ.2).2)

private theorem usubH {σ : PreSub} {Δ Γ : IICtx} {h : WfSub Δ.1 Γ.1 σ} {d d' : (R).Ctx Δ}
    {g g' : (R).Ctx Γ} {x : (R).Sub d g ⟨σ, h⟩} {y : (R).Sub d' g' ⟨σ, h⟩} (ed : d = d')
    (eg : g = g') (p : GSub R σ Δ Γ h d g x) (q : GSub R σ Δ Γ h d' g' y) : x.down ≍ y.down := by
  cases ed; cases eg; exact heq_of_eq (congrArg Raise.down (usub R σ Δ Γ h d g x y p q))

private theorem utyH {A : PreTy} {Γ : IICtx} {h : WfTy Γ.1 A} {g g' : (R).Ctx Γ}
    {x : (R).Ty g ⟨A, h⟩} {y : (R).Ty g' ⟨A, h⟩} (eg : g = g') (p : GTy R A Γ h g x)
    (q : GTy R A Γ h g' y) : x.down ≍ y.down := by
  cases eg; exact heq_of_eq (congrArg Raise.down (uty R A Γ h g x y p q))

private theorem utmH {t : PreTm} {Γ : IICtx} {C : IITy Γ} {h : WfTm Γ.1 C.1 t} {g g' : D.Ctx Γ}
    {c : D.Ty g C} {c' : D.Ty g' C} {x : (R).Tm ⟨g⟩ ⟨c⟩ ⟨t, h⟩} {y : (R).Tm ⟨g'⟩ ⟨c'⟩ ⟨t, h⟩}
    (eg : g = g') (ec : c ≍ c') (p : GTm R t Γ C h ⟨g⟩ ⟨c⟩ x) (q : GTm R t Γ C h ⟨g'⟩ ⟨c'⟩ y) :
    x.down ≍ y.down := by
  cases eg; cases ec; exact heq_of_eq (congrArg Raise.down (utm R t Γ C h _ _ x y p q))

theorem section_sub {Δ Γ : IICtx} (σ : IISub Δ Γ) : s.sub σ ≍ (elimII D).sub σ :=
  usubH (congrArg Raise.up (section_ctx s Δ)) (congrArg Raise.up (section_ctx s Γ))
    (ssub s σ.1 Δ Γ σ.2) (vsub R σ.1 Δ Γ σ.2 _ _ (vctx R Δ.1 Δ.2).2 (vctx R Γ.1 Γ.2).2).2

theorem section_ty {Γ : IICtx} (A : IITy Γ) : s.ty A ≍ (elimII D).ty A :=
  utyH (congrArg Raise.up (section_ctx s Γ)) (sty s A.1 Γ A.2)
    (vty R A.1 Γ A.2 _ (vctx R Γ.1 Γ.2).2).2

theorem section_tm {Γ : IICtx} {A : IITy Γ} (t : IITm Γ A) : s.tm t ≍ (elimII D).tm t :=
  utmH (section_ctx s Γ) (section_ty s A) (stm s t.1 Γ A t.2)
    (vtm R t.1 Γ A t.2 _ _ (vctx R Γ.1 Γ.2).2 (vty R A.1 Γ A.2 _ (vctx R Γ.1 Γ.2).2).2).2

end Graph

/-- Each displayed algebra over the intrinsic syntax has exactly one section. -/
theorem ii_section_unique (D : IIDispAlg.{0, 0, 0, 0, v₁, v₂, v₃, v₄} TermII) (s t : IISection D) :
    s = t := by
  have key : ∀ r : IISection D, r = elimII D := fun r =>
    IISection.ext (section_ctx r) (section_sub r) (section_ty r) (section_tm r)
  exact (key s).trans (key t).symm

/-- The recursor of the intrinsic syntax into an algebra in any universes. -/
def recII (B : IIAlg.{u₁, u₂, u₃, u₄}) : IIHom TermII B :=
  elimII (constDisp TermII B)

/-! ## 5. Initiality and unique sections -/

structure IIIsInitial (S : IIAlg.{u₁, u₂, u₃, u₄}) :
    Type (max (u₁+1) (u₂+1) (u₃+1) (u₄+1)) where
  fold (B : IIAlg.{u₁, u₂, u₃, u₄}) : IIHom S B
  unique (B : IIAlg.{u₁, u₂, u₃, u₄}) (h : IIHom S B) : h = fold B

theorem IIIsInitial.ext {S : IIAlg.{u₁, u₂, u₃, u₄}} {i j : IIIsInitial S} : i = j := by
  obtain ⟨f, uf⟩ := i
  obtain ⟨g, ug⟩ := j
  cases (funext fun B => ug B (f B) : f = g)
  rfl

def termII_isInitial : IIIsInitial TermII where
  fold B := recII B
  unique _ h := ii_section_unique _ h _

section Total

variable {S : IIAlg.{u₁, u₂, u₃, u₄}}
  (D : IIDispAlg.{u₁, u₂, u₃, u₄, u₁+1, u₂+1, u₃+1, u₄+1} S)

/-- The total algebra of a displayed algebra. -/
def totalAlg : IIAlg.{u₁, u₂, u₃, u₄} where
  Ctx := (Γ : S.Ctx) × D.Ctx Γ
  Sub d g := (σ : S.Sub d.1 g.1) × D.Sub d.2 g.2 σ
  Ty g := (A : S.Ty g.1) × D.Ty g.2 A
  Tm g a := (t : S.Tm g.1 a.1) × D.Tm g.2 a.2 t
  nil := ⟨S.nil, D.nil⟩
  snoc g a := ⟨S.snoc g.1 a.1, D.snoc g.2 a.2⟩
  idSub g := ⟨S.idSub g.1, D.idSub g.2⟩
  compSub s t := ⟨S.compSub s.1 t.1, D.compSub s.2 t.2⟩
  empSub g := ⟨S.empSub g.1, D.empSub g.2⟩
  tySub a s := ⟨S.tySub a.1 s.1, D.tySub a.2 s.2⟩
  extSub s a t := ⟨S.extSub s.1 a.1 t.1, D.extSub s.2 a.2 t.2⟩
  wkSub a := ⟨S.wkSub a.1, D.wkSub a.2⟩
  oneSub a t := ⟨S.oneSub a.1 t.1, D.oneSub a.2 t.2⟩
  u0 g := ⟨S.u0 g.1, D.u0 g.2⟩
  el c := ⟨S.el c.1, D.el c.2⟩
  empty g := ⟨S.empty g.1, D.empty g.2⟩
  unit g := ⟨S.unit g.1, D.unit g.2⟩
  pi a b := ⟨S.pi a.1 b.1, D.pi a.2 b.2⟩
  tmSub t s := ⟨S.tmSub t.1 s.1, D.tmSub t.2 s.2⟩
  q a := ⟨S.q a.1, D.q a.2⟩
  lam t := ⟨S.lam t.1, D.lam t.2⟩
  app f t := ⟨S.app f.1 t.1, D.app f.2 t.2⟩
  star g := ⟨S.star g.1, D.star g.2⟩
  codeEmpty g := ⟨S.codeEmpty g.1, D.codeEmpty g.2⟩
  codeUnit g := ⟨S.codeUnit g.1, D.codeUnit g.2⟩
  codePi c e := ⟨S.codePi c.1 e.1, D.codePi c.2 e.2⟩
  uSub s t := ⟨S.uSub s.1 t.1, D.uSub s.2 t.2⟩

variable {D}

private theorem sndSub {g₁ g₂ g₃ g₄ : (totalAlg D).Ctx} {x : (totalAlg D).Sub g₁ g₂}
    {y : (totalAlg D).Sub g₃ g₄} (e : g₁ = g₃) (f : g₂ = g₄) (h : x ≍ y) : x.2 ≍ y.2 := by
  cases e; cases f; cases h; exact .rfl

private theorem sndTy {g g' : (totalAlg D).Ctx} {x : (totalAlg D).Ty g} {y : (totalAlg D).Ty g'}
    (e : g = g') (h : x ≍ y) : x.2 ≍ y.2 := by
  cases e; cases h; exact .rfl

private theorem sndTm {g g' : (totalAlg D).Ctx} {a : (totalAlg D).Ty g} {a' : (totalAlg D).Ty g'}
    {x : (totalAlg D).Tm g a} {y : (totalAlg D).Tm g' a'} (e : g = g') (f : a ≍ a') (h : x ≍ y) :
    x.2 ≍ y.2 := by
  cases e; cases f; cases h; exact .rfl

private theorem tySub_congr {d d' g g' : (totalAlg D).Ctx} {a : (totalAlg D).Ty g}
    {a' : (totalAlg D).Ty g'} {s : (totalAlg D).Sub d g} {s' : (totalAlg D).Sub d' g'}
    (e : d = d') (f : g = g') (h : a ≍ a') (k : s ≍ s') :
    (totalAlg D).tySub a s ≍ (totalAlg D).tySub a' s' := by
  cases e; cases f; cases h; cases k; exact .rfl

private theorem mkSub {Δ Γ : S.Ctx} {σ : S.Sub Δ Γ} {d d' : D.Ctx Δ} {g g' : D.Ctx Γ}
    {x : D.Sub d g σ} {y : D.Sub d' g' σ} (e : d = d') (f : g = g') (h : x ≍ y) :
    (⟨σ, x⟩ : (totalAlg D).Sub ⟨Δ, d⟩ ⟨Γ, g⟩) ≍ (⟨σ, y⟩ : (totalAlg D).Sub ⟨Δ, d'⟩ ⟨Γ, g'⟩) := by
  cases e; cases f; cases h; exact .rfl

private theorem mkTy {Γ : S.Ctx} {A : S.Ty Γ} {g g' : D.Ctx Γ} {x : D.Ty g A} {y : D.Ty g' A}
    (e : g = g') (h : x ≍ y) :
    (⟨A, x⟩ : (totalAlg D).Ty ⟨Γ, g⟩) ≍ (⟨A, y⟩ : (totalAlg D).Ty ⟨Γ, g'⟩) := by
  cases e; cases h; exact .rfl

private theorem mkTm {Γ : S.Ctx} {A : S.Ty Γ} {t : S.Tm Γ A} {g g' : D.Ctx Γ} {a : D.Ty g A}
    {a' : D.Ty g' A} {x : D.Tm g a t} {y : D.Tm g' a' t} (e : g = g') (f : a ≍ a') (h : x ≍ y) :
    (⟨t, x⟩ : (totalAlg D).Tm ⟨Γ, g⟩ ⟨A, a⟩) ≍ (⟨t, y⟩ : (totalAlg D).Tm ⟨Γ, g'⟩ ⟨A, a'⟩) := by
  cases e; cases f; cases h; exact .rfl

private theorem unTy {Γ : S.Ctx} {A : S.Ty Γ} {g g' : D.Ctx Γ} {x : D.Ty g A}
    {y : (totalAlg D).Ty ⟨Γ, g'⟩} (e : g = g')
    (h : (⟨A, x⟩ : (totalAlg D).Ty ⟨Γ, g⟩) ≍ y) : A = y.1 ∧ x ≍ y.2 := by
  cases e; cases h; exact ⟨rfl, .rfl⟩

private theorem unTm {Γ : S.Ctx} {A : S.Ty Γ} {t : S.Tm Γ A} {g g' : D.Ctx Γ} {a : D.Ty g A}
    {a' : D.Ty g' A} {x : D.Tm g a t} {y : (totalAlg D).Tm ⟨Γ, g'⟩ ⟨A, a'⟩} (e : g = g')
    (f : a ≍ a') (h : (⟨t, x⟩ : (totalAlg D).Tm ⟨Γ, g⟩ ⟨A, a⟩) ≍ y) : t = y.1 ∧ x ≍ y.2 := by
  cases e; cases f; cases h; exact ⟨rfl, .rfl⟩

variable (D) in
/-- The projection from the total algebra. -/
def totalProj : IIHom (totalAlg D) S where
  ctx := Sigma.fst
  sub := Sigma.fst
  ty := Sigma.fst
  tm := Sigma.fst
  nil := rfl
  snoc _ _ := rfl
  idSub _ := .rfl
  compSub _ _ := .rfl
  empSub _ := .rfl
  tySub _ _ := .rfl
  extSub _ _ _ _ e := by cases e; exact .rfl
  wkSub _ := .rfl
  oneSub _ _ := .rfl
  u0 _ := .rfl
  el _ _ e := by cases e; exact .rfl
  empty _ := .rfl
  unit _ := .rfl
  pi _ _ _ e := by cases e; exact .rfl
  tmSub _ _ := .rfl
  q _ := .rfl
  lam _ _ _ e f := by cases e; cases f; exact .rfl
  app _ _ _ _ e f := by cases e; cases f; exact .rfl
  star _ := .rfl
  codeEmpty _ := .rfl
  codeUnit _ := .rfl
  codePi _ _ _ _ e f := by cases e; cases f; exact .rfl
  uSub _ _ _ e := by cases e; exact .rfl

/-- Compose a map into the total algebra with the projection. -/
abbrev projHom (h : IIHom S (totalAlg D)) : IIHom S S := (totalProj D).comp h

/-- A section determines a map into the total algebra. -/
def pairHom (s : IISection D) : IIHom S (totalAlg D) where
  ctx Γ := ⟨Γ, s.ctx Γ⟩
  sub σ := ⟨σ, s.sub σ⟩
  ty A := ⟨A, s.ty A⟩
  tm t := ⟨t, s.tm t⟩
  nil := congrArg (Sigma.mk _) s.nil
  snoc Γ A := congrArg (Sigma.mk _) (s.snoc Γ A)
  idSub Γ := mkSub rfl rfl (s.idSub Γ)
  compSub σ τ := mkSub rfl rfl (s.compSub σ τ)
  empSub Γ := mkSub rfl s.nil (s.empSub Γ)
  tySub A σ := mkTy rfl (s.tySub A σ)
  extSub {Δ Γ} σ A t t' e := by
    obtain ⟨k, e'⟩ := unTm (D := D) rfl (s.tySub A σ) e
    obtain ⟨t₁, u⟩ := t'
    change _ = t₁ at k; subst t₁
    exact mkSub rfl (s.snoc Γ A) (s.extSub σ A t u e')
  wkSub {Γ} A := mkSub (s.snoc Γ A) rfl (s.wkSub A)
  oneSub {Γ} A t := mkSub rfl (s.snoc Γ A) (s.oneSub A t)
  u0 Γ := mkTy rfl (s.u0 Γ)
  el {Γ} c c' e := by
    obtain ⟨k, e'⟩ := unTm (D := D) rfl (s.u0 Γ) e
    obtain ⟨c₁, u⟩ := c'
    change _ = c₁ at k; subst c₁
    exact mkTy rfl (s.el c u e')
  empty Γ := mkTy rfl (s.empty Γ)
  unit Γ := mkTy rfl (s.unit Γ)
  pi {Γ} A B B' e := by
    obtain ⟨k, e'⟩ := unTy (D := D) (s.snoc Γ A) e
    obtain ⟨B₁, b⟩ := B'
    change _ = B₁ at k; subst B₁
    exact mkTy rfl (s.pi A B b e')
  tmSub t σ := mkTm rfl (s.tySub _ σ) (s.tmSub t σ)
  q {Γ} A := mkTm (s.snoc Γ A)
    ((s.tySub A _).trans (by
      have k := s.wkSub A
      revert k
      generalize s.sub (S.wkSub A) = w
      revert w
      rw [s.snoc Γ A]
      intro w k; cases k; exact .rfl))
    (s.q A)
  lam {Γ A B} t B' t' eB et := by
    obtain ⟨k, eb⟩ := unTy (D := D) (s.snoc Γ A) eB
    obtain ⟨B₁, b⟩ := B'
    change _ = B₁ at k; subst B₁
    obtain ⟨k, eu⟩ := unTm (D := D) (s.snoc Γ A) eb et
    obtain ⟨t₁, u⟩ := t'
    change _ = t₁ at k; subst t₁
    exact mkTm rfl (s.pi A B b eb) (s.lam t b u eb eu)
  app {Γ A B} f t B' f' eB ef := by
    obtain ⟨k, eb⟩ := unTy (D := D) (s.snoc Γ A) eB
    obtain ⟨B₁, b⟩ := B'
    change _ = B₁ at k; subst B₁
    obtain ⟨k, ev⟩ := unTm (D := D) rfl (s.pi A B b eb) ef
    obtain ⟨f₁, v⟩ := f'
    change _ = f₁ at k; subst f₁
    refine mkTm rfl ((s.tySub B _).trans ?_) (s.app f t b v eb ev)
    have k := s.oneSub A t
    revert k eb
    generalize s.sub (S.oneSub A t) = w
    generalize s.ty B = z
    revert w z
    rw [s.snoc Γ A]
    intro w z eb k; cases eb; cases k; exact .rfl
  star Γ := mkTm rfl (s.unit Γ) (s.star Γ)
  codeEmpty Γ := mkTm rfl (s.u0 Γ) (s.codeEmpty Γ)
  codeUnit Γ := mkTm rfl (s.u0 Γ) (s.codeUnit Γ)
  codePi {Γ} c e c' e' ec ee := by
    obtain ⟨k, ev⟩ := unTm (D := D) rfl (s.u0 Γ) ec
    obtain ⟨c₁, v⟩ := c'
    change _ = c₁ at k; subst c₁
    have eΔ : s.ctx (S.snoc Γ (S.el c)) = D.snoc (s.ctx Γ) (D.el v) :=
      (s.snoc Γ (S.el c)).trans (congrArg (D.snoc (s.ctx Γ)) (eq_of_heq (s.el c v ev)))
    have eU : s.ty (S.u0 (S.snoc Γ (S.el c))) ≍ D.u0 (D.snoc (s.ctx Γ) (D.el v)) := by
      rw [← eΔ]; exact s.u0 _
    obtain ⟨k, ez⟩ := unTm (D := D) eΔ eU ee
    obtain ⟨e₁, z⟩ := e'
    change _ = e₁ at k; subst e₁
    exact mkTm rfl (s.u0 Γ) (s.codePi c e v z ev ez)
  uSub {Δ Γ} σ t t' e := by
    have eC : s.ty (S.tySub (S.u0 Γ) σ) ≍ D.tySub (D.u0 (s.ctx Γ)) (s.sub σ) :=
      (s.tySub (S.u0 Γ) σ).trans
        (heq_of_eq (congrArg (fun a => D.tySub a (s.sub σ)) (eq_of_heq (s.u0 Γ))))
    obtain ⟨k, e'⟩ := unTm (D := D) rfl eC e
    obtain ⟨t₁, u⟩ := t'
    change _ = t₁ at k; subst t₁
    exact mkTm rfl (s.u0 Δ) (s.uSub σ t u e')

theorem pairHom_injective {s t : IISection D} (h : pairHom s = pairHom t) : s = t := by
  have hc : ∀ Γ, (pairHom s).ctx Γ = (pairHom t).ctx Γ := fun Γ => by rw [h]
  refine IISection.ext (fun Γ => eq_of_heq (Sigma.mk.inj (hc Γ)).2) (fun σ => ?_) (fun A => ?_)
    (fun {Γ A} x => ?_)
  · have k : (pairHom s).sub σ ≍ (pairHom t).sub σ := by rw [h]
    exact sndSub (hc _) (hc _) k
  · have k : (pairHom s).ty A ≍ (pairHom t).ty A := by rw [h]
    exact sndTy (hc _) k
  · have a : (pairHom s).ty A ≍ (pairHom t).ty A := by rw [h]
    have k : (pairHom s).tm x ≍ (pairHom t).tm x := by rw [h]
    exact sndTm (hc _) a k

private theorem sigma_eta_of_fst {α : Type u₁} {P : α → Type u₂} (p : Sigma P) {a : α}
    (e : p.1 = a) : p = ⟨a, e ▸ p.2⟩ := by
  cases p; cases e; rfl

/-- A map into the total algebra lying over the identity is the pairing of a section. -/
def splitHom (h : IIHom S (totalAlg D)) (over : projHom h = IIHom.id S) :
    { s : IISection D // pairHom s = h } := by
  have pc : ∀ Γ, (h.ctx Γ).1 = Γ := fun Γ =>
    show (projHom h).ctx Γ = (IIHom.id S).ctx Γ by rw [over]
  have ps : ∀ {Δ Γ} (σ : S.Sub Δ Γ), (h.sub σ).1 ≍ σ := fun σ =>
    show (projHom h).sub σ ≍ (IIHom.id S).sub σ by rw [over]
  have pt : ∀ {Γ} (A : S.Ty Γ), (h.ty A).1 ≍ A := fun A =>
    show (projHom h).ty A ≍ (IIHom.id S).ty A by rw [over]
  have pm : ∀ {Γ A} (t : S.Tm Γ A), (h.tm t).1 ≍ t := fun t =>
    show (projHom h).tm t ≍ (IIHom.id S).tm t by rw [over]
  clear over
  obtain ⟨hctx, hsub, hty, htm, lnil, lsnoc, lidSub, lcompSub, lempSub, ltySub, lextSub, lwkSub,
    loneSub, lu0, lel, lempty, lunit, lpi, ltmSub, lq, llam, lapp, lstar, lcodeEmpty, lcodeUnit,
    lcodePi, luSub⟩ := h
  dsimp only at pc ps pt pm
  suffices H : ∀ sc : (Γ : S.Ctx) → D.Ctx Γ, hctx = (fun Γ => ⟨Γ, sc Γ⟩) → _ from
    H (fun Γ => pc Γ ▸ (hctx Γ).2) (funext fun Γ => sigma_eta_of_fst _ (pc Γ))
  intro sc ec
  subst ec
  suffices H : ∀ ss : {Δ Γ : S.Ctx} → (σ : S.Sub Δ Γ) → D.Sub (sc Δ) (sc Γ) σ,
      @hsub = (fun {_ _} σ => ⟨σ, ss σ⟩) → _ from
    H (fun σ => eq_of_heq (ps σ) ▸ (hsub σ).2)
      (by funext Δ Γ σ; exact sigma_eta_of_fst _ (eq_of_heq (ps σ)))
  intro ss es
  subst es
  suffices H : ∀ sa : {Γ : S.Ctx} → (A : S.Ty Γ) → D.Ty (sc Γ) A,
      @hty = (fun {_} A => ⟨A, sa A⟩) → _ from
    H (fun A => eq_of_heq (pt A) ▸ (hty A).2)
      (by funext Γ A; exact sigma_eta_of_fst _ (eq_of_heq (pt A)))
  intro sa ea
  subst ea
  suffices H : ∀ sm : {Γ : S.Ctx} → {A : S.Ty Γ} → (t : S.Tm Γ A) → D.Tm (sc Γ) (sa A) t,
      @htm = (fun {_ _} t => ⟨t, sm t⟩) → _ from
    H (fun t => eq_of_heq (pm t) ▸ (htm t).2)
      (by funext Γ A t; exact sigma_eta_of_fst _ (eq_of_heq (pm t)))
  intro sm em
  subst em
  have nil' : sc S.nil = D.nil := eq_of_heq (Sigma.mk.inj lnil).2
  have snoc' : ∀ Γ A, sc (S.snoc Γ A) = D.snoc (sc Γ) (sa A) :=
    fun Γ A => eq_of_heq (Sigma.mk.inj (lsnoc Γ A)).2
  refine ⟨{
    ctx := sc
    sub := ss
    ty := sa
    tm := sm
    nil := nil'
    snoc := snoc'
    idSub := fun Γ => sndSub rfl rfl (lidSub Γ)
    compSub := fun σ τ => sndSub rfl rfl (lcompSub σ τ)
    empSub := fun Γ => sndSub rfl lnil (lempSub Γ)
    tySub := fun A σ => sndTy rfl (ltySub A σ)
    extSub := fun {Δ Γ} σ A t t' e =>
      sndSub rfl (lsnoc Γ A) (lextSub σ A t ⟨t, t'⟩ (mkTm rfl (sndTy rfl (ltySub A σ)) e))
    wkSub := fun {Γ} A => sndSub (lsnoc Γ A) rfl (lwkSub A)
    oneSub := fun {Γ} A t => sndSub rfl (lsnoc Γ A) (loneSub A t)
    u0 := fun Γ => sndTy rfl (lu0 Γ)
    el := fun {Γ} c c' e => sndTy rfl (lel c ⟨c, c'⟩ (mkTm rfl (sndTy rfl (lu0 Γ)) e))
    empty := fun Γ => sndTy rfl (lempty Γ)
    unit := fun Γ => sndTy rfl (lunit Γ)
    pi := fun {Γ} A B B' e => sndTy rfl (lpi A B ⟨B, B'⟩ (mkTy (snoc' Γ A) e))
    tmSub := fun t σ => sndTm rfl (ltySub _ σ) (ltmSub t σ)
    q := fun {Γ} A => sndTm (lsnoc Γ A)
      ((ltySub A _).trans (tySub_congr (lsnoc Γ A) rfl .rfl (lwkSub A))) (lq A)
    lam := fun {Γ A B} t B' t' eB et =>
      have kB := mkTy (D := D) (snoc' Γ A) eB
      sndTm rfl (lpi A B ⟨B, B'⟩ kB) (llam t ⟨B, B'⟩ ⟨t, t'⟩ kB (mkTm (snoc' Γ A) eB et))
    app := fun {Γ A B} f t B' f' eB ef =>
      have kB := mkTy (D := D) (snoc' Γ A) eB
      sndTm rfl ((ltySub B _).trans (tySub_congr rfl (lsnoc Γ A) kB (loneSub A t)))
        (lapp f t ⟨B, B'⟩ ⟨f, f'⟩ kB (mkTm rfl (sndTy rfl (lpi A B ⟨B, B'⟩ kB)) ef))
    star := fun Γ => sndTm rfl (lunit Γ) (lstar Γ)
    codeEmpty := fun Γ => sndTm rfl (lu0 Γ) (lcodeEmpty Γ)
    codeUnit := fun Γ => sndTm rfl (lu0 Γ) (lcodeUnit Γ)
    codePi := fun {Γ} c e c' e' ec ee => by
      have kc : (⟨c, sm c⟩ : (totalAlg D).Tm ⟨Γ, sc Γ⟩ ⟨S.u0 Γ, sa (S.u0 Γ)⟩) ≍
          (⟨c, c'⟩ : (totalAlg D).Tm ⟨Γ, sc Γ⟩ ⟨S.u0 Γ, D.u0 (sc Γ)⟩) :=
        mkTm rfl (sndTy rfl (lu0 Γ)) ec
      have eΔ : sc (S.snoc Γ (S.el c)) = D.snoc (sc Γ) (D.el c') :=
        (snoc' Γ (S.el c)).trans (congrArg (D.snoc (sc Γ))
          (eq_of_heq (sndTy rfl (lel c ⟨c, c'⟩ kc))))
      have eU : sa (S.u0 (S.snoc Γ (S.el c))) ≍ D.u0 (D.snoc (sc Γ) (D.el c')) := by
        rw [← eΔ]; exact sndTy rfl (lu0 _)
      exact sndTm rfl (lu0 Γ) (lcodePi c e ⟨c, c'⟩ ⟨e, e'⟩ kc (mkTm eΔ eU ee))
    uSub := fun {Δ Γ} σ t t' e => by
      have eC : sa (S.tySub (S.u0 Γ) σ) ≍ D.tySub (D.u0 (sc Γ)) (ss σ) :=
        (sndTy rfl (ltySub (S.u0 Γ) σ)).trans
          (sndTy rfl (tySub_congr (D := D) rfl rfl (lu0 Γ) .rfl))
      exact sndTm rfl (lu0 Δ) (luSub σ t ⟨t, t'⟩ (mkTm rfl eC e)) }, rfl⟩

end Total

/-! ### The equivalence -/

/-- **Initiality implies unique displayed sections.** Every same-universe displayed algebra
over an initial algebra has exactly one section, built through the total algebra. -/
def ii_initiality_implies_displayed_sections {S : IIAlg.{u₁, u₂, u₃, u₄}} (init : IIIsInitial S)
    (D : IIDispAlg.{u₁, u₂, u₃, u₄, u₁+1, u₂+1, u₃+1, u₄+1} S) :
    { s : IISection D // ∀ t : IISection D, t = s } :=
  let h := init.fold (totalAlg D)
  let r := splitHom h ((init.unique S _).trans (init.unique S (IIHom.id S)).symm)
  ⟨r.1, fun t => pairHom_injective ((init.unique _ (pairHom t)).trans r.2.symm)⟩

/-- Unique sections at constant displayed algebras are initiality. -/
def ii_displayed_sections_imply_initiality {S : IIAlg.{u₁, u₂, u₃, u₄}}
    (secs : (D : IIDispAlg.{u₁, u₂, u₃, u₄, u₁+1, u₂+1, u₃+1, u₄+1} S) →
      { s : IISection D // ∀ t : IISection D, t = s }) : IIIsInitial S where
  fold B := (secs (constDisp S B)).1
  unique B h := (secs (constDisp S B)).2 h

/-- The Awodey–Gambino–Sojakova equivalence for the four-sort signature. -/
def iiInitiality_equiv_unique_displayed_sections (S : IIAlg.{u₁, u₂, u₃, u₄}) :
    Equiv (IIIsInitial S)
      ((D : IIDispAlg.{u₁, u₂, u₃, u₄, u₁+1, u₂+1, u₃+1, u₄+1} S) →
        { s : IISection D // ∀ t : IISection D, t = s }) where
  toFun := ii_initiality_implies_displayed_sections
  invFun := ii_displayed_sections_imply_initiality
  left_inv _ := IIIsInitial.ext
  right_inv f := funext fun D => Subtype.ext <|
    (f D).2 (ii_initiality_implies_displayed_sections (ii_displayed_sections_imply_initiality f) D).1

/-- The intrinsic syntax has a unique section over each of its displayed algebras. -/
def termII_displayed_sections (D : IIDispAlg.{0, 0, 0, 0, v₁, v₂, v₃, v₄} TermII) :
    { s : IISection D // ∀ t : IISection D, t = s } :=
  ⟨elimII D, fun t => ii_section_unique D t _⟩

/-! ## 6. The standard model -/

/-- The code of a dependent product of codes over a finite domain, by tabulation. -/
def piCode : (A : BaseCode) → (evalBase A → BaseCode) → BaseCode
  | .void, _ => .unit
  | .unit, B => B ()
  | .bool, B => .prod (B false) (B true)
  | .prod X Y, B => piCode X fun x => piCode Y fun y => B (x, y)
  | .sum X Y, B => .prod (piCode X fun x => B (.inl x)) (piCode Y fun y => B (.inr y))

def piLam : (A : BaseCode) → (B : evalBase A → BaseCode) → ((a : evalBase A) → evalBase (B a)) →
    evalBase (piCode A B)
  | .void, _, _ => ()
  | .unit, _, f => f ()
  | .bool, _, f => (f false, f true)
  | .prod X Y, B, f => piLam X _ fun x => piLam Y (fun y => B (x, y)) fun y => f (x, y)
  | .sum X Y, B, f =>
      (piLam X (fun x => B (.inl x)) fun x => f (.inl x),
       piLam Y (fun y => B (.inr y)) fun y => f (.inr y))

def piApp : (A : BaseCode) → (B : evalBase A → BaseCode) → evalBase (piCode A B) →
    (a : evalBase A) → evalBase (B a)
  | .void, _, _, a => a.elim
  | .unit, _, f, () => f
  | .bool, _, f, false => f.1
  | .bool, _, f, true => f.2
  | .prod X Y, B, f, (x, y) =>
      piApp Y (fun y => B (x, y)) (piApp X (fun x => piCode Y fun y => B (x, y)) f x) y
  | .sum X _, B, f, .inl x => piApp X (fun x => B (.inl x)) f.1 x
  | .sum _ Y, B, f, .inr y => piApp Y (fun y => B (.inr y)) f.2 y

theorem piApp_piLam : (A : BaseCode) → (B : evalBase A → BaseCode) →
    (f : (a : evalBase A) → evalBase (B a)) → (a : evalBase A) → piApp A B (piLam A B f) a = f a
  | .void, _, _, a => a.elim
  | .unit, _, _, () => rfl
  | .bool, _, _, false => rfl
  | .bool, _, _, true => rfl
  | .prod X Y, B, f, (x, y) => by
      show piApp Y _ (piApp X _ (piLam X _ fun x => piLam Y _ fun y => f (x, y)) x) y = _
      rw [piApp_piLam X]
      exact piApp_piLam Y (fun y => B (x, y)) (fun y => f (x, y)) y
  | .sum X _, B, f, .inl x => piApp_piLam X (fun x => B (.inl x)) (fun x => f (.inl x)) x
  | .sum _ Y, B, f, .inr y => piApp_piLam Y (fun y => B (.inr y)) (fun y => f (.inr y)) y

theorem piLam_piApp : (A : BaseCode) → (B : evalBase A → BaseCode) → (f : evalBase (piCode A B)) →
    piLam A B (piApp A B f) = f
  | .void, _, () => rfl
  | .unit, _, _ => rfl
  | .bool, _, (_, _) => rfl
  | .prod X Y, B, f => by
      show piLam X _ (fun x => piLam Y _ fun y => piApp Y _ (piApp X _ f x) y) = f
      have h : (fun x => piLam Y (fun y => B (x, y)) fun y =>
          piApp Y (fun y => B (x, y)) (piApp X (fun x => piCode Y fun y => B (x, y)) f x) y) =
          piApp X (fun x => piCode Y fun y => B (x, y)) f :=
        funext fun x => piLam_piApp Y (fun y => B (x, y)) _
      rw [h]
      exact piLam_piApp X _ f
  | .sum X Y, B, (f, g) =>
      Prod.ext (piLam_piApp X (fun x => B (.inl x)) f) (piLam_piApp Y (fun y => B (.inr y)) g)

/-- `piCode` decodes to the dependent function type. -/
def piCodeEquiv (A : BaseCode) (B : evalBase A → BaseCode) :
    Equiv (evalBase (piCode A B)) ((a : evalBase A) → evalBase (B a)) :=
  ⟨piApp A B, piLam A B, piLam_piApp A B, fun f => funext (piApp_piLam A B f)⟩

/-- Contexts are types, types are families, terms are dependent functions, and the universe
is the finite universe `BaseCode` of Part II. -/
def stdModel : IIAlg.{1, 0, 1, 0} where
  Ctx := Type
  Sub Δ Γ := Δ → Γ
  Ty Γ := Γ → Type
  Tm Γ A := (γ : Γ) → A γ
  nil := PUnit
  snoc Γ A := (γ : Γ) × A γ
  idSub _ := fun γ => γ
  compSub σ τ := fun θ => σ (τ θ)
  empSub _ := fun _ => ⟨⟩
  tySub A σ := fun δ => A (σ δ)
  extSub σ _ t := fun δ => ⟨σ δ, t δ⟩
  wkSub _ := fun p => p.1
  oneSub _ a := fun γ => ⟨γ, a γ⟩
  u0 _ := fun _ => BaseCode
  el c := fun γ => evalBase (c γ)
  empty _ := fun _ => PEmpty
  unit _ := fun _ => PUnit
  pi A B := fun γ => (x : A γ) → B ⟨γ, x⟩
  tmSub t σ := fun δ => t (σ δ)
  q _ := fun p => p.2
  lam t := fun γ x => t ⟨γ, x⟩
  app f a := fun γ => f γ (a γ)
  star _ := fun _ => ⟨⟩
  codeEmpty _ := fun _ => .void
  codeUnit _ := fun _ => .unit
  codePi c e := fun γ => piCode (c γ) fun x => e ⟨γ, x⟩
  uSub _ t := t

/-- Semantic evaluation of the intrinsic syntax. -/
def evalII : IIHom TermII stdModel := recII stdModel

theorem evalII_beta {Γ : IICtx} {A : IITy Γ} {B : IITy (TermII.snoc Γ A)}
    (b : IITm (TermII.snoc Γ A) B) (a : IITm Γ A) (γ : evalII.onCtx Γ) :
    evalII.onTm (TermII.app (TermII.lam b) a) γ = evalII.onTm b ⟨γ, evalII.onTm a γ⟩ := rfl

/-- The empty type has no closed term. -/
theorem ii_consistent : ¬ Nonempty (IITm TermII.nil (TermII.empty TermII.nil)) :=
  fun ⟨t⟩ => nomatch (evalII.onTm t PUnit.unit : PEmpty)

/-- No closed term inhabits the type decoded from the empty code. -/
theorem ii_consistent_code :
    ¬ Nonempty (IITm TermII.nil (TermII.el (TermII.codeEmpty TermII.nil))) :=
  fun ⟨t⟩ => nomatch (evalII.onTm t PUnit.unit : Empty)

/-! ## 7. Object-language examples -/

namespace Example

/-- `c : u0`. -/
abbrev ctxU : IICtx := TermII.snoc TermII.nil (TermII.u0 TermII.nil)

/-- The variable `c`, read as a code. -/
abbrev varCode : IITm ctxU (TermII.u0 ctxU) :=
  TermII.uSub (TermII.wkSub (TermII.u0 TermII.nil)) (TermII.q (TermII.u0 TermII.nil))

/-- The codomain `el c` weakened past `x : el c`. -/
abbrev elWk : IITy (TermII.snoc ctxU (TermII.el varCode)) :=
  TermII.tySub (TermII.el varCode) (TermII.wkSub (TermII.el varCode))

/-- `λ (c : u0) (x : el c). x`. -/
def polyId : IITm TermII.nil
    (TermII.pi (TermII.u0 TermII.nil) (TermII.pi (TermII.el varCode) elWk)) :=
  TermII.lam (TermII.lam (TermII.q (TermII.el varCode)))

theorem eval_polyId :
    evalII.onTm polyId PUnit.unit = fun (_ : BaseCode) x => x := rfl

/-- The dependent application of `polyId` to the code of the unit type. -/
def polyIdUnit :=
  TermII.app polyId (TermII.codeUnit TermII.nil)

theorem eval_polyIdUnit : evalII.onTm polyIdUnit PUnit.unit = fun (x : Unit) => x := rfl

/-- The identity on `unit` applied to `star`. -/
def idStar :=
  TermII.app (TermII.lam (TermII.q (TermII.unit TermII.nil))) (TermII.star TermII.nil)

theorem eval_idStar : evalII.onTm idStar PUnit.unit = PUnit.unit := rfl

/-- The code of `Π (x : el codeUnit). codeEmpty`. -/
def negUnit : IITm TermII.nil (TermII.u0 TermII.nil) :=
  TermII.codePi (TermII.codeUnit TermII.nil)
    (TermII.codeEmpty (TermII.snoc TermII.nil (TermII.el (TermII.codeUnit TermII.nil))))

theorem eval_negUnit : evalII.onTm negUnit PUnit.unit = BaseCode.void := rfl

theorem codeUnit_ne_codeEmpty : TermII.codeUnit TermII.nil ≠ TermII.codeEmpty TermII.nil :=
  fun h => BaseCode.noConfusion
    (congrArg (fun t : IITm TermII.nil (TermII.u0 TermII.nil) =>
      (evalII.onTm t PUnit.unit : BaseCode)) h)

/-- The decision procedure for well-formedness rejects an ill-typed application. -/
theorem star_app_star_ill_formed :
    ¬ WfTm .nil (.unit .nil) (.app .nil (.unit .nil) (.unit .nil) (.star .nil) (.star .nil)) := by
  decide

end Example

end DisplayedSelf.Functorial.IndInd
