/-
Copyright (c) 2026. All rights reserved.
-/

/-!
# Bidirectional Self Types Audit (`DisplayedSelf.Audit.SelfTypesAreGreat`)

Mechanized audit of Eduardo Rafael's "Self Types for better languages"
(`self_types_are_great.md`, gist `2678516b536fadd44f8c4836b1007bfe`,
lines 418–475 `SYSTEM: Bidirectional Self Types`) and the December 1, 2025
self-propagating application rule note.

Key findings mechanized in this module:
1. `subject_reduction_fails_selfLet_headStep` (and corollary `subject_reduction_fails_selfLet`):
   Exhibits a closed well-typed `letSelf` term (`Check .empty selfLetTerm .univ`) that
   contracts in one strict outermost CBV `HeadStep` on a syntactic value (`fix(_) => Type`,
   with zero reduction under binders) to `selfLetReduct`, which is untypable both
   standalone (`¬ Check`) and under every self `S` (`∀ S, ¬ CheckSelf`), matching the
   verbatim unannotated `self-let` rule in lines 352–363 and 434–436 of the gist.
   Because `self-let` substitutes `N` without a type annotation, `selfLetReduct` fails
   syntactically (`fix` is check-only while `.@` requires `Infer`); Theorem 2 escalates
   this to an annotation-resistant counterexample where even type-annotated substitution
   fails semantically.
2. `subject_reduction_fails_propagating_app_headStep` (and corollary
   `subject_reduction_fails_propagating_app`): Formalizes the December 1 self-propagating
   application rule (with standalone `lamTy` checking and symmetric identity formation
   `idTy`/`idTySym`) and proves that `(λ(unit : Unit) => self(u) -> (unit == u))(fix(u) => refl())`
   checks against `Type` under `Unit : Type | Unit` and contracts in one strict outermost
   CBV `HeadStep` to both the annotated reduct `self(u) -> ((fix(u) => refl() : Unit) == u)`
   and the raw reduct `self(u) -> ((fix(u) => refl()) == u)`. Modulo unrestricted
   `(β + fix + letSelf + annot)` definitional equality (`DefEq`, proved confluent via
   Takahashi complete developments):
   - the annotated reduct fails under *every* self `S : Term` and standalone `CheckDec1`
     because `(fix(u) => refl() : Unit)` demands `DefEq _ Unit (.selfTy B)`;
   - the raw reduct fails under every variable self `S = .var v` (including `S = Unit`)
     and standalone `CheckDec1` for the same semantic confluence reason (`var_ne_selfTy`),
     even when `idTySym` synthesizes `u`'s type on the RHS (whereas erasing `: Unit` allows
     a contrived self-referential `S = self(v) -> (v == v)` to check via `idTySym`,
     witnessed by `dec1RawReduct_checks_at_selfRef_self`).
3. `skolem_self_blocks_internal_unfold`: Under `check-to-check-with-self`
   (`Γ, a : A | a ⊢ M ⇐ A`, lines 472–474) and `self-form`
   (`Γ | A ⊢ self(x) -> B ⇒ Type`, lines 451–453), checking standalone `self(x) -> x.@`
   against `Type` assigns `x` a fresh neutral variable `a : Type` rather than a `self(...)`
   type, blocking `x.@` (`¬ Check .empty (.selfTy (.unfold (.var 0))) .univ`), whereas
   `x.@` checks against `Type` whenever `x : self(x) -> Type`.
-/

namespace DisplayedSelf.Audit.SelfTypesAreGreat

/-- Syntax of `SYSTEM: Bidirectional Self Types` (`self_types_are_great.md`,
lines 418–500) in de Bruijn form, including type annotations, domain-annotated
lambdas, and identity types (`M == N`, `refl()`) from lines 484–498 for the
December 1 self-propagating application system. -/
inductive Term where
  | univ : Term
  | var : Nat → Term
  | letSelf : (val : Term) → (body : Term) → Term
  | pi : (dom : Term) → (cod : Term) → Term
  | lam : (body : Term) → Term
  | app : Term → Term → Term
  | selfTy : (body : Term) → Term
  | fix : (body : Term) → Term
  | unfold : Term → Term
  | annot : (term : Term) → (ty : Term) → Term
  | lamTy : (dom : Term) → (body : Term) → Term
  | idTy : (lhs : Term) → (rhs : Term) → Term
  | refl : Term
  deriving Repr, DecidableEq

/-- Shift free de Bruijn indices `≥ cutoff` upward by `amount`. -/
def shift (cutoff amount : Nat) : Term → Term
  | .univ => .univ
  | .var i => if i < cutoff then .var i else .var (i + amount)
  | .letSelf n k => .letSelf (shift cutoff amount n) (shift (cutoff + 1) amount k)
  | .pi a b => .pi (shift cutoff amount a) (shift (cutoff + 1) amount b)
  | .lam k => .lam (shift (cutoff + 1) amount k)
  | .app m n => .app (shift cutoff amount m) (shift cutoff amount n)
  | .selfTy b => .selfTy (shift (cutoff + 1) amount b)
  | .fix k => .fix (shift (cutoff + 1) amount k)
  | .unfold m => .unfold (shift cutoff amount m)
  | .annot m a => .annot (shift cutoff amount m) (shift cutoff amount a)
  | .lamTy a k => .lamTy (shift cutoff amount a) (shift (cutoff + 1) amount k)
  | .idTy x y => .idTy (shift cutoff amount x) (shift cutoff amount y)
  | .refl => .refl

/-- Capture-avoiding substitution for de Bruijn index `idx`, decrementing free
indices `> idx` (`idx = 0` implements `B{a := N}`). -/
def substAt (idx : Nat) (s : Term) : Term → Term
  | .univ => .univ
  | .var i =>
      if i < idx then .var i
      else if i == idx then s
      else .var (i - 1)
  | .letSelf n k => .letSelf (substAt idx s n) (substAt (idx + 1) (shift 0 1 s) k)
  | .pi a b => .pi (substAt idx s a) (substAt (idx + 1) (shift 0 1 s) b)
  | .lam k => .lam (substAt (idx + 1) (shift 0 1 s) k)
  | .app m n => .app (substAt idx s m) (substAt idx s n)
  | .selfTy b => .selfTy (substAt (idx + 1) (shift 0 1 s) b)
  | .fix k => .fix (substAt (idx + 1) (shift 0 1 s) k)
  | .unfold m => .unfold (substAt idx s m)
  | .annot m a => .annot (substAt idx s m) (substAt idx s a)
  | .lamTy a k => .lamTy (substAt idx s a) (substAt (idx + 1) (shift 0 1 s) k)
  | .idTy x y => .idTy (substAt idx s x) (substAt idx s y)
  | .refl => .refl

/-- Substitute `arg` for de Bruijn index `0` (`B{a := N}`). -/
def subst0 (body arg : Term) : Term :=
  substAt 0 arg body

/-! ### Small-Step Operational Semantics and Definitional Equality -/

/-- Standard small-step reduction `Step`, covering `letSelf` substitution
(`(a = N; K) ↝ K{a := N}`), `β`-reduction (`((a) => K)(N) ↝ K{a := N}`),
domain-annotated `β`-reduction (both unannotated `K{a := N}` and type-preserving
`K{a := (N : A)}` from the December 1 note), and congruence. -/
inductive Step : Term → Term → Prop where
  | letSelfSubst (n k : Term) :
      Step (.letSelf n k) (subst0 k n)
  | beta (k n : Term) :
      Step (.app (.lam k) n) (subst0 k n)
  | betaLamTy (a k n : Term) :
      Step (.app (.lamTy a k) n) (subst0 k n)
  | betaLamTyAnnot (a k n : Term) :
      Step (.app (.lamTy a k) n) (subst0 k (.annot n a))
  | unfoldFix (k : Term) :
      Step (.unfold (.fix k)) (subst0 k (.fix k))
  | annotDrop (m a : Term) :
      Step (.annot m a) m
  | congFix {k k' : Term} :
      Step k k' → Step (.fix k) (.fix k')
  | congSelfTy {b b' : Term} :
      Step b b' → Step (.selfTy b) (.selfTy b')
  | congAppL {m m' n : Term} :
      Step m m' → Step (.app m n) (.app m' n)
  | congAppR {m n n' : Term} :
      Step n n' → Step (.app m n) (.app m n')

/-- Syntactic weak-head / call-by-value values: universes, abstractions, self types,
`fix` thunks, function/identity types, and `refl()`. -/
inductive IsValue : Term → Prop where
  | univ : IsValue .univ
  | pi (a b : Term) : IsValue (.pi a b)
  | lam (k : Term) : IsValue (.lam k)
  | lamTy (a k : Term) : IsValue (.lamTy a k)
  | selfTy (b : Term) : IsValue (.selfTy b)
  | fix (k : Term) : IsValue (.fix k)
  | idTy (x y : Term) : IsValue (.idTy x y)
  | refl : IsValue .refl

/-- Strict top-level weak-head / call-by-value contraction (`HeadStep`):
contracts only outermost root redexes with zero congruence under any binder
(`λ`, `self`, `fix`, `Π`) and requires the substituted bound term or argument
to already be a syntactic value (`IsValue`). -/
inductive HeadStep : Term → Term → Prop where
  | letSelfSubst {n : Term} (k : Term) :
      IsValue n → HeadStep (.letSelf n k) (subst0 k n)
  | beta (k : Term) {n : Term} :
      IsValue n → HeadStep (.app (.lam k) n) (subst0 k n)
  | betaLamTy (a k : Term) {n : Term} :
      IsValue n → HeadStep (.app (.lamTy a k) n) (subst0 k n)
  | betaLamTyAnnot (a k : Term) {n : Term} :
      IsValue n → HeadStep (.app (.lamTy a k) n) (subst0 k (.annot n a))
  | unfoldFix (k : Term) :
      HeadStep (.unfold (.fix k)) (subst0 k (.fix k))

theorem HeadStep.toStep {t t' : Term} : HeadStep t t' → Step t t'
  | .letSelfSubst k _ => .letSelfSubst _ k
  | .beta k _ => .beta k _
  | .betaLamTy a k _ => .betaLamTy a k _
  | .betaLamTyAnnot a k _ => .betaLamTyAnnot a k _
  | .unfoldFix k => .unfoldFix k

/-- Typing context `Γ` storing variable types `vars` (`vars[0]` is `.var 0`) and
definitional equations `eqs` in the current de Bruijn scope. -/
structure Ctx where
  vars : List Term
  eqs : List (Term × Term)
  deriving Repr, DecidableEq

def Ctx.empty : Ctx :=
  { vars := [], eqs := [] }

def Ctx.lookupVar? (Γ : Ctx) (i : Nat) : Option Term :=
  Γ.vars[i]?

/-- Push `a : ty` (and optional definitional equation `a == val`) onto `Γ`. -/
def Ctx.pushVar (Γ : Ctx) (ty : Term) (val? : Option Term := none) : Ctx :=
  let vars' := shift 0 1 ty :: Γ.vars.map (shift 0 1)
  let eqsShifted := Γ.eqs.map fun (l, r) => (shift 0 1 l, shift 0 1 r)
  let eqs' := match val? with
    | none => eqsShifted
    | some val => (.var 0, shift 0 1 val) :: eqsShifted
  { vars := vars', eqs := eqs' }

/-- Add an equation constraint `lhs == rhs` in the current scope of `Γ`. -/
def Ctx.pushEq (Γ : Ctx) (lhs rhs : Term) : Ctx :=
  { vars := Γ.vars, eqs := (lhs, rhs) :: Γ.eqs }

/-- Unrestricted definitional equality `Γ ⊢ M == N` generated by context
equations (`Γ.eqs`), `β`-equivalence, `letSelf`-equivalence, `fix`-unfolding,
annotation erasure `(M : A) == M`, equivalence laws, and full congruence. -/
inductive DefEq : Ctx → Term → Term → Prop where
  | refl {Γ : Ctx} (t : Term) : DefEq Γ t t
  | symm {Γ : Ctx} {a b : Term} : DefEq Γ a b → DefEq Γ b a
  | trans {Γ : Ctx} {a b c : Term} : DefEq Γ a b → DefEq Γ b c → DefEq Γ a c
  | ctxEq {Γ : Ctx} {lhs rhs : Term} : (lhs, rhs) ∈ Γ.eqs → DefEq Γ lhs rhs
  | beta {Γ : Ctx} (k n : Term) : DefEq Γ (.app (.lam k) n) (subst0 k n)
  | betaLamTy {Γ : Ctx} (a k n : Term) : DefEq Γ (.app (.lamTy a k) n) (subst0 k n)
  | letSelfSubst {Γ : Ctx} (n k : Term) : DefEq Γ (.letSelf n k) (subst0 k n)
  | unfoldFix {Γ : Ctx} (k : Term) : DefEq Γ (.unfold (.fix k)) (subst0 k (.fix k))
  | annotDrop {Γ : Ctx} (m a : Term) : DefEq Γ (.annot m a) m
  -- Note: `DefEq` inspects only `Γ.eqs` (shifting indices via `pushVar`) and never reads `Γ.vars`,
  -- so `.univ` on untyped binders (`letSelf`, `lam`, `selfTy`, `fix`) serves purely to shift `Γ.eqs`.
  | congLetSelf {Γ : Ctx} {n₁ n₂ k₁ k₂ : Term} :
      DefEq Γ n₁ n₂ → DefEq (Γ.pushVar .univ) k₁ k₂ →
      DefEq Γ (.letSelf n₁ k₁) (.letSelf n₂ k₂)
  | congPi {Γ : Ctx} {a₁ a₂ b₁ b₂ : Term} :
      DefEq Γ a₁ a₂ → DefEq (Γ.pushVar a₁) b₁ b₂ →
      DefEq Γ (.pi a₁ b₁) (.pi a₂ b₂)
  | congLam {Γ : Ctx} {k₁ k₂ : Term} :
      DefEq (Γ.pushVar .univ) k₁ k₂ → DefEq Γ (.lam k₁) (.lam k₂)
  | congLamTy {Γ : Ctx} {a₁ a₂ k₁ k₂ : Term} :
      DefEq Γ a₁ a₂ → DefEq (Γ.pushVar a₁) k₁ k₂ →
      DefEq Γ (.lamTy a₁ k₁) (.lamTy a₂ k₂)
  | congApp {Γ : Ctx} {m₁ m₂ n₁ n₂ : Term} :
      DefEq Γ m₁ m₂ → DefEq Γ n₁ n₂ → DefEq Γ (.app m₁ n₁) (.app m₂ n₂)
  | congSelfTy {Γ : Ctx} {b₁ b₂ : Term} :
      DefEq (Γ.pushVar .univ) b₁ b₂ → DefEq Γ (.selfTy b₁) (.selfTy b₂)
  | congFix {Γ : Ctx} {k₁ k₂ : Term} :
      DefEq (Γ.pushVar .univ) k₁ k₂ → DefEq Γ (.fix k₁) (.fix k₂)
  | congUnfold {Γ : Ctx} {m₁ m₂ : Term} :
      DefEq Γ m₁ m₂ → DefEq Γ (.unfold m₁) (.unfold m₂)
  | congAnnot {Γ : Ctx} {m₁ m₂ a₁ a₂ : Term} :
      DefEq Γ m₁ m₂ → DefEq Γ a₁ a₂ → DefEq Γ (.annot m₁ a₁) (.annot m₂ a₂)
  | congIdTy {Γ : Ctx} {x₁ x₂ y₁ y₂ : Term} :
      DefEq Γ x₁ x₂ → DefEq Γ y₁ y₂ → DefEq Γ (.idTy x₁ y₁) (.idTy x₂ y₂)

/-! ### Exact 12-Rule `SYSTEM: Bidirectional Self Types` (Lines 428–475) -/

mutual
  /-- `Γ |- M ⇒ A` (`infer`, line 422). -/
  inductive Infer : Ctx → Term → Term → Prop where
    /-- `Γ |- Type ⇒ Type` (lines 428–429). -/
    | univ (Γ : Ctx) :
        Infer Γ .univ .univ
    /-- `Γ, a : A |- a ⇒ A` (lines 431–432). -/
    | var {Γ : Ctx} {i : Nat} {A : Term} :
        Γ.lookupVar? i = some A →
        Infer Γ (.var i) A
    /-- `Γ |- A ⇐ Type  Γ, a : A |- B ⇐ Type  ⟹  Γ |- (a : A) -> B ⇒ Type` (lines 438–440). -/
    | pi {Γ : Ctx} {A B : Term} :
        Check Γ A .univ →
        Check (Γ.pushVar A) B .univ →
        Infer Γ (.pi A B) .univ
    /-- `Γ |- M ⇒ (a : A) -> B  Γ |- N ⇐ A  ⟹  Γ |- M(N) ⇒ B{a := N}` (lines 447–449). -/
    | app {Γ : Ctx} {M N A B : Term} :
        Infer Γ M (.pi A B) →
        Check Γ N A →
        Infer Γ (.app M N) (subst0 B N)
    /-- `Γ |- M ⇒ self(a) -> B  ⟹  Γ |- M.@ ⇒ B{a := M}` (lines 459–461). -/
    | unfold {Γ : Ctx} {M B : Term} :
        Infer Γ M (.selfTy B) →
        Infer Γ (.unfold M) (subst0 B M)

  /-- `Γ |- M ⇐ A` (`check`, line 423). -/
  inductive Check : Ctx → Term → Term → Prop where
    /-- `Γ, a : A | a |- M ⇐ A  ⟹  Γ |- M ⇐ A` (`check-to-check-with-self`, lines 472–474). -/
    | checkToSelf {Γ : Ctx} {M A : Term} :
        CheckSelf (Γ.pushVar A) (.var 0) (shift 0 1 M) (shift 0 1 A) →
        Check Γ M A

  /-- `Γ | S |- M ⇒ A` (`infer-with-self`, line 424). -/
  inductive InferSelf : Ctx → Term → Term → Term → Prop where
    /-- `Γ, a : A | S |- K ⇒ B  Γ, a : A, S == K | a |- N ⇐ A  ⟹  Γ | S |- a = N; K ⇒ B{a := N}`
        (`self-let`, lines 434–436). -/
    | letSelf {Γ : Ctx} {S A N K B : Term} :
        InferSelf (Γ.pushVar A) (shift 0 1 S) K B →
        CheckSelf ((Γ.pushVar A).pushEq (shift 0 1 S) K) (.var 0) (shift 0 1 N) (shift 0 1 A) →
        InferSelf Γ S (.letSelf N K) (subst0 B N)
    /-- `Γ |- A ⇐ Type  Γ, a : A |- B ⇐ Type  ⟹  Γ | A |- self(a) -> B ⇒ Type` (lines 451–453). -/
    | selfForm {Γ : Ctx} {A B : Term} :
        Check Γ A .univ →
        Check (Γ.pushVar A) B .univ →
        InferSelf Γ A (.selfTy B) .univ

  /-- `Γ | S |- M ⇐ A` (`check-with-self`, line 425). -/
  inductive CheckSelf : Ctx → Term → Term → Term → Prop where
    /-- `Γ, a : A | S(a) |- K ⇐ B  ⟹  Γ | S |- (a) => K ⇐ (a : A) -> B` (lines 442–444). -/
    | lam {Γ : Ctx} {S A K B : Term} :
        CheckSelf (Γ.pushVar A) (.app (shift 0 1 S) (.var 0)) K B →
        CheckSelf Γ S (.lam K) (.pi A B)
    /-- `Γ, a : self(a) -> B == S | S.@ |- K ⇐ B  ⟹  Γ | S |- fix(a) => K ⇐ self(a) -> B` (lines 455–457). -/
    | fix {Γ : Ctx} {S K B : Term} :
        CheckSelf (Γ.pushVar (.selfTy B) (some S)) (.unfold (shift 0 1 S)) K B →
        CheckSelf Γ S (.fix K) (.selfTy B)
    /-- `Γ |- M ⇒ B  Γ |- A == B  ⟹  Γ | S |- M ⇐ A` (`check-with-self-to-infer`, lines 464–466). -/
    | fromInfer {Γ : Ctx} {S M A B : Term} :
        Infer Γ M B →
        DefEq Γ A B →
        CheckSelf Γ S M A
    /-- `Γ | S |- M ⇒ A  ⟹  Γ | S |- M ⇐ A` (`infer-with-self-to-check-with-self`, lines 468–470). -/
    | fromInferSelf {Γ : Ctx} {S M A : Term} :
        InferSelf Γ S M A →
        CheckSelf Γ S M A
end

/-! ### Theorem 1: Subject Reduction Fails for `self-let` -/

private theorem check_var (Γ : Ctx) (i : Nat) (A : Term)
    (h : Γ.lookupVar? i = some A) : Check Γ (.var i) A := by
  simp only [Ctx.lookupVar?] at h
  refine .checkToSelf (.fromInfer (.var ?_) (.refl (shift 0 1 A)))
  simp [Ctx.pushVar, Ctx.lookupVar?, h]

/-- Closed well-typed `letSelf` term `a = (fix(_) => Type); self(u) -> a.@`
(inside `self(u)`, `u` is `.var 0` and `a` is `.var 1`). -/
def selfLetTerm : Term :=
  .letSelf (.fix .univ) (.selfTy (.unfold (.var 1)))

/-- 1-step `letSelf`-reduct `self(u) -> (fix(_) => Type).@` of `selfLetTerm`. -/
def selfLetReduct : Term :=
  .selfTy (.unfold (.fix .univ))

theorem selfLetTerm_headStep : HeadStep selfLetTerm selfLetReduct :=
  .letSelfSubst (.selfTy (.unfold (.var 1))) (.fix .univ)

theorem selfLetTerm_checks_in (Γ : Ctx) : Check Γ selfLetTerm .univ := by
  refine .checkToSelf (.fromInferSelf (.letSelf (A := .selfTy .univ) (B := .univ) ?_ ?_))
  · refine .selfForm (check_var _ 1 .univ rfl) (.checkToSelf ?_)
    have hVarA : Infer ((Γ.pushVar .univ |>.pushVar (.selfTy .univ) |>.pushVar (.var 1)).pushVar .univ)
        (.var 2) (.selfTy .univ) := .var rfl
    exact .fromInfer (.unfold hVarA) (.refl .univ)
  · exact .fix (.fromInfer (.univ _) (.refl .univ))

theorem selfLetTerm_checks : Check .empty selfLetTerm .univ :=
  selfLetTerm_checks_in .empty

theorem selfLetReduct_untypable_ctx {Γ : Ctx} (S : Term) {A : Term} :
    ¬ CheckSelf Γ S selfLetReduct A
  | .fromInfer hInf _ => nomatch hInf
  | .fromInferSelf (.selfForm _ (.checkToSelf hBodyCS)) =>
      match hBodyCS with
      | .fromInferSelf hBodyIS => nomatch hBodyIS
      | .fromInfer (.unfold hFixInf) _ => nomatch hFixInf

theorem selfLetReduct_untypable_any_self (S : Term) :
    ¬ CheckSelf .empty S selfLetReduct .univ :=
  selfLetReduct_untypable_ctx S

theorem selfLetReduct_untypable_check : ¬ Check .empty selfLetReduct .univ
  | .checkToSelf hCS => selfLetReduct_untypable_ctx _ hCS

/-- The same closed redex witnesses failure in every ambient context. Its reduct
admits no classifier in either checking judgment, even with an arbitrary self. -/
theorem subject_reduction_fails_selfLet_in_context (Γ : Ctx) :
    Check Γ selfLetTerm .univ ∧ HeadStep selfLetTerm selfLetReduct ∧
    (∀ A, ¬ Check Γ selfLetReduct A) ∧ (∀ S A, ¬ CheckSelf Γ S selfLetReduct A) :=
  ⟨selfLetTerm_checks_in Γ, selfLetTerm_headStep,
   fun _ (.checkToSelf h) => selfLetReduct_untypable_ctx _ h,
   fun S _ => selfLetReduct_untypable_ctx S⟩

/-- **Weak-Head / CBV Subject Reduction Failure (`subject_reduction_fails_selfLet_headStep`)**:
`selfLetTerm` is closed and checks against `Type`, contracts in one strict outermost CBV
`HeadStep` on a syntactic value (`fix(_) => Type`, with zero reduction under any binder)
to `selfLetReduct`, and `selfLetReduct` fails to check against `Type` both standalone
(`¬ Check`) and under every self `S` (`∀ S, ¬ CheckSelf`). -/
theorem subject_reduction_fails_selfLet_headStep :
    Check .empty selfLetTerm .univ ∧
    HeadStep selfLetTerm selfLetReduct ∧
    ¬ Check .empty selfLetReduct .univ ∧
    (∀ S : Term, ¬ CheckSelf .empty S selfLetReduct .univ) :=
  ⟨selfLetTerm_checks, selfLetTerm_headStep,
   selfLetReduct_untypable_check, selfLetReduct_untypable_any_self⟩

/-- **Corollary (`subject_reduction_fails_selfLet`)**:
Small-step `Step` projection of `subject_reduction_fails_selfLet_headStep`. -/
theorem subject_reduction_fails_selfLet :
    Check .empty selfLetTerm .univ ∧
    Step selfLetTerm selfLetReduct ∧
    ¬ Check .empty selfLetReduct .univ :=
  let ⟨hChk, hHead, hUnchk, _⟩ := subject_reduction_fails_selfLet_headStep
  ⟨hChk, hHead.toStep, hUnchk⟩

/-! ### Theorem 3: Skolem Self Blocks Internal Unfolding (`self(x) -> x.@`) -/

/-- Non-vacuity witness: when `x` has type `self(x) -> Type`, `x.@` checks against `Type`. -/
theorem unfold_self_var_checks_when_self_typed :
    Check (Ctx.empty.pushVar (.selfTy .univ)) (.unfold (.var 0)) .univ :=
  have hV : Infer ((Ctx.empty.pushVar (.selfTy .univ)).pushVar .univ) (.var 1) (.selfTy .univ) :=
    .var rfl
  .checkToSelf (.fromInfer (.unfold hV) (.refl .univ))

/-- **Theorem 3 (`skolem_self_blocks_internal_unfold`)**:
Even though `x.@` checks against `Type` when `x : self(x) -> Type`, checking
the standalone self type `self(x) -> x.@` against `Type` fails because
`check-to-check-with-self` introduces a fresh neutral variable `a : Type` and
`self-form` binds `x : a`, preventing `x.@` from synthesizing. -/
theorem skolem_self_blocks_internal_unfold :
    Check (Ctx.empty.pushVar (.selfTy .univ)) (.unfold (.var 0)) .univ ∧
    ¬ Check .empty (.selfTy (.unfold (.var 0))) .univ := by
  refine ⟨unfold_self_var_checks_when_self_typed, ?_⟩
  rintro ⟨hCS⟩
  cases hCS with
  | fromInfer hInf _ => cases hInf
  | fromInferSelf hIS =>
      cases hIS with
      | selfForm _ hBody =>
          rcases hBody with ⟨hBodyCS⟩
          cases hBodyCS with
          | fromInferSelf hBodyIS => cases hBodyIS
          | fromInfer hBodyInf _ =>
              cases hBodyInf with
              | unfold hVar =>
                  cases hVar with
                  | var hLookup => cases hLookup

/-! ### Confluence via Takahashi Complete Developments (for Dec 1 Conversion) -/

section Confluence

/-- Erase type annotations `(M : A) ↦ M` and domain annotations `λ(a : A) => K ↦ (a) => K`. -/
def eraseAnnot : Term → Term
  | .univ => .univ
  | .var i => .var i
  | .letSelf n k => .letSelf (eraseAnnot n) (eraseAnnot k)
  | .pi a b => .pi (eraseAnnot a) (eraseAnnot b)
  | .lam k => .lam (eraseAnnot k)
  | .app m n => .app (eraseAnnot m) (eraseAnnot n)
  | .selfTy b => .selfTy (eraseAnnot b)
  | .fix k => .fix (eraseAnnot k)
  | .unfold m => .unfold (eraseAnnot m)
  | .annot m _ => eraseAnnot m
  | .lamTy _ k => .lam (eraseAnnot k)
  | .idTy x y => .idTy (eraseAnnot x) (eraseAnnot y)
  | .refl => .refl

theorem eraseAnnot_shift (c amt : Nat) (t : Term) :
    eraseAnnot (shift c amt t) = shift c amt (eraseAnnot t) := by
  induction t generalizing c with
  | univ | refl => rfl
  | var i => by_cases h : i < c <;> simp [shift, eraseAnnot, h]
  | letSelf _ _ ih₁ ih₂ | pi _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ | idTy _ _ ih₁ ih₂ =>
      simp [shift, eraseAnnot, ih₁, ih₂]
  | lam _ ih | selfTy _ ih | fix _ ih | unfold _ ih | annot _ _ ih _ | lamTy _ _ _ ih =>
      simp [shift, eraseAnnot, ih]

theorem eraseAnnot_substAt (idx : Nat) (s t : Term) :
    eraseAnnot (substAt idx s t) = substAt idx (eraseAnnot s) (eraseAnnot t) := by
  induction t generalizing idx s with
  | univ | refl => rfl
  | var i =>
      simp only [substAt, eraseAnnot]
      split
      · rfl
      · split <;> rfl
  | letSelf _ _ ih₁ ih₂ | pi _ _ ih₁ ih₂ =>
      simp [substAt, eraseAnnot, ih₁, ih₂, eraseAnnot_shift]
  | app _ _ ih₁ ih₂ | idTy _ _ ih₁ ih₂ =>
      simp [substAt, eraseAnnot, ih₁, ih₂]
  | lam _ ih | selfTy _ ih | fix _ ih | lamTy _ _ _ ih =>
      simp [substAt, eraseAnnot, ih, eraseAnnot_shift]
  | unfold _ ih | annot _ _ ih _ =>
      simp [substAt, eraseAnnot, ih]

theorem shift_shift {c₁ c₂ d₁ d₂ : Nat} (h : c₁ ≤ c₂) (t : Term) :
    shift c₁ d₁ (shift c₂ d₂ t) = shift (c₂ + d₁) d₂ (shift c₁ d₁ t) := by
  induction t generalizing c₁ c₂ with
  | univ | refl => rfl
  | var i =>
      by_cases h1 : i < c₁
      · simp [shift, h1, Nat.lt_of_lt_of_le h1 h, show i < c₂ + d₁ by omega]
      · by_cases h2 : i < c₂
        · simp [shift, h1, h2, show i + d₁ < c₂ + d₁ by omega]
        · simp [shift, h1, h2, show ¬ (i + d₂ < c₁) by omega,
            show ¬ (i + d₁ < c₂ + d₁) by omega, show i + d₂ + d₁ = i + d₁ + d₂ by omega]
  | letSelf _ _ ih₁ ih₂ | pi _ _ ih₁ ih₂ | lamTy _ _ ih₁ ih₂ =>
      simp [shift, ih₁ h, ih₂ (show c₁ + 1 ≤ c₂ + 1 by omega), show c₂ + 1 + d₁ = c₂ + d₁ + 1 by omega]
  | lam _ ih | selfTy _ ih | fix _ ih =>
      simp [shift, ih (show c₁ + 1 ≤ c₂ + 1 by omega), show c₂ + 1 + d₁ = c₂ + d₁ + 1 by omega]
  | app _ _ ih₁ ih₂ | annot _ _ ih₁ ih₂ | idTy _ _ ih₁ ih₂ =>
      simp [shift, ih₁ h, ih₂ h]
  | unfold _ ih =>
      simp [shift, ih h]

private theorem nat_beq_self (n : Nat) : (n == n) = true := Nat.beq_refl n

private theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false :=
  Bool.eq_false_iff.mpr (fun eq => h (Nat.eq_of_beq_eq_true eq))

theorem shift_substAt_le {c idx : Nat} (h : c ≤ idx) (s t : Term) :
    shift c 1 (substAt idx s t) = substAt (idx + 1) (shift c 1 s) (shift c 1 t) := by
  induction t generalizing c idx s with
  | univ | refl => rfl
  | var i =>
      by_cases h1 : i < c
      · simp [substAt, shift, h1, Nat.lt_of_lt_of_le h1 h, show i < idx + 1 by omega]
      · by_cases h2 : i < idx
        · simp [substAt, shift, h1, h2, show i + 1 < idx + 1 by omega]
        · by_cases hEq : i == idx
          · obtain rfl := Nat.eq_of_beq_eq_true hEq
            simp only [substAt, shift, h1, h2, Nat.lt_irrefl, nat_beq_self, ite_true, ite_false]
          · have hne : i ≠ idx := fun he => by subst he; exact hEq (Nat.beq_refl i)
            simp [substAt, shift, h1, h2, hEq, show ¬ (i + 1 < idx + 1) by omega,
              nat_beq_false_of_ne (show i + 1 ≠ idx + 1 by omega),
              show ¬ (i - 1 < c) by omega, show i - 1 + 1 = i by omega]
  | letSelf _ _ ih₁ ih₂ | pi _ _ ih₁ ih₂ | lamTy _ _ ih₁ ih₂ =>
      simp [substAt, shift, ih₁ h, ih₂ (show c + 1 ≤ idx + 1 by omega), shift_shift (Nat.zero_le c) s]
  | lam _ ih | selfTy _ ih | fix _ ih =>
      simp [substAt, shift, ih (show c + 1 ≤ idx + 1 by omega), shift_shift (Nat.zero_le c) s]
  | app _ _ ih₁ ih₂ | annot _ _ ih₁ ih₂ | idTy _ _ ih₁ ih₂ =>
      simp [substAt, shift, ih₁ h, ih₂ h]
  | unfold _ ih =>
      simp [substAt, shift, ih h]

theorem shift_substAt_ge {idx c : Nat} (h : idx ≤ c) (s t : Term) :
    shift c 1 (substAt idx s t) = substAt idx (shift c 1 s) (shift (c + 1) 1 t) := by
  induction t generalizing idx c s with
  | univ | refl => rfl
  | var i =>
      by_cases h1 : i < idx
      · simp [substAt, shift, h1, show i < c + 1 by omega, Nat.lt_of_lt_of_le h1 h]
      · by_cases hEq : i == idx
        · obtain rfl := Nat.eq_of_beq_eq_true hEq
          simp only [substAt, shift, h1, show i < c + 1 by omega, nat_beq_self, ite_true, ite_false]
        · have hne : i ≠ idx := fun he => by subst he; exact hEq (Nat.beq_refl i)
          by_cases h2 : i < c + 1
          · simp [substAt, shift, h1, hEq, h2, show i - 1 < c by omega]
          · simp [substAt, shift, h1, hEq, h2, show ¬ (i + 1 < idx) by omega,
              nat_beq_false_of_ne (show i + 1 ≠ idx by omega),
              show ¬ (i - 1 < c) by omega, show i - 1 + 1 = i by omega]
  | letSelf _ _ ih₁ ih₂ | pi _ _ ih₁ ih₂ | lamTy _ _ ih₁ ih₂ =>
      simp [substAt, shift, ih₁ h, ih₂ (show idx + 1 ≤ c + 1 by omega), shift_shift (Nat.zero_le c) s]
  | lam _ ih | selfTy _ ih | fix _ ih =>
      simp [substAt, shift, ih (show idx + 1 ≤ c + 1 by omega), shift_shift (Nat.zero_le c) s]
  | app _ _ ih₁ ih₂ | annot _ _ ih₁ ih₂ | idTy _ _ ih₁ ih₂ =>
      simp [substAt, shift, ih₁ h, ih₂ h]
  | unfold _ ih =>
      simp [substAt, shift, ih h]

theorem substAt_shift_cancel (idx : Nat) (r u : Term) :
    substAt idx r (shift idx 1 u) = u := by
  induction u generalizing idx r with
  | univ | refl => rfl
  | var m =>
      simp only [shift]
      by_cases hm : m < idx
      · simp [hm, substAt]
      · simp [hm, substAt, show ¬ (m + 1 < idx) by omega,
          nat_beq_false_of_ne (show m + 1 ≠ idx by omega)]
  | letSelf _ _ ih₁ ih₂ | pi _ _ ih₁ ih₂ | app _ _ ih₁ ih₂
  | annot _ _ ih₁ ih₂ | lamTy _ _ ih₁ ih₂ | idTy _ _ ih₁ ih₂ =>
      simp [shift, substAt, ih₁, ih₂]
  | lam _ ih | selfTy _ ih | fix _ ih | unfold _ ih =>
      simp [shift, substAt, ih]

theorem substAt_substAt {i j : Nat} (h : i ≤ j) (u s t : Term) :
    substAt j u (substAt i s t) =
      substAt i (substAt j u s) (substAt (j + 1) (shift i 1 u) t) := by
  induction t generalizing i j u s with
  | univ | refl => rfl
  | var k =>
      simp only [substAt]
      by_cases hki : k < i
      · simp [hki, Nat.lt_of_lt_of_le hki h, show k < j + 1 by omega, substAt]
      · by_cases hkEqI : k == i
        · obtain rfl := Nat.eq_of_beq_eq_true hkEqI
          simp only [hki, show k < j + 1 by omega, substAt, nat_beq_self, ite_true, ite_false]
        · have hneI : k ≠ i := fun he => by subst he; exact hkEqI (Nat.beq_refl k)
          by_cases hkj1 : k < j + 1
          · simp [hki, hkEqI, hkj1, substAt, show k - 1 < j by omega]
          · by_cases hkEqJ1 : k == j + 1
            · obtain rfl := Nat.eq_of_beq_eq_true hkEqJ1
              simp only [hki, hkEqI, hkj1, nat_beq_self, Bool.false_eq_true, ite_true, ite_false,
                Nat.add_sub_cancel, substAt, Nat.lt_irrefl, substAt_shift_cancel]
            · have hneJ : k ≠ j + 1 := fun he => by subst he; exact hkEqJ1 (Nat.beq_refl (j + 1))
              simp [hki, hkEqI, hkj1, hkEqJ1, substAt, show ¬ (k - 1 < j) by omega,
                nat_beq_false_of_ne (show k - 1 ≠ j by omega),
                show ¬ (k - 1 < i) by omega, nat_beq_false_of_ne (show k - 1 ≠ i by omega)]
  | letSelf _ _ ih₁ ih₂ | pi _ _ ih₁ ih₂ | lamTy _ _ ih₁ ih₂ =>
      simp [substAt, ih₁ h, ih₂ (show i + 1 ≤ j + 1 by omega),
        shift_substAt_le (Nat.zero_le j) u s, shift_shift (Nat.zero_le i) u]
  | lam _ ih | selfTy _ ih | fix _ ih =>
      simp [substAt, ih (show i + 1 ≤ j + 1 by omega),
        shift_substAt_le (Nat.zero_le j) u s, shift_shift (Nat.zero_le i) u]
  | app _ _ ih₁ ih₂ | annot _ _ ih₁ ih₂ | idTy _ _ ih₁ ih₂ =>
      simp [substAt, ih₁ h, ih₂ h]
  | unfold _ ih =>
      simp [substAt, ih h]

/-- Tait–Martin-Löf parallel reduction on terms. -/
inductive ParRed : Term → Term → Prop where
  | univ : ParRed .univ .univ
  | refl : ParRed .refl .refl
  | var (i : Nat) : ParRed (.var i) (.var i)
  | letSelf {n n' k k' : Term} :
      ParRed n n' → ParRed k k' → ParRed (.letSelf n k) (.letSelf n' k')
  | letSelfBeta {n n' k k' : Term} :
      ParRed n n' → ParRed k k' → ParRed (.letSelf n k) (subst0 k' n')
  | pi {a a' b b' : Term} :
      ParRed a a' → ParRed b b' → ParRed (.pi a b) (.pi a' b')
  | lam {k k' : Term} :
      ParRed k k' → ParRed (.lam k) (.lam k')
  | app {m m' n n' : Term} :
      ParRed m m' → ParRed n n' → ParRed (.app m n) (.app m' n')
  | appBeta {k k' n n' : Term} :
      ParRed k k' → ParRed n n' → ParRed (.app (.lam k) n) (subst0 k' n')
  | selfTy {b b' : Term} :
      ParRed b b' → ParRed (.selfTy b) (.selfTy b')
  | fix {k k' : Term} :
      ParRed k k' → ParRed (.fix k) (.fix k')
  | unfold {m m' : Term} :
      ParRed m m' → ParRed (.unfold m) (.unfold m')
  | unfoldBeta {k k' : Term} :
      ParRed k k' → ParRed (.unfold (.fix k)) (subst0 k' (.fix k'))
  | annot {m m' a a' : Term} :
      ParRed m m' → ParRed a a' → ParRed (.annot m a) (.annot m' a')
  | lamTy {a a' k k' : Term} :
      ParRed a a' → ParRed k k' → ParRed (.lamTy a k) (.lamTy a' k')
  | idTy {x x' y y' : Term} :
      ParRed x x' → ParRed y y' → ParRed (.idTy x y) (.idTy x' y')

theorem ParRed.rfl : (t : Term) → ParRed t t
  | .univ => .univ
  | .refl => .refl
  | .var i => .var i
  | .letSelf n k => .letSelf (.rfl n) (.rfl k)
  | .pi a b => .pi (.rfl a) (.rfl b)
  | .lam k => .lam (.rfl k)
  | .app m n => .app (.rfl m) (.rfl n)
  | .selfTy b => .selfTy (.rfl b)
  | .fix k => .fix (.rfl k)
  | .unfold m => .unfold (.rfl m)
  | .annot m a => .annot (.rfl m) (.rfl a)
  | .lamTy a k => .lamTy (.rfl a) (.rfl k)
  | .idTy x y => .idTy (.rfl x) (.rfl y)

theorem ParRed.shift1 {t t' : Term} (c : Nat) (h : ParRed t t') :
    ParRed (shift c 1 t) (shift c 1 t') := by
  induction h generalizing c with
  | univ => exact .univ
  | refl => exact .refl
  | var _ => simp only [shift]; split <;> exact .var _
  | letSelf _ _ ihn ihk => exact .letSelf (ihn c) (ihk (c + 1))
  | letSelfBeta _ _ ihn ihk =>
      simp only [shift, subst0, shift_substAt_ge (Nat.zero_le c)]
      exact .letSelfBeta (ihn c) (ihk (c + 1))
  | pi _ _ iha ihb => exact .pi (iha c) (ihb (c + 1))
  | lam _ ihk => exact .lam (ihk (c + 1))
  | app _ _ ihm ihn => exact .app (ihm c) (ihn c)
  | appBeta _ _ ihk ihn =>
      simp only [shift, subst0, shift_substAt_ge (Nat.zero_le c)]
      exact .appBeta (ihk (c + 1)) (ihn c)
  | selfTy _ ihb => exact .selfTy (ihb (c + 1))
  | fix _ ihk => exact .fix (ihk (c + 1))
  | unfold _ ihm => exact .unfold (ihm c)
  | unfoldBeta _ ihk =>
      simp only [shift, subst0, shift_substAt_ge (Nat.zero_le c)]
      exact .unfoldBeta (ihk (c + 1))
  | annot _ _ ihm iha => exact .annot (ihm c) (iha c)
  | lamTy _ _ iha ihk => exact .lamTy (iha c) (ihk (c + 1))
  | idTy _ _ ihx ihy => exact .idTy (ihx c) (ihy c)

theorem ParRed.subst {t t' s s' : Term} (idx : Nat) (ht : ParRed t t') (hs : ParRed s s') :
    ParRed (substAt idx s t) (substAt idx s' t') := by
  induction ht generalizing idx s s' with
  | univ => exact .univ
  | refl => exact .refl
  | var i =>
      simp only [substAt]
      split
      · exact .var i
      · split
        · exact hs
        · exact .var (i - 1)
  | letSelf _ _ ihn ihk => exact .letSelf (ihn idx hs) (ihk (idx + 1) (hs.shift1 0))
  | letSelfBeta _ _ ihn ihk =>
      simp only [subst0, substAt_substAt (Nat.zero_le idx), substAt]
      exact .letSelfBeta (ihn idx hs) (ihk (idx + 1) (hs.shift1 0))
  | pi _ _ iha ihb => exact .pi (iha idx hs) (ihb (idx + 1) (hs.shift1 0))
  | lam _ ihk => exact .lam (ihk (idx + 1) (hs.shift1 0))
  | app _ _ ihm ihn => exact .app (ihm idx hs) (ihn idx hs)
  | appBeta _ _ ihk ihn =>
      simp only [subst0, substAt_substAt (Nat.zero_le idx), substAt]
      exact .appBeta (ihk (idx + 1) (hs.shift1 0)) (ihn idx hs)
  | selfTy _ ihb => exact .selfTy (ihb (idx + 1) (hs.shift1 0))
  | fix _ ihk => exact .fix (ihk (idx + 1) (hs.shift1 0))
  | unfold _ ihm => exact .unfold (ihm idx hs)
  | unfoldBeta _ ihk =>
      simp only [subst0, substAt_substAt (Nat.zero_le idx), substAt]
      exact .unfoldBeta (ihk (idx + 1) (hs.shift1 0))
  | annot _ _ ihm iha => exact .annot (ihm idx hs) (iha idx hs)
  | lamTy _ _ iha ihk => exact .lamTy (iha idx hs) (ihk (idx + 1) (hs.shift1 0))
  | idTy _ _ ihx ihy => exact .idTy (ihx idx hs) (ihy idx hs)

/-- Takahashi complete development contracting all redexes in parallel. -/
def cd : Term → Term
  | .letSelf n k => subst0 (cd k) (cd n)
  | .app (.lam k) n => subst0 (cd k) (cd n)
  | .unfold (.fix k) => subst0 (cd k) (.fix (cd k))
  | .univ => .univ
  | .refl => .refl
  | .var i => .var i
  | .pi a b => .pi (cd a) (cd b)
  | .lam k => .lam (cd k)
  | .app m n => .app (cd m) (cd n)
  | .selfTy b => .selfTy (cd b)
  | .fix k => .fix (cd k)
  | .unfold m => .unfold (cd m)
  | .annot m a => .annot (cd m) (cd a)
  | .lamTy a k => .lamTy (cd a) (cd k)
  | .idTy x y => .idTy (cd x) (cd y)

theorem ParRed.triangle {t t' : Term} (h : ParRed t t') : ParRed t' (cd t) := by
  induction h with
  | univ => exact .univ
  | refl => exact .refl
  | var i => exact .var i
  | letSelf _ _ ihn ihk => exact .letSelfBeta ihn ihk
  | letSelfBeta _ _ ihn ihk => exact ParRed.subst 0 ihk ihn
  | pi _ _ iha ihb => exact .pi iha ihb
  | lam _ ihk => exact .lam ihk
  | @app m _ _ _ hm _ ihm ihn =>
      cases m with
      | lam _ =>
          cases hm with
          | lam _ =>
              cases ihm with
              | lam ihk => exact .appBeta ihk ihn
      | _ => exact .app ihm ihn
  | appBeta _ _ ihk ihn => exact ParRed.subst 0 ihk ihn
  | selfTy _ ihb => exact .selfTy ihb
  | fix _ ihk => exact .fix ihk
  | @unfold m _ hm ihm =>
      cases m with
      | fix _ =>
          cases hm with
          | fix _ =>
              cases ihm with
              | fix ihk => exact .unfoldBeta ihk
      | _ => exact .unfold ihm
  | unfoldBeta _ ihk => exact ParRed.subst 0 ihk (.fix ihk)
  | annot _ _ ihm iha => exact .annot ihm iha
  | lamTy _ _ iha ihk => exact .lamTy iha ihk
  | idTy _ _ ihx ihy => exact .idTy ihx ihy

/-- Reflexive-transitive closure of parallel reduction. -/
inductive ParRedStar : Term → Term → Prop where
  | refl (t : Term) : ParRedStar t t
  | step {a b c : Term} : ParRed a b → ParRedStar b c → ParRedStar a c

theorem ParRedStar.trans {a b c : Term} (h₁ : ParRedStar a b) (h₂ : ParRedStar b c) :
    ParRedStar a c := by
  induction h₁ with
  | refl _ => exact h₂
  | step hab _ ih => exact .step hab (ih h₂)

theorem ParRedStar.single {a b : Term} (h : ParRed a b) : ParRedStar a b :=
  .step h (.refl b)

theorem ParRedStar.strip {a b c : Term} (hab : ParRed a b) (hac : ParRedStar a c) :
    ∃ d : Term, ParRedStar b d ∧ ParRed c d := by
  induction hac generalizing b with
  | refl _ => exact ⟨b, .refl b, hab⟩
  | step hxy _ ih =>
      obtain ⟨d, hcd, hzd⟩ := ih hxy.triangle
      exact ⟨d, .step hab.triangle hcd, hzd⟩

theorem ParRedStar.confluence {a b c : Term} (hab : ParRedStar a b) (hac : ParRedStar a c) :
    ∃ d : Term, ParRedStar b d ∧ ParRedStar c d := by
  induction hab generalizing c with
  | refl _ => exact ⟨c, hac, .refl c⟩
  | step hxy _ ih =>
      obtain ⟨u, hyu, hcu⟩ := ParRedStar.strip hxy hac
      obtain ⟨d, hbd, hud⟩ := ih hyu
      exact ⟨d, hbd, .step hcu hud⟩

theorem ParRedStar.map (f : Term → Term)
    (hf : ∀ {a b : Term}, ParRed a b → ParRed (f a) (f b))
    {a b : Term} (h : ParRedStar a b) : ParRedStar (f a) (f b) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (hf s) ih

theorem ParRedStar.map2 (f : Term → Term → Term)
    (hf : ∀ {a₁ a₂ b₁ b₂ : Term}, ParRed a₁ a₂ → ParRed b₁ b₂ → ParRed (f a₁ b₁) (f a₂ b₂))
    {a₁ a₂ b₁ b₂ : Term} (ha : ParRedStar a₁ a₂) (hb : ParRedStar b₁ b₂) :
    ParRedStar (f a₁ b₁) (f a₂ b₂) :=
  (ha.map (fun x => f x b₁) (fun s => hf s (.rfl b₁))).trans
    (hb.map (fun y => f a₂ y) (fun s => hf (.rfl a₂) s))

/-- Each context equation is valid after annotation erasure and parallel reduction. -/
def Ctx.JoinableEqs (Γ : Ctx) : Prop :=
  ∀ ⦃a b⦄, (a, b) ∈ Γ.eqs → ∃ d, ParRedStar (eraseAnnot a) d ∧ ParRedStar (eraseAnnot b) d

theorem Ctx.joinableEqs_of_empty {Γ : Ctx} (h : Γ.eqs = []) : Γ.JoinableEqs := by
  intro _ _ mem
  rw [h] at mem
  cases mem

theorem Ctx.JoinableEqs.pushVar {Γ : Ctx} (h : Γ.JoinableEqs) (ty : Term) :
    (Γ.pushVar ty).JoinableEqs := by
  intro a b mem
  obtain ⟨⟨l, r⟩, hm, eq⟩ := List.mem_map.mp mem
  cases eq
  obtain ⟨d, hl, hr⟩ := h hm
  simpa only [eraseAnnot_shift] using
    ⟨shift 0 1 d, hl.map _ (fun s => s.shift1 0), hr.map _ (fun s => s.shift1 0)⟩

/-- Definitional equality has a common erased reduct whenever the context's
own equations have common erased reducts. -/
theorem DefEq.joinable_of_joinable_eqs {Γ : Ctx} {a b : Term}
    (h : DefEq Γ a b) (heq : Γ.JoinableEqs) :
    ∃ d : Term, ParRedStar (eraseAnnot a) d ∧ ParRedStar (eraseAnnot b) d := by
  induction h with
  | refl t => exact ⟨eraseAnnot t, .refl _, .refl _⟩
  | symm _ ih =>
      obtain ⟨d, h₁, h₂⟩ := ih heq
      exact ⟨d, h₂, h₁⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨d₁, ha, hb₁⟩ := ih₁ heq
      obtain ⟨d₂, hb₂, hc⟩ := ih₂ heq
      obtain ⟨w, hw₁, hw₂⟩ := ParRedStar.confluence hb₁ hb₂
      exact ⟨w, ha.trans hw₁, hc.trans hw₂⟩
  | ctxEq hmem => exact heq hmem
  | beta _ _ | betaLamTy _ _ _ =>
      simp only [eraseAnnot, subst0, eraseAnnot_substAt]
      exact ⟨_, .single (.appBeta (.rfl _) (.rfl _)), .refl _⟩
  | letSelfSubst _ _ =>
      simp only [eraseAnnot, subst0, eraseAnnot_substAt]
      exact ⟨_, .single (.letSelfBeta (.rfl _) (.rfl _)), .refl _⟩
  | unfoldFix _ =>
      simp only [eraseAnnot, subst0, eraseAnnot_substAt]
      exact ⟨_, .single (.unfoldBeta (.rfl _)), .refl _⟩
  | annotDrop m _ => exact ⟨eraseAnnot m, .refl _, .refl _⟩
  | congLetSelf _ _ ihn ihk =>
      obtain ⟨dn, hn₁, hn₂⟩ := ihn heq
      obtain ⟨dk, hk₁, hk₂⟩ := ihk (heq.pushVar _)
      exact ⟨.letSelf dn dk, hn₁.map2 .letSelf .letSelf hk₁, hn₂.map2 .letSelf .letSelf hk₂⟩
  | congPi _ _ iha ihb =>
      obtain ⟨da, ha₁, ha₂⟩ := iha heq
      obtain ⟨db, hb₁, hb₂⟩ := ihb (heq.pushVar _)
      exact ⟨.pi da db, ha₁.map2 .pi .pi hb₁, ha₂.map2 .pi .pi hb₂⟩
  | congLam _ ihk | congLamTy _ _ _ ihk =>
      obtain ⟨dk, hk₁, hk₂⟩ := ihk (heq.pushVar _)
      exact ⟨.lam dk, hk₁.map .lam .lam, hk₂.map .lam .lam⟩
  | congApp _ _ ihm ihn =>
      obtain ⟨dm, hm₁, hm₂⟩ := ihm heq
      obtain ⟨dn, hn₁, hn₂⟩ := ihn heq
      exact ⟨.app dm dn, hm₁.map2 .app .app hn₁, hm₂.map2 .app .app hn₂⟩
  | congSelfTy _ ihb =>
      obtain ⟨db, hb₁, hb₂⟩ := ihb (heq.pushVar _)
      exact ⟨.selfTy db, hb₁.map .selfTy .selfTy, hb₂.map .selfTy .selfTy⟩
  | congFix _ ihk =>
      obtain ⟨dk, hk₁, hk₂⟩ := ihk (heq.pushVar _)
      exact ⟨.fix dk, hk₁.map .fix .fix, hk₂.map .fix .fix⟩
  | congUnfold _ ihm =>
      obtain ⟨dm, hm₁, hm₂⟩ := ihm heq
      exact ⟨.unfold dm, hm₁.map .unfold .unfold, hm₂.map .unfold .unfold⟩
  | congAnnot _ _ ihm _ => exact ihm heq
  | congIdTy _ _ ihx ihy =>
      obtain ⟨dx, hx₁, hx₂⟩ := ihx heq
      obtain ⟨dy, hy₁, hy₂⟩ := ihy heq
      exact ⟨.idTy dx dy, hx₁.map2 .idTy .idTy hy₁, hx₂.map2 .idTy .idTy hy₂⟩

theorem ParRedStar.var_inv {i : Nat} {d : Term} (h : ParRedStar (.var i) d) :
    d = .var i := by
  generalize eq : Term.var i = v at h
  induction h with
  | refl => rfl
  | step hs _ ih => cases eq; cases hs; exact ih rfl

/-- Parallel reduction preserves an outer self-type constructor at its endpoint. -/
theorem ParRedStar.selfTy_inv {b d : Term} (h : ParRedStar (.selfTy b) d) :
    ∃ b' : Term, d = .selfTy b' := by
  generalize eq : Term.selfTy b = v at h
  induction h generalizing b with
  | refl => exact ⟨b, eq.symm⟩
  | step hs _ ih =>
    cases eq
    cases hs with
    | selfTy _ => exact ih rfl

/-- Parallel reduction preserves both outer constructors, so admissible context
equations cannot identify a variable with a self type. -/
theorem Ctx.JoinableEqs.var_ne_selfTy {Γ : Ctx} (heq : Γ.JoinableEqs) (i : Nat) (b : Term) :
    ¬ DefEq Γ (.var i) (.selfTy b) := by
  intro h
  obtain ⟨d, hv, hs⟩ := h.joinable_of_joinable_eqs heq
  obtain ⟨_, eq⟩ := hs.selfTy_inv
  rw [hv.var_inv] at eq
  cases eq

theorem not_defEq_var_selfTy {Γ : Ctx} (heq : Γ.eqs = []) (i : Nat) (b : Term) :
    ¬ DefEq Γ (.var i) (.selfTy b) :=
  Ctx.JoinableEqs.var_ne_selfTy (Ctx.joinableEqs_of_empty heq) i b

end Confluence

/-! ### Theorem 2: December 1 Self-Propagating Application Counterexample -/

section Dec1PropagatingApp

/-
  Formalization of Eduardo Rafael's December 1, 2025 self-propagating application rule:

    Γ, a : A | S ⊢ M(a) : B(a)
    Γ, a : A, S = M(a) | a ⊢ N : A
    ──────────────────────────────
    Γ | S ⊢ M(N) : B(N)

  extending `SYSTEM: Bidirectional Self Types` with `(M : A)`, `M == N`, `refl()`,
  type conversion in `fix`, and the propagating application rule above.
-/

mutual
  inductive InferDec1 : Ctx → Term → Term → Prop where
    | univ (Γ : Ctx) :
        InferDec1 Γ .univ .univ
    | var {Γ : Ctx} {i : Nat} {A : Term} :
        Γ.lookupVar? i = some A →
        InferDec1 Γ (.var i) A
    | annot {Γ : Ctx} {M A : Term} :
        CheckDec1 Γ A .univ →
        CheckDec1 Γ M A →
        InferDec1 Γ (.annot M A) A
    | pi {Γ : Ctx} {A B : Term} :
        CheckDec1 Γ A .univ →
        CheckDec1 (Γ.pushVar A) B .univ →
        InferDec1 Γ (.pi A B) .univ
    | app {Γ : Ctx} {M N A B : Term} :
        InferDec1 Γ M (.pi A B) →
        CheckDec1 Γ N A →
        InferDec1 Γ (.app M N) (subst0 B N)
    | unfold {Γ : Ctx} {M B : Term} :
        InferDec1 Γ M (.selfTy B) →
        InferDec1 Γ (.unfold M) (subst0 B M)
    | idTy {Γ : Ctx} {x y A : Term} :
        InferDec1 Γ x A →
        CheckDec1 Γ y A →
        InferDec1 Γ (.idTy x y) .univ
    /-- Symmetric right-to-left identity formation so `x == y` can synthesize `A` from `y`
        and check `x` against `A` (ensuring raw-reduct untypability is semantic via `DefEq`
        confluence rather than an artifact of left-to-right operand ordering). -/
    | idTySym {Γ : Ctx} {x y A : Term} :
        InferDec1 Γ y A →
        CheckDec1 Γ x A →
        InferDec1 Γ (.idTy x y) .univ

  inductive CheckDec1 : Ctx → Term → Term → Prop where
    | checkToSelf {Γ : Ctx} {M A : Term} :
        CheckSelfDec1 (Γ.pushVar A) (.var 0) (shift 0 1 M) (shift 0 1 A) →
        CheckDec1 Γ M A

  inductive InferSelfDec1 : Ctx → Term → Term → Term → Prop where
    | letSelf {Γ : Ctx} {S A N K B : Term} :
        InferSelfDec1 (Γ.pushVar A) (shift 0 1 S) K B →
        CheckSelfDec1 ((Γ.pushVar A).pushEq (shift 0 1 S) K) (.var 0) (shift 0 1 N) (shift 0 1 A) →
        InferSelfDec1 Γ S (.letSelf N K) (subst0 B N)
    | selfForm {Γ : Ctx} {A B : Term} :
        CheckDec1 Γ A .univ →
        CheckDec1 (Γ.pushVar A) B .univ →
        InferSelfDec1 Γ A (.selfTy B) .univ

  inductive CheckSelfDec1 : Ctx → Term → Term → Term → Prop where
    | lam {Γ : Ctx} {S A K B : Term} :
        CheckSelfDec1 (Γ.pushVar A) (.app (shift 0 1 S) (.var 0)) K B →
        CheckSelfDec1 Γ S (.lam K) (.pi A B)
    | lamTy {Γ : Ctx} {S A K B : Term} :
        CheckDec1 Γ A .univ →
        CheckSelfDec1 (Γ.pushVar A) (.app (shift 0 1 S) (.var 0)) K B →
        CheckSelfDec1 Γ S (.lamTy A K) (.pi A B)
    | fix {Γ : Ctx} {S K A B : Term} :
        DefEq Γ A (.selfTy B) →
        CheckSelfDec1 (Γ.pushVar (.selfTy B) (some S)) (.unfold (shift 0 1 S)) K B →
        CheckSelfDec1 Γ S (.fix K) A
    | refl {Γ : Ctx} {S x y A : Term} :
        DefEq Γ A (.idTy x y) →
        DefEq Γ x y →
        CheckSelfDec1 Γ S .refl A
    /-- Head-β checking rule for `(λ(a : A) => K)(x)` on a variable `x : A`.
        In Premise 1 (`Γ, a : A | S ⊢ M(a) : B(a)`) of the December 1 rule,
        `M = λ(unit : Unit) => self(u) -> (unit == u)` cannot synthesize a `Π`-type via
        `InferDec1` because `self(u) -> ...` requires an ambient self `S`; Premise 1
        therefore checks the head-applied form `(λ(a : A) => K)(a)` by substituting `a`
        under `CheckSelfDec1`. -/
    | betaVar {Γ : Ctx} {S A K B : Term} {i : Nat} :
        CheckDec1 Γ (.var i) A →
        CheckSelfDec1 Γ S (subst0 K (.var i)) B →
        CheckSelfDec1 Γ S (.app (.lamTy A K) (.var i)) B
    /-- December 1 self-propagating application rule:
        `Γ, a : A | S ⊢ M(a) : B(a)` and `Γ, a : A, S = M(a) | a ⊢ N : A`
        imply `Γ | S ⊢ M(N) : B(N)`. -/
    | propApp {Γ : Ctx} {S M N A B : Term} :
        CheckDec1 Γ A .univ →
        CheckSelfDec1 (Γ.pushVar A) (shift 0 1 S) (.app (shift 0 1 M) (.var 0)) B →
        CheckSelfDec1 ((Γ.pushVar A).pushEq (shift 0 1 S) (.app (shift 0 1 M) (.var 0)))
          (.var 0) (shift 0 1 N) (shift 0 1 A) →
        CheckSelfDec1 Γ S (.app M N) (subst0 B N)
    | fromInfer {Γ : Ctx} {S M A B : Term} :
        InferDec1 Γ M B →
        DefEq Γ A B →
        CheckSelfDec1 Γ S M A
    | fromInferSelf {Γ : Ctx} {S M A : Term} :
        InferSelfDec1 Γ S M A →
        CheckSelfDec1 Γ S M A
end

private theorem checkDec1_var (Γ : Ctx) (i : Nat) (A : Term)
    (h : Γ.lookupVar? i = some A) : CheckDec1 Γ (.var i) A := by
  simp only [Ctx.lookupVar?] at h
  refine .checkToSelf (.fromInfer (.var ?_) (.refl (shift 0 1 A)))
  simp [Ctx.pushVar, Ctx.lookupVar?, h]

/-- Context `[Unit : Type]` from the December 1 counterexample. -/
def dec1Ctx : Ctx :=
  Ctx.empty.pushVar .univ

/-- `(λ(unit : Unit) => self(u) -> (unit == u))(fix(u) => refl())`. -/
def dec1AppTerm : Term :=
  .app (.lamTy (.var 0) (.selfTy (.idTy (.var 1) (.var 0)))) (.fix .refl)

/-- Annotated 1-step β-reduct `self(u) -> ((fix(u) => refl() : Unit) == u)`. -/
def dec1AnnotReduct : Term :=
  .selfTy (.idTy (.annot (.fix .refl) (.var 1)) (.var 0))

/-- Unannotated 1-step β-reduct `self(u) -> ((fix(u) => refl()) == u)`. -/
def dec1RawReduct : Term :=
  .selfTy (.idTy (.fix .refl) (.var 0))

theorem dec1_headStep_annot : HeadStep dec1AppTerm dec1AnnotReduct :=
  .betaLamTyAnnot (.var 0) (.selfTy (.idTy (.var 1) (.var 0))) (.fix .refl)

theorem dec1_headStep_raw : HeadStep dec1AppTerm dec1RawReduct :=
  .betaLamTy (.var 0) (.selfTy (.idTy (.var 1) (.var 0))) (.fix .refl)

/-- Before β-reduction, `dec1AppTerm` checks against `Type` with self `Unit`
in `dec1Ctx = [Unit : Type]`. -/
theorem dec1AppTerm_checks_in (Γ : Ctx) (unitTy : Γ.lookupVar? 0 = some .univ) :
    CheckSelfDec1 Γ (.var 0) dec1AppTerm .univ := by
  refine .propApp (A := .var 0) (B := .univ) (checkDec1_var Γ 0 .univ unitTy) ?_ ?_
  · refine .betaVar (checkDec1_var _ 0 (.var 1) rfl) (.fromInferSelf ?_)
    refine .selfForm (checkDec1_var _ 1 .univ (by
      simpa [Ctx.pushVar, Ctx.lookupVar?, shift] using congrArg (Option.map (shift 0 1)) unitTy)) (.checkToSelf ?_)
    exact .fromInfer (.idTy (A := .var 3) (.var rfl) (checkDec1_var _ 1 (.var 3) rfl)) (.refl .univ)
  · let appA : Term := .app (.lamTy (.var 1) (.selfTy (.idTy (.var 1) (.var 0)))) (.var 0)
    have hUnitEq :
        DefEq ((Γ.pushVar (.var 0)).pushEq (.var 1) appA)
          (.var 1) (.selfTy (.idTy (.var 1) (.var 0))) :=
      .trans (.ctxEq (rhs := appA) (.head _))
        (.betaLamTy (.var 1) (.selfTy (.idTy (.var 1) (.var 0))) (.var 0))
    exact .fix (B := .idTy (.var 1) (.var 0)) hUnitEq (.refl (.refl _) (.symm (.ctxEq (.head _))))

theorem dec1AppTerm_checks : CheckSelfDec1 dec1Ctx (.var 0) dec1AppTerm .univ :=
  dec1AppTerm_checks_in dec1Ctx rfl

theorem dec1AnnotShape_untypable_ctx {Γ : Ctx} (heq : Γ.JoinableEqs) (v : Nat) (S : Term)
    {body rhs A : Term} :
    ¬ CheckSelfDec1 Γ S (.selfTy (.idTy (.annot (.fix body) (.var v)) rhs)) A
  | .fromInfer hInf _ => nomatch hInf
  | .fromInferSelf (.selfForm _ (.checkToSelf hBodyCS)) =>
      match hBodyCS with
      | .fromInferSelf hBodyIS => nomatch hBodyIS
      | .fromInfer (.idTy (.annot _ (.checkToSelf hFixCS)) _) _ =>
          match hFixCS with
          | .fromInfer hFixInf _ => nomatch hFixInf
          | .fromInferSelf hFixIS => nomatch hFixIS
          | .fix hEq _ =>
              (((heq.pushVar _).pushVar _).pushVar _).var_ne_selfTy _ _ hEq
      | .fromInfer (.idTySym _ (.checkToSelf hAnnotCS)) _ =>
          match hAnnotCS with
          | .fromInferSelf hAnnotIS => nomatch hAnnotIS
          | .fromInfer (.annot _ (.checkToSelf hFixCS)) _ =>
              match hFixCS with
              | .fromInfer hFixInf _ => nomatch hFixInf
              | .fromInferSelf hFixIS => nomatch hFixIS
              | .fix hEq _ =>
                  ((((heq.pushVar _).pushVar _).pushVar _).pushVar _).var_ne_selfTy _ _ hEq

/-- Even with symmetric `idTySym` allowing the RHS `u` (`.var 0`) to synthesize its classifier,
`self(u) -> ((fix(u) => body) == u)` fails under every variable self `S = .var w` by Takahashi
confluence (`var_ne_selfTy`): `u` synthesizes the shifted variable `.var (w + 2)`, against which
checking `.fix _` requires `DefEq _ (.var (w + 3)) (.selfTy B)`. -/
theorem dec1RawShape_untypable_var_self {Γ : Ctx} (heq : Γ.JoinableEqs) (w : Nat)
    {body A : Term} :
    ¬ CheckSelfDec1 Γ (.var w) (.selfTy (.idTy (.fix body) (.var 0))) A
  | .fromInfer hInf _ => nomatch hInf
  | .fromInferSelf (.selfForm _ (.checkToSelf hBodyCS)) =>
      match hBodyCS with
      | .fromInferSelf hBodyIS => nomatch hBodyIS
      | .fromInfer (.idTy hFixInf _) _ => nomatch hFixInf
      | .fromInfer (.idTySym (.var hLookup) (.checkToSelf hFixCS)) _ => by
          simp only [Ctx.pushVar, Ctx.lookupVar?, List.getElem?_cons_succ, shift,
            Nat.not_lt_zero, ↓reduceIte] at hLookup
          cases hLookup
          exact match hFixCS with
          | .fromInfer hFixInf _ => nomatch hFixInf
          | .fromInferSelf hFixIS => nomatch hFixIS
          | .fix hEq _ =>
              (((heq.pushVar _).pushVar _).pushVar _).var_ne_selfTy _ _ hEq

/-- Sharpness witness: once unannotated β-reduction erases `: Unit` from `dec1RawReduct`,
picking the self-referential `S = self(v) -> (v == v)` allows `idTySym` to synthesize
`self(v) -> (v == v)` for `u` and check `fix(w) => refl()` against it (whereas `dec1AnnotReduct`
remains untypable for *every* `S : Term`). -/
theorem dec1RawReduct_checks_at_selfRef_self :
    CheckSelfDec1 dec1Ctx (.selfTy (.idTy (.var 0) (.var 0))) dec1RawReduct .univ := by
  let selfRef : Term := .selfTy (.idTy (.var 0) (.var 0))
  refine .fromInferSelf (.selfForm ?_ (.checkToSelf ?_))
  · refine .checkToSelf (.fromInferSelf (.selfForm (checkDec1_var _ 0 .univ rfl) (.checkToSelf ?_)))
    exact .fromInfer (.idTy (.var (A := .var 2) rfl) (checkDec1_var _ 1 (.var 2) rfl)) (.refl .univ)
  · refine .fromInfer (.idTySym (.var (A := selfRef) rfl) (.checkToSelf ?_)) (.refl .univ)
    exact .fix (.refl selfRef) (.refl (.refl (.idTy (.var 0) (.var 0))) (.refl (.var 0)))

theorem dec1AnnotReduct_untypable_any_self (S : Term) :
    ¬ CheckSelfDec1 dec1Ctx S dec1AnnotReduct .univ :=
  dec1AnnotShape_untypable_ctx (Ctx.joinableEqs_of_empty rfl) 1 S

theorem dec1RawReduct_untypable_var_self (v : Nat) :
    ¬ CheckSelfDec1 dec1Ctx (.var v) dec1RawReduct .univ :=
  dec1RawShape_untypable_var_self (Ctx.joinableEqs_of_empty rfl) v

theorem dec1AnnotReduct_untypable_check :
    ¬ CheckDec1 dec1Ctx dec1AnnotReduct .univ
  | .checkToSelf hCS => dec1AnnotShape_untypable_ctx (Ctx.joinableEqs_of_empty rfl) 2 _ hCS

theorem dec1RawReduct_untypable_check :
    ¬ CheckDec1 dec1Ctx dec1RawReduct .univ
  | .checkToSelf hCS => dec1RawShape_untypable_var_self (Ctx.joinableEqs_of_empty rfl) 0 hCS

/-- **Weak-Head / CBV Subject Reduction Failure (`subject_reduction_fails_propagating_app_headStep`)**:
Under the December 1 self-propagating application rule (including symmetric `idTySym` and `lamTy`),
`dec1AppTerm` checks against `Type` with self `Unit` in `[Unit : Type]`, contracts in one strict
outermost CBV `HeadStep` on a syntactic value argument (`fix(u) => refl()`, with zero reduction
under binders) to both `dec1AnnotReduct` and `dec1RawReduct`:
- `dec1AnnotReduct` fails under *every* self `S : Term` and standalone `CheckDec1`;
- `dec1RawReduct` fails under every variable self `S = .var v` (including the pre-step self
  `Unit = .var 0`) and standalone `CheckDec1` via `DefEq` confluence (`var_ne_selfTy`). -/
theorem subject_reduction_fails_propagating_app_headStep :
    CheckSelfDec1 dec1Ctx (.var 0) dec1AppTerm .univ ∧
    HeadStep dec1AppTerm dec1AnnotReduct ∧
    HeadStep dec1AppTerm dec1RawReduct ∧
    (∀ S : Term, ¬ CheckSelfDec1 dec1Ctx S dec1AnnotReduct .univ) ∧
    (∀ v : Nat, ¬ CheckSelfDec1 dec1Ctx (.var v) dec1RawReduct .univ) ∧
    ¬ CheckDec1 dec1Ctx dec1AnnotReduct .univ ∧
    ¬ CheckDec1 dec1Ctx dec1RawReduct .univ :=
  ⟨dec1AppTerm_checks, dec1_headStep_annot, dec1_headStep_raw,
   dec1AnnotReduct_untypable_any_self, dec1RawReduct_untypable_var_self,
   dec1AnnotReduct_untypable_check, dec1RawReduct_untypable_check⟩

/-- **Corollary (`subject_reduction_fails_propagating_app`)**:
Small-step `Step` projection of `subject_reduction_fails_propagating_app_headStep` at `S = Unit`. -/
theorem subject_reduction_fails_propagating_app :
    CheckSelfDec1 dec1Ctx (.var 0) dec1AppTerm .univ ∧
    Step dec1AppTerm dec1AnnotReduct ∧
    Step dec1AppTerm dec1RawReduct ∧
    ¬ CheckSelfDec1 dec1Ctx (.var 0) dec1AnnotReduct .univ ∧
    ¬ CheckSelfDec1 dec1Ctx (.var 0) dec1RawReduct .univ :=
  let ⟨hChk, hA, hR, hUA, hUR, _, _⟩ := subject_reduction_fails_propagating_app_headStep
  ⟨hChk, hA.toStep, hR.toStep, hUA (.var 0), hUR 0⟩

end Dec1PropagatingApp

end DisplayedSelf.Audit.SelfTypesAreGreat
