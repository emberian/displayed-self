/-
  DisplayedSelf.Audit.SelfTypesAreGreat

  Mechanized audit of Eduardo Rafael's "Self Types for better languages"
  (`self_types_are_great.md`, gist `2678516b536fadd44f8c4836b1007bfe`,
  lines 418–475 `SYSTEM: Bidirectional Self Types`) and the December 1
  self-propagating application rule (`eduardo_dec1_rules.jpg`).

  Key findings mechanized in this module:
  1. `subject_reduction_fails_selfLet`: Exhibits a closed well-typed `letSelf`
     term `t` (`Check .empty t .univ`) and a 1-step `letSelf`-reduct `t'`
     (`Step t t'`) such that `¬ Check .empty t' .univ` (substituting a `fix`
     term out of a `self-let` binding destroys typability, matching lines
     352–363 of the gist).
  2. `subject_reduction_fails_propagating_app`: Formalizes the December 1
     self-propagating application rule (`eduardo_dec1_rules.jpg`) and proves
     that `(λ(unit : Unit) => self(u) -> (unit == u))(fix(u) => refl())` is
     well-typed under `Unit : Type | Unit`, steps in 1 β-reduction step to
     `self(u) -> ((fix(u) => refl() : Unit) == u)` (and to the unannotated
     reduct `self(u) -> ((fix(u) => refl()) == u)`), and is untypable after
     β-reduction even modulo unrestricted `(β + fix + letSelf + annot)`
     definitional equality (established via Takahashi complete developments).
  3. `skolem_self_blocks_internal_unfold`: Under `check-to-check-with-self`
     (`Γ, a : A | a ⊢ M ⇐ A`, lines 472–474) and `self-form`
     (`Γ | A ⊢ self(x) -> B ⇒ Type`, lines 451–453), checking a standalone
     `self(x) -> x.@` against `Type` assigns `x` a fresh neutral variable
     `a : Type` rather than a `self(...)` type, so `x.@` cannot synthesize
     (`¬ Check .empty (.selfTy (.unfold (.var 0))) .univ`), even though `x.@`
     checks against `Type` whenever `x : self(x) -> Type`.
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
`K{a := (N : A)}` as written in `eduardo_dec1_rules.jpg` line 9), and congruence. -/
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

/-- Closed well-typed `letSelf` term:
`a = (fix(_) => Type); self(u) -> a.@`
(inside `self(u)`, `u` is `.var 0` and `a` is `.var 1`). -/
def selfLetTerm : Term :=
  .letSelf (.fix .univ) (.selfTy (.unfold (.var 1)))

/-- 1-step `letSelf`-reduct of `selfLetTerm`:
`self(u) -> (fix(_) => Type).@`. -/
def selfLetReduct : Term :=
  .selfTy (.unfold (.fix .univ))

theorem selfLetTerm_steps : Step selfLetTerm selfLetReduct :=
  Step.letSelfSubst (.fix .univ) (.selfTy (.unfold (.var 1)))

theorem selfLetTerm_checks : Check .empty selfLetTerm .univ := by
  apply Check.checkToSelf
  apply CheckSelf.fromInferSelf
  refine InferSelf.letSelf (A := .selfTy .univ) (B := .univ) ?_ ?_
  · refine InferSelf.selfForm ?_ ?_
    · exact check_var _ 1 .univ rfl
    · apply Check.checkToSelf
      have hVarA : Infer ((Ctx.empty.pushVar .univ |>.pushVar (.selfTy .univ) |>.pushVar (.var 1)).pushVar .univ)
          (.var 2) (.selfTy .univ) :=
        Infer.var rfl
      exact CheckSelf.fromInfer (Infer.unfold hVarA) (.refl .univ)
  · exact CheckSelf.fix (CheckSelf.fromInfer (Infer.univ _) (.refl .univ))

/-- **Theorem 1 (`subject_reduction_fails_selfLet`)**:
`selfLetTerm` is closed and checks against `Type`, steps in one `letSelf`
substitution step to `selfLetReduct`, and `selfLetReduct` fails to check
against `Type`. -/
theorem subject_reduction_fails_selfLet :
    Check .empty selfLetTerm .univ ∧
    Step selfLetTerm selfLetReduct ∧
    ¬ Check .empty selfLetReduct .univ := by
  refine ⟨selfLetTerm_checks, selfLetTerm_steps, ?_⟩
  intro hCheck
  cases hCheck with
  | checkToSelf hCS =>
      cases hCS with
      | fromInfer hInf _ => cases hInf
      | fromInferSelf hIS =>
          cases hIS with
          | selfForm _ hBody =>
              cases hBody with
              | checkToSelf hBodyCS =>
                  cases hBodyCS with
                  | fromInferSelf hBodyIS => cases hBodyIS
                  | fromInfer hBodyInf _ =>
                      cases hBodyInf with
                      | unfold hFixInf => cases hFixInf

/-! ### Theorem 3: Skolem Self Blocks Internal Unfolding (`self(x) -> x.@`) -/

/-- Non-vacuity witness: when `x` has type `self(x) -> Type`, `x.@` checks against `Type`. -/
theorem unfold_self_var_checks_when_self_typed :
    Check (Ctx.empty.pushVar (.selfTy .univ)) (.unfold (.var 0)) .univ := by
  apply Check.checkToSelf
  have hV : Infer ((Ctx.empty.pushVar (.selfTy .univ)).pushVar .univ) (.var 1) (.selfTy .univ) :=
    Infer.var rfl
  exact CheckSelf.fromInfer (Infer.unfold hV) (.refl .univ)

/-- **Theorem 3 (`skolem_self_blocks_internal_unfold`)**:
Even though `x.@` checks against `Type` when `x : self(x) -> Type`, checking
the standalone self type `self(x) -> x.@` against `Type` fails because
`check-to-check-with-self` introduces a fresh neutral variable `a : Type` and
`self-form` binds `x : a`, preventing `x.@` from synthesizing. -/
theorem skolem_self_blocks_internal_unfold :
    Check (Ctx.empty.pushVar (.selfTy .univ)) (.unfold (.var 0)) .univ ∧
    ¬ Check .empty (.selfTy (.unfold (.var 0))) .univ := by
  refine ⟨unfold_self_var_checks_when_self_typed, ?_⟩
  intro hCheck
  cases hCheck with
  | checkToSelf hCS =>
      cases hCS with
      | fromInfer hInf _ => cases hInf
      | fromInferSelf hIS =>
          cases hIS with
          | selfForm _ hBody =>
              cases hBody with
              | checkToSelf hBodyCS =>
                  cases hBodyCS with
                  | fromInferSelf hBodyIS => cases hBodyIS
                  | fromInfer hBodyInf _ =>
                      cases hBodyInf with
                      | unfold hVarInf =>
                          cases hVarInf with
                          | var hLookup =>
                              simp [Ctx.pushVar, Ctx.empty, Ctx.lookupVar?, shift] at hLookup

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
  | var i =>
      by_cases h : i < c <;> simp [shift, eraseAnnot, h]
  | letSelf n k ihn ihk => simp [shift, eraseAnnot, ihn, ihk]
  | pi a b iha ihb => simp [shift, eraseAnnot, iha, ihb]
  | lam k ihk => simp [shift, eraseAnnot, ihk]
  | app m n ihm ihn => simp [shift, eraseAnnot, ihm, ihn]
  | selfTy b ihb => simp [shift, eraseAnnot, ihb]
  | fix k ihk => simp [shift, eraseAnnot, ihk]
  | unfold m ihm => simp [shift, eraseAnnot, ihm]
  | annot m _ ihm _ => simp [shift, eraseAnnot, ihm]
  | lamTy _ k _ ihk => simp [shift, eraseAnnot, ihk]
  | idTy x y ihx ihy => simp [shift, eraseAnnot, ihx, ihy]

theorem eraseAnnot_substAt (idx : Nat) (s t : Term) :
    eraseAnnot (substAt idx s t) = substAt idx (eraseAnnot s) (eraseAnnot t) := by
  induction t generalizing idx s with
  | univ | refl => rfl
  | var i =>
      simp only [substAt, eraseAnnot]
      split
      · rfl
      · split <;> rfl
  | letSelf n k ihn ihk => simp [substAt, eraseAnnot, ihn, ihk, eraseAnnot_shift]
  | pi a b iha ihb => simp [substAt, eraseAnnot, iha, ihb, eraseAnnot_shift]
  | lam k ihk => simp [substAt, eraseAnnot, ihk, eraseAnnot_shift]
  | app m n ihm ihn => simp [substAt, eraseAnnot, ihm, ihn]
  | selfTy b ihb => simp [substAt, eraseAnnot, ihb, eraseAnnot_shift]
  | fix k ihk => simp [substAt, eraseAnnot, ihk, eraseAnnot_shift]
  | unfold m ihm => simp [substAt, eraseAnnot, ihm]
  | annot m _ ihm _ => simp [substAt, eraseAnnot, ihm]
  | lamTy _ k _ ihk => simp [substAt, eraseAnnot, ihk, eraseAnnot_shift]
  | idTy x y ihx ihy => simp [substAt, eraseAnnot, ihx, ihy]

theorem shift_shift {c₁ c₂ d₁ d₂ : Nat} (h : c₁ ≤ c₂) (t : Term) :
    shift c₁ d₁ (shift c₂ d₂ t) = shift (c₂ + d₁) d₂ (shift c₁ d₁ t) := by
  induction t generalizing c₁ c₂ with
  | univ | refl => rfl
  | var i =>
      by_cases h1 : i < c₁
      · have h2 : i < c₂ := Nat.lt_of_lt_of_le h1 h
        have h3 : i < c₂ + d₁ := by omega
        simp [shift, h1, h2, h3]
      · by_cases h2 : i < c₂
        · have h3 : i + d₁ < c₂ + d₁ := by omega
          simp [shift, h1, h2, h3]
        · have h3 : ¬ (i + d₂ < c₁) := by omega
          have h4 : ¬ (i + d₁ < c₂ + d₁) := by omega
          have h5 : i + d₂ + d₁ = i + d₁ + d₂ := by omega
          simp [shift, h1, h2, h3, h4, h5]
  | letSelf n k ihn ihk =>
      have h' : c₁ + 1 ≤ c₂ + 1 := by omega
      have heq : c₂ + 1 + d₁ = c₂ + d₁ + 1 := by omega
      simp [shift, ihn h, ihk h', heq]
  | pi a b iha ihb =>
      have h' : c₁ + 1 ≤ c₂ + 1 := by omega
      have heq : c₂ + 1 + d₁ = c₂ + d₁ + 1 := by omega
      simp [shift, iha h, ihb h', heq]
  | lam k ihk =>
      have h' : c₁ + 1 ≤ c₂ + 1 := by omega
      have heq : c₂ + 1 + d₁ = c₂ + d₁ + 1 := by omega
      simp [shift, ihk h', heq]
  | app m n ihm ihn => simp [shift, ihm h, ihn h]
  | selfTy b ihb =>
      have h' : c₁ + 1 ≤ c₂ + 1 := by omega
      have heq : c₂ + 1 + d₁ = c₂ + d₁ + 1 := by omega
      simp [shift, ihb h', heq]
  | fix k ihk =>
      have h' : c₁ + 1 ≤ c₂ + 1 := by omega
      have heq : c₂ + 1 + d₁ = c₂ + d₁ + 1 := by omega
      simp [shift, ihk h', heq]
  | unfold m ihm => simp [shift, ihm h]
  | annot m a ihm iha => simp [shift, ihm h, iha h]
  | lamTy a k iha ihk =>
      have h' : c₁ + 1 ≤ c₂ + 1 := by omega
      have heq : c₂ + 1 + d₁ = c₂ + d₁ + 1 := by omega
      simp [shift, iha h, ihk h', heq]
  | idTy x y ihx ihy => simp [shift, ihx h, ihy h]

theorem shift_substAt_le {c idx : Nat} (h : c ≤ idx) (s t : Term) :
    shift c 1 (substAt idx s t) = substAt (idx + 1) (shift c 1 s) (shift c 1 t) := by
  induction t generalizing c idx s with
  | univ | refl => rfl
  | var i =>
      by_cases h1 : i < c
      · have h2 : i < idx := Nat.lt_of_lt_of_le h1 h
        have h3 : i < idx + 1 := by omega
        simp [substAt, shift, h1, h2, h3]
      · by_cases h2 : i < idx
        · have h3 : i + 1 < idx + 1 := by omega
          simp [substAt, shift, h1, h2, h3]
        · by_cases hEq : i == idx
          · have hi : i = idx := LawfulBEq.eq_of_beq hEq
            subst hi
            have hn1 : ¬ (i + 1 < i + 1) := Nat.lt_irrefl (i + 1)
            simp [substAt, shift, h1, h2, hn1]
          · have hgt : idx < i := by
              have hne : i ≠ idx := fun he => hEq (beq_iff_eq.mpr he)
              omega
            have h4 : ¬ (i + 1 < idx + 1) := by omega
            have h5 : (i + 1 == idx + 1) = false := beq_false_of_ne (by omega)
            have h6 : ¬ (i - 1 < c) := by omega
            have h7 : i - 1 + 1 = i := by omega
            simp [substAt, shift, h1, h2, hEq, h4, h5, h6, h7]
  | letSelf n k ihn ihk =>
      have h' : c + 1 ≤ idx + 1 := by omega
      have hs : shift 0 1 (shift c 1 s) = shift (c + 1) 1 (shift 0 1 s) :=
        shift_shift (Nat.zero_le c) s
      simp [substAt, shift, ihn h, ihk h', hs]
  | pi a b iha ihb =>
      have h' : c + 1 ≤ idx + 1 := by omega
      have hs : shift 0 1 (shift c 1 s) = shift (c + 1) 1 (shift 0 1 s) :=
        shift_shift (Nat.zero_le c) s
      simp [substAt, shift, iha h, ihb h', hs]
  | lam k ihk =>
      have h' : c + 1 ≤ idx + 1 := by omega
      have hs : shift 0 1 (shift c 1 s) = shift (c + 1) 1 (shift 0 1 s) :=
        shift_shift (Nat.zero_le c) s
      simp [substAt, shift, ihk h', hs]
  | app m n ihm ihn => simp [substAt, shift, ihm h, ihn h]
  | selfTy b ihb =>
      have h' : c + 1 ≤ idx + 1 := by omega
      have hs : shift 0 1 (shift c 1 s) = shift (c + 1) 1 (shift 0 1 s) :=
        shift_shift (Nat.zero_le c) s
      simp [substAt, shift, ihb h', hs]
  | fix k ihk =>
      have h' : c + 1 ≤ idx + 1 := by omega
      have hs : shift 0 1 (shift c 1 s) = shift (c + 1) 1 (shift 0 1 s) :=
        shift_shift (Nat.zero_le c) s
      simp [substAt, shift, ihk h', hs]
  | unfold m ihm => simp [substAt, shift, ihm h]
  | annot m a ihm iha => simp [substAt, shift, ihm h, iha h]
  | lamTy a k iha ihk =>
      have h' : c + 1 ≤ idx + 1 := by omega
      have hs : shift 0 1 (shift c 1 s) = shift (c + 1) 1 (shift 0 1 s) :=
        shift_shift (Nat.zero_le c) s
      simp [substAt, shift, iha h, ihk h', hs]
  | idTy x y ihx ihy => simp [substAt, shift, ihx h, ihy h]

theorem shift_substAt_ge {idx c : Nat} (h : idx ≤ c) (s t : Term) :
    shift c 1 (substAt idx s t) = substAt idx (shift c 1 s) (shift (c + 1) 1 t) := by
  induction t generalizing idx c s with
  | univ | refl => rfl
  | var i =>
      by_cases h1 : i < idx
      · have h2 : i < c + 1 := by omega
        have h3 : i < c := Nat.lt_of_lt_of_le h1 h
        simp [substAt, shift, h1, h2, h3]
      · by_cases hEq : i == idx
        · have hi : i = idx := LawfulBEq.eq_of_beq hEq
          subst hi
          have h2 : i < c + 1 := by omega
          simp [substAt, shift, h1, h2]
        · have hgt : idx < i := by
            have hne : i ≠ idx := fun he => hEq (beq_iff_eq.mpr he)
            omega
          by_cases h2 : i < c + 1
          · have h3 : i - 1 < c := by omega
            simp [substAt, shift, h1, hEq, h2, h3]
          · have h3 : ¬ (i + 1 < idx) := by omega
            have h4 : (i + 1 == idx) = false := beq_false_of_ne (by omega)
            have h5 : ¬ (i - 1 < c) := by omega
            have h6 : i - 1 + 1 = i := by omega
            simp [substAt, shift, h1, hEq, h2, h3, h4, h5, h6]
  | letSelf n k ihn ihk =>
      have h' : idx + 1 ≤ c + 1 := by omega
      have hs : shift 0 1 (shift c 1 s) = shift (c + 1) 1 (shift 0 1 s) :=
        shift_shift (Nat.zero_le c) s
      simp [substAt, shift, ihn h, ihk h', hs]
  | pi a b iha ihb =>
      have h' : idx + 1 ≤ c + 1 := by omega
      have hs : shift 0 1 (shift c 1 s) = shift (c + 1) 1 (shift 0 1 s) :=
        shift_shift (Nat.zero_le c) s
      simp [substAt, shift, iha h, ihb h', hs]
  | lam k ihk =>
      have h' : idx + 1 ≤ c + 1 := by omega
      have hs : shift 0 1 (shift c 1 s) = shift (c + 1) 1 (shift 0 1 s) :=
        shift_shift (Nat.zero_le c) s
      simp [substAt, shift, ihk h', hs]
  | app m n ihm ihn => simp [substAt, shift, ihm h, ihn h]
  | selfTy b ihb =>
      have h' : idx + 1 ≤ c + 1 := by omega
      have hs : shift 0 1 (shift c 1 s) = shift (c + 1) 1 (shift 0 1 s) :=
        shift_shift (Nat.zero_le c) s
      simp [substAt, shift, ihb h', hs]
  | fix k ihk =>
      have h' : idx + 1 ≤ c + 1 := by omega
      have hs : shift 0 1 (shift c 1 s) = shift (c + 1) 1 (shift 0 1 s) :=
        shift_shift (Nat.zero_le c) s
      simp [substAt, shift, ihk h', hs]
  | unfold m ihm => simp [substAt, shift, ihm h]
  | annot m a ihm iha => simp [substAt, shift, ihm h, iha h]
  | lamTy a k iha ihk =>
      have h' : idx + 1 ≤ c + 1 := by omega
      have hs : shift 0 1 (shift c 1 s) = shift (c + 1) 1 (shift 0 1 s) :=
        shift_shift (Nat.zero_le c) s
      simp [substAt, shift, iha h, ihk h', hs]
  | idTy x y ihx ihy => simp [substAt, shift, ihx h, ihy h]

theorem substAt_shift_cancel (idx : Nat) (r u : Term) :
    substAt idx r (shift idx 1 u) = u := by
  induction u generalizing idx r with
  | univ | refl => rfl
  | var m =>
      simp only [shift]
      by_cases hm : m < idx
      · simp [hm, substAt]
      · have h1 : ¬ (m + 1 < idx) := by omega
        have h2 : (m + 1 == idx) = false := beq_false_of_ne (by omega)
        simp [hm, substAt, h1, h2]
  | letSelf n k ihn ihk => simp [shift, substAt, ihn, ihk]
  | pi a b iha ihb => simp [shift, substAt, iha, ihb]
  | lam k ihk => simp [shift, substAt, ihk]
  | app m n ihm ihn => simp [shift, substAt, ihm, ihn]
  | selfTy b ihb => simp [shift, substAt, ihb]
  | fix k ihk => simp [shift, substAt, ihk]
  | unfold m ihm => simp [shift, substAt, ihm]
  | annot m a ihm iha => simp [shift, substAt, ihm, iha]
  | lamTy a k iha ihk => simp [shift, substAt, iha, ihk]
  | idTy x y ihx ihy => simp [shift, substAt, ihx, ihy]

theorem substAt_substAt {i j : Nat} (h : i ≤ j) (u s t : Term) :
    substAt j u (substAt i s t) =
      substAt i (substAt j u s) (substAt (j + 1) (shift i 1 u) t) := by
  induction t generalizing i j u s with
  | univ | refl => rfl
  | var k =>
      simp only [substAt]
      by_cases hki : k < i
      · have hkj : k < j := Nat.lt_of_lt_of_le hki h
        have hkj1 : k < j + 1 := by omega
        simp [hki, hkj, hkj1, substAt]
      · by_cases hkEqI : k == i
        · have heq : k = i := LawfulBEq.eq_of_beq hkEqI
          subst heq
          have hij1 : k < j + 1 := by omega
          simp [hki, hij1, substAt]
        · have hkgtI : i < k := by
            have hne : k ≠ i := fun he => hkEqI (beq_iff_eq.mpr he)
            omega
          by_cases hkj1 : k < j + 1
          · have hkm1 : k - 1 < j := by omega
            simp [hki, hkEqI, hkj1, substAt, hkm1]
          · by_cases hkEqJ1 : k == j + 1
            · have heq : k = j + 1 := LawfulBEq.eq_of_beq hkEqJ1
              subst heq
              have hnj : ¬ (j < j) := Nat.lt_irrefl j
              simp [substAt, hki, hkEqI, hkj1, hnj, substAt_shift_cancel]
            · have hkgtJ1 : j + 1 < k := by
                have hne : k ≠ j + 1 := fun he => hkEqJ1 (beq_iff_eq.mpr he)
                omega
              have h1 : ¬ (k - 1 < j) := by omega
              have h2 : (k - 1 == j) = false := beq_false_of_ne (by omega)
              have h3 : ¬ (k - 1 < i) := by omega
              have h4 : (k - 1 == i) = false := beq_false_of_ne (by omega)
              simp [hki, hkEqI, hkj1, hkEqJ1, substAt, h1, h2, h3, h4]
  | letSelf n k ihn ihk =>
      have h' : i + 1 ≤ j + 1 := by omega
      have hs : shift 0 1 (substAt j u s) = substAt (j + 1) (shift 0 1 u) (shift 0 1 s) :=
        shift_substAt_le (Nat.zero_le j) u s
      have hu : shift 0 1 (shift i 1 u) = shift (i + 1) 1 (shift 0 1 u) :=
        shift_shift (Nat.zero_le i) u
      simp [substAt, ihn h, ihk h', hs, hu]
  | pi a b iha ihb =>
      have h' : i + 1 ≤ j + 1 := by omega
      have hs : shift 0 1 (substAt j u s) = substAt (j + 1) (shift 0 1 u) (shift 0 1 s) :=
        shift_substAt_le (Nat.zero_le j) u s
      have hu : shift 0 1 (shift i 1 u) = shift (i + 1) 1 (shift 0 1 u) :=
        shift_shift (Nat.zero_le i) u
      simp [substAt, iha h, ihb h', hs, hu]
  | lam k ihk =>
      have h' : i + 1 ≤ j + 1 := by omega
      have hs : shift 0 1 (substAt j u s) = substAt (j + 1) (shift 0 1 u) (shift 0 1 s) :=
        shift_substAt_le (Nat.zero_le j) u s
      have hu : shift 0 1 (shift i 1 u) = shift (i + 1) 1 (shift 0 1 u) :=
        shift_shift (Nat.zero_le i) u
      simp [substAt, ihk h', hs, hu]
  | app m n ihm ihn => simp [substAt, ihm h, ihn h]
  | selfTy b ihb =>
      have h' : i + 1 ≤ j + 1 := by omega
      have hs : shift 0 1 (substAt j u s) = substAt (j + 1) (shift 0 1 u) (shift 0 1 s) :=
        shift_substAt_le (Nat.zero_le j) u s
      have hu : shift 0 1 (shift i 1 u) = shift (i + 1) 1 (shift 0 1 u) :=
        shift_shift (Nat.zero_le i) u
      simp [substAt, ihb h', hs, hu]
  | fix k ihk =>
      have h' : i + 1 ≤ j + 1 := by omega
      have hs : shift 0 1 (substAt j u s) = substAt (j + 1) (shift 0 1 u) (shift 0 1 s) :=
        shift_substAt_le (Nat.zero_le j) u s
      have hu : shift 0 1 (shift i 1 u) = shift (i + 1) 1 (shift 0 1 u) :=
        shift_shift (Nat.zero_le i) u
      simp [substAt, ihk h', hs, hu]
  | unfold m ihm => simp [substAt, ihm h]
  | annot m a ihm iha => simp [substAt, ihm h, iha h]
  | lamTy a k iha ihk =>
      have h' : i + 1 ≤ j + 1 := by omega
      have hs : shift 0 1 (substAt j u s) = substAt (j + 1) (shift 0 1 u) (shift 0 1 s) :=
        shift_substAt_le (Nat.zero_le j) u s
      have hu : shift 0 1 (shift i 1 u) = shift (i + 1) 1 (shift 0 1 u) :=
        shift_shift (Nat.zero_le i) u
      simp [substAt, iha h, ihk h', hs, hu]
  | idTy x y ihx ihy => simp [substAt, ihx h, ihy h]

/-- Tait–Martin-Löf parallel reduction on annotation-erased terms. -/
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

theorem ParRed.rfl (t : Term) : ParRed t t := by
  induction t with
  | univ => exact .univ
  | refl => exact .refl
  | var i => exact .var i
  | letSelf _ _ ihn ihk => exact .letSelf ihn ihk
  | pi _ _ iha ihb => exact .pi iha ihb
  | lam _ ihk => exact .lam ihk
  | app _ _ ihm ihn => exact .app ihm ihn
  | selfTy _ ihb => exact .selfTy ihb
  | fix _ ihk => exact .fix ihk
  | unfold _ ihm => exact .unfold ihm
  | annot _ _ ihm iha => exact .annot ihm iha
  | lamTy _ _ iha ihk => exact .lamTy iha ihk
  | idTy _ _ ihx ihy => exact .idTy ihx ihy

theorem ParRed.shift1 {t t' : Term} (c : Nat) (h : ParRed t t') :
    ParRed (shift c 1 t) (shift c 1 t') := by
  induction h generalizing c with
  | univ => exact .univ
  | refl => exact .refl
  | var i => simp only [shift]; split <;> exact .var _
  | letSelf _ _ ihn ihk => exact .letSelf (ihn c) (ihk (c + 1))
  | @letSelfBeta n n' k k' _ _ ihn ihk =>
      simp only [shift, subst0, shift_substAt_ge (Nat.zero_le c)]
      exact .letSelfBeta (ihn c) (ihk (c + 1))
  | pi _ _ iha ihb => exact .pi (iha c) (ihb (c + 1))
  | lam _ ihk => exact .lam (ihk (c + 1))
  | app _ _ ihm ihn => exact .app (ihm c) (ihn c)
  | @appBeta k k' n n' _ _ ihk ihn =>
      simp only [shift, subst0, shift_substAt_ge (Nat.zero_le c)]
      exact .appBeta (ihk (c + 1)) (ihn c)
  | selfTy _ ihb => exact .selfTy (ihb (c + 1))
  | fix _ ihk => exact .fix (ihk (c + 1))
  | unfold _ ihm => exact .unfold (ihm c)
  | @unfoldBeta k k' _ ihk =>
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
  | letSelf _ _ ihn ihk =>
      exact .letSelf (ihn idx hs) (ihk (idx + 1) (hs.shift1 0))
  | @letSelfBeta n n' k k' _ _ ihn ihk =>
      simp only [subst0, substAt_substAt (Nat.zero_le idx), substAt]
      exact .letSelfBeta (ihn idx hs) (ihk (idx + 1) (hs.shift1 0))
  | pi _ _ iha ihb =>
      exact .pi (iha idx hs) (ihb (idx + 1) (hs.shift1 0))
  | lam _ ihk =>
      exact .lam (ihk (idx + 1) (hs.shift1 0))
  | app _ _ ihm ihn =>
      exact .app (ihm idx hs) (ihn idx hs)
  | @appBeta k k' n n' _ _ ihk ihn =>
      simp only [subst0, substAt_substAt (Nat.zero_le idx), substAt]
      exact .appBeta (ihk (idx + 1) (hs.shift1 0)) (ihn idx hs)
  | selfTy _ ihb =>
      exact .selfTy (ihb (idx + 1) (hs.shift1 0))
  | fix _ ihk =>
      exact .fix (ihk (idx + 1) (hs.shift1 0))
  | unfold _ ihm =>
      exact .unfold (ihm idx hs)
  | @unfoldBeta k k' _ ihk =>
      simp only [subst0, substAt_substAt (Nat.zero_le idx), substAt]
      exact .unfoldBeta (ihk (idx + 1) (hs.shift1 0))
  | annot _ _ ihm iha =>
      exact .annot (ihm idx hs) (iha idx hs)
  | lamTy _ _ iha ihk =>
      exact .lamTy (iha idx hs) (ihk (idx + 1) (hs.shift1 0))
  | idTy _ _ ihx ihy =>
      exact .idTy (ihx idx hs) (ihy idx hs)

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
  | @app m m' n n' hm _ ihm ihn =>
      cases m with
      | lam k =>
          cases hm with
          | lam hk =>
              cases ihm with
              | lam ihk => exact .appBeta ihk ihn
      | _ => exact .app ihm ihn
  | appBeta _ _ ihk ihn => exact ParRed.subst 0 ihk ihn
  | selfTy _ ihb => exact .selfTy ihb
  | fix _ ihk => exact .fix ihk
  | @unfold m m' hm ihm =>
      cases m with
      | fix k =>
          cases hm with
          | fix hk =>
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
  | @step x y z hxy _ ih =>
      have hbx : ParRed b (cd x) := hab.triangle
      have hyx : ParRed y (cd x) := hxy.triangle
      obtain ⟨d, hcd, hzd⟩ := ih hyx
      exact ⟨d, .step hbx hcd, hzd⟩

theorem ParRedStar.confluence {a b c : Term} (hab : ParRedStar a b) (hac : ParRedStar a c) :
    ∃ d : Term, ParRedStar b d ∧ ParRedStar c d := by
  induction hab generalizing c with
  | refl _ => exact ⟨c, hac, .refl c⟩
  | step hxy _ ih =>
      obtain ⟨u, hyu, hcu⟩ := ParRedStar.strip hxy hac
      obtain ⟨d, hbd, hud⟩ := ih hyu
      exact ⟨d, hbd, .step hcu hud⟩

theorem ParRedStar.congLetSelf {n₁ n₂ k₁ k₂ : Term}
    (hn : ParRedStar n₁ n₂) (hk : ParRedStar k₁ k₂) :
    ParRedStar (.letSelf n₁ k₁) (.letSelf n₂ k₂) := by
  have h₂ : ParRedStar (.letSelf n₂ k₁) (.letSelf n₂ k₂) := by
    clear hn
    induction hk with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.letSelf (.rfl _) s) ih
  have h₁ : ParRedStar (.letSelf n₁ k₁) (.letSelf n₂ k₁) := by
    clear hk h₂
    induction hn with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.letSelf s (.rfl _)) ih
  exact h₁.trans h₂

theorem ParRedStar.congPi {a₁ a₂ b₁ b₂ : Term}
    (ha : ParRedStar a₁ a₂) (hb : ParRedStar b₁ b₂) :
    ParRedStar (.pi a₁ b₁) (.pi a₂ b₂) := by
  have h₂ : ParRedStar (.pi a₂ b₁) (.pi a₂ b₂) := by
    clear ha
    induction hb with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.pi (.rfl _) s) ih
  have h₁ : ParRedStar (.pi a₁ b₁) (.pi a₂ b₁) := by
    clear hb h₂
    induction ha with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.pi s (.rfl _)) ih
  exact h₁.trans h₂

theorem ParRedStar.congLam {k₁ k₂ : Term} (hk : ParRedStar k₁ k₂) :
    ParRedStar (.lam k₁) (.lam k₂) := by
  induction hk with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.lam s) ih

theorem ParRedStar.congApp {m₁ m₂ n₁ n₂ : Term}
    (hm : ParRedStar m₁ m₂) (hn : ParRedStar n₁ n₂) :
    ParRedStar (.app m₁ n₁) (.app m₂ n₂) := by
  have h₂ : ParRedStar (.app m₂ n₁) (.app m₂ n₂) := by
    clear hm
    induction hn with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.app (.rfl _) s) ih
  have h₁ : ParRedStar (.app m₁ n₁) (.app m₂ n₁) := by
    clear hn h₂
    induction hm with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.app s (.rfl _)) ih
  exact h₁.trans h₂

theorem ParRedStar.congSelfTy {b₁ b₂ : Term} (hb : ParRedStar b₁ b₂) :
    ParRedStar (.selfTy b₁) (.selfTy b₂) := by
  induction hb with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.selfTy s) ih

theorem ParRedStar.congFix {k₁ k₂ : Term} (hk : ParRedStar k₁ k₂) :
    ParRedStar (.fix k₁) (.fix k₂) := by
  induction hk with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.fix s) ih

theorem ParRedStar.congUnfold {m₁ m₂ : Term} (hm : ParRedStar m₁ m₂) :
    ParRedStar (.unfold m₁) (.unfold m₂) := by
  induction hm with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.unfold s) ih

theorem ParRedStar.congIdTy {x₁ x₂ y₁ y₂ : Term}
    (hx : ParRedStar x₁ x₂) (hy : ParRedStar y₁ y₂) :
    ParRedStar (.idTy x₁ y₁) (.idTy x₂ y₂) := by
  have h₂ : ParRedStar (.idTy x₂ y₁) (.idTy x₂ y₂) := by
    clear hx
    induction hy with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.idTy (.rfl _) s) ih
  have h₁ : ParRedStar (.idTy x₁ y₁) (.idTy x₂ y₁) := by
    clear hy h₂
    induction hx with
    | refl _ => exact .refl _
    | step s _ ih => exact .step (.idTy s (.rfl _)) ih
  exact h₁.trans h₂

private theorem pushVar_eqs_empty {Γ : Ctx} (ty : Term) (heq : Γ.eqs = []) :
    (Γ.pushVar ty).eqs = [] := by
  simp [Ctx.pushVar, heq]

/-- When a context contains no equational assumptions (`Γ.eqs = []`), any two
`DefEq`-convertible terms have a common reduct after annotation erasure. -/
theorem DefEq.joinable_of_empty_eqs {Γ : Ctx} {a b : Term}
    (h : DefEq Γ a b) (heq : Γ.eqs = []) :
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
  | ctxEq hmem =>
      rw [heq] at hmem
      cases hmem
  | beta k n =>
      simp only [eraseAnnot, subst0, eraseAnnot_substAt]
      exact ⟨_, .single (.appBeta (.rfl _) (.rfl _)), .refl _⟩
  | betaLamTy _ k n =>
      simp only [eraseAnnot, subst0, eraseAnnot_substAt]
      exact ⟨_, .single (.appBeta (.rfl _) (.rfl _)), .refl _⟩
  | letSelfSubst n k =>
      simp only [eraseAnnot, subst0, eraseAnnot_substAt]
      exact ⟨_, .single (.letSelfBeta (.rfl _) (.rfl _)), .refl _⟩
  | unfoldFix k =>
      simp only [eraseAnnot, subst0, eraseAnnot_substAt]
      exact ⟨_, .single (.unfoldBeta (.rfl _)), .refl _⟩
  | annotDrop m _ =>
      exact ⟨eraseAnnot m, .refl _, .refl _⟩
  | congLetSelf _ _ ihn ihk =>
      obtain ⟨dn, hn₁, hn₂⟩ := ihn heq
      obtain ⟨dk, hk₁, hk₂⟩ := ihk (pushVar_eqs_empty _ heq)
      exact ⟨.letSelf dn dk, .congLetSelf hn₁ hk₁, .congLetSelf hn₂ hk₂⟩
  | congPi _ _ iha ihb =>
      obtain ⟨da, ha₁, ha₂⟩ := iha heq
      obtain ⟨db, hb₁, hb₂⟩ := ihb (pushVar_eqs_empty _ heq)
      exact ⟨.pi da db, .congPi ha₁ hb₁, .congPi ha₂ hb₂⟩
  | congLam _ ihk =>
      obtain ⟨dk, hk₁, hk₂⟩ := ihk (pushVar_eqs_empty _ heq)
      exact ⟨.lam dk, .congLam hk₁, .congLam hk₂⟩
  | congLamTy _ _ _ ihk =>
      obtain ⟨dk, hk₁, hk₂⟩ := ihk (pushVar_eqs_empty _ heq)
      exact ⟨.lam dk, .congLam hk₁, .congLam hk₂⟩
  | congApp _ _ ihm ihn =>
      obtain ⟨dm, hm₁, hm₂⟩ := ihm heq
      obtain ⟨dn, hn₁, hn₂⟩ := ihn heq
      exact ⟨.app dm dn, .congApp hm₁ hn₁, .congApp hm₂ hn₂⟩
  | congSelfTy _ ihb =>
      obtain ⟨db, hb₁, hb₂⟩ := ihb (pushVar_eqs_empty _ heq)
      exact ⟨.selfTy db, .congSelfTy hb₁, .congSelfTy hb₂⟩
  | congFix _ ihk =>
      obtain ⟨dk, hk₁, hk₂⟩ := ihk (pushVar_eqs_empty _ heq)
      exact ⟨.fix dk, .congFix hk₁, .congFix hk₂⟩
  | congUnfold _ ihm =>
      obtain ⟨dm, hm₁, hm₂⟩ := ihm heq
      exact ⟨.unfold dm, .congUnfold hm₁, .congUnfold hm₂⟩
  | congAnnot _ _ ihm _ =>
      exact ihm heq
  | congIdTy _ _ ihx ihy =>
      obtain ⟨dx, hx₁, hx₂⟩ := ihx heq
      obtain ⟨dy, hy₁, hy₂⟩ := ihy heq
      exact ⟨.idTy dx dy, .congIdTy hx₁ hy₁, .congIdTy hx₂ hy₂⟩

private theorem var_inv_aux {v d : Term} (h : ParRedStar v d) (i : Nat) (hv : v = .var i) :
    d = .var i := by
  induction h with
  | refl _ => exact hv
  | step hs _ ih =>
      subst hv
      cases hs
      exact ih rfl

theorem ParRedStar.var_inv {i : Nat} {d : Term} (h : ParRedStar (.var i) d) :
    d = .var i :=
  var_inv_aux h i rfl

private theorem selfTy_inv_aux {v d : Term} (h : ParRedStar v d) :
    (∃ b : Term, v = .selfTy b) → ∃ b' : Term, d = .selfTy b' := by
  induction h with
  | refl _ => intro hv; exact hv
  | step hs _ ih =>
      rintro ⟨b, rfl⟩
      cases hs with
      | @selfTy _ b₁ _ => exact ih ⟨b₁, rfl⟩

theorem ParRedStar.selfTy_inv {b d : Term} (h : ParRedStar (.selfTy b) d) :
    ∃ b' : Term, d = .selfTy b' :=
  selfTy_inv_aux h ⟨b, rfl⟩

/-- No neutral variable `.var i` is convertible with a self type `.selfTy b`
in an equation-free context (`Γ.eqs = []`). -/
theorem not_defEq_var_selfTy {Γ : Ctx} (heq : Γ.eqs = []) (i : Nat) (b : Term) :
    ¬ DefEq Γ (.var i) (.selfTy b) := by
  intro hDef
  obtain ⟨d, hVar, hSelf⟩ := hDef.joinable_of_empty_eqs heq
  have hd₁ : d = .var i := ParRedStar.var_inv hVar
  obtain ⟨b', hd₂⟩ := ParRedStar.selfTy_inv hSelf
  rw [hd₁] at hd₂
  cases hd₂

end Confluence

/-! ### Theorem 2: December 1 Self-Propagating Application Counterexample -/

section Dec1PropagatingApp

/-
  Formalization of Eduardo Rafael's December 1 self-propagating application rule
  (`eduardo_dec1_rules.jpg`):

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
    | fix {Γ : Ctx} {S K A B : Term} :
        DefEq Γ A (.selfTy B) →
        CheckSelfDec1 (Γ.pushVar (.selfTy B) (some S)) (.unfold (shift 0 1 S)) K B →
        CheckSelfDec1 Γ S (.fix K) A
    | refl {Γ : Ctx} {S x y A : Term} :
        DefEq Γ A (.idTy x y) →
        DefEq Γ x y →
        CheckSelfDec1 Γ S .refl A
    /-- Typed head check of `(λ(a : A) => K)(x)` when `x` is a variable of type `A`
        (used in Premise 1 `Γ, a : A | S ⊢ M(a) : B(a)` when `M = λ(a : A) => K`). -/
    | betaVar {Γ : Ctx} {S A K B : Term} {i : Nat} :
        CheckDec1 Γ (.var i) A →
        CheckSelfDec1 Γ S (subst0 K (.var i)) B →
        CheckSelfDec1 Γ S (.app (.lamTy A K) (.var i)) B
    /-- The December 1 self-propagating application rule (`eduardo_dec1_rules.jpg`):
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

/-- Context `[Unit : Type]` from `eduardo_dec1_rules.jpg` line 6. -/
def dec1Ctx : Ctx :=
  Ctx.empty.pushVar .univ

/-- `(λ(unit : Unit) => self(u) -> (unit == u))(fix(u) => refl())`
(`eduardo_dec1_rules.jpg`, line 7). -/
def dec1AppTerm : Term :=
  .app (.lamTy (.var 0) (.selfTy (.idTy (.var 1) (.var 0)))) (.fix .refl)

/-- Annotated 1-step β-reduct `self(u) -> ((fix(u) => refl() : Unit) == u)`
(`eduardo_dec1_rules.jpg`, line 10). -/
def dec1AnnotReduct : Term :=
  .selfTy (.idTy (.annot (.fix .refl) (.var 1)) (.var 0))

/-- Unannotated 1-step β-reduct `self(u) -> ((fix(u) => refl()) == u)`. -/
def dec1RawReduct : Term :=
  .selfTy (.idTy (.fix .refl) (.var 0))

theorem dec1_step_annot : Step dec1AppTerm dec1AnnotReduct :=
  Step.betaLamTyAnnot (.var 0) (.selfTy (.idTy (.var 1) (.var 0))) (.fix .refl)

theorem dec1_step_raw : Step dec1AppTerm dec1RawReduct :=
  Step.betaLamTy (.var 0) (.selfTy (.idTy (.var 1) (.var 0))) (.fix .refl)

/-- Before β-reduction, `dec1AppTerm` checks against `Type` with self `Unit`
in `dec1Ctx = [Unit : Type]`. -/
theorem dec1AppTerm_checks :
    CheckSelfDec1 dec1Ctx (.var 0) dec1AppTerm .univ := by
  -- Apply `propApp` with `A = .var 0` (`Unit`), `B = .univ` (`subst0 .univ _ = .univ`)
  refine CheckSelfDec1.propApp (A := .var 0) (B := .univ) ?_ ?_ ?_
  · -- `dec1Ctx |- Unit ⇐ Type`
    exact checkDec1_var dec1Ctx 0 .univ rfl
  · -- Premise 1: `[a : Unit, Unit : Type] | Unit |- (λ(unit : Unit) => self(u) -> (unit == u))(a) ⇐ Type`
    apply CheckSelfDec1.betaVar
    · exact checkDec1_var _ 0 (.var 1) rfl
    · -- `subst0 (.selfTy (.idTy (.var 1) (.var 0))) (.var 0) = .selfTy (.idTy (.var 1) (.var 0))`
      apply CheckSelfDec1.fromInferSelf
      refine InferSelfDec1.selfForm ?_ ?_
      · exact checkDec1_var _ 1 .univ rfl
      · -- In `[u : Unit, a : Unit, Unit : Type]`, `.var 1` is `a : Unit` (`.var 2`) and `.var 0` is `u : Unit` (`.var 2`)
        apply CheckDec1.checkToSelf
        -- Now in `[s : Type, u : Unit, a : Unit, Unit : Type]`, `.var 2` is `a : .var 3` and `.var 1` is `u : .var 3`
        refine CheckSelfDec1.fromInfer ?_ (.refl .univ)
        refine InferDec1.idTy (A := .var 3) (InferDec1.var rfl) ?_
        exact checkDec1_var _ 1 (.var 3) rfl
  · -- Premise 2: `[a : Unit, Unit : Type, Unit == M(a)] | a |- fix(u) => refl() ⇐ Unit`
    let appA : Term := .app (.lamTy (.var 1) (.selfTy (.idTy (.var 1) (.var 0)))) (.var 0)
    have hUnitEq :
        DefEq ((dec1Ctx.pushVar (.var 0)).pushEq (.var 1) appA)
          (.var 1) (.selfTy (.idTy (.var 1) (.var 0))) := by
      apply DefEq.trans (DefEq.ctxEq (rhs := appA) (.head _))
      exact DefEq.betaLamTy (.var 1) (.selfTy (.idTy (.var 1) (.var 0))) (.var 0)
    refine CheckSelfDec1.fix (B := .idTy (.var 1) (.var 0)) hUnitEq ?_
    refine CheckSelfDec1.refl (.refl _) ?_
    apply DefEq.symm
    exact DefEq.ctxEq (.head _)

/-- **Theorem 2 (`subject_reduction_fails_propagating_app`)**:
Under the December 1 self-propagating application rule (`eduardo_dec1_rules.jpg`),
`dec1AppTerm` checks against `Type` with self `Unit` in `[Unit : Type]`,
steps in 1 β-reduction step to both `dec1AnnotReduct` and `dec1RawReduct`,
and neither β-reduct is typable (neither with self `Unit` nor via standalone `CheckDec1`). -/
theorem subject_reduction_fails_propagating_app :
    CheckSelfDec1 dec1Ctx (.var 0) dec1AppTerm .univ ∧
    Step dec1AppTerm dec1AnnotReduct ∧
    Step dec1AppTerm dec1RawReduct ∧
    ¬ CheckSelfDec1 dec1Ctx (.var 0) dec1AnnotReduct .univ ∧
    ¬ CheckSelfDec1 dec1Ctx (.var 0) dec1RawReduct .univ := by
  refine ⟨dec1AppTerm_checks, dec1_step_annot, dec1_step_raw, ?_, ?_⟩
  · -- Annotated reduct `self(u) -> ((fix(u) => refl() : Unit) == u)` fails:
    intro hCS
    cases hCS with
    | fromInfer hInf _ => cases hInf
    | fromInferSelf hIS =>
        cases hIS with
        | selfForm _ hBody =>
            cases hBody with
            | checkToSelf hBodyCS =>
                cases hBodyCS with
                | fromInferSelf hBodyIS => cases hBodyIS
                | fromInfer hBodyInf _ =>
                    cases hBodyInf with
                    | idTy hLhsInf _ =>
                        cases hLhsInf with
                        | annot _ hFixChk =>
                            cases hFixChk with
                            | checkToSelf hFixCS =>
                                cases hFixCS with
                                | fromInfer hFixInf _ => cases hFixInf
                                | fromInferSelf hFixIS => cases hFixIS
                                | fix hEq _ =>
                                    -- Context has `eqs = []`, so `.var 3` (`Unit`) cannot convert to `.selfTy _`
                                    exact not_defEq_var_selfTy rfl 3 _ hEq
  · -- Unannotated reduct `self(u) -> ((fix(u) => refl()) == u)` also fails:
    intro hCS
    cases hCS with
    | fromInfer hInf _ => cases hInf
    | fromInferSelf hIS =>
        cases hIS with
        | selfForm _ hBody =>
            cases hBody with
            | checkToSelf hBodyCS =>
                cases hBodyCS with
                | fromInferSelf hBodyIS => cases hBodyIS
                | fromInfer hBodyInf _ =>
                    cases hBodyInf with
                    | idTy hFixInf _ => cases hFixInf

end Dec1PropagatingApp

end DisplayedSelf.Audit.SelfTypesAreGreat
