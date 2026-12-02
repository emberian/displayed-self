/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Syntax

/-!
# Operational Reduction, Parallel Confluence, & Conversion (`DisplayedSelf.Core.Reduction`)

This module mechanizes small-step operational evaluation (`Step`, `Steps`), Takahashi-style
parallel reduction (`ParRed`) and complete development (`completeDev`), Church–Rosser confluence
of definitional conversion (`Conv`), and head-constructor injectivity and disjointness for `λ_GDS`.

Crucially, general recursion (`fixComp`) unfolds **only** in operational evaluation (`Step.fixUnfold`)
and is strictly opaque in definitional type conversion (`ParRed` includes `ParRed.fixCong` and
omits `fixBeta`), keeping `Conv` confined to the normalizing pure/monadic-return fragment.
-/

namespace DisplayedSelf.Core

open DisplayedSelf.Core.Grades
open DisplayedSelf.Functorial.Dilemma (PolyDesc)

/-! ## Small-Step Operational Reduction (`Step`) -/

/-- Small-step operational semantics of unified `λ_GDS`, covering pure β/ι-reductions,
dependent displayed-algebra `indBox` induction, dependent-intersection projections,
monadic `bindComp`/`ret` sequencing, and runtime `fixComp` open-recursion unfolding. -/
inductive Step : Term → Term → Prop where
  | appFun {q : Grade} {f f' a : Term} :
      Step f f' → Step (.app q f a) (.app q f' a)
  | appBeta {q : Grade} {A body a : Term} :
      Step (.app q (.lam q A body) a) (subst0 a body)
  | letPairScrut {q r : Grade} {C s s' body : Term} :
      Step s s' → Step (.letPair q r C s body) (.letPair q r C s' body)
  | letPairBeta {q r : Grade} {C A B a b body : Term} :
      Step (.letPair q r C (.pair q A B a b) body) (subst2 a b body)
  | eqElimScrut {A C r x y p p' : Term} :
      Step p p' → Step (.eqElim A C r x y p) (.eqElim A C r x y p')
  | eqElimBeta {A C r x y z : Term} :
      Step (.eqElim A C r x y (.refl z)) r
  | absurdScrut {A e e' : Term} :
      Step e e' → Step (.absurd A e) (.absurd A e')
  | unitElimScrut {C u u' body : Term} :
      Step u u' → Step (.unitElim C u body) (.unitElim C u' body)
  | unitElimBeta {C body : Term} :
      Step (.unitElim C .star body) body
  | caseSumScrut {r : Grade} {C A B s s' l b : Term} :
      Step s s' → Step (.caseSum r C A B s l b) (.caseSum r C A B s' l b)
  | caseSumInl {r : Grade} {C A B A₀ B₀ a l b : Term} :
      Step (.caseSum r C A B (.inl A₀ B₀ a) l b) (subst0 a l)
  | caseSumInr {r : Grade} {C A B A₀ B₀ a l b : Term} :
      Step (.caseSum r C A B (.inr A₀ B₀ a) l b) (subst0 a b)
  | indBoxScrut {P : PolyDesc} {M step s s' : Term} :
      Step s s' → Step (.indBox P M step s) (.indBox P M step s')
  | indBoxBeta {P : PolyDesc} {M step v : Term} :
      Step (.indBox P M step (.roll P v))
        (.app .one (.app .zero step v)
          (liftAllPoly P (.box P) M
            (.lam .one (.box P)
              (.indBox P (rename (liftRen (· + 1)) M) (rename (· + 1) step) (.var 0))) v))
  | isectBaseCong {m m' : Term} :
      Step m m' → Step (.isectBase m) (.isectBase m')
  | isectBaseBeta {A B w p : Term} :
      Step (.isectBase (.isectIntro A B w p)) w
  | isectFiberCong {m m' : Term} :
      Step m m' → Step (.isectFiber m) (.isectFiber m')
  | isectFiberBeta {A B w p : Term} :
      Step (.isectFiber (.isectIntro A B w p)) p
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

theorem Steps.single {t₁ t₂ : Term} (h : Step t₁ t₂) : Steps t₁ t₂ :=
  Steps.step h (Steps.refl _)

/-- Substitution transports an evaluation step, including unfolding general recursion. -/
theorem Step.psubst {t u : Term} (h : Step t u) (θ : Nat → Term) :
    Step (Core.psubst θ t) (Core.psubst θ u) := by
  induction h <;> simp only [Core.psubst, psubst_subst0_comm, psubst_subst2_comm, psubst_liftAllPoly]
  case indBoxBeta P M step v =>
    rw [show Core.psubst (liftSub θ) (rename (· + 1) step) = _ from liftSubN_add 1 θ step,
      show Core.psubst (liftSub (liftSub θ)) (rename (liftRen (· + 1)) M) = _ from liftSubN_lift_add 1 θ M]
    exact .indBoxBeta
  all_goals solve | constructor | constructor <;> assumption

/-- Every evaluation of an open term remains valid at arbitrary actual arguments. -/
theorem Steps.psubst {t u : Term} (h : Steps t u) (θ : Nat → Term) :
    Steps (Core.psubst θ t) (Core.psubst θ u) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (hs.psubst θ) ih

theorem Steps.trans {t₁ t₂ t₃ : Term} (h₁ : Steps t₁ t₂) (h₂ : Steps t₂ t₃) :
    Steps t₁ t₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact Steps.step hs (ih h₂)

theorem Steps.appFun {q : Grade} {f f' a : Term} (h : Steps f f') :
    Steps (.app q f a) (.app q f' a) := by
  induction h with
  | refl _ => exact Steps.refl _
  | step hs _ ih => exact Steps.step (Step.appFun hs) ih

theorem Steps.letPairScrut {q r : Grade} {C s s' body : Term} (h : Steps s s') :
    Steps (.letPair q r C s body) (.letPair q r C s' body) := by
  induction h with
  | refl _ => exact Steps.refl _
  | step hs _ ih => exact Steps.step (Step.letPairScrut hs) ih

theorem Steps.unitElimScrut {C u u' body : Term} (h : Steps u u') :
    Steps (.unitElim C u body) (.unitElim C u' body) := by
  induction h with
  | refl _ => exact Steps.refl _
  | step hs _ ih => exact Steps.step (Step.unitElimScrut hs) ih

theorem Steps.caseSumScrut {r : Grade} {C A B s s' l b : Term} (h : Steps s s') :
    Steps (.caseSum r C A B s l b) (.caseSum r C A B s' l b) := by
  induction h with
  | refl _ => exact Steps.refl _
  | step hs _ ih => exact Steps.step (Step.caseSumScrut hs) ih

theorem Steps.indBoxScrut {P : PolyDesc} {M step s s' : Term} (h : Steps s s') :
    Steps (.indBox P M step s) (.indBox P M step s') := by
  induction h with
  | refl _ => exact Steps.refl _
  | step hs _ ih => exact Steps.step (Step.indBoxScrut hs) ih

theorem Steps.retCong {e e' : Term} (h : Steps e e') :
    Steps (.ret e) (.ret e') := by
  induction h with
  | refl _ => exact Steps.refl _
  | step hs _ ih => exact Steps.step (Step.retCong hs) ih

theorem Steps.bindLeft {q : Grade} {m m' k : Term} (h : Steps m m') :
    Steps (.bindComp q m k) (.bindComp q m' k) := by
  induction h with
  | refl _ => exact Steps.refl _
  | step hs _ ih => exact Steps.step (Step.bindLeft hs) ih

/-! ## Parallel Reduction (`ParRed`), Complete Development, & Confluence (`Conv`) -/

/-- Parallel reduction across all subterms (Takahashi 1995) for the pure/monadic-return fragment
of `λ_GDS`. Notice `fixComp` has `fixCong` ONLY (no `fixBeta`), keeping general recursion opaque
inside definitional type conversion `Conv`. -/
inductive ParRed : Term → Term → Prop where
  | var (i : Nat) : ParRed (.var i) (.var i)
  | univ (l : Nat) : ParRed (.univ l) (.univ l)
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
  | eqTy {A A' x x' y y' : Term} :
      ParRed A A' → ParRed x x' → ParRed y y' →
      ParRed (.eqTy A x y) (.eqTy A' x' y')
  | reflCong {x x' : Term} : ParRed x x' → ParRed (.refl x) (.refl x')
  | eqElimCong {A A' C C' r r' x x' y y' p p' : Term} :
      ParRed A A' → ParRed C C' → ParRed r r' → ParRed x x' → ParRed y y' → ParRed p p' →
      ParRed (.eqElim A C r x y p) (.eqElim A' C' r' x' y' p')
  | eqElimBeta {A C r r' x y z : Term} :
      ParRed r r' → ParRed (.eqElim A C r x y (.refl z)) r'
  | empty : ParRed .empty .empty
  | absurdCong {A A' e e' : Term} :
      ParRed A A' → ParRed e e' → ParRed (.absurd A e) (.absurd A' e')
  | unitTy : ParRed .unitTy .unitTy
  | star : ParRed .star .star
  | unitElimCong {C C' u u' b b' : Term} :
      ParRed C C' → ParRed u u' → ParRed b b' →
      ParRed (.unitElim C u b) (.unitElim C' u' b')
  | unitElimBeta {C b b' : Term} :
      ParRed b b' → ParRed (.unitElim C .star b) b'
  | sumTy {A A' B B' : Term} :
      ParRed A A' → ParRed B B' → ParRed (.sumTy A B) (.sumTy A' B')
  | inl {A A' B B' a a' : Term} :
      ParRed A A' → ParRed B B' → ParRed a a' →
      ParRed (.inl A B a) (.inl A' B' a')
  | inr {A A' B B' b b' : Term} :
      ParRed A A' → ParRed B B' → ParRed b b' →
      ParRed (.inr A B b) (.inr A' B' b')
  | caseSumCong {r : Grade} {C C' A A' B B' s s' l l' b b' : Term} :
      ParRed C C' → ParRed A A' → ParRed B B' → ParRed s s' → ParRed l l' → ParRed b b' →
      ParRed (.caseSum r C A B s l b) (.caseSum r C' A' B' s' l' b')
  | caseSumInl {r : Grade} {C A B A₀ B₀ a a' l l' b : Term} :
      ParRed a a' → ParRed l l' →
      ParRed (.caseSum r C A B (.inl A₀ B₀ a) l b) (subst0 a' l')
  | caseSumInr {r : Grade} {C A B A₀ B₀ a a' l b b' : Term} :
      ParRed a a' → ParRed b b' →
      ParRed (.caseSum r C A B (.inr A₀ B₀ a) l b) (subst0 a' b')
  | box (P : PolyDesc) : ParRed (.box P) (.box P)
  | roll {P : PolyDesc} {a a' : Term} : ParRed a a' → ParRed (.roll P a) (.roll P a')
  | indBoxCong {P : PolyDesc} {M M' step step' s s' : Term} :
      ParRed M M' → ParRed step step' → ParRed s s' →
      ParRed (.indBox P M step s) (.indBox P M' step' s')
  | indBoxBeta {P : PolyDesc} {M M' step step' v v' : Term} :
      ParRed M M' → ParRed step step' → ParRed v v' →
      ParRed (.indBox P M step (.roll P v))
        (.app .one (.app .zero step' v')
          (liftAllPoly P (.box P) M'
            (.lam .one (.box P)
              (.indBox P (rename (liftRen (· + 1)) M') (rename (· + 1) step') (.var 0))) v'))
  | isect {A A' B B' : Term} :
      ParRed A A' → ParRed B B' → ParRed (.isect A B) (.isect A' B')
  | isectIntro {A A' B B' w w' p p' : Term} :
      ParRed A A' → ParRed B B' → ParRed w w' → ParRed p p' →
      ParRed (.isectIntro A B w p) (.isectIntro A' B' w' p')
  | isectBaseCong {m m' : Term} :
      ParRed m m' → ParRed (.isectBase m) (.isectBase m')
  | isectBaseBeta {A B w w' p : Term} :
      ParRed w w' → ParRed (.isectBase (.isectIntro A B w p)) w'
  | isectFiberCong {m m' : Term} :
      ParRed m m' → ParRed (.isectFiber m) (.isectFiber m')
  | isectFiberBeta {A B w p p' : Term} :
      ParRed p p' → ParRed (.isectFiber (.isectIntro A B w p)) p'
  | comp {A A' : Term} : ParRed A A' → ParRed (.comp A) (.comp A')
  | ret {e e' : Term} : ParRed e e' → ParRed (.ret e) (.ret e')
  | bindCong {q : Grade} {m m' k k' : Term} :
      ParRed m m' → ParRed k k' → ParRed (.bindComp q m k) (.bindComp q m' k')
  | bindRet {q : Grade} {v v' k k' : Term} :
      ParRed v v' → ParRed k k' → ParRed (.bindComp q (.ret v) k) (subst0 v' k')
  | fixCong {A A' body body' : Term} :
      ParRed A A' → ParRed body body' → ParRed (.fixComp A body) (.fixComp A' body')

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
  | eqTy _ _ _ ihA ihx ihy => exact ParRed.eqTy ihA ihx ihy
  | refl _ ihx => exact ParRed.reflCong ihx
  | eqElim _ _ _ _ _ _ ihA ihC ihr ihx ihy ihp => exact ParRed.eqElimCong ihA ihC ihr ihx ihy ihp
  | empty => exact ParRed.empty
  | absurd _ _ ihA ihe => exact ParRed.absurdCong ihA ihe
  | unitTy => exact ParRed.unitTy
  | star => exact ParRed.star
  | unitElim _ _ _ ihC ihu ihb => exact ParRed.unitElimCong ihC ihu ihb
  | sumTy _ _ ihA ihB => exact ParRed.sumTy ihA ihB
  | inl _ _ _ ihA ihB iha => exact ParRed.inl ihA ihB iha
  | inr _ _ _ ihA ihB ihb => exact ParRed.inr ihA ihB ihb
  | caseSum _ _ _ _ _ _ _ ihC ihA ihB ihs ihl ihb =>
      exact ParRed.caseSumCong ihC ihA ihB ihs ihl ihb
  | box P => exact ParRed.box P
  | roll _ _ iha => exact ParRed.roll iha
  | indBox _ _ _ _ ihM ihst ihs => exact ParRed.indBoxCong ihM ihst ihs
  | isect _ _ ihA ihB => exact ParRed.isect ihA ihB
  | isectIntro _ _ _ _ ihA ihB ihw ihp => exact ParRed.isectIntro ihA ihB ihw ihp
  | isectBase _ ihm => exact ParRed.isectBaseCong ihm
  | isectFiber _ ihm => exact ParRed.isectFiberCong ihm
  | comp _ ihA => exact ParRed.comp ihA
  | ret _ ihe => exact ParRed.ret ihe
  | bindComp _ _ _ ihm ihk => exact ParRed.bindCong ihm ihk
  | fixComp _ _ ihA ihb => exact ParRed.fixCong ihA ihb

theorem ParRed.rename {t t' : Term} (ξ : Nat → Nat) (h : ParRed t t') :
    ParRed (Core.rename ξ t) (Core.rename ξ t') := by
  induction h generalizing ξ with
  | var i => exact ParRed.var (ξ i)
  | univ l => exact ParRed.univ l
  | pi _ _ ihA ihB => exact ParRed.pi (ihA ξ) (ihB (liftRen ξ))
  | lam _ _ ihA ihB => exact ParRed.lam (ihA ξ) (ihB (liftRen ξ))
  | appCong _ _ ihf iha => exact ParRed.appCong (ihf ξ) (iha ξ)
  | @appBeta q A body body' a a' _ _ ihb iha =>
    rw [rename_subst0_comm]
    exact ParRed.appBeta (ihb (liftRen ξ)) (iha ξ)
  | sigma _ _ ihA ihB => exact ParRed.sigma (ihA ξ) (ihB (liftRen ξ))
  | pair _ _ _ _ ihA ihB iha ihb =>
    exact ParRed.pair (ihA ξ) (ihB (liftRen ξ)) (iha ξ) (ihb ξ)
  | letPairCong _ _ _ ihC ihs ihb =>
    exact ParRed.letPairCong (ihC (liftRen ξ)) (ihs ξ) (ihb (liftRen (liftRen ξ)))
  | @letPairBeta q r C A B a a' b b' body body' _ _ _ iha ihb ihbody =>
    have hcomm : Core.rename ξ (subst2 a' b' body') =
        subst2 (Core.rename ξ a') (Core.rename ξ b')
          (Core.rename (liftRen (liftRen ξ)) body') := by
      subst_comm i
      cases i with
      | zero => rfl
      | succ i => cases i <;> rfl
    rw [hcomm]
    exact ParRed.letPairBeta (iha ξ) (ihb ξ) (ihbody (liftRen (liftRen ξ)))
  | eqTy _ _ _ ihA ihx ihy => exact ParRed.eqTy (ihA ξ) (ihx ξ) (ihy ξ)
  | reflCong _ ihx => exact ParRed.reflCong (ihx ξ)
  | eqElimCong _ _ _ _ _ _ ihA ihC ihr ihx ihy ihp =>
    exact ParRed.eqElimCong (ihA ξ) (ihC (liftRen ξ)) (ihr ξ) (ihx ξ) (ihy ξ) (ihp ξ)
  | eqElimBeta _ ihr => exact ParRed.eqElimBeta (ihr ξ)
  | empty => exact ParRed.empty
  | absurdCong _ _ ihA ihe => exact ParRed.absurdCong (ihA ξ) (ihe ξ)
  | unitTy => exact ParRed.unitTy
  | star => exact ParRed.star
  | unitElimCong _ _ _ ihC ihu ihb =>
    exact ParRed.unitElimCong (ihC (liftRen ξ)) (ihu ξ) (ihb ξ)
  | unitElimBeta _ ihb => exact ParRed.unitElimBeta (ihb ξ)
  | sumTy _ _ ihA ihB => exact ParRed.sumTy (ihA ξ) (ihB ξ)
  | inl _ _ _ ihA ihB iha => exact ParRed.inl (ihA ξ) (ihB ξ) (iha ξ)
  | inr _ _ _ ihA ihB ihb => exact ParRed.inr (ihA ξ) (ihB ξ) (ihb ξ)
  | caseSumCong _ _ _ _ _ _ ihC ihA ihB ihs ihl ihb =>
    exact ParRed.caseSumCong (ihC (liftRen ξ)) (ihA ξ) (ihB ξ) (ihs ξ)
      (ihl (liftRen ξ)) (ihb (liftRen ξ))
  | @caseSumInl r C A B A₀ B₀ a a' l l' b _ _ iha ihl =>
    rw [rename_subst0_comm]
    exact ParRed.caseSumInl (iha ξ) (ihl (liftRen ξ))
  | @caseSumInr r C A B A₀ B₀ a a' l b b' _ _ iha ihb =>
    rw [rename_subst0_comm]
    exact ParRed.caseSumInr (iha ξ) (ihb (liftRen ξ))
  | box P => exact ParRed.box P
  | roll _ iha => exact ParRed.roll (iha ξ)
  | indBoxCong _ _ _ ihM ihst ihs => exact ParRed.indBoxCong (ihM (liftRen ξ)) (ihst ξ) (ihs ξ)
  | @indBoxBeta P M M' step step' v v' _ _ _ ihM ihst ihv =>
    have hshift1 : ∀ u, Core.rename (liftRen ξ) (Core.rename (· + 1) u) =
        Core.rename (· + 1) (Core.rename ξ u) := by
      intro u; rw [rename_rename, rename_rename]; rfl
    have hshiftM : Core.rename (liftRen (liftRen ξ)) (Core.rename (liftRen (· + 1)) M') =
        Core.rename (liftRen (· + 1)) (Core.rename (liftRen ξ) M') := by
      rw [rename_rename, rename_rename]
      exact rename_ext M' (fun | 0 => rfl | _ + 1 => rfl)
    simp only [Core.rename, rename_liftAllPoly, liftRen, hshift1, hshiftM]
    exact ParRed.indBoxBeta (ihM (liftRen ξ)) (ihst ξ) (ihv ξ)
  | isect _ _ ihA ihB => exact ParRed.isect (ihA ξ) (ihB (liftRen ξ))
  | isectIntro _ _ _ _ ihA ihB ihw ihp =>
    exact ParRed.isectIntro (ihA ξ) (ihB (liftRen ξ)) (ihw ξ) (ihp ξ)
  | isectBaseCong _ ihm => exact ParRed.isectBaseCong (ihm ξ)
  | isectBaseBeta _ ihw => exact ParRed.isectBaseBeta (ihw ξ)
  | isectFiberCong _ ihm => exact ParRed.isectFiberCong (ihm ξ)
  | isectFiberBeta _ ihp => exact ParRed.isectFiberBeta (ihp ξ)
  | comp _ ihA => exact ParRed.comp (ihA ξ)
  | ret _ ihe => exact ParRed.ret (ihe ξ)
  | bindCong _ _ ihm ihk => exact ParRed.bindCong (ihm ξ) (ihk (liftRen ξ))
  | @bindRet q v v' k k' _ _ ihv ihk =>
    rw [rename_subst0_comm]
    exact ParRed.bindRet (ihv ξ) (ihk (liftRen ξ))
  | fixCong _ _ ihA ihb => exact ParRed.fixCong (ihA ξ) (ihb (liftRen ξ))

theorem ParRed.liftSub {σ σ' : Nat → Term} (h : ∀ i, ParRed (σ i) (σ' i)) :
    ∀ i, ParRed (Core.liftSub σ i) (Core.liftSub σ' i)
  | 0     => ParRed.var 0
  | i + 1 => ParRed.rename (· + 1) (h i)

theorem ParRed.psubst {σ σ' : Nat → Term} {t t' : Term}
    (hσ : ∀ i, ParRed (σ i) (σ' i)) (ht : ParRed t t') :
    ParRed (Core.psubst σ t) (Core.psubst σ' t') := by
  induction ht generalizing σ σ' with
  | var i => exact hσ i
  | univ l => exact ParRed.univ l
  | pi _ _ ihA ihB => exact ParRed.pi (ihA hσ) (ihB (ParRed.liftSub hσ))
  | lam _ _ ihA ihB => exact ParRed.lam (ihA hσ) (ihB (ParRed.liftSub hσ))
  | appCong _ _ ihf iha => exact ParRed.appCong (ihf hσ) (iha hσ)
  | @appBeta q A body body' a a' _ _ ihb iha =>
    rw [psubst_subst0_comm]
    exact ParRed.appBeta (ihb (ParRed.liftSub hσ)) (iha hσ)
  | sigma _ _ ihA ihB => exact ParRed.sigma (ihA hσ) (ihB (ParRed.liftSub hσ))
  | pair _ _ _ _ ihA ihB iha ihb =>
    exact ParRed.pair (ihA hσ) (ihB (ParRed.liftSub hσ)) (iha hσ) (ihb hσ)
  | letPairCong _ _ _ ihC ihs ihb =>
    exact ParRed.letPairCong (ihC (ParRed.liftSub hσ)) (ihs hσ)
      (ihb (ParRed.liftSub (ParRed.liftSub hσ)))
  | @letPairBeta q r C A B a a' b b' body body' _ _ _ iha ihb ihbody =>
    rw [psubst_subst2_comm]
    exact ParRed.letPairBeta (iha hσ) (ihb hσ) (ihbody (ParRed.liftSub (ParRed.liftSub hσ)))
  | eqTy _ _ _ ihA ihx ihy => exact ParRed.eqTy (ihA hσ) (ihx hσ) (ihy hσ)
  | reflCong _ ihx => exact ParRed.reflCong (ihx hσ)
  | eqElimCong _ _ _ _ _ _ ihA ihC ihr ihx ihy ihp =>
    exact ParRed.eqElimCong (ihA hσ) (ihC (ParRed.liftSub hσ)) (ihr hσ) (ihx hσ) (ihy hσ) (ihp hσ)
  | eqElimBeta _ ihr => exact ParRed.eqElimBeta (ihr hσ)
  | empty => exact ParRed.empty
  | absurdCong _ _ ihA ihe => exact ParRed.absurdCong (ihA hσ) (ihe hσ)
  | unitTy => exact ParRed.unitTy
  | star => exact ParRed.star
  | unitElimCong _ _ _ ihC ihu ihb =>
    exact ParRed.unitElimCong (ihC (ParRed.liftSub hσ)) (ihu hσ) (ihb hσ)
  | unitElimBeta _ ihb => exact ParRed.unitElimBeta (ihb hσ)
  | sumTy _ _ ihA ihB => exact ParRed.sumTy (ihA hσ) (ihB hσ)
  | inl _ _ _ ihA ihB iha => exact ParRed.inl (ihA hσ) (ihB hσ) (iha hσ)
  | inr _ _ _ ihA ihB ihb => exact ParRed.inr (ihA hσ) (ihB hσ) (ihb hσ)
  | caseSumCong _ _ _ _ _ _ ihC ihA ihB ihs ihl ihb =>
    exact ParRed.caseSumCong (ihC (ParRed.liftSub hσ)) (ihA hσ) (ihB hσ) (ihs hσ)
      (ihl (ParRed.liftSub hσ)) (ihb (ParRed.liftSub hσ))
  | @caseSumInl r C A B A₀ B₀ a a' l l' b _ _ iha ihl =>
    rw [psubst_subst0_comm]
    exact ParRed.caseSumInl (iha hσ) (ihl (ParRed.liftSub hσ))
  | @caseSumInr r C A B A₀ B₀ a a' l b b' _ _ iha ihb =>
    rw [psubst_subst0_comm]
    exact ParRed.caseSumInr (iha hσ) (ihb (ParRed.liftSub hσ))
  | box P => exact ParRed.box P
  | roll _ iha => exact ParRed.roll (iha hσ)
  | indBoxCong _ _ _ ihM ihst ihs =>
    exact ParRed.indBoxCong (ihM (ParRed.liftSub hσ)) (ihst hσ) (ihs hσ)
  | @indBoxBeta P M M' step step' v v' _ _ _ ihM ihst ihv =>
    simp only [Core.psubst, psubst_liftAllPoly]
    rw [show Core.psubst (Core.liftSub σ') (Core.rename (· + 1) step') = _ from liftSubN_add 1 σ' step',
      show Core.psubst (Core.liftSub (Core.liftSub σ')) (Core.rename (liftRen (· + 1)) M') = _ from
        liftSubN_lift_add 1 σ' M']
    exact ParRed.indBoxBeta (ihM (ParRed.liftSub hσ)) (ihst hσ) (ihv hσ)
  | isect _ _ ihA ihB => exact ParRed.isect (ihA hσ) (ihB (ParRed.liftSub hσ))
  | isectIntro _ _ _ _ ihA ihB ihw ihp =>
    exact ParRed.isectIntro (ihA hσ) (ihB (ParRed.liftSub hσ)) (ihw hσ) (ihp hσ)
  | isectBaseCong _ ihm => exact ParRed.isectBaseCong (ihm hσ)
  | isectBaseBeta _ ihw => exact ParRed.isectBaseBeta (ihw hσ)
  | isectFiberCong _ ihm => exact ParRed.isectFiberCong (ihm hσ)
  | isectFiberBeta _ ihp => exact ParRed.isectFiberBeta (ihp hσ)
  | comp _ ihA => exact ParRed.comp (ihA hσ)
  | ret _ ihe => exact ParRed.ret (ihe hσ)
  | bindCong _ _ ihm ihk => exact ParRed.bindCong (ihm hσ) (ihk (ParRed.liftSub hσ))
  | @bindRet q v v' k k' _ _ ihv ihk =>
    rw [psubst_subst0_comm]
    exact ParRed.bindRet (ihv hσ) (ihk (ParRed.liftSub hσ))
  | fixCong _ _ ihA ihb => exact ParRed.fixCong (ihA hσ) (ihb (ParRed.liftSub hσ))

theorem ParRed.subst0 {u u' t t' : Term} (hu : ParRed u u') (ht : ParRed t t') :
    ParRed (Core.subst0 u t) (Core.subst0 u' t') :=
  ParRed.psubst (fun | 0 => hu | i + 1 => ParRed.var i) ht

theorem ParRed.subst2 {a a' b b' t t' : Term}
    (ha : ParRed a a') (hb : ParRed b b') (ht : ParRed t t') :
    ParRed (Core.subst2 a b t) (Core.subst2 a' b' t') :=
  ParRed.psubst (fun | 0 => hb | 1 => ha | i + 2 => ParRed.var i) ht

theorem ParRed.interpPoly (P : PolyDesc) {X X' : Term} (hX : ParRed X X') :
    ParRed (Core.interpPoly P X) (Core.interpPoly P X') := by
  induction P with
  | void => exact ParRed.empty
  | unit => exact ParRed.unitTy
  | recVar => exact hX
  | sum P₁ P₂ ih₁ ih₂ => exact ParRed.sumTy ih₁ ih₂
  | prod P₁ P₂ ih₁ ih₂ => exact ParRed.sigma ih₁ (ParRed.rename (· + 1) ih₂)

theorem ParRed.allPoly (Q : PolyDesc) {X X' M M' v v' : Term}
    (hX : ParRed X X') (hM : ParRed M M') (hv : ParRed v v') :
    ParRed (Core.allPoly Q X M v) (Core.allPoly Q X' M' v') := by
  induction Q generalizing X X' M M' v v' with
  | void => exact ParRed.empty
  | unit => exact ParRed.sigma (ParRed.eqTy ParRed.unitTy ParRed.star hv) ParRed.unitTy
  | recVar => exact ParRed.subst0 hv hM
  | sum Q₁ Q₂ ih₁ ih₂ =>
    have hA₁ := ParRed.interpPoly Q₁ hX
    have hA₂ := ParRed.interpPoly Q₂ hX
    have hS  := ParRed.sumTy hA₁ hA₂
    exact ParRed.sumTy
      (ParRed.sigma hA₁
        (ParRed.sigma
          (ParRed.eqTy (ParRed.rename (· + 1) hS)
            (ParRed.inl (ParRed.rename (· + 1) hA₁) (ParRed.rename (· + 1) hA₂) (ParRed.var 0))
            (ParRed.rename (· + 1) hv))
          (ih₁ (ParRed.rename (· + 2) hX) (ParRed.rename (liftRen (· + 2)) hM) (ParRed.var 1))))
      (ParRed.sigma hA₂
        (ParRed.sigma
          (ParRed.eqTy (ParRed.rename (· + 1) hS)
            (ParRed.inr (ParRed.rename (· + 1) hA₁) (ParRed.rename (· + 1) hA₂) (ParRed.var 0))
            (ParRed.rename (· + 1) hv))
          (ih₂ (ParRed.rename (· + 2) hX) (ParRed.rename (liftRen (· + 2)) hM) (ParRed.var 1))))
  | prod Q₁ Q₂ ih₁ ih₂ =>
    have hA₁ := ParRed.interpPoly Q₁ hX
    have hA₂ := ParRed.interpPoly Q₂ hX
    have hPr := ParRed.sigma (q := .one) hA₁ (ParRed.rename (· + 1) hA₂)
    exact ParRed.sigma hA₁
      (ParRed.sigma (ParRed.rename (· + 1) hA₂)
        (ParRed.sigma
          (ParRed.eqTy (ParRed.rename (· + 2) hPr)
            (ParRed.pair (ParRed.rename (· + 2) hA₁)
              (ParRed.rename (liftRen (· + 2)) (ParRed.rename (· + 1) hA₂))
              (ParRed.var 1) (ParRed.var 0))
            (ParRed.rename (· + 2) hv))
          (ParRed.sigma
            (ih₁ (ParRed.rename (· + 3) hX) (ParRed.rename (liftRen (· + 3)) hM) (ParRed.var 2))
            (ParRed.rename (· + 1)
              (ih₂ (ParRed.rename (· + 3) hX) (ParRed.rename (liftRen (· + 3)) hM) (ParRed.var 1))))))

theorem ParRed.liftAllPoly (Q : PolyDesc) {X X' M M' f f' v v' : Term}
    (hX : ParRed X X') (hM : ParRed M M') (hf : ParRed f f') (hv : ParRed v v') :
    ParRed (Core.liftAllPoly Q X M f v) (Core.liftAllPoly Q X' M' f' v') := by
  induction Q generalizing X X' M M' f f' v v' with
  | void => exact hv
  | unit =>
    exact ParRed.unitElimCong
      (ParRed.allPoly .unit (ParRed.rename (· + 1) hX) (ParRed.rename (liftRen (· + 1)) hM)
        (ParRed.var 0))
      hv
      (ParRed.pair (ParRed.eqTy ParRed.unitTy ParRed.star ParRed.star) ParRed.unitTy
        (ParRed.reflCong ParRed.star) ParRed.star)
  | recVar => exact ParRed.appCong hf hv
  | sum Q₁ Q₂ ih₁ ih₂ =>
    have hX₁ := ParRed.rename (· + 1) hX
    have hM₁ := ParRed.rename (liftRen (· + 1)) hM
    have hA₁ := ParRed.interpPoly Q₁ hX
    have hA₂ := ParRed.interpPoly Q₂ hX
    have hA₁₁ := ParRed.interpPoly Q₁ hX₁
    have hA₂₁ := ParRed.interpPoly Q₂ hX₁
    have hS₁ := ParRed.sumTy hA₁₁ hA₂₁
    have hvL := ParRed.inl hA₁₁ hA₂₁ (ParRed.var 0)
    have hvR := ParRed.inr hA₁₁ hA₂₁ (ParRed.var 0)
    have hLcod : ∀ {t t'}, ParRed t t' →
        ParRed
          (.sigma .zero (.eqTy (Core.rename (· + 1) (.sumTy (Core.interpPoly Q₁ (Core.rename (· + 1) X)) (Core.interpPoly Q₂ (Core.rename (· + 1) X))))
            (.inl (Core.rename (· + 1) (Core.interpPoly Q₁ (Core.rename (· + 1) X))) (Core.rename (· + 1) (Core.interpPoly Q₂ (Core.rename (· + 1) X))) (.var 0))
            (Core.rename (· + 1) t))
            (Core.allPoly Q₁ (Core.rename (· + 2) (Core.rename (· + 1) X)) (Core.rename (liftRen (· + 2)) (Core.rename (liftRen (· + 1)) M)) (.var 1)))
          (.sigma .zero (.eqTy (Core.rename (· + 1) (.sumTy (Core.interpPoly Q₁ (Core.rename (· + 1) X')) (Core.interpPoly Q₂ (Core.rename (· + 1) X'))))
            (.inl (Core.rename (· + 1) (Core.interpPoly Q₁ (Core.rename (· + 1) X'))) (Core.rename (· + 1) (Core.interpPoly Q₂ (Core.rename (· + 1) X'))) (.var 0))
            (Core.rename (· + 1) t'))
            (Core.allPoly Q₁ (Core.rename (· + 2) (Core.rename (· + 1) X')) (Core.rename (liftRen (· + 2)) (Core.rename (liftRen (· + 1)) M')) (.var 1))) :=
      fun ht => ParRed.sigma
        (ParRed.eqTy (ParRed.rename (· + 1) hS₁)
          (ParRed.inl (ParRed.rename (· + 1) hA₁₁) (ParRed.rename (· + 1) hA₂₁) (ParRed.var 0))
          (ParRed.rename (· + 1) ht))
        (ParRed.allPoly Q₁ (ParRed.rename (· + 2) hX₁) (ParRed.rename (liftRen (· + 2)) hM₁) (ParRed.var 1))
    have hRcod : ∀ {t t'}, ParRed t t' →
        ParRed
          (.sigma .zero (.eqTy (Core.rename (· + 1) (.sumTy (Core.interpPoly Q₁ (Core.rename (· + 1) X)) (Core.interpPoly Q₂ (Core.rename (· + 1) X))))
            (.inr (Core.rename (· + 1) (Core.interpPoly Q₁ (Core.rename (· + 1) X))) (Core.rename (· + 1) (Core.interpPoly Q₂ (Core.rename (· + 1) X))) (.var 0))
            (Core.rename (· + 1) t))
            (Core.allPoly Q₂ (Core.rename (· + 2) (Core.rename (· + 1) X)) (Core.rename (liftRen (· + 2)) (Core.rename (liftRen (· + 1)) M)) (.var 1)))
          (.sigma .zero (.eqTy (Core.rename (· + 1) (.sumTy (Core.interpPoly Q₁ (Core.rename (· + 1) X')) (Core.interpPoly Q₂ (Core.rename (· + 1) X'))))
            (.inr (Core.rename (· + 1) (Core.interpPoly Q₁ (Core.rename (· + 1) X'))) (Core.rename (· + 1) (Core.interpPoly Q₂ (Core.rename (· + 1) X'))) (.var 0))
            (Core.rename (· + 1) t'))
            (Core.allPoly Q₂ (Core.rename (· + 2) (Core.rename (· + 1) X')) (Core.rename (liftRen (· + 2)) (Core.rename (liftRen (· + 1)) M')) (.var 1))) :=
      fun ht => ParRed.sigma
        (ParRed.eqTy (ParRed.rename (· + 1) hS₁)
          (ParRed.inr (ParRed.rename (· + 1) hA₁₁) (ParRed.rename (· + 1) hA₂₁) (ParRed.var 0))
          (ParRed.rename (· + 1) ht))
        (ParRed.allPoly Q₂ (ParRed.rename (· + 2) hX₁) (ParRed.rename (liftRen (· + 2)) hM₁) (ParRed.var 1))
    exact ParRed.caseSumCong
      (ParRed.allPoly (.sum Q₁ Q₂) hX₁ hM₁ (ParRed.var 0)) hA₁ hA₂ hv
      (ParRed.inl (ParRed.sigma hA₁₁ (hLcod hvL)) (ParRed.sigma hA₂₁ (hRcod hvL))
        (ParRed.pair hA₁₁ (hLcod hvL) (ParRed.var 0)
          (ParRed.pair (ParRed.eqTy hS₁ hvL hvL)
            (ParRed.allPoly Q₁ (ParRed.rename (· + 1) hX₁) (ParRed.rename (liftRen (· + 1)) hM₁) (ParRed.var 1))
            (ParRed.reflCong hvL)
            (ih₁ hX₁ hM₁ (ParRed.rename (· + 1) hf) (ParRed.var 0)))))
      (ParRed.inr (ParRed.sigma hA₁₁ (hLcod hvR)) (ParRed.sigma hA₂₁ (hRcod hvR))
        (ParRed.pair hA₂₁ (hRcod hvR) (ParRed.var 0)
          (ParRed.pair (ParRed.eqTy hS₁ hvR hvR)
            (ParRed.allPoly Q₂ (ParRed.rename (· + 1) hX₁) (ParRed.rename (liftRen (· + 1)) hM₁) (ParRed.var 1))
            (ParRed.reflCong hvR)
            (ih₂ hX₁ hM₁ (ParRed.rename (· + 1) hf) (ParRed.var 0)))))
  | prod Q₁ Q₂ ih₁ ih₂ =>
    have hX₁ := ParRed.rename (· + 1) hX
    have hM₁ := ParRed.rename (liftRen (· + 1)) hM
    have hX₂ := ParRed.rename (· + 2) hX
    have hM₂ := ParRed.rename (liftRen (· + 2)) hM
    have hA₁₂ := ParRed.interpPoly Q₁ hX₂
    have hA₂₂ := ParRed.interpPoly Q₂ hX₂
    have hPr₂ := ParRed.sigma (q := .one) hA₁₂ (ParRed.rename (· + 1) hA₂₂)
    have hvP := ParRed.pair (q := .one) hA₁₂ (ParRed.rename (· + 1) hA₂₂) (ParRed.var 1) (ParRed.var 0)
    have hCod1 := ParRed.sigma (q := .zero) (ParRed.rename (· + 1) hA₂₂)
      (ParRed.sigma (q := .zero)
        (ParRed.eqTy (ParRed.rename (· + 2) hPr₂)
          (ParRed.pair (q := .one) (ParRed.rename (· + 2) hA₁₂)
            (ParRed.rename (liftRen (· + 2)) (ParRed.rename (· + 1) hA₂₂))
            (ParRed.var 1) (ParRed.var 0))
          (ParRed.rename (· + 2) hvP))
        (ParRed.sigma (q := .one)
          (ParRed.allPoly Q₁ (ParRed.rename (· + 3) hX₂) (ParRed.rename (liftRen (· + 3)) hM₂) (ParRed.var 2))
          (ParRed.rename (· + 1)
            (ParRed.allPoly Q₂ (ParRed.rename (· + 3) hX₂) (ParRed.rename (liftRen (· + 3)) hM₂) (ParRed.var 1)))))
    have hCod2 := ParRed.sigma (q := .zero)
      (ParRed.eqTy (ParRed.rename (· + 1) hPr₂)
        (ParRed.pair (q := .one) (ParRed.rename (· + 1) hA₁₂)
          (ParRed.rename (liftRen (· + 1)) (ParRed.rename (· + 1) hA₂₂))
          (ParRed.var 2) (ParRed.var 0))
        (ParRed.rename (· + 1) hvP))
      (ParRed.sigma (q := .one)
        (ParRed.allPoly Q₁ (ParRed.rename (· + 2) hX₂) (ParRed.rename (liftRen (· + 2)) hM₂) (ParRed.var 3))
        (ParRed.rename (· + 1)
          (ParRed.allPoly Q₂ (ParRed.rename (· + 2) hX₂) (ParRed.rename (liftRen (· + 2)) hM₂) (ParRed.var 1))))
    have hCod3 := ParRed.sigma (q := .one)
      (ParRed.allPoly Q₁ (ParRed.rename (· + 1) hX₂) (ParRed.rename (liftRen (· + 1)) hM₂) (ParRed.var 2))
      (ParRed.rename (· + 1)
        (ParRed.allPoly Q₂ (ParRed.rename (· + 1) hX₂) (ParRed.rename (liftRen (· + 1)) hM₂) (ParRed.var 1)))
    exact ParRed.letPairCong
      (ParRed.allPoly (.prod Q₁ Q₂) hX₁ hM₁ (ParRed.var 0)) hv
      (ParRed.pair hA₁₂ hCod1 (ParRed.var 1)
        (ParRed.pair hA₂₂ hCod2 (ParRed.var 0)
          (ParRed.pair (ParRed.eqTy hPr₂ hvP hvP) hCod3 (ParRed.reflCong hvP)
            (ParRed.pair
              (ParRed.allPoly Q₁ hX₂ hM₂ (ParRed.var 1))
              (ParRed.rename (· + 1) (ParRed.allPoly Q₂ hX₂ hM₂ (ParRed.var 0)))
              (ih₁ hX₂ hM₂ (ParRed.rename (· + 2) hf) (ParRed.var 1))
              (ih₂ hX₂ hM₂ (ParRed.rename (· + 2) hf) (ParRed.var 0))))))

/-- Complete parallel development (Takahashi 1995) contracting all pure/monadic-return redexes
simultaneously while keeping `fixComp` opaque. -/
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
  | .eqTy A x y => .eqTy (completeDev A) (completeDev x) (completeDev y)
  | .refl x => .refl (completeDev x)
  | .eqElim _ _ r _ _ (.refl _) => completeDev r
  | .eqElim A C r x y p =>
      .eqElim (completeDev A) (completeDev C) (completeDev r)
        (completeDev x) (completeDev y) (completeDev p)
  | .empty => .empty
  | .absurd A e => .absurd (completeDev A) (completeDev e)
  | .unitTy => .unitTy
  | .star => .star
  | .unitElim _ .star b => completeDev b
  | .unitElim C u b => .unitElim (completeDev C) (completeDev u) (completeDev b)
  | .sumTy A B => .sumTy (completeDev A) (completeDev B)
  | .inl A B a => .inl (completeDev A) (completeDev B) (completeDev a)
  | .inr A B b => .inr (completeDev A) (completeDev B) (completeDev b)
  | .caseSum _ _ _ _ (.inl _ _ a) l _ => subst0 (completeDev a) (completeDev l)
  | .caseSum _ _ _ _ (.inr _ _ a) _ b => subst0 (completeDev a) (completeDev b)
  | .caseSum r C A B s l b =>
      .caseSum r (completeDev C) (completeDev A) (completeDev B)
        (completeDev s) (completeDev l) (completeDev b)
  | .box P => .box P
  | .roll P arg => .roll P (completeDev arg)
  | .indBox P M step (.roll P' v) =>
      if P = P' then
        .app .one (.app .zero (completeDev step) (completeDev v))
          (liftAllPoly P (.box P) (completeDev M)
            (.lam .one (.box P)
              (.indBox P (rename (liftRen (· + 1)) (completeDev M))
                (rename (· + 1) (completeDev step)) (.var 0)))
            (completeDev v))
      else
        .indBox P (completeDev M) (completeDev step) (.roll P' (completeDev v))
  | .indBox P M step scrut =>
      .indBox P (completeDev M) (completeDev step) (completeDev scrut)
  | .isect A B => .isect (completeDev A) (completeDev B)
  | .isectIntro A B w p =>
      .isectIntro (completeDev A) (completeDev B) (completeDev w) (completeDev p)
  | .isectBase (.isectIntro _ _ w _) => completeDev w
  | .isectBase m => .isectBase (completeDev m)
  | .isectFiber (.isectIntro _ _ _ p) => completeDev p
  | .isectFiber m => .isectFiber (completeDev m)
  | .comp A => .comp (completeDev A)
  | .ret e => .ret (completeDev e)
  | .bindComp _ (.ret v) k => subst0 (completeDev v) (completeDev k)
  | .bindComp q m k => .bindComp q (completeDev m) (completeDev k)
  | .fixComp A body => .fixComp (completeDev A) (completeDev body)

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
      | lam _ _ =>
        by_cases hq : q = q'
        · subst hq
          simp only [completeDev, ite_true]
          exact ParRed.appBeta (by cases ihf with | lam _ ihb => exact ihb) iha
        · simp only [completeDev, hq, ite_false]
          exact ParRed.appCong ihf iha
    | _ => exact ParRed.appCong ihf iha
  | appBeta _ _ ihb iha =>
    simp only [completeDev, ite_true]
    exact ParRed.subst0 iha ihb
  | sigma _ _ ihA ihB => exact ParRed.sigma ihA ihB
  | pair _ _ _ _ ihA ihB iha ihb => exact ParRed.pair ihA ihB iha ihb
  | @letPairCong q r C C' s s' body body' _ hs _ ihC ihs ihb =>
    cases s with
    | pair q' A B a b =>
      cases hs with
      | pair _ _ _ _ =>
        by_cases hq : q = q'
        · subst hq
          simp only [completeDev, ite_true]
          cases ihs with
          | pair _ _ iha ihb' => exact ParRed.letPairBeta iha ihb' ihb
        · simp only [completeDev, hq, ite_false]
          exact ParRed.letPairCong ihC ihs ihb
    | _ => exact ParRed.letPairCong ihC ihs ihb
  | letPairBeta _ _ _ iha ihb ihbody =>
    simp only [completeDev, ite_true]
    exact ParRed.subst2 iha ihb ihbody
  | eqTy _ _ _ ihA ihx ihy => exact ParRed.eqTy ihA ihx ihy
  | reflCong _ ihx => exact ParRed.reflCong ihx
  | @eqElimCong _ _ _ _ _ _ _ _ _ _ p _ _ _ _ _ _ hp ihA ihC ihr ihx ihy ihp =>
    cases p with
    | refl _ => cases hp; exact ParRed.eqElimBeta ihr
    | _ => exact ParRed.eqElimCong ihA ihC ihr ihx ihy ihp
  | eqElimBeta _ ihr => exact ihr
  | empty => exact ParRed.empty
  | absurdCong _ _ ihA ihe => exact ParRed.absurdCong ihA ihe
  | unitTy => exact ParRed.unitTy
  | star => exact ParRed.star
  | @unitElimCong _ _ u _ _ _ _ hu _ ihC ihu ihb =>
    cases u with
    | star => cases hu; exact ParRed.unitElimBeta ihb
    | _ => exact ParRed.unitElimCong ihC ihu ihb
  | unitElimBeta _ ihb => exact ihb
  | sumTy _ _ ihA ihB => exact ParRed.sumTy ihA ihB
  | inl _ _ _ ihA ihB iha => exact ParRed.inl ihA ihB iha
  | inr _ _ _ ihA ihB ihb => exact ParRed.inr ihA ihB ihb
  | @caseSumCong r C C' A A' B B' s s' l l' b b' _ _ _ hs _ _ ihC ihA ihB ihs ihl ihb =>
    cases s with
    | inl _ _ _ =>
      cases hs
      cases ihs with
      | inl _ _ iha => exact ParRed.caseSumInl iha ihl
    | inr _ _ _ =>
      cases hs
      cases ihs with
      | inr _ _ iha => exact ParRed.caseSumInr iha ihb
    | _ => exact ParRed.caseSumCong ihC ihA ihB ihs ihl ihb
  | caseSumInl _ _ iha ihl => exact ParRed.subst0 iha ihl
  | caseSumInr _ _ iha ihb => exact ParRed.subst0 iha ihb
  | box P => exact ParRed.box P
  | roll _ iha => exact ParRed.roll iha
  | @indBoxCong P M M' step step' s s' _ _ hs ihM ihst ihs =>
    cases s with
    | roll P' v =>
      cases hs with
      | roll _ =>
        by_cases hP : P = P'
        · subst hP
          simp only [completeDev, ite_true]
          cases ihs with
          | roll ihv => exact ParRed.indBoxBeta ihM ihst ihv
        · simp only [completeDev, hP, ite_false]
          exact ParRed.indBoxCong ihM ihst ihs
    | _ => exact ParRed.indBoxCong ihM ihst ihs
  | @indBoxBeta P M M' step step' v v' _ _ _ ihM ihst ihv =>
    simp only [completeDev, ite_true]
    exact ParRed.appCong (ParRed.appCong ihst ihv)
      (ParRed.liftAllPoly P (ParRed.box P) ihM
        (ParRed.lam (ParRed.box P)
          (ParRed.indBoxCong (ParRed.rename (liftRen (· + 1)) ihM)
            (ParRed.rename (· + 1) ihst) (ParRed.var 0)))
        ihv)
  | isect _ _ ihA ihB => exact ParRed.isect ihA ihB
  | isectIntro _ _ _ _ ihA ihB ihw ihp => exact ParRed.isectIntro ihA ihB ihw ihp
  | @isectBaseCong m _ hm ihm =>
    cases m with
    | isectIntro _ _ _ _ =>
      cases hm
      cases ihm with
      | isectIntro _ _ ihw _ => exact ParRed.isectBaseBeta ihw
    | _ => exact ParRed.isectBaseCong ihm
  | isectBaseBeta _ ihw => exact ihw
  | @isectFiberCong m _ hm ihm =>
    cases m with
    | isectIntro _ _ _ _ =>
      cases hm
      cases ihm with
      | isectIntro _ _ _ ihp => exact ParRed.isectFiberBeta ihp
    | _ => exact ParRed.isectFiberCong ihm
  | isectFiberBeta _ ihp => exact ihp
  | comp _ ihA => exact ParRed.comp ihA
  | ret _ ihe => exact ParRed.ret ihe
  | @bindCong q m m' k k' hm _ ihm ihk =>
    cases m with
    | ret v =>
      cases hm
      cases ihm with
      | ret ihv => exact ParRed.bindRet ihv ihk
    | _ => exact ParRed.bindCong ihm ihk
  | bindRet _ _ ihv ihk => exact ParRed.subst0 ihv ihk
  | fixCong _ _ ihA ihb => exact ParRed.fixCong ihA ihb

/-- Diamond property of `ParRed`. -/
theorem parRed_diamond {t t₁ t₂ : Term} (h₁ : ParRed t t₁) (h₂ : ParRed t t₂) :
    ∃ u, ParRed t₁ u ∧ ParRed t₂ u :=
  ⟨completeDev t, parRed_triangle h₁, parRed_triangle h₂⟩

/-- Multi-step parallel reduction (`ParSteps`). -/
inductive ParSteps : Term → Term → Prop where
  | refl (t : Term) : ParSteps t t
  | step {t₁ t₂ t₃ : Term} : ParRed t₁ t₂ → ParSteps t₂ t₃ → ParSteps t₁ t₃

theorem ParSteps.trans {t₁ t₂ t₃ : Term} (h₁ : ParSteps t₁ t₂) (h₂ : ParSteps t₂ t₃) :
    ParSteps t₁ t₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hp _ ih => exact ParSteps.step hp (ih h₂)

theorem parRed_strip {t t₁ t₂ : Term} (h₁ : ParRed t t₁) (h₂ : ParSteps t t₂) :
    ∃ u, ParSteps t₁ u ∧ ParRed t₂ u := by
  induction h₂ generalizing t₁ with
  | refl _ => exact ⟨t₁, ParSteps.refl t₁, h₁⟩
  | step hp _ ih =>
    obtain ⟨w, hw₁, hw₂⟩ := parRed_diamond h₁ hp
    obtain ⟨u, hu₁, hu₂⟩ := ih hw₂
    exact ⟨u, ParSteps.step hw₁ hu₁, hu₂⟩

theorem parSteps_confluence {t t₁ t₂ : Term} (h₁ : ParSteps t t₁) (h₂ : ParSteps t t₂) :
    ∃ u, ParSteps t₁ u ∧ ParSteps t₂ u := by
  induction h₁ generalizing t₂ with
  | refl _ => exact ⟨t₂, h₂, ParSteps.refl t₂⟩
  | step hp _ ih =>
    obtain ⟨w, hw₁, hw₂⟩ := parRed_strip hp h₂
    obtain ⟨u, hu₁, hu₂⟩ := ih hw₁
    exact ⟨u, hu₁, ParSteps.step hw₂ hu₂⟩

/-- Symmetric, reflexive, transitive definitional conversion (`Conv`) generated by `ParRed`. -/
inductive Conv : Term → Term → Prop where
  | refl (t : Term) : Conv t t
  | par {t₁ t₂ : Term} : ParRed t₁ t₂ → Conv t₁ t₂
  | symm {t₁ t₂ : Term} : Conv t₁ t₂ → Conv t₂ t₁
  | trans {t₁ t₂ t₃ : Term} : Conv t₁ t₂ → Conv t₂ t₃ → Conv t₁ t₃

theorem parSteps_to_conv {t₁ t₂ : Term} (h : ParSteps t₁ t₂) : Conv t₁ t₂ := by
  induction h with
  | refl t => exact Conv.refl t
  | step hp _ ih => exact Conv.trans (Conv.par hp) ih

/-- **Church–Rosser Confluence of Definitional Conversion (`conv_confluence`)**:
Any two convertible terms `Conv t₁ t₂` join at a common multi-step parallel reduct `u`
without unfolding `fixComp`. -/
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

/-! ## Conversion Congruences & Substitution Preservation -/

theorem Conv.rename {t₁ t₂ : Term} (ξ : Nat → Nat) (h : Conv t₁ t₂) :
    Conv (Core.rename ξ t₁) (Core.rename ξ t₂) := by
  induction h with
  | refl t => exact Conv.refl (Core.rename ξ t)
  | par hp => exact Conv.par (ParRed.rename ξ hp)
  | symm _ ih => exact Conv.symm ih
  | trans _ _ ih₁ ih₂ => exact Conv.trans ih₁ ih₂

theorem Conv.psubst_right {σ : Nat → Term} {t₁ t₂ : Term} (h : Conv t₁ t₂) :
    Conv (Core.psubst σ t₁) (Core.psubst σ t₂) := by
  induction h with
  | refl t => exact Conv.refl (Core.psubst σ t)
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
  exact Conv.trans h₁ (Conv.psubst_right ht)

/-- Lift a one-hole context that respects parallel reduction through definitional conversion. -/
theorem Conv.map {f : Term → Term} (hf : ∀ {x y}, ParRed x y → ParRed (f x) (f y))
    {a b : Term} (hc : Conv a b) : Conv (f a) (f b) := by
  induction hc with
  | refl _ => exact Conv.refl _
  | par hp => exact Conv.par (hf hp)
  | symm _ ih => exact Conv.symm ih
  | trans _ _ ih₁ ih₂ => exact Conv.trans ih₁ ih₂

theorem Conv.pair_types {q : Grade} {A₁ A₂ B₁ B₂ a b : Term}
    (hA : Conv A₁ A₂) (hB : Conv B₁ B₂) :
    Conv (.pair q A₁ B₁ a b) (.pair q A₂ B₂ a b) :=
  (Conv.map (fun h => ParRed.pair h (.refl _) (.refl _) (.refl _)) hA).trans
    (Conv.map (fun h => ParRed.pair (.refl _) h (.refl _) (.refl _)) hB)

theorem Conv.inl_types {A₁ A₂ B₁ B₂ a : Term} (hA : Conv A₁ A₂) (hB : Conv B₁ B₂) :
    Conv (.inl A₁ B₁ a) (.inl A₂ B₂ a) :=
  (Conv.map (fun h => ParRed.inl h (.refl _) (.refl _)) hA).trans
    (Conv.map (fun h => ParRed.inl (.refl _) h (.refl _)) hB)

theorem Conv.inr_types {A₁ A₂ B₁ B₂ b : Term} (hA : Conv A₁ A₂) (hB : Conv B₁ B₂) :
    Conv (.inr A₁ B₁ b) (.inr A₂ B₂ b) :=
  (Conv.map (fun h => ParRed.inr h (.refl _) (.refl _)) hA).trans
    (Conv.map (fun h => ParRed.inr (.refl _) h (.refl _)) hB)

theorem Conv.app_left {q : Grade} {f₁ f₂ : Term} (hf : Conv f₁ f₂) (a : Term) :
    Conv (.app q f₁ a) (.app q f₂ a) :=
  Conv.map (fun hp => ParRed.appCong hp (ParRed.refl a)) hf

theorem Conv.app_right {q : Grade} (f : Term) {a₁ a₂ : Term} (ha : Conv a₁ a₂) :
    Conv (.app q f a₁) (.app q f a₂) :=
  Conv.map (fun hp => ParRed.appCong (ParRed.refl f) hp) ha

theorem Conv.letPair_scrut {q r : Grade} (C : Term) {s₁ s₂ : Term} (hs : Conv s₁ s₂) (body : Term) :
    Conv (.letPair q r C s₁ body) (.letPair q r C s₂ body) :=
  Conv.map (fun hp => ParRed.letPairCong (ParRed.refl C) hp (ParRed.refl body)) hs

theorem Conv.eqElim_scrut (A C r x y : Term) {p₁ p₂ : Term} (hp : Conv p₁ p₂) :
    Conv (.eqElim A C r x y p₁) (.eqElim A C r x y p₂) :=
  Conv.map (fun hp => ParRed.eqElimCong (ParRed.refl A) (ParRed.refl C) (ParRed.refl r)
        (ParRed.refl x) (ParRed.refl y) hp) hp

theorem Conv.unitElim_scrut (C : Term) {u₁ u₂ : Term} (hu : Conv u₁ u₂) (b : Term) :
    Conv (.unitElim C u₁ b) (.unitElim C u₂ b) :=
  Conv.map (fun hp => ParRed.unitElimCong (ParRed.refl C) hp (ParRed.refl b)) hu

theorem Conv.caseSum_scrut (r : Grade) (C A B : Term) {s₁ s₂ : Term} (hs : Conv s₁ s₂)
    (l b : Term) : Conv (.caseSum r C A B s₁ l b) (.caseSum r C A B s₂ l b) :=
  Conv.map (fun hp => ParRed.caseSumCong (ParRed.refl C) (ParRed.refl A) (ParRed.refl B)
        hp (ParRed.refl l) (ParRed.refl b)) hs

theorem Conv.roll_cong (P : PolyDesc) {a₁ a₂ : Term} (ha : Conv a₁ a₂) :
    Conv (.roll P a₁) (.roll P a₂) :=
  Conv.map (fun hp => ParRed.roll hp) ha

theorem Conv.indBox_scrut (P : PolyDesc) (M step : Term) {s₁ s₂ : Term} (hs : Conv s₁ s₂) :
    Conv (.indBox P M step s₁) (.indBox P M step s₂) :=
  Conv.map (fun hp => ParRed.indBoxCong (ParRed.refl M) (ParRed.refl step) hp) hs

theorem Conv.isectBase_cong {m₁ m₂ : Term} (hm : Conv m₁ m₂) :
    Conv (.isectBase m₁) (.isectBase m₂) :=
  Conv.map (fun hp => ParRed.isectBaseCong hp) hm

theorem Conv.isectFiber_cong {m₁ m₂ : Term} (hm : Conv m₁ m₂) :
    Conv (.isectFiber m₁) (.isectFiber m₂) :=
  Conv.map (fun hp => ParRed.isectFiberCong hp) hm

theorem Conv.inl_cong {A A' B B' a a' : Term} (hA : Conv A A') (hB : Conv B B') (ha : Conv a a') :
    Conv (.inl A B a) (.inl A' B' a') :=
  (Conv.inl_types hA hB).trans (Conv.map (fun h => ParRed.inl (.refl _) (.refl _) h) ha)

theorem Conv.inr_cong {A A' B B' b b' : Term} (hA : Conv A A') (hB : Conv B B') (hb : Conv b b') :
    Conv (.inr A B b) (.inr A' B' b') :=
  (Conv.inr_types hA hB).trans (Conv.map (fun h => ParRed.inr (.refl _) (.refl _) h) hb)

theorem Conv.pair_cong {q : Grade} {A A' B B' a a' b b' : Term}
    (hA : Conv A A') (hB : Conv B B') (ha : Conv a a') (hb : Conv b b') :
    Conv (.pair q A B a b) (.pair q A' B' a' b') :=
  (Conv.pair_types hA hB).trans
    ((Conv.map (fun h => ParRed.pair (.refl _) (.refl _) h (.refl _)) ha).trans
      (Conv.map (fun h => ParRed.pair (.refl _) (.refl _) (.refl _) h) hb))

/-! ## Head-Constructor Disjointness & Injectivity Up to `Conv` -/

/-- Head tags of canonical type formers in `λ_GDS`. -/
inductive TypeHeadTag where
  | univ (l : Nat)
  | pi (q : Grade)
  | sigma (q : Grade)
  | eqTy
  | empty
  | unitTy
  | sumTy
  | box (P : PolyDesc)
  | isect
  | comp
  deriving DecidableEq, Repr

/-- Extracts the head tag of a canonical type constructor, or `none` on neutral/non-type heads. -/
def typeHead? : Term → Option TypeHeadTag
  | .univ l      => some (.univ l)
  | .pi q _ _    => some (.pi q)
  | .sigma q _ _ => some (.sigma q)
  | .eqTy _ _ _  => some .eqTy
  | .empty       => some .empty
  | .unitTy      => some .unitTy
  | .sumTy _ _   => some .sumTy
  | .box P       => some (.box P)
  | .isect _ _   => some .isect
  | .comp _      => some .comp
  | _            => none

theorem parRed_preserves_typeHead {t t' : Term} {h : TypeHeadTag}
    (hp : ParRed t t') (htag : typeHead? t = some h) :
    typeHead? t' = some h := by
  cases hp <;> cases htag <;> rfl

theorem parSteps_preserves_typeHead {t u : Term} {h : TypeHeadTag}
    (hs : ParSteps t u) (htag : typeHead? t = some h) :
    typeHead? u = some h := by
  induction hs with
  | refl _ => exact htag
  | step hp _ ih => exact ih (parRed_preserves_typeHead hp htag)

/-- Any two convertible canonical type formers have identical `TypeHeadTag`s. -/
theorem conv_typeHead_eq {t₁ t₂ : Term} {h₁ h₂ : TypeHeadTag}
    (hc : Conv t₁ t₂) (ht₁ : typeHead? t₁ = some h₁) (ht₂ : typeHead? t₂ = some h₂) :
    h₁ = h₂ := by
  obtain ⟨u, hs₁, hs₂⟩ := conv_confluence hc
  have hu₁ := parSteps_preserves_typeHead hs₁ ht₁
  have hu₂ := parSteps_preserves_typeHead hs₂ ht₂
  rw [hu₁] at hu₂
  injection hu₂

theorem parSteps_pi_inv {q : Grade} {A B u : Term} (h : ParSteps (.pi q A B) u) :
    ∃ A' B', u = .pi q A' B' ∧ ParSteps A A' ∧ ParSteps B B' := by
  generalize heq : Term.pi q A B = t at h
  induction h generalizing A B with
  | refl _ => subst heq; exact ⟨A, B, rfl, ParSteps.refl A, ParSteps.refl B⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | pi hA hB =>
      obtain ⟨A'', B'', hu, hsA, hsB⟩ := ih rfl
      exact ⟨A'', B'', hu, ParSteps.step hA hsA, ParSteps.step hB hsB⟩

theorem parSteps_sigma_inv {q : Grade} {A B u : Term} (h : ParSteps (.sigma q A B) u) :
    ∃ A' B', u = .sigma q A' B' ∧ ParSteps A A' ∧ ParSteps B B' := by
  generalize heq : Term.sigma q A B = t at h
  induction h generalizing A B with
  | refl _ => subst heq; exact ⟨A, B, rfl, ParSteps.refl A, ParSteps.refl B⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | sigma hA hB =>
      obtain ⟨A'', B'', hu, hsA, hsB⟩ := ih rfl
      exact ⟨A'', B'', hu, ParSteps.step hA hsA, ParSteps.step hB hsB⟩

theorem parSteps_sumTy_inv {A B u : Term} (h : ParSteps (.sumTy A B) u) :
    ∃ A' B', u = .sumTy A' B' ∧ ParSteps A A' ∧ ParSteps B B' := by
  generalize heq : Term.sumTy A B = t at h
  induction h generalizing A B with
  | refl _ => subst heq; exact ⟨A, B, rfl, ParSteps.refl A, ParSteps.refl B⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | sumTy hA hB =>
      obtain ⟨A'', B'', hu, hsA, hsB⟩ := ih rfl
      exact ⟨A'', B'', hu, ParSteps.step hA hsA, ParSteps.step hB hsB⟩

theorem parSteps_isect_inv {A B u : Term} (h : ParSteps (.isect A B) u) :
    ∃ A' B', u = .isect A' B' ∧ ParSteps A A' ∧ ParSteps B B' := by
  generalize heq : Term.isect A B = t at h
  induction h generalizing A B with
  | refl _ => subst heq; exact ⟨A, B, rfl, ParSteps.refl A, ParSteps.refl B⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | isect hA hB =>
      obtain ⟨A'', B'', hu, hsA, hsB⟩ := ih rfl
      exact ⟨A'', B'', hu, ParSteps.step hA hsA, ParSteps.step hB hsB⟩

theorem parSteps_comp_inv {A u : Term} (h : ParSteps (.comp A) u) :
    ∃ A', u = .comp A' ∧ ParSteps A A' := by
  generalize heq : Term.comp A = t at h
  induction h generalizing A with
  | refl _ => subst heq; exact ⟨A, rfl, ParSteps.refl A⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | comp hA =>
      obtain ⟨A'', hu, hsA⟩ := ih rfl
      exact ⟨A'', hu, ParSteps.step hA hsA⟩

theorem parSteps_eqTy_inv {A x y u : Term} (h : ParSteps (.eqTy A x y) u) :
    ∃ A' x' y', u = .eqTy A' x' y' ∧ ParSteps A A' ∧ ParSteps x x' ∧ ParSteps y y' := by
  generalize heq : Term.eqTy A x y = t at h
  induction h generalizing A x y with
  | refl _ =>
    subst heq
    exact ⟨A, x, y, rfl, ParSteps.refl A, ParSteps.refl x, ParSteps.refl y⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | eqTy hA hx hy =>
      obtain ⟨A'', x'', y'', hu, hsA, hsx, hsy⟩ := ih rfl
      exact ⟨A'', x'', y'', hu,
        ParSteps.step hA hsA, ParSteps.step hx hsx, ParSteps.step hy hsy⟩

theorem parSteps_roll_inv {P : PolyDesc} {a u : Term} (h : ParSteps (.roll P a) u) :
    ∃ a', u = .roll P a' ∧ ParSteps a a' := by
  generalize heq : Term.roll P a = t at h
  induction h generalizing a with
  | refl _ => subst heq; exact ⟨a, rfl, ParSteps.refl a⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | roll ha =>
      obtain ⟨a'', hu, hsa⟩ := ih rfl
      exact ⟨a'', hu, ParSteps.step ha hsa⟩

theorem parSteps_inl_inv {A B a u : Term} (h : ParSteps (.inl A B a) u) :
    ∃ A' B' a', u = .inl A' B' a' ∧ ParSteps A A' ∧ ParSteps B B' ∧ ParSteps a a' := by
  generalize heq : Term.inl A B a = t at h
  induction h generalizing A B a with
  | refl _ => subst heq; exact ⟨A, B, a, rfl, ParSteps.refl A, ParSteps.refl B, ParSteps.refl a⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | inl hA hB ha =>
      obtain ⟨A'', B'', a'', hu, hsA, hsB, hsa⟩ := ih rfl
      exact ⟨A'', B'', a'', hu, ParSteps.step hA hsA, ParSteps.step hB hsB, ParSteps.step ha hsa⟩

theorem parSteps_inr_inv {A B b u : Term} (h : ParSteps (.inr A B b) u) :
    ∃ A' B' b', u = .inr A' B' b' ∧ ParSteps A A' ∧ ParSteps B B' ∧ ParSteps b b' := by
  generalize heq : Term.inr A B b = t at h
  induction h generalizing A B b with
  | refl _ => subst heq; exact ⟨A, B, b, rfl, ParSteps.refl A, ParSteps.refl B, ParSteps.refl b⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | inr hA hB hb =>
      obtain ⟨A'', B'', b'', hu, hsA, hsB, hsb⟩ := ih rfl
      exact ⟨A'', B'', b'', hu, ParSteps.step hA hsA, ParSteps.step hB hsB, ParSteps.step hb hsb⟩

theorem pi_inj {q₁ q₂ : Grade} {A₁ B₁ A₂ B₂ : Term}
    (h : Conv (.pi q₁ A₁ B₁) (.pi q₂ A₂ B₂)) :
    q₁ = q₂ ∧ Conv A₁ A₂ ∧ Conv B₁ B₂ := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence h
  obtain ⟨A₁', B₁', rfl, hsA₁, hsB₁⟩ := parSteps_pi_inv h₁
  obtain ⟨A₂', B₂', heq, hsA₂, hsB₂⟩ := parSteps_pi_inv h₂
  injection heq with hq hA hB
  subst hq; subst hA; subst hB
  exact ⟨rfl,
    Conv.trans (parSteps_to_conv hsA₁) (Conv.symm (parSteps_to_conv hsA₂)),
    Conv.trans (parSteps_to_conv hsB₁) (Conv.symm (parSteps_to_conv hsB₂))⟩

theorem sigma_inj {q₁ q₂ : Grade} {A₁ B₁ A₂ B₂ : Term}
    (h : Conv (.sigma q₁ A₁ B₁) (.sigma q₂ A₂ B₂)) :
    q₁ = q₂ ∧ Conv A₁ A₂ ∧ Conv B₁ B₂ := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence h
  obtain ⟨A₁', B₁', rfl, hsA₁, hsB₁⟩ := parSteps_sigma_inv h₁
  obtain ⟨A₂', B₂', heq, hsA₂, hsB₂⟩ := parSteps_sigma_inv h₂
  injection heq with hq hA hB
  subst hq; subst hA; subst hB
  exact ⟨rfl,
    Conv.trans (parSteps_to_conv hsA₁) (Conv.symm (parSteps_to_conv hsA₂)),
    Conv.trans (parSteps_to_conv hsB₁) (Conv.symm (parSteps_to_conv hsB₂))⟩

theorem sumTy_inj {A₁ B₁ A₂ B₂ : Term}
    (h : Conv (.sumTy A₁ B₁) (.sumTy A₂ B₂)) :
    Conv A₁ A₂ ∧ Conv B₁ B₂ := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence h
  obtain ⟨A₁', B₁', rfl, hsA₁, hsB₁⟩ := parSteps_sumTy_inv h₁
  obtain ⟨A₂', B₂', heq, hsA₂, hsB₂⟩ := parSteps_sumTy_inv h₂
  injection heq with hA hB
  subst hA; subst hB
  exact ⟨Conv.trans (parSteps_to_conv hsA₁) (Conv.symm (parSteps_to_conv hsA₂)),
    Conv.trans (parSteps_to_conv hsB₁) (Conv.symm (parSteps_to_conv hsB₂))⟩

theorem isect_inj {A₁ B₁ A₂ B₂ : Term}
    (h : Conv (.isect A₁ B₁) (.isect A₂ B₂)) :
    Conv A₁ A₂ ∧ Conv B₁ B₂ := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence h
  obtain ⟨A₁', B₁', rfl, hsA₁, hsB₁⟩ := parSteps_isect_inv h₁
  obtain ⟨A₂', B₂', heq, hsA₂, hsB₂⟩ := parSteps_isect_inv h₂
  injection heq with hA hB
  subst hA; subst hB
  exact ⟨Conv.trans (parSteps_to_conv hsA₁) (Conv.symm (parSteps_to_conv hsA₂)),
    Conv.trans (parSteps_to_conv hsB₁) (Conv.symm (parSteps_to_conv hsB₂))⟩

theorem comp_inj {A₁ A₂ : Term} (h : Conv (.comp A₁) (.comp A₂)) : Conv A₁ A₂ := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence h
  obtain ⟨A₁', rfl, hsA₁⟩ := parSteps_comp_inv h₁
  obtain ⟨A₂', heq, hsA₂⟩ := parSteps_comp_inv h₂
  injection heq with hA
  subst hA
  exact Conv.trans (parSteps_to_conv hsA₁) (Conv.symm (parSteps_to_conv hsA₂))

theorem eqTy_inj {A₁ x₁ y₁ A₂ x₂ y₂ : Term}
    (h : Conv (.eqTy A₁ x₁ y₁) (.eqTy A₂ x₂ y₂)) :
    Conv A₁ A₂ ∧ Conv x₁ x₂ ∧ Conv y₁ y₂ := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence h
  obtain ⟨A₁', x₁', y₁', rfl, hsA₁, hsx₁, hsy₁⟩ := parSteps_eqTy_inv h₁
  obtain ⟨A₂', x₂', y₂', heq, hsA₂, hsx₂, hsy₂⟩ := parSteps_eqTy_inv h₂
  injection heq with hA hx hy
  subst hA; subst hx; subst hy
  exact ⟨Conv.trans (parSteps_to_conv hsA₁) (Conv.symm (parSteps_to_conv hsA₂)),
    Conv.trans (parSteps_to_conv hsx₁) (Conv.symm (parSteps_to_conv hsx₂)),
    Conv.trans (parSteps_to_conv hsy₁) (Conv.symm (parSteps_to_conv hsy₂))⟩

theorem box_inj {P₁ P₂ : PolyDesc} (h : Conv (.box P₁) (.box P₂)) : P₁ = P₂ := by
  have heq := conv_typeHead_eq h rfl rfl
  injection heq

theorem univ_inj {l₁ l₂ : Nat} (h : Conv (.univ l₁) (.univ l₂)) : l₁ = l₂ := by
  have heq := conv_typeHead_eq h rfl rfl
  injection heq

theorem roll_inj {P : PolyDesc} {a b : Term} (h : Conv (.roll P a) (.roll P b)) : Conv a b := by
  obtain ⟨_, hl, hr⟩ := conv_confluence h
  obtain ⟨x, rfl, hx⟩ := parSteps_roll_inv hl
  obtain ⟨y, he, hy⟩ := parSteps_roll_inv hr
  injection he with _ hxy
  subst y
  exact (parSteps_to_conv hx).trans (parSteps_to_conv hy).symm

theorem inl_ne_inr_conv {A B A' B' a b : Term} : ¬ Conv (.inl A B a) (.inr A' B' b) := by
  intro h
  obtain ⟨_, hl, hr⟩ := conv_confluence h
  obtain ⟨_, _, _, rfl, _⟩ := parSteps_inl_inv hl
  obtain ⟨_, _, _, he, _⟩ := parSteps_inr_inv hr
  cases he

theorem inl_payload_inj {A B A' B' a b : Term} (h : Conv (.inl A B a) (.inl A' B' b)) : Conv a b := by
  obtain ⟨_, hl, hr⟩ := conv_confluence h
  obtain ⟨_, _, _, rfl, _, _, hl⟩ := parSteps_inl_inv hl
  obtain ⟨_, _, _, he, _, _, hr⟩ := parSteps_inl_inv hr
  cases he
  exact (parSteps_to_conv hl).trans (parSteps_to_conv hr).symm

theorem inr_payload_inj {A B A' B' a b : Term} (h : Conv (.inr A B a) (.inr A' B' b)) : Conv a b := by
  obtain ⟨_, hl, hr⟩ := conv_confluence h
  obtain ⟨_, _, _, rfl, _, _, hl⟩ := parSteps_inr_inv hl
  obtain ⟨_, _, _, he, _, _, hr⟩ := parSteps_inr_inv hr
  cases he
  exact (parSteps_to_conv hl).trans (parSteps_to_conv hr).symm

theorem pair_components_inj {q : Grade} {A B A' B' a b c d : Term}
    (h : Conv (.pair q A B a b) (.pair q A' B' c d)) : Conv a c ∧ Conv b d := by
  have project (body : Term) : Conv (subst2 a b body) (subst2 c d body) :=
    (Conv.par (ParRed.letPairBeta (q := q) (r := .one) (C := .unitTy) (A := A) (B := B)
      (.refl a) (.refl b) (.refl body))).symm.trans
      ((Conv.letPair_scrut .unitTy h body).trans
        (.par (.letPairBeta (.refl c) (.refl d) (.refl body))))
  exact ⟨project (.var 1), project (.var 0)⟩

theorem true_ne_false_conv : ¬ Conv trueB falseB := fun h => inl_ne_inr_conv (roll_inj h)

theorem zeroNat_ne_succNat_conv (n : Term) : ¬ Conv zeroNat (succNat n) :=
  fun h => inl_ne_inr_conv (roll_inj h)

/-- Distinct natural numerals remain distinct under definitional conversion. -/
theorem natLit_conv_iff : ∀ m n, Conv (natLit m) (natLit n) ↔ m = n
  | 0, 0 => ⟨fun _ => rfl, fun _ => .refl _⟩
  | 0, n + 1 => ⟨fun h => False.elim (zeroNat_ne_succNat_conv (natLit n) h), fun h => nomatch h⟩
  | m + 1, 0 => ⟨fun h => False.elim (zeroNat_ne_succNat_conv (natLit m) h.symm), fun h => nomatch h⟩
  | m + 1, n + 1 => ⟨fun h => congrArg Nat.succ ((natLit_conv_iff m n).mp (inr_payload_inj (roll_inj h))),
      fun h => h ▸ Conv.refl _⟩

end DisplayedSelf.Core
