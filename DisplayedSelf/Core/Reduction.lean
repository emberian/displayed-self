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
  | indBoxScrut {P : PPolyDesc} {Pa M step s s' : Term} :
      Step s s' → Step (.indBox P Pa M step s) (.indBox P Pa M step s')
  | indBoxBeta {P : PPolyDesc} {Pa Pb M step v : Term} :
      Step (.indBox P Pa M step (.roll P Pb v))
        (.app .one (.app .zero step v)
          (liftAllPoly P Pa (.box P Pa) M
            (.lam .one (.box P Pa)
              (.indBox P (rename (· + 1) Pa) (rename (liftRen (· + 1)) M)
                (rename (· + 1) step) (.var 0))) v))
  | outNuScrut {P : PPolyDesc} {Pa t t' : Term} :
      Step t t' → Step (.outNu P Pa t) (.outNu P Pa t')
  | outNuBeta {P : PPolyDesc} {Pa Pb S coalg seed : Term} :
      Step (.outNu P Pa (.unfoldNu P Pb S coalg seed))
        (mapPoly P Pa S (.nuBox P Pa)
          (.lam .one S
            (.unfoldNu P (rename (· + 1) Pa) (rename (· + 1) S) (rename (· + 1) coalg) (.var 0)))
          (.app .one coalg seed))
  | indIBoxScrut {I : PPolyDesc} {D : IPolyDesc} {Pa M step idx s s' : Term} :
      Step s s' → Step (.indIBox I D Pa M step idx s) (.indIBox I D Pa M step idx s')
  | indIBoxBeta {I : PPolyDesc} {D : IPolyDesc} {Pa Pb M step idx idx' v : Term} :
      Step (.indIBox I D Pa M step idx (.iroll I D Pb idx' v))
        (.app .one (.app .zero (.app .zero step idx') v)
          (liftAllIPoly I D D Pa [idx'] M
            (.lam .zero (.box I .unitTy)
              (.lam .one (.ibox I D (rename (· + 1) Pa) (.var 0))
                (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M)
                  (rename (· + 2) step) (.var 1) (.var 0)))) v))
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
  induction h <;>
    simp only [Core.psubst, psubst_subst0_comm, psubst_subst2_comm,
      psubst_liftAllPoly, psubst_mapPoly, psubst_liftAllIPoly, List.map_cons, List.map_nil,
      psubst_lift1_shift, psubst_lift2_shift]
  case indBoxBeta P Pa Pb M step v =>
    rw [show Core.psubst (liftSub (liftSub θ)) (rename (liftRen (· + 1)) M) = _ from liftSubN_lift_add 1 θ M]
    exact .indBoxBeta
  case outNuBeta P Pa Pb S coalg seed =>
    exact .outNuBeta
  case indIBoxBeta I D Pa Pb M step idx idx' v =>
    have hM : Core.psubst (liftSub (liftSub (liftSub (liftSub θ)))) (rename (liftRen (liftRen (· + 2))) M) =
        rename (liftRen (liftRen (· + 2))) (Core.psubst (liftSub (liftSub θ)) M) := by
      have := liftSubN_lift2_add 2 θ M; simpa [liftSubN] using this
    have hv1 : liftSub (liftSub θ) 1 = .var 1 := rfl
    rw [hM, hv1]
    exact .indIBoxBeta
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

theorem Steps.indBoxScrut {P : PPolyDesc} {Pa M step s s' : Term} (h : Steps s s') :
    Steps (.indBox P Pa M step s) (.indBox P Pa M step s') := by
  induction h with
  | refl _ => exact Steps.refl _
  | step hs _ ih => exact Steps.step (Step.indBoxScrut hs) ih

theorem Steps.outNuScrut {P : PPolyDesc} {Pa t t' : Term} (h : Steps t t') :
    Steps (.outNu P Pa t) (.outNu P Pa t') := by
  induction h with
  | refl _ => exact Steps.refl _
  | step hs _ ih => exact Steps.step (Step.outNuScrut hs) ih

theorem Steps.indIBoxScrut {I : PPolyDesc} {D : IPolyDesc} {Pa M step idx s s' : Term} (h : Steps s s') :
    Steps (.indIBox I D Pa M step idx s) (.indIBox I D Pa M step idx s') := by
  induction h with
  | refl _ => exact Steps.refl _
  | step hs _ ih => exact Steps.step (Step.indIBoxScrut hs) ih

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
  | box {P : PPolyDesc} {Pa Pa' : Term} : ParRed Pa Pa' → ParRed (.box P Pa) (.box P Pa')
  | roll {P : PPolyDesc} {Pa Pa' a a' : Term} :
      ParRed Pa Pa' → ParRed a a' → ParRed (.roll P Pa a) (.roll P Pa' a')
  | indBoxCong {P : PPolyDesc} {Pa Pa' M M' step step' s s' : Term} :
      ParRed Pa Pa' → ParRed M M' → ParRed step step' → ParRed s s' →
      ParRed (.indBox P Pa M step s) (.indBox P Pa' M' step' s')
  | indBoxBeta {P : PPolyDesc} {Pa Pa' Pb M M' step step' v v' : Term} :
      ParRed Pa Pa' → ParRed M M' → ParRed step step' → ParRed v v' →
      ParRed (.indBox P Pa M step (.roll P Pb v))
        (.app .one (.app .zero step' v')
          (liftAllPoly P Pa' (.box P Pa') M'
            (.lam .one (.box P Pa')
              (.indBox P (rename (· + 1) Pa') (rename (liftRen (· + 1)) M')
                (rename (· + 1) step') (.var 0))) v'))
  | nuBox {P : PPolyDesc} {Pa Pa' : Term} : ParRed Pa Pa' → ParRed (.nuBox P Pa) (.nuBox P Pa')
  | unfoldNu {P : PPolyDesc} {Pa Pa' S S' c c' s s' : Term} :
      ParRed Pa Pa' → ParRed S S' → ParRed c c' → ParRed s s' →
      ParRed (.unfoldNu P Pa S c s) (.unfoldNu P Pa' S' c' s')
  | outNuCong {P : PPolyDesc} {Pa Pa' t t' : Term} :
      ParRed Pa Pa' → ParRed t t' → ParRed (.outNu P Pa t) (.outNu P Pa' t')
  | outNuBeta {P : PPolyDesc} {Pa Pa' Pb S S' c c' s s' : Term} :
      ParRed Pa Pa' → ParRed S S' → ParRed c c' → ParRed s s' →
      ParRed (.outNu P Pa (.unfoldNu P Pb S c s))
        (mapPoly P Pa' S' (.nuBox P Pa')
          (.lam .one S'
            (.unfoldNu P (rename (· + 1) Pa') (rename (· + 1) S') (rename (· + 1) c') (.var 0)))
          (.app .one c' s'))
  | ibox {I : PPolyDesc} {D : IPolyDesc} {Pa Pa' i i' : Term} :
      ParRed Pa Pa' → ParRed i i' → ParRed (.ibox I D Pa i) (.ibox I D Pa' i')
  | iroll {I : PPolyDesc} {D : IPolyDesc} {Pa Pa' i i' a a' : Term} :
      ParRed Pa Pa' → ParRed i i' → ParRed a a' →
      ParRed (.iroll I D Pa i a) (.iroll I D Pa' i' a')
  | indIBoxCong {I : PPolyDesc} {D : IPolyDesc} {Pa Pa' M M' step step' idx idx' s s' : Term} :
      ParRed Pa Pa' → ParRed M M' → ParRed step step' → ParRed idx idx' → ParRed s s' →
      ParRed (.indIBox I D Pa M step idx s) (.indIBox I D Pa' M' step' idx' s')
  | indIBoxBeta {I : PPolyDesc} {D : IPolyDesc}
      {Pa Pa' Pb M M' step step' idx idx' idx'' v v' : Term} :
      ParRed Pa Pa' → ParRed M M' → ParRed step step' → ParRed idx' idx'' → ParRed v v' →
      ParRed (.indIBox I D Pa M step idx (.iroll I D Pb idx' v))
        (.app .one (.app .zero (.app .zero step' idx'') v')
          (liftAllIPoly I D D Pa' [idx''] M'
            (.lam .zero (.box I .unitTy)
              (.lam .one (.ibox I D (rename (· + 1) Pa') (.var 0))
                (.indIBox I D (rename (· + 2) Pa') (rename (liftRen (liftRen (· + 2))) M')
                  (rename (· + 2) step') (.var 1) (.var 0)))) v'))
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
  | box _ _ ihP => exact ParRed.box ihP
  | roll _ _ _ ihP iha => exact ParRed.roll ihP iha
  | indBox _ _ _ _ _ ihP ihM ihst ihs => exact ParRed.indBoxCong ihP ihM ihst ihs
  | nuBox _ _ ihP => exact ParRed.nuBox ihP
  | unfoldNu _ _ _ _ _ ihP ihS ihc ihs => exact ParRed.unfoldNu ihP ihS ihc ihs
  | outNu _ _ _ ihP iht => exact ParRed.outNuCong ihP iht
  | ibox _ _ _ _ ihP ihi => exact ParRed.ibox ihP ihi
  | iroll _ _ _ _ _ ihP ihi iha => exact ParRed.iroll ihP ihi iha
  | indIBox _ _ _ _ _ _ _ ihP ihM ihst ihi ihs => exact ParRed.indIBoxCong ihP ihM ihst ihi ihs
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
  | box _ ihP => exact ParRed.box (ihP ξ)
  | roll _ _ ihP iha => exact ParRed.roll (ihP ξ) (iha ξ)
  | indBoxCong _ _ _ _ ihP ihM ihst ihs =>
    exact ParRed.indBoxCong (ihP ξ) (ihM (liftRen ξ)) (ihst ξ) (ihs ξ)
  | @indBoxBeta P Pa Pa' Pb M M' step step' v v' _ _ _ _ ihP ihM ihst ihv =>
    have hshiftM : Core.rename (liftRen (liftRen ξ)) (Core.rename (liftRen (· + 1)) M') =
        Core.rename (liftRen (· + 1)) (Core.rename (liftRen ξ) M') := by
      rw [rename_rename, rename_rename]
      exact rename_ext M' (fun | 0 => rfl | _ + 1 => rfl)
    simp only [Core.rename, rename_liftAllPoly, liftRen, rename_lift1_shift, hshiftM]
    exact ParRed.indBoxBeta (ihP ξ) (ihM (liftRen ξ)) (ihst ξ) (ihv ξ)
  | nuBox _ ihP => exact ParRed.nuBox (ihP ξ)
  | unfoldNu _ _ _ _ ihP ihS ihc ihs => exact ParRed.unfoldNu (ihP ξ) (ihS ξ) (ihc ξ) (ihs ξ)
  | outNuCong _ _ ihP iht => exact ParRed.outNuCong (ihP ξ) (iht ξ)
  | @outNuBeta P Pa Pa' Pb S S' c c' s s' _ _ _ _ ihP ihS ihc ihs =>
    simp only [Core.rename, rename_mapPoly, liftRen, rename_lift1_shift]
    exact ParRed.outNuBeta (ihP ξ) (ihS ξ) (ihc ξ) (ihs ξ)
  | ibox _ _ ihP ihi => exact ParRed.ibox (ihP ξ) (ihi ξ)
  | iroll _ _ _ ihP ihi iha => exact ParRed.iroll (ihP ξ) (ihi ξ) (iha ξ)
  | indIBoxCong _ _ _ _ _ ihP ihM ihst ihi ihs =>
    exact ParRed.indIBoxCong (ihP ξ) (ihM (liftRen (liftRen ξ))) (ihst ξ) (ihi ξ) (ihs ξ)
  | @indIBoxBeta I D Pa Pa' Pb M M' step step' idx idx' idx'' v v' _ _ _ _ _ ihP ihM ihst ihi ihv =>
    have hM : Core.rename (liftRen (liftRen (liftRen (liftRen ξ)))) (Core.rename (liftRen (liftRen (· + 2))) M') =
        Core.rename (liftRen (liftRen (· + 2))) (Core.rename (liftRen (liftRen ξ)) M') := by
      have := liftRenN_lift2_add 2 ξ M'; simpa [liftRenN] using this
    simp only [Core.rename, rename_liftAllIPoly, List.map_cons, List.map_nil, liftRen,
      rename_lift1_shift, rename_lift2_shift, hM]
    exact ParRed.indIBoxBeta (ihP ξ) (ihM (liftRen (liftRen ξ))) (ihst ξ) (ihi ξ) (ihv ξ)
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
  | box _ ihP => exact ParRed.box (ihP hσ)
  | roll _ _ ihP iha => exact ParRed.roll (ihP hσ) (iha hσ)
  | indBoxCong _ _ _ _ ihP ihM ihst ihs =>
    exact ParRed.indBoxCong (ihP hσ) (ihM (ParRed.liftSub hσ)) (ihst hσ) (ihs hσ)
  | @indBoxBeta P Pa Pa' Pb M M' step step' v v' _ _ _ _ ihP ihM ihst ihv =>
    simp only [Core.psubst, psubst_liftAllPoly, psubst_lift1_shift]
    rw [show Core.psubst (Core.liftSub (Core.liftSub σ')) (Core.rename (liftRen (· + 1)) M') = _ from
        liftSubN_lift_add 1 σ' M']
    exact ParRed.indBoxBeta (ihP hσ) (ihM (ParRed.liftSub hσ)) (ihst hσ) (ihv hσ)
  | nuBox _ ihP => exact ParRed.nuBox (ihP hσ)
  | unfoldNu _ _ _ _ ihP ihS ihc ihs => exact ParRed.unfoldNu (ihP hσ) (ihS hσ) (ihc hσ) (ihs hσ)
  | outNuCong _ _ ihP iht => exact ParRed.outNuCong (ihP hσ) (iht hσ)
  | @outNuBeta P Pa Pa' Pb S S' c c' s s' _ _ _ _ ihP ihS ihc ihs =>
    simp only [Core.psubst, psubst_mapPoly, psubst_lift1_shift]
    exact ParRed.outNuBeta (ihP hσ) (ihS hσ) (ihc hσ) (ihs hσ)
  | ibox _ _ ihP ihi => exact ParRed.ibox (ihP hσ) (ihi hσ)
  | iroll _ _ _ ihP ihi iha => exact ParRed.iroll (ihP hσ) (ihi hσ) (iha hσ)
  | indIBoxCong _ _ _ _ _ ihP ihM ihst ihi ihs =>
    exact ParRed.indIBoxCong (ihP hσ) (ihM (ParRed.liftSub (ParRed.liftSub hσ))) (ihst hσ) (ihi hσ)
      (ihs hσ)
  | @indIBoxBeta I D Pa Pa' Pb M M' step step' idx idx' idx'' v v' _ _ _ _ _ ihP ihM ihst ihi ihv =>
    have hM : Core.psubst (Core.liftSub (Core.liftSub (Core.liftSub (Core.liftSub σ'))))
        (Core.rename (liftRen (liftRen (· + 2))) M') =
        Core.rename (liftRen (liftRen (· + 2))) (Core.psubst (Core.liftSub (Core.liftSub σ')) M') := by
      have := liftSubN_lift2_add 2 σ' M'; simpa [liftSubN] using this
    simp only [Core.psubst, psubst_liftAllIPoly, List.map_cons, List.map_nil,
      psubst_lift1_shift, psubst_lift2_shift]
    rw [hM]
    exact ParRed.indIBoxBeta (ihP hσ) (ihM (ParRed.liftSub (ParRed.liftSub hσ))) (ihst hσ) (ihi hσ)
      (ihv hσ)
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

theorem ParRed.interpPoly (P : PPolyDesc) {Pa Pa' X X' : Term} (hPa : ParRed Pa Pa') (hX : ParRed X X') :
    ParRed (Core.interpPoly P Pa X) (Core.interpPoly P Pa' X') := by
  induction P with
  | void => exact ParRed.empty
  | unit => exact ParRed.unitTy
  | param => exact hPa
  | recVar => exact hX
  | sum P₁ P₂ ih₁ ih₂ => exact ParRed.sumTy ih₁ ih₂
  | prod P₁ P₂ ih₁ ih₂ => exact ParRed.sigma ih₁ (ParRed.rename (· + 1) ih₂)

theorem ParRed.allPoly (Q : PPolyDesc) {Pa Pa' X X' M M' v v' : Term}
    (hPa : ParRed Pa Pa') (hX : ParRed X X') (hM : ParRed M M') (hv : ParRed v v') :
    ParRed (Core.allPoly Q Pa X M v) (Core.allPoly Q Pa' X' M' v') := by
  induction Q generalizing Pa Pa' X X' M M' v v' with
  | void => exact ParRed.empty
  | unit => exact ParRed.sigma (ParRed.eqTy ParRed.unitTy ParRed.star hv) ParRed.unitTy
  | param =>
    exact ParRed.isect hPa
      (ParRed.sigma (ParRed.eqTy (ParRed.rename (· + 1) hPa) (ParRed.var 0) (ParRed.rename (· + 1) hv))
        (ParRed.rename (· + 2) hPa))
  | recVar => exact ParRed.subst0 hv hM
  | sum Q₁ Q₂ ih₁ ih₂ =>
    have hA₁ := ParRed.interpPoly Q₁ hPa hX
    have hA₂ := ParRed.interpPoly Q₂ hPa hX
    have hS  := ParRed.sumTy hA₁ hA₂
    exact ParRed.sumTy
      (ParRed.sigma hA₁
        (ParRed.sigma
          (ParRed.eqTy (ParRed.rename (· + 1) hS)
            (ParRed.inl (ParRed.rename (· + 1) hA₁) (ParRed.rename (· + 1) hA₂) (ParRed.var 0))
            (ParRed.rename (· + 1) hv))
          (ih₁ (ParRed.rename (· + 2) hPa) (ParRed.rename (· + 2) hX) (ParRed.rename (liftRen (· + 2)) hM) (ParRed.var 1))))
      (ParRed.sigma hA₂
        (ParRed.sigma
          (ParRed.eqTy (ParRed.rename (· + 1) hS)
            (ParRed.inr (ParRed.rename (· + 1) hA₁) (ParRed.rename (· + 1) hA₂) (ParRed.var 0))
            (ParRed.rename (· + 1) hv))
          (ih₂ (ParRed.rename (· + 2) hPa) (ParRed.rename (· + 2) hX) (ParRed.rename (liftRen (· + 2)) hM) (ParRed.var 1))))
  | prod Q₁ Q₂ ih₁ ih₂ =>
    have hA₁ := ParRed.interpPoly Q₁ hPa hX
    have hA₂ := ParRed.interpPoly Q₂ hPa hX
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
            (ih₁ (ParRed.rename (· + 3) hPa) (ParRed.rename (· + 3) hX) (ParRed.rename (liftRen (· + 3)) hM) (ParRed.var 2))
            (ParRed.rename (· + 1)
              (ih₂ (ParRed.rename (· + 3) hPa) (ParRed.rename (· + 3) hX) (ParRed.rename (liftRen (· + 3)) hM) (ParRed.var 1))))))

theorem ParRed.liftAllPoly (Q : PPolyDesc) {Pa Pa' X X' M M' f f' v v' : Term}
    (hPa : ParRed Pa Pa') (hX : ParRed X X') (hM : ParRed M M') (hf : ParRed f f') (hv : ParRed v v') :
    ParRed (Core.liftAllPoly Q Pa X M f v) (Core.liftAllPoly Q Pa' X' M' f' v') := by
  induction Q generalizing Pa Pa' X X' M M' f f' v v' with
  | void => exact hv
  | unit =>
    exact ParRed.unitElimCong
      (ParRed.allPoly .unit (ParRed.rename (· + 1) hPa) (ParRed.rename (· + 1) hX) (ParRed.rename (liftRen (· + 1)) hM)
        (ParRed.var 0))
      hv
      (ParRed.pair (ParRed.eqTy ParRed.unitTy ParRed.star ParRed.star) ParRed.unitTy
        (ParRed.reflCong ParRed.star) ParRed.star)
  | param =>
    exact ParRed.isectIntro hPa
      (ParRed.sigma (ParRed.eqTy (ParRed.rename (· + 1) hPa) (ParRed.var 0) (ParRed.rename (· + 1) hv))
        (ParRed.rename (· + 2) hPa))
      hv
      (ParRed.pair (ParRed.eqTy hPa hv hv) (ParRed.rename (· + 1) hPa) (ParRed.reflCong hv) hv)
  | recVar => exact ParRed.appCong hf hv
  | sum Q₁ Q₂ ih₁ ih₂ =>
    have hX₁ := ParRed.rename (· + 1) hX
    have hPa₁ := ParRed.rename (· + 1) hPa
    have hM₁ := ParRed.rename (liftRen (· + 1)) hM
    have hA₁ := ParRed.interpPoly Q₁ hPa hX
    have hA₂ := ParRed.interpPoly Q₂ hPa hX
    have hA₁₁ := ParRed.interpPoly Q₁ hPa₁ hX₁
    have hA₂₁ := ParRed.interpPoly Q₂ hPa₁ hX₁
    have hS₁ := ParRed.sumTy hA₁₁ hA₂₁
    have hvL := ParRed.inl hA₁₁ hA₂₁ (ParRed.var 0)
    have hvR := ParRed.inr hA₁₁ hA₂₁ (ParRed.var 0)
    have hLcod := fun {t t' : Term} (ht : ParRed t t') =>
      ParRed.sigma (q := .zero)
        (ParRed.eqTy (ParRed.rename (· + 1) hS₁)
          (ParRed.inl (ParRed.rename (· + 1) hA₁₁) (ParRed.rename (· + 1) hA₂₁) (ParRed.var 0))
          (ParRed.rename (· + 1) ht))
        (ParRed.allPoly Q₁ (ParRed.rename (· + 2) hPa₁) (ParRed.rename (· + 2) hX₁)
          (ParRed.rename (liftRen (· + 2)) hM₁) (ParRed.var 1))
    have hRcod := fun {t t' : Term} (ht : ParRed t t') =>
      ParRed.sigma (q := .zero)
        (ParRed.eqTy (ParRed.rename (· + 1) hS₁)
          (ParRed.inr (ParRed.rename (· + 1) hA₁₁) (ParRed.rename (· + 1) hA₂₁) (ParRed.var 0))
          (ParRed.rename (· + 1) ht))
        (ParRed.allPoly Q₂ (ParRed.rename (· + 2) hPa₁) (ParRed.rename (· + 2) hX₁)
          (ParRed.rename (liftRen (· + 2)) hM₁) (ParRed.var 1))
    exact ParRed.caseSumCong
      (ParRed.allPoly (.sum Q₁ Q₂) hPa₁ hX₁ hM₁ (ParRed.var 0)) hA₁ hA₂ hv
      (ParRed.inl (ParRed.sigma hA₁₁ (hLcod hvL)) (ParRed.sigma hA₂₁ (hRcod hvL))
        (ParRed.pair hA₁₁ (hLcod hvL) (ParRed.var 0)
          (ParRed.pair (ParRed.eqTy hS₁ hvL hvL)
            (ParRed.allPoly Q₁ (ParRed.rename (· + 1) hPa₁) (ParRed.rename (· + 1) hX₁) (ParRed.rename (liftRen (· + 1)) hM₁) (ParRed.var 1))
            (ParRed.reflCong hvL)
            (ih₁ hPa₁ hX₁ hM₁ (ParRed.rename (· + 1) hf) (ParRed.var 0)))))
      (ParRed.inr (ParRed.sigma hA₁₁ (hLcod hvR)) (ParRed.sigma hA₂₁ (hRcod hvR))
        (ParRed.pair hA₂₁ (hRcod hvR) (ParRed.var 0)
          (ParRed.pair (ParRed.eqTy hS₁ hvR hvR)
            (ParRed.allPoly Q₂ (ParRed.rename (· + 1) hPa₁) (ParRed.rename (· + 1) hX₁) (ParRed.rename (liftRen (· + 1)) hM₁) (ParRed.var 1))
            (ParRed.reflCong hvR)
            (ih₂ hPa₁ hX₁ hM₁ (ParRed.rename (· + 1) hf) (ParRed.var 0)))))
  | prod Q₁ Q₂ ih₁ ih₂ =>
    have hX₁ := ParRed.rename (· + 1) hX
    have hPa₁ := ParRed.rename (· + 1) hPa
    have hM₁ := ParRed.rename (liftRen (· + 1)) hM
    have hX₂ := ParRed.rename (· + 2) hX
    have hPa₂ := ParRed.rename (· + 2) hPa
    have hM₂ := ParRed.rename (liftRen (· + 2)) hM
    have hA₁₂ := ParRed.interpPoly Q₁ hPa₂ hX₂
    have hA₂₂ := ParRed.interpPoly Q₂ hPa₂ hX₂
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
          (ParRed.allPoly Q₁ (ParRed.rename (· + 3) hPa₂) (ParRed.rename (· + 3) hX₂) (ParRed.rename (liftRen (· + 3)) hM₂) (ParRed.var 2))
          (ParRed.rename (· + 1)
            (ParRed.allPoly Q₂ (ParRed.rename (· + 3) hPa₂) (ParRed.rename (· + 3) hX₂) (ParRed.rename (liftRen (· + 3)) hM₂) (ParRed.var 1)))))
    have hCod2 := ParRed.sigma (q := .zero)
      (ParRed.eqTy (ParRed.rename (· + 1) hPr₂)
        (ParRed.pair (q := .one) (ParRed.rename (· + 1) hA₁₂)
          (ParRed.rename (liftRen (· + 1)) (ParRed.rename (· + 1) hA₂₂))
          (ParRed.var 2) (ParRed.var 0))
        (ParRed.rename (· + 1) hvP))
      (ParRed.sigma (q := .one)
        (ParRed.allPoly Q₁ (ParRed.rename (· + 2) hPa₂) (ParRed.rename (· + 2) hX₂) (ParRed.rename (liftRen (· + 2)) hM₂) (ParRed.var 3))
        (ParRed.rename (· + 1)
          (ParRed.allPoly Q₂ (ParRed.rename (· + 2) hPa₂) (ParRed.rename (· + 2) hX₂) (ParRed.rename (liftRen (· + 2)) hM₂) (ParRed.var 1))))
    have hCod3 := ParRed.sigma (q := .one)
      (ParRed.allPoly Q₁ (ParRed.rename (· + 1) hPa₂) (ParRed.rename (· + 1) hX₂) (ParRed.rename (liftRen (· + 1)) hM₂) (ParRed.var 2))
      (ParRed.rename (· + 1)
        (ParRed.allPoly Q₂ (ParRed.rename (· + 1) hPa₂) (ParRed.rename (· + 1) hX₂) (ParRed.rename (liftRen (· + 1)) hM₂) (ParRed.var 1)))
    exact ParRed.letPairCong
      (ParRed.allPoly (.prod Q₁ Q₂) hPa₁ hX₁ hM₁ (ParRed.var 0)) hv
      (ParRed.pair hA₁₂ hCod1 (ParRed.var 1)
        (ParRed.pair hA₂₂ hCod2 (ParRed.var 0)
          (ParRed.pair (ParRed.eqTy hPr₂ hvP hvP) hCod3 (ParRed.reflCong hvP)
            (ParRed.pair
              (ParRed.allPoly Q₁ hPa₂ hX₂ hM₂ (ParRed.var 1))
              (ParRed.rename (· + 1) (ParRed.allPoly Q₂ hPa₂ hX₂ hM₂ (ParRed.var 0)))
              (ih₁ hPa₂ hX₂ hM₂ (ParRed.rename (· + 2) hf) (ParRed.var 1))
              (ih₂ hPa₂ hX₂ hM₂ (ParRed.rename (· + 2) hf) (ParRed.var 0))))))

theorem ParRed.mapPoly (P : PPolyDesc) {Pa Pa' X X' Y Y' f f' v v' : Term}
    (hPa : ParRed Pa Pa') (hX : ParRed X X') (hY : ParRed Y Y') (hf : ParRed f f') (hv : ParRed v v') :
    ParRed (Core.mapPoly P Pa X Y f v) (Core.mapPoly P Pa' X' Y' f' v') := by
  induction P generalizing Pa Pa' X X' Y Y' f f' v v' with
  | void | unit | param => exact hv
  | recVar => exact ParRed.appCong hf hv
  | sum P₁ P₂ ih₁ ih₂ =>
    have hX₁ := ParRed.rename (· + 1) hX
    have hPa₁ := ParRed.rename (· + 1) hPa
    have hY₁ := ParRed.rename (· + 1) hY
    exact ParRed.caseSumCong
      (ParRed.interpPoly (.sum P₁ P₂) hPa₁ hY₁)
      (ParRed.interpPoly P₁ hPa hX) (ParRed.interpPoly P₂ hPa hX) hv
      (ParRed.inl (ParRed.interpPoly P₁ hPa₁ hY₁) (ParRed.interpPoly P₂ hPa₁ hY₁)
        (ih₁ hPa₁ hX₁ hY₁ (ParRed.rename (· + 1) hf) (ParRed.var 0)))
      (ParRed.inr (ParRed.interpPoly P₁ hPa₁ hY₁) (ParRed.interpPoly P₂ hPa₁ hY₁)
        (ih₂ hPa₁ hX₁ hY₁ (ParRed.rename (· + 1) hf) (ParRed.var 0)))
  | prod P₁ P₂ ih₁ ih₂ =>
    have hX₂ := ParRed.rename (· + 2) hX
    have hPa₂ := ParRed.rename (· + 2) hPa
    have hY₂ := ParRed.rename (· + 2) hY
    exact ParRed.letPairCong
      (ParRed.interpPoly (.prod P₁ P₂) (ParRed.rename (· + 1) hPa) (ParRed.rename (· + 1) hY)) hv
      (ParRed.pair (ParRed.interpPoly P₁ hPa₂ hY₂) (ParRed.rename (· + 1) (ParRed.interpPoly P₂ hPa₂ hY₂))
        (ih₁ hPa₂ hX₂ hY₂ (ParRed.rename (· + 2) hf) (ParRed.var 1))
        (ih₂ hPa₂ hX₂ hY₂ (ParRed.rename (· + 2) hf) (ParRed.var 0)))

/-- Pointwise parallel reduction across an indexed polynomial environment list. -/
inductive ParRedEnv : List Term → List Term → Prop where
  | nil : ParRedEnv [] []
  | cons {t t' : Term} {ts ts' : List Term} :
      ParRed t t' → ParRedEnv ts ts' → ParRedEnv (t :: ts) (t' :: ts')

theorem ParRedEnv.shiftEnv (k : Nat) {env env' : List Term}
    (h : ParRedEnv env env') :
    ParRedEnv (Core.shiftEnv k env) (Core.shiftEnv k env') := by
  induction h with
  | nil => exact .nil
  | cons ht _ ih => exact .cons (ParRed.rename (· + k) ht) ih

theorem ParRedEnv.lookupCtx_getD {env env' : List Term}
    (h : ParRedEnv env env') (k : Nat) :
    ParRed ((lookupCtx env k).getD .star) ((lookupCtx env' k).getD .star) := by
  induction h generalizing k with
  | nil => exact ParRed.star
  | cons ht _ ih =>
    cases k with
    | zero => exact ht
    | succ k => exact ih k

theorem ParRed.evalPolyValExpr {env env' : List Term} (h : ParRedEnv env env')
    (P : PPolyDesc) (e : PolyValExpr) :
    ParRed (Core.evalPolyValExpr env P e) (Core.evalPolyValExpr env' P e) := by
  induction e generalizing P with
  | ivar k => exact ParRedEnv.lookupCtx_getD h k
  | star => exact ParRed.star
  | inl P₁ P₂ _ ih => exact ParRed.inl (ParRed.refl _) (ParRed.refl _) (ih P)
  | inr P₁ P₂ _ ih => exact ParRed.inr (ParRed.refl _) (ParRed.refl _) (ih P)
  | pair P₁ P₂ _ _ ih₁ ih₂ => exact ParRed.pair (ParRed.refl _) (ParRed.refl _) (ih₁ P) (ih₂ P)
  | roll P' _ ih => exact ParRed.roll ParRed.unitTy (ih P')

theorem ParRed.interpIPoly (I : PPolyDesc) (D_root D : IPolyDesc) {Pa Pa' : Term} {env env' : List Term}
    (hPa : ParRed Pa Pa') (h : ParRedEnv env env') :
    ParRed (Core.interpIPoly I D_root D Pa env) (Core.interpIPoly I D_root D Pa' env') := by
  induction D generalizing Pa Pa' env env' with
  | void => exact ParRed.empty
  | unit => exact ParRed.unitTy
  | constBox Q => exact ParRed.box (P := Q) ParRed.unitTy
  | param => exact hPa
  | recVar idx => exact ParRed.ibox hPa (ParRed.evalPolyValExpr h I idx)
  | existsIdx P_k D ih =>
    exact ParRed.sigma (ParRed.box (P := P_k) ParRed.unitTy)
      (ih (ParRed.rename (· + 1) hPa) (.cons (ParRed.var 0) (ParRedEnv.shiftEnv 1 h)))
  | guardEq lhs rhs D ih =>
    exact ParRed.sigma
      (ParRed.eqTy (ParRed.box (P := I) ParRed.unitTy) (ParRed.evalPolyValExpr h I lhs) (ParRed.evalPolyValExpr h I rhs))
      (ih (ParRed.rename (· + 1) hPa) (ParRedEnv.shiftEnv 1 h))
  | sum D₁ D₂ ih₁ ih₂ => exact ParRed.sumTy (ih₁ hPa h) (ih₂ hPa h)
  | prod D₁ D₂ ih₁ ih₂ => exact ParRed.sigma (ih₁ hPa h) (ParRed.rename (· + 1) (ih₂ hPa h))

theorem ParRed.allIPoly (I : PPolyDesc) (D_root D : IPolyDesc) {Pa Pa' : Term} {env env' : List Term}
    {M M' v v' : Term} (hPa : ParRed Pa Pa') (henv : ParRedEnv env env')
    (hM : ParRed M M') (hv : ParRed v v') :
    ParRed (Core.allIPoly I D_root D Pa env M v) (Core.allIPoly I D_root D Pa' env' M' v') := by
  induction D generalizing Pa Pa' env env' M M' v v' with
  | void => exact ParRed.empty
  | unit => exact ParRed.sigma (ParRed.eqTy ParRed.unitTy ParRed.star hv) ParRed.unitTy
  | constBox Q =>
    exact ParRed.isect (ParRed.box (P := Q) ParRed.unitTy)
      (ParRed.sigma (ParRed.eqTy (ParRed.box (P := Q) ParRed.unitTy) (ParRed.var 0) (ParRed.rename (· + 1) hv))
        (ParRed.box (P := Q) ParRed.unitTy))
  | param =>
    exact ParRed.isect hPa
      (ParRed.sigma (ParRed.eqTy (ParRed.rename (· + 1) hPa) (ParRed.var 0) (ParRed.rename (· + 1) hv))
        (ParRed.rename (· + 2) hPa))
  | recVar idx => exact ParRed.subst2 (ParRed.evalPolyValExpr henv I idx) hv hM
  | existsIdx P_k D ih =>
    have hB := ParRed.interpIPoly I D_root D (ParRed.rename (· + 1) hPa) (.cons (ParRed.var 0) (ParRedEnv.shiftEnv 1 henv))
    have hSig := ParRed.sigma (q := .zero) (ParRed.box (P := P_k) ParRed.unitTy) hB
    exact ParRed.sigma (ParRed.box (P := P_k) ParRed.unitTy)
      (ParRed.sigma hB
        (ParRed.sigma
          (ParRed.eqTy (ParRed.rename (· + 2) hSig)
            (ParRed.pair (ParRed.box (P := P_k) ParRed.unitTy) (ParRed.rename (liftRen (· + 2)) hB)
              (ParRed.var 1) (ParRed.var 0))
            (ParRed.rename (· + 2) hv))
          (ih (ParRed.rename (· + 3) hPa) (.cons (ParRed.var 2) (ParRedEnv.shiftEnv 3 henv))
            (ParRed.rename (liftRen (liftRen (· + 3))) hM) (ParRed.var 1))))
  | guardEq lhs rhs D ih =>
    have hEq := ParRed.eqTy (ParRed.box (P := I) ParRed.unitTy)
      (ParRed.evalPolyValExpr henv I lhs) (ParRed.evalPolyValExpr henv I rhs)
    have hB := ParRed.interpIPoly I D_root D (ParRed.rename (· + 1) hPa) (ParRedEnv.shiftEnv 1 henv)
    have hSig := ParRed.sigma (q := .zero) hEq hB
    exact ParRed.sigma hEq
      (ParRed.sigma hB
        (ParRed.sigma
          (ParRed.eqTy (ParRed.rename (· + 2) hSig)
            (ParRed.pair (ParRed.rename (· + 2) hEq) (ParRed.rename (liftRen (· + 2)) hB)
              (ParRed.var 1) (ParRed.var 0))
            (ParRed.rename (· + 2) hv))
          (ih (ParRed.rename (· + 3) hPa) (ParRedEnv.shiftEnv 3 henv)
            (ParRed.rename (liftRen (liftRen (· + 3))) hM) (ParRed.var 1))))
  | sum D₁ D₂ ih₁ ih₂ =>
    have hA₁ := ParRed.interpIPoly I D_root D₁ hPa henv
    have hA₂ := ParRed.interpIPoly I D_root D₂ hPa henv
    have hS  := ParRed.sumTy hA₁ hA₂
    exact ParRed.sumTy
      (ParRed.sigma hA₁
        (ParRed.sigma
          (ParRed.eqTy (ParRed.rename (· + 1) hS)
            (ParRed.inl (ParRed.rename (· + 1) hA₁) (ParRed.rename (· + 1) hA₂) (ParRed.var 0))
            (ParRed.rename (· + 1) hv))
          (ih₁ (ParRed.rename (· + 2) hPa) (ParRedEnv.shiftEnv 2 henv) (ParRed.rename (liftRen (liftRen (· + 2))) hM) (ParRed.var 1))))
      (ParRed.sigma hA₂
        (ParRed.sigma
          (ParRed.eqTy (ParRed.rename (· + 1) hS)
            (ParRed.inr (ParRed.rename (· + 1) hA₁) (ParRed.rename (· + 1) hA₂) (ParRed.var 0))
            (ParRed.rename (· + 1) hv))
          (ih₂ (ParRed.rename (· + 2) hPa) (ParRedEnv.shiftEnv 2 henv) (ParRed.rename (liftRen (liftRen (· + 2))) hM) (ParRed.var 1))))
  | prod D₁ D₂ ih₁ ih₂ =>
    have hA₁ := ParRed.interpIPoly I D_root D₁ hPa henv
    have hA₂ := ParRed.interpIPoly I D_root D₂ hPa henv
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
            (ih₁ (ParRed.rename (· + 3) hPa) (ParRedEnv.shiftEnv 3 henv) (ParRed.rename (liftRen (liftRen (· + 3))) hM) (ParRed.var 2))
            (ParRed.rename (· + 1)
              (ih₂ (ParRed.rename (· + 3) hPa) (ParRedEnv.shiftEnv 3 henv) (ParRed.rename (liftRen (liftRen (· + 3))) hM) (ParRed.var 1))))))

theorem ParRed.liftAllIPoly (I : PPolyDesc) (D_root D : IPolyDesc) {Pa Pa' : Term} {env env' : List Term}
    {M M' f f' v v' : Term} (hPa : ParRed Pa Pa') (henv : ParRedEnv env env')
    (hM : ParRed M M') (hf : ParRed f f') (hv : ParRed v v') :
    ParRed (Core.liftAllIPoly I D_root D Pa env M f v)
      (Core.liftAllIPoly I D_root D Pa' env' M' f' v') := by
  induction D generalizing Pa Pa' env env' M M' f f' v v' with
  | void => exact hv
  | unit =>
    exact ParRed.unitElimCong
      (ParRed.allIPoly I D_root .unit (ParRed.rename (· + 1) hPa) (ParRedEnv.shiftEnv 1 henv)
        (ParRed.rename (liftRen (liftRen (· + 1))) hM) (ParRed.var 0))
      hv
      (ParRed.pair (ParRed.eqTy ParRed.unitTy ParRed.star ParRed.star) ParRed.unitTy
        (ParRed.reflCong ParRed.star) ParRed.star)
  | constBox Q =>
    exact ParRed.isectIntro (ParRed.box (P := Q) ParRed.unitTy)
      (ParRed.sigma (ParRed.eqTy (ParRed.box (P := Q) ParRed.unitTy) (ParRed.var 0) (ParRed.rename (· + 1) hv)) (ParRed.box (P := Q) ParRed.unitTy))
      hv
      (ParRed.pair (ParRed.eqTy (ParRed.box (P := Q) ParRed.unitTy) hv hv) (ParRed.box (P := Q) ParRed.unitTy) (ParRed.reflCong hv) hv)
  | param =>
    exact ParRed.isectIntro hPa
      (ParRed.sigma (ParRed.eqTy (ParRed.rename (· + 1) hPa) (ParRed.var 0) (ParRed.rename (· + 1) hv))
        (ParRed.rename (· + 2) hPa))
      hv
      (ParRed.pair (ParRed.eqTy hPa hv hv) (ParRed.rename (· + 1) hPa) (ParRed.reflCong hv) hv)
  | recVar idx =>
    exact ParRed.appCong (ParRed.appCong hf (ParRed.evalPolyValExpr henv I idx)) hv
  | existsIdx P_k D ih =>
    have hM₁ := ParRed.rename (liftRen (liftRen (· + 1))) hM
    have hM₂ := ParRed.rename (liftRen (liftRen (· + 2))) hM
    have henv₂ := ParRedEnv.shiftEnv 2 henv
    have hPa₂ := ParRed.rename (· + 2) hPa
    have hB₂ := ParRed.interpIPoly I D_root D (ParRed.rename (· + 1) hPa₂) (.cons (ParRed.var 0) (ParRedEnv.shiftEnv 1 henv₂))
    have hSig₂ := ParRed.sigma (q := .zero) (ParRed.box (P := P_k) ParRed.unitTy) hB₂
    have hvP := ParRed.pair (q := .zero) (ParRed.box (P := P_k) ParRed.unitTy) hB₂ (ParRed.var 1) (ParRed.var 0)
    have hCod1 := ParRed.sigma (q := .zero) hB₂
      (ParRed.sigma (q := .zero)
        (ParRed.eqTy (ParRed.rename (· + 2) hSig₂)
          (ParRed.pair (q := .zero) (ParRed.box (P := P_k) ParRed.unitTy) (ParRed.rename (liftRen (· + 2)) hB₂)
            (ParRed.var 1) (ParRed.var 0))
          (ParRed.rename (· + 2) hvP))
        (ParRed.allIPoly I D_root D (ParRed.rename (· + 3) hPa₂) (.cons (ParRed.var 2) (ParRedEnv.shiftEnv 3 henv₂))
          (ParRed.rename (liftRen (liftRen (· + 3))) hM₂) (ParRed.var 1)))
    have hCod2 := ParRed.sigma (q := .zero)
      (ParRed.eqTy (ParRed.rename (· + 1) hSig₂)
        (ParRed.pair (q := .zero) (ParRed.box (P := P_k) ParRed.unitTy) (ParRed.rename (liftRen (· + 1)) hB₂)
          (ParRed.var 2) (ParRed.var 0))
        (ParRed.rename (· + 1) hvP))
      (ParRed.allIPoly I D_root D (ParRed.rename (· + 2) hPa₂) (.cons (ParRed.var 3) (ParRedEnv.shiftEnv 2 henv₂))
        (ParRed.rename (liftRen (liftRen (· + 2))) hM₂) (ParRed.var 1))
    have hCod3 := ParRed.allIPoly I D_root D (ParRed.rename (· + 1) hPa₂) (.cons (ParRed.var 2) (ParRedEnv.shiftEnv 1 henv₂))
      (ParRed.rename (liftRen (liftRen (· + 1))) hM₂) (ParRed.var 1)
    exact ParRed.letPairCong
      (ParRed.allIPoly I D_root (.existsIdx P_k D) (ParRed.rename (· + 1) hPa) (ParRedEnv.shiftEnv 1 henv) hM₁ (ParRed.var 0)) hv
      (ParRed.pair (ParRed.box (P := P_k) ParRed.unitTy) hCod1 (ParRed.var 1)
        (ParRed.pair (ParRed.interpIPoly I D_root D hPa₂ (.cons (ParRed.var 1) henv₂)) hCod2 (ParRed.var 0)
          (ParRed.pair (ParRed.eqTy hSig₂ hvP hvP) hCod3 (ParRed.reflCong hvP)
            (ih hPa₂ (.cons (ParRed.var 1) henv₂) hM₂ (ParRed.rename (· + 2) hf) (ParRed.var 0)))))
  | guardEq lhs rhs D ih =>
    have hM₁ := ParRed.rename (liftRen (liftRen (· + 1))) hM
    have hM₂ := ParRed.rename (liftRen (liftRen (· + 2))) hM
    have henv₂ := ParRedEnv.shiftEnv 2 henv
    have hPa₂ := ParRed.rename (· + 2) hPa
    have hEq₂ := ParRed.eqTy (ParRed.box (P := I) ParRed.unitTy)
      (ParRed.evalPolyValExpr henv₂ I lhs) (ParRed.evalPolyValExpr henv₂ I rhs)
    have hB₂ := ParRed.interpIPoly I D_root D (ParRed.rename (· + 1) hPa₂) (ParRedEnv.shiftEnv 1 henv₂)
    have hSig₂ := ParRed.sigma (q := .zero) hEq₂ hB₂
    have hvP := ParRed.pair (q := .zero) hEq₂ hB₂ (ParRed.var 1) (ParRed.var 0)
    have hCod1 := ParRed.sigma (q := .zero) hB₂
      (ParRed.sigma (q := .zero)
        (ParRed.eqTy (ParRed.rename (· + 2) hSig₂)
          (ParRed.pair (q := .zero) (ParRed.rename (· + 2) hEq₂) (ParRed.rename (liftRen (· + 2)) hB₂)
            (ParRed.var 1) (ParRed.var 0))
          (ParRed.rename (· + 2) hvP))
        (ParRed.allIPoly I D_root D (ParRed.rename (· + 3) hPa₂) (ParRedEnv.shiftEnv 3 henv₂)
          (ParRed.rename (liftRen (liftRen (· + 3))) hM₂) (ParRed.var 1)))
    have hCod2 := ParRed.sigma (q := .zero)
      (ParRed.eqTy (ParRed.rename (· + 1) hSig₂)
        (ParRed.pair (q := .zero) (ParRed.rename (· + 1) hEq₂) (ParRed.rename (liftRen (· + 1)) hB₂)
          (ParRed.var 2) (ParRed.var 0))
        (ParRed.rename (· + 1) hvP))
      (ParRed.allIPoly I D_root D (ParRed.rename (· + 2) hPa₂) (ParRedEnv.shiftEnv 2 henv₂)
        (ParRed.rename (liftRen (liftRen (· + 2))) hM₂) (ParRed.var 1))
    have hCod3 := ParRed.allIPoly I D_root D (ParRed.rename (· + 1) hPa₂) (ParRedEnv.shiftEnv 1 henv₂)
      (ParRed.rename (liftRen (liftRen (· + 1))) hM₂) (ParRed.var 1)
    exact ParRed.letPairCong
      (ParRed.allIPoly I D_root (.guardEq lhs rhs D) (ParRed.rename (· + 1) hPa) (ParRedEnv.shiftEnv 1 henv) hM₁ (ParRed.var 0)) hv
      (ParRed.pair hEq₂ hCod1 (ParRed.var 1)
        (ParRed.pair (ParRed.interpIPoly I D_root D hPa₂ henv₂) hCod2 (ParRed.var 0)
          (ParRed.pair (ParRed.eqTy hSig₂ hvP hvP) hCod3 (ParRed.reflCong hvP)
            (ih hPa₂ henv₂ hM₂ (ParRed.rename (· + 2) hf) (ParRed.var 0)))))
  | sum D₁ D₂ ih₁ ih₂ =>
    have henv₁ := ParRedEnv.shiftEnv 1 henv
    have hPa₁ := ParRed.rename (· + 1) hPa
    have hM₁ := ParRed.rename (liftRen (liftRen (· + 1))) hM
    have hA₁ := ParRed.interpIPoly I D_root D₁ hPa henv
    have hA₂ := ParRed.interpIPoly I D_root D₂ hPa henv
    have hA₁₁ := ParRed.interpIPoly I D_root D₁ hPa₁ henv₁
    have hA₂₁ := ParRed.interpIPoly I D_root D₂ hPa₁ henv₁
    have hS₁ := ParRed.sumTy hA₁₁ hA₂₁
    have hvL := ParRed.inl hA₁₁ hA₂₁ (ParRed.var 0)
    have hvR := ParRed.inr hA₁₁ hA₂₁ (ParRed.var 0)
    have hLcod := fun {t t' : Term} (ht : ParRed t t') =>
      ParRed.sigma (q := .zero)
        (ParRed.eqTy (ParRed.rename (· + 1) hS₁)
          (ParRed.inl (ParRed.rename (· + 1) hA₁₁) (ParRed.rename (· + 1) hA₂₁) (ParRed.var 0))
          (ParRed.rename (· + 1) ht))
        (ParRed.allIPoly I D_root D₁ (ParRed.rename (· + 2) hPa₁) (ParRedEnv.shiftEnv 2 henv₁)
          (ParRed.rename (liftRen (liftRen (· + 2))) hM₁) (ParRed.var 1))
    have hRcod := fun {t t' : Term} (ht : ParRed t t') =>
      ParRed.sigma (q := .zero)
        (ParRed.eqTy (ParRed.rename (· + 1) hS₁)
          (ParRed.inr (ParRed.rename (· + 1) hA₁₁) (ParRed.rename (· + 1) hA₂₁) (ParRed.var 0))
          (ParRed.rename (· + 1) ht))
        (ParRed.allIPoly I D_root D₂ (ParRed.rename (· + 2) hPa₁) (ParRedEnv.shiftEnv 2 henv₁)
          (ParRed.rename (liftRen (liftRen (· + 2))) hM₁) (ParRed.var 1))
    exact ParRed.caseSumCong
      (ParRed.allIPoly I D_root (.sum D₁ D₂) hPa₁ henv₁ hM₁ (ParRed.var 0)) hA₁ hA₂ hv
      (ParRed.inl (ParRed.sigma hA₁₁ (hLcod hvL)) (ParRed.sigma hA₂₁ (hRcod hvL))
        (ParRed.pair hA₁₁ (hLcod hvL) (ParRed.var 0)
          (ParRed.pair (ParRed.eqTy hS₁ hvL hvL)
            (ParRed.allIPoly I D_root D₁ (ParRed.rename (· + 1) hPa₁) (ParRedEnv.shiftEnv 1 henv₁)
              (ParRed.rename (liftRen (liftRen (· + 1))) hM₁) (ParRed.var 1))
            (ParRed.reflCong hvL)
            (ih₁ hPa₁ henv₁ hM₁ (ParRed.rename (· + 1) hf) (ParRed.var 0)))))
      (ParRed.inr (ParRed.sigma hA₁₁ (hLcod hvR)) (ParRed.sigma hA₂₁ (hRcod hvR))
        (ParRed.pair hA₂₁ (hRcod hvR) (ParRed.var 0)
          (ParRed.pair (ParRed.eqTy hS₁ hvR hvR)
            (ParRed.allIPoly I D_root D₂ (ParRed.rename (· + 1) hPa₁) (ParRedEnv.shiftEnv 1 henv₁)
              (ParRed.rename (liftRen (liftRen (· + 1))) hM₁) (ParRed.var 1))
            (ParRed.reflCong hvR)
            (ih₂ hPa₁ henv₁ hM₁ (ParRed.rename (· + 1) hf) (ParRed.var 0)))))
  | prod D₁ D₂ ih₁ ih₂ =>
    have henv₁ := ParRedEnv.shiftEnv 1 henv
    have hPa₁ := ParRed.rename (· + 1) hPa
    have hM₁ := ParRed.rename (liftRen (liftRen (· + 1))) hM
    have henv₂ := ParRedEnv.shiftEnv 2 henv
    have hPa₂ := ParRed.rename (· + 2) hPa
    have hM₂ := ParRed.rename (liftRen (liftRen (· + 2))) hM
    have hA₁₂ := ParRed.interpIPoly I D_root D₁ hPa₂ henv₂
    have hA₂₂ := ParRed.interpIPoly I D_root D₂ hPa₂ henv₂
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
          (ParRed.allIPoly I D_root D₁ (ParRed.rename (· + 3) hPa₂) (ParRedEnv.shiftEnv 3 henv₂)
            (ParRed.rename (liftRen (liftRen (· + 3))) hM₂) (ParRed.var 2))
          (ParRed.rename (· + 1)
            (ParRed.allIPoly I D_root D₂ (ParRed.rename (· + 3) hPa₂) (ParRedEnv.shiftEnv 3 henv₂)
              (ParRed.rename (liftRen (liftRen (· + 3))) hM₂) (ParRed.var 1)))))
    have hCod2 := ParRed.sigma (q := .zero)
      (ParRed.eqTy (ParRed.rename (· + 1) hPr₂)
        (ParRed.pair (q := .one) (ParRed.rename (· + 1) hA₁₂)
          (ParRed.rename (liftRen (· + 1)) (ParRed.rename (· + 1) hA₂₂))
          (ParRed.var 2) (ParRed.var 0))
        (ParRed.rename (· + 1) hvP))
      (ParRed.sigma (q := .one)
        (ParRed.allIPoly I D_root D₁ (ParRed.rename (· + 2) hPa₂) (ParRedEnv.shiftEnv 2 henv₂)
          (ParRed.rename (liftRen (liftRen (· + 2))) hM₂) (ParRed.var 3))
        (ParRed.rename (· + 1)
          (ParRed.allIPoly I D_root D₂ (ParRed.rename (· + 2) hPa₂) (ParRedEnv.shiftEnv 2 henv₂)
            (ParRed.rename (liftRen (liftRen (· + 2))) hM₂) (ParRed.var 1))))
    have hCod3 := ParRed.sigma (q := .one)
      (ParRed.allIPoly I D_root D₁ (ParRed.rename (· + 1) hPa₂) (ParRedEnv.shiftEnv 1 henv₂)
        (ParRed.rename (liftRen (liftRen (· + 1))) hM₂) (ParRed.var 2))
      (ParRed.rename (· + 1)
        (ParRed.allIPoly I D_root D₂ (ParRed.rename (· + 1) hPa₂) (ParRedEnv.shiftEnv 1 henv₂)
          (ParRed.rename (liftRen (liftRen (· + 1))) hM₂) (ParRed.var 1)))
    exact ParRed.letPairCong
      (ParRed.allIPoly I D_root (.prod D₁ D₂) hPa₁ henv₁ hM₁ (ParRed.var 0)) hv
      (ParRed.pair hA₁₂ hCod1 (ParRed.var 1)
        (ParRed.pair hA₂₂ hCod2 (ParRed.var 0)
          (ParRed.pair (ParRed.eqTy hPr₂ hvP hvP) hCod3 (ParRed.reflCong hvP)
            (ParRed.pair
              (ParRed.allIPoly I D_root D₁ hPa₂ henv₂ hM₂ (ParRed.var 1))
              (ParRed.rename (· + 1) (ParRed.allIPoly I D_root D₂ hPa₂ henv₂ hM₂ (ParRed.var 0)))
              (ih₁ hPa₂ henv₂ hM₂ (ParRed.rename (· + 2) hf) (ParRed.var 1))
              (ih₂ hPa₂ henv₂ hM₂ (ParRed.rename (· + 2) hf) (ParRed.var 0))))))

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
  | .box P Pa => .box P (completeDev Pa)
  | .roll P Pa arg => .roll P (completeDev Pa) (completeDev arg)
  | .indBox P Pa M step (.roll P' Pb v) =>
      if P = P' then
        .app .one (.app .zero (completeDev step) (completeDev v))
          (liftAllPoly P (completeDev Pa) (.box P (completeDev Pa)) (completeDev M)
            (.lam .one (.box P (completeDev Pa))
              (.indBox P (rename (· + 1) (completeDev Pa)) (rename (liftRen (· + 1)) (completeDev M))
                (rename (· + 1) (completeDev step)) (.var 0)))
            (completeDev v))
      else
        .indBox P (completeDev Pa) (completeDev M) (completeDev step)
          (.roll P' (completeDev Pb) (completeDev v))
  | .indBox P Pa M step scrut =>
      .indBox P (completeDev Pa) (completeDev M) (completeDev step) (completeDev scrut)
  | .nuBox P Pa => .nuBox P (completeDev Pa)
  | .unfoldNu P Pa S c s =>
      .unfoldNu P (completeDev Pa) (completeDev S) (completeDev c) (completeDev s)
  | .outNu P Pa (.unfoldNu P' Pb S c s) =>
      if P = P' then
        mapPoly P (completeDev Pa) (completeDev S) (.nuBox P (completeDev Pa))
          (.lam .one (completeDev S)
            (.unfoldNu P (rename (· + 1) (completeDev Pa)) (rename (· + 1) (completeDev S))
              (rename (· + 1) (completeDev c)) (.var 0)))
          (.app .one (completeDev c) (completeDev s))
      else
        .outNu P (completeDev Pa)
          (.unfoldNu P' (completeDev Pb) (completeDev S) (completeDev c) (completeDev s))
  | .outNu P Pa t => .outNu P (completeDev Pa) (completeDev t)
  | .ibox I D Pa idx => .ibox I D (completeDev Pa) (completeDev idx)
  | .iroll I D Pa idx arg => .iroll I D (completeDev Pa) (completeDev idx) (completeDev arg)
  | .indIBox I D Pa M step idx (.iroll I' D' Pb idx' v) =>
      if I = I' ∧ D = D' then
        .app .one (.app .zero (.app .zero (completeDev step) (completeDev idx')) (completeDev v))
          (liftAllIPoly I D D (completeDev Pa) [completeDev idx'] (completeDev M)
            (.lam .zero (.box I .unitTy)
              (.lam .one (.ibox I D (rename (· + 1) (completeDev Pa)) (.var 0))
                (.indIBox I D (rename (· + 2) (completeDev Pa))
                  (rename (liftRen (liftRen (· + 2))) (completeDev M))
                  (rename (· + 2) (completeDev step)) (.var 1) (.var 0))))
            (completeDev v))
      else
        .indIBox I D (completeDev Pa) (completeDev M) (completeDev step) (completeDev idx)
          (.iroll I' D' (completeDev Pb) (completeDev idx') (completeDev v))
  | .indIBox I D Pa M step idx scrut =>
      .indIBox I D (completeDev Pa) (completeDev M) (completeDev step) (completeDev idx)
        (completeDev scrut)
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
  | box _ ihP => exact ParRed.box ihP
  | roll _ _ ihP iha => exact ParRed.roll ihP iha
  | @indBoxCong P Pa Pa' M M' step step' s s' _ _ _ hs ihP ihM ihst ihs =>
    cases s with
    | roll P' Pb v =>
      cases hs with
      | roll _ _ =>
        by_cases hP : P = P'
        · subst hP
          simp only [completeDev, ite_true]
          cases ihs with
          | roll _ ihv => exact ParRed.indBoxBeta ihP ihM ihst ihv
        · simp only [completeDev, hP, ite_false]
          exact ParRed.indBoxCong ihP ihM ihst ihs
    | _ => exact ParRed.indBoxCong ihP ihM ihst ihs
  | @indBoxBeta P Pa Pa' Pb M M' step step' v v' _ _ _ _ ihP ihM ihst ihv =>
    simp only [completeDev, ite_true]
    exact ParRed.appCong (ParRed.appCong ihst ihv)
      (ParRed.liftAllPoly P ihP (ParRed.box ihP) ihM
        (ParRed.lam (ParRed.box ihP)
          (ParRed.indBoxCong (ParRed.rename (· + 1) ihP) (ParRed.rename (liftRen (· + 1)) ihM)
            (ParRed.rename (· + 1) ihst) (ParRed.var 0)))
        ihv)
  | nuBox _ ihP => exact ParRed.nuBox ihP
  | unfoldNu _ _ _ _ ihP ihS ihc ihs => exact ParRed.unfoldNu ihP ihS ihc ihs
  | @outNuCong P Pa Pa' t t' _ ht ihP iht =>
    cases t with
    | unfoldNu P' Pb S c s =>
      cases ht with
      | unfoldNu _ _ _ _ =>
        by_cases hP : P = P'
        · subst hP
          simp only [completeDev, ite_true]
          cases iht with
          | unfoldNu _ ihS ihc ihs => exact ParRed.outNuBeta ihP ihS ihc ihs
        · simp only [completeDev, hP, ite_false]
          exact ParRed.outNuCong ihP iht
    | _ => exact ParRed.outNuCong ihP iht
  | @outNuBeta P Pa Pa' Pb S S' c c' s s' _ _ _ _ ihP ihS ihc ihs =>
    simp only [completeDev, ite_true]
    exact ParRed.mapPoly P ihP ihS (ParRed.nuBox ihP)
      (ParRed.lam ihS
        (ParRed.unfoldNu (ParRed.rename (· + 1) ihP) (ParRed.rename (· + 1) ihS)
          (ParRed.rename (· + 1) ihc) (ParRed.var 0)))
      (ParRed.appCong ihc ihs)
  | ibox _ _ ihP ihi => exact ParRed.ibox ihP ihi
  | iroll _ _ _ ihP ihi iha => exact ParRed.iroll ihP ihi iha
  | @indIBoxCong I D Pa Pa' M M' step step' idx idx' s s' _ _ _ _ hs ihP ihM ihst ihi ihs =>
    cases s with
    | iroll I' D' Pb idx0 v =>
      cases hs with
      | iroll _ _ _ =>
        by_cases hID : I = I' ∧ D = D'
        · obtain ⟨rfl, rfl⟩ := hID
          simp only [completeDev, and_self, ite_true]
          cases ihs with
          | iroll _ ihi0 ihv => exact ParRed.indIBoxBeta ihP ihM ihst ihi0 ihv
        · simp only [completeDev, hID, ite_false]
          exact ParRed.indIBoxCong ihP ihM ihst ihi ihs
    | _ => exact ParRed.indIBoxCong ihP ihM ihst ihi ihs
  | @indIBoxBeta I D Pa Pa' Pb M M' step step' idx idx' idx'' v v' _ _ _ _ _ ihP ihM ihst ihi ihv =>
    simp only [completeDev, and_self, ite_true]
    exact ParRed.appCong (ParRed.appCong (ParRed.appCong ihst ihi) ihv)
      (ParRed.liftAllIPoly I D D ihP (.cons ihi .nil) ihM
        (ParRed.lam (ParRed.box ParRed.unitTy)
          (ParRed.lam (ParRed.ibox (ParRed.rename (· + 1) ihP) (ParRed.var 0))
            (ParRed.indIBoxCong (ParRed.rename (· + 2) ihP)
              (ParRed.rename (liftRen (liftRen (· + 2))) ihM)
              (ParRed.rename (· + 2) ihst) (ParRed.var 1) (ParRed.var 0))))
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

theorem Conv.subst2 {a₁ a₂ b₁ b₂ t₁ t₂ : Term}
    (ha : Conv a₁ a₂) (hb : Conv b₁ b₂) (ht : Conv t₁ t₂) :
    Conv (Core.subst2 a₁ b₁ t₁) (Core.subst2 a₂ b₂ t₂) := by
  have h₁ : Conv (Core.subst2 a₁ b₁ t₁) (Core.subst2 a₂ b₁ t₁) :=
    Conv.map (fun hp => ParRed.subst2 hp (ParRed.refl b₁) (ParRed.refl t₁)) ha
  have h₂ : Conv (Core.subst2 a₂ b₁ t₁) (Core.subst2 a₂ b₂ t₁) :=
    Conv.map (fun hp => ParRed.subst2 (ParRed.refl a₂) hp (ParRed.refl t₁)) hb
  exact Conv.trans (Conv.trans h₁ h₂) (Conv.psubst_right ht)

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

theorem Conv.box_cong (P : PPolyDesc) {A₁ A₂ : Term} (hA : Conv A₁ A₂) :
    Conv (.box P A₁) (.box P A₂) :=
  Conv.map (fun hp => ParRed.box hp) hA

theorem Conv.nuBox_cong (P : PPolyDesc) {A₁ A₂ : Term} (hA : Conv A₁ A₂) :
    Conv (.nuBox P A₁) (.nuBox P A₂) :=
  Conv.map (fun hp => ParRed.nuBox hp) hA

theorem Conv.roll_cong (P : PPolyDesc) {Pa a₁ a₂ : Term} (ha : Conv a₁ a₂) :
    Conv (.roll P Pa a₁) (.roll P Pa a₂) :=
  Conv.map (fun hp => ParRed.roll (ParRed.refl Pa) hp) ha

theorem Conv.roll_param_cong (P : PPolyDesc) {A₁ A₂ : Term} (hA : Conv A₁ A₂) (a : Term) :
    Conv (.roll P A₁ a) (.roll P A₂ a) :=
  Conv.map (fun hp => ParRed.roll hp (ParRed.refl a)) hA

theorem Conv.indBox_scrut (P : PPolyDesc) {Pa : Term} (M step : Term) {s₁ s₂ : Term}
    (hs : Conv s₁ s₂) :
    Conv (.indBox P Pa M step s₁) (.indBox P Pa M step s₂) :=
  Conv.map (fun hp => ParRed.indBoxCong (ParRed.refl Pa) (ParRed.refl M) (ParRed.refl step) hp) hs

theorem Conv.outNu_cong (P : PPolyDesc) {Pa t₁ t₂ : Term} (ht : Conv t₁ t₂) :
    Conv (.outNu P Pa t₁) (.outNu P Pa t₂) :=
  Conv.map (fun hp => ParRed.outNuCong (ParRed.refl Pa) hp) ht

theorem Conv.ibox_cong (I : PPolyDesc) (D : IPolyDesc) {Pa i₁ i₂ : Term} (hi : Conv i₁ i₂) :
    Conv (.ibox I D Pa i₁) (.ibox I D Pa i₂) :=
  Conv.map (fun hp => ParRed.ibox (ParRed.refl Pa) hp) hi

theorem Conv.ibox_param_cong (I : PPolyDesc) (D : IPolyDesc) {A₁ A₂ : Term} (hA : Conv A₁ A₂)
    (i : Term) : Conv (.ibox I D A₁ i) (.ibox I D A₂ i) :=
  Conv.map (fun hp => ParRed.ibox hp (ParRed.refl i)) hA

theorem Conv.iroll_cong (I : PPolyDesc) (D : IPolyDesc) {Pa i₁ i₂ a₁ a₂ : Term}
    (hi : Conv i₁ i₂) (ha : Conv a₁ a₂) :
    Conv (.iroll I D Pa i₁ a₁) (.iroll I D Pa i₂ a₂) :=
  (Conv.map (fun hp => ParRed.iroll (.refl _) hp (.refl _)) hi).trans
    (Conv.map (fun hp => ParRed.iroll (.refl _) (.refl _) hp) ha)

theorem Conv.indIBox_scrut (I : PPolyDesc) (D : IPolyDesc) {Pa : Term} (M step idx : Term)
    {s₁ s₂ : Term} (hs : Conv s₁ s₂) :
    Conv (.indIBox I D Pa M step idx s₁) (.indIBox I D Pa M step idx s₂) :=
  Conv.map (fun hp => ParRed.indIBoxCong (ParRed.refl Pa) (ParRed.refl M) (ParRed.refl step)
    (ParRed.refl idx) hp) hs

theorem Conv.interpIPoly_singleton (I : PPolyDesc) (D_root D : IPolyDesc) {Pa i₁ i₂ : Term}
    (hi : Conv i₁ i₂) :
    Conv (Core.interpIPoly I D_root D Pa [i₁]) (Core.interpIPoly I D_root D Pa [i₂]) :=
  Conv.map (fun hp => ParRed.interpIPoly I D_root D (ParRed.refl Pa) (.cons hp .nil)) hi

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
  | box (P : PPolyDesc)
  | nuBox (P : PPolyDesc)
  | ibox (I : PPolyDesc) (D : IPolyDesc)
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
  | .box P _     => some (.box P)
  | .nuBox P _   => some (.nuBox P)
  | .ibox I D _ _ => some (.ibox I D)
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

theorem parSteps_roll_inv {P : PPolyDesc} {Pa a u : Term} (h : ParSteps (.roll P Pa a) u) :
    ∃ Pa' a', u = .roll P Pa' a' ∧ ParSteps Pa Pa' ∧ ParSteps a a' := by
  generalize heq : Term.roll P Pa a = t at h
  induction h generalizing Pa a with
  | refl _ => subst heq; exact ⟨Pa, a, rfl, ParSteps.refl Pa, ParSteps.refl a⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | roll hP ha =>
      obtain ⟨Pa'', a'', hu, hsP, hsa⟩ := ih rfl
      exact ⟨Pa'', a'', hu, ParSteps.step hP hsP, ParSteps.step ha hsa⟩

theorem parSteps_box_inv {P : PPolyDesc} {Pa u : Term} (h : ParSteps (.box P Pa) u) :
    ∃ Pa', u = .box P Pa' ∧ ParSteps Pa Pa' := by
  generalize heq : Term.box P Pa = t at h
  induction h generalizing Pa with
  | refl _ => subst heq; exact ⟨Pa, rfl, ParSteps.refl Pa⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | box hP =>
      obtain ⟨Pa'', hu, hsP⟩ := ih rfl
      exact ⟨Pa'', hu, ParSteps.step hP hsP⟩

theorem parSteps_nuBox_inv {P : PPolyDesc} {Pa u : Term} (h : ParSteps (.nuBox P Pa) u) :
    ∃ Pa', u = .nuBox P Pa' ∧ ParSteps Pa Pa' := by
  generalize heq : Term.nuBox P Pa = t at h
  induction h generalizing Pa with
  | refl _ => subst heq; exact ⟨Pa, rfl, ParSteps.refl Pa⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | nuBox hP =>
      obtain ⟨Pa'', hu, hsP⟩ := ih rfl
      exact ⟨Pa'', hu, ParSteps.step hP hsP⟩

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

theorem box_inj {P₁ P₂ : PPolyDesc} {A₁ A₂ : Term} (h : Conv (.box P₁ A₁) (.box P₂ A₂)) :
    P₁ = P₂ ∧ Conv A₁ A₂ := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence h
  obtain ⟨A₁', rfl, hs₁⟩ := parSteps_box_inv h₁
  obtain ⟨A₂', heq, hs₂⟩ := parSteps_box_inv h₂
  injection heq with hP hA
  subst hP; subst hA
  exact ⟨rfl, Conv.trans (parSteps_to_conv hs₁) (Conv.symm (parSteps_to_conv hs₂))⟩

theorem univ_inj {l₁ l₂ : Nat} (h : Conv (.univ l₁) (.univ l₂)) : l₁ = l₂ := by
  have heq := conv_typeHead_eq h rfl rfl
  injection heq

theorem roll_inj {P : PPolyDesc} {Pa Pb a b : Term} (h : Conv (.roll P Pa a) (.roll P Pb b)) :
    Conv a b := by
  obtain ⟨_, hl, hr⟩ := conv_confluence h
  obtain ⟨_, x, rfl, _, hx⟩ := parSteps_roll_inv hl
  obtain ⟨_, y, he, _, hy⟩ := parSteps_roll_inv hr
  injection he with _ _ hxy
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

theorem parSteps_ibox_inv {I : PPolyDesc} {D : IPolyDesc} {Pa i u : Term}
    (h : ParSteps (.ibox I D Pa i) u) :
    ∃ Pa' i', u = .ibox I D Pa' i' ∧ ParSteps Pa Pa' ∧ ParSteps i i' := by
  generalize heq : Term.ibox I D Pa i = t at h
  induction h generalizing Pa i with
  | refl _ => subst heq; exact ⟨Pa, i, rfl, ParSteps.refl Pa, ParSteps.refl i⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | ibox hP hi =>
      obtain ⟨Pa'', i'', hu, hsP, hsi⟩ := ih rfl
      exact ⟨Pa'', i'', hu, ParSteps.step hP hsP, ParSteps.step hi hsi⟩

theorem parSteps_iroll_inv {I : PPolyDesc} {D : IPolyDesc} {Pa i a u : Term}
    (h : ParSteps (.iroll I D Pa i a) u) :
    ∃ Pa' i' a', u = .iroll I D Pa' i' a' ∧ ParSteps Pa Pa' ∧ ParSteps i i' ∧ ParSteps a a' := by
  generalize heq : Term.iroll I D Pa i a = t at h
  induction h generalizing Pa i a with
  | refl _ => subst heq; exact ⟨Pa, i, a, rfl, ParSteps.refl Pa, ParSteps.refl i, ParSteps.refl a⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | iroll hP hi ha =>
      obtain ⟨Pa'', i'', a'', hu, hsP, hsi, hsa⟩ := ih rfl
      exact ⟨Pa'', i'', a'', hu, ParSteps.step hP hsP, ParSteps.step hi hsi, ParSteps.step ha hsa⟩

theorem nuBox_inj {P₁ P₂ : PPolyDesc} {A₁ A₂ : Term} (h : Conv (.nuBox P₁ A₁) (.nuBox P₂ A₂)) :
    P₁ = P₂ ∧ Conv A₁ A₂ := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence h
  obtain ⟨A₁', rfl, hs₁⟩ := parSteps_nuBox_inv h₁
  obtain ⟨A₂', heq, hs₂⟩ := parSteps_nuBox_inv h₂
  injection heq with hP hA
  subst hP; subst hA
  exact ⟨rfl, Conv.trans (parSteps_to_conv hs₁) (Conv.symm (parSteps_to_conv hs₂))⟩

theorem ibox_inj {I₁ I₂ : PPolyDesc} {D₁ D₂ : IPolyDesc} {A₁ A₂ i₁ i₂ : Term}
    (h : Conv (.ibox I₁ D₁ A₁ i₁) (.ibox I₂ D₂ A₂ i₂)) :
    I₁ = I₂ ∧ D₁ = D₂ ∧ Conv A₁ A₂ ∧ Conv i₁ i₂ := by
  obtain ⟨u, h₁, h₂⟩ := conv_confluence h
  obtain ⟨A₁', i₁', rfl, hsA₁, hs₁⟩ := parSteps_ibox_inv h₁
  obtain ⟨A₂', i₂', heq, hsA₂, hs₂⟩ := parSteps_ibox_inv h₂
  injection heq with hI hD hA hi
  subst hI; subst hD; subst hA; subst hi
  exact ⟨rfl, rfl, Conv.trans (parSteps_to_conv hsA₁) (Conv.symm (parSteps_to_conv hsA₂)),
    Conv.trans (parSteps_to_conv hs₁) (Conv.symm (parSteps_to_conv hs₂))⟩

theorem iroll_inj {I : PPolyDesc} {D : IPolyDesc} {Pa Pb i₁ a₁ i₂ a₂ : Term}
    (h : Conv (.iroll I D Pa i₁ a₁) (.iroll I D Pb i₂ a₂)) :
    Conv i₁ i₂ ∧ Conv a₁ a₂ := by
  obtain ⟨_, hl, hr⟩ := conv_confluence h
  obtain ⟨_, x₁, y₁, rfl, _, hx₁, hy₁⟩ := parSteps_iroll_inv hl
  obtain ⟨_, x₂, y₂, he, _, hx₂, hy₂⟩ := parSteps_iroll_inv hr
  injection he with _ _ _ hx hy
  subst x₂; subst y₂
  exact ⟨(parSteps_to_conv hx₁).trans (parSteps_to_conv hx₂).symm,
    (parSteps_to_conv hy₁).trans (parSteps_to_conv hy₂).symm⟩

/-! ## Cumulative Covariant Subtyping (`SubType`) -/

/-- Cumulative covariant subtyping for `λ_GDS`, extending definitional conversion `Conv` with
universe cumulativity (`U l₁ ≤ U l₂`), Π-codomain covariance, `Comp` covariance, and `Eq`
ambient-type covariance. -/
inductive SubType : Term → Term → Prop where
  | conv {A B : Term} : Conv A B → SubType A B
  | univ {l₁ l₂ : Nat} : l₁ ≤ l₂ → SubType (.univ l₁) (.univ l₂)
  | pi {q : Grade} {A₁ A₂ B₁ B₂ : Term} :
      Conv A₁ A₂ → SubType B₁ B₂ → SubType (.pi q A₁ B₁) (.pi q A₂ B₂)
  | comp {A B : Term} : SubType A B → SubType (.comp A) (.comp B)
  | eqTy {A B x₁ x₂ y₁ y₂ : Term} :
      SubType A B → Conv x₁ x₂ → Conv y₁ y₂ → SubType (.eqTy A x₁ y₁) (.eqTy B x₂ y₂)
  | trans {A B C : Term} : SubType A B → SubType B C → SubType A C

theorem SubType.refl (A : Term) : SubType A A := SubType.conv (Conv.refl A)

theorem SubType.rename {A B : Term} (ξ : Nat → Nat) (h : SubType A B) :
    SubType (Core.rename ξ A) (Core.rename ξ B) := by
  induction h generalizing ξ with
  | conv hc => exact SubType.conv (hc.rename ξ)
  | univ hle => exact SubType.univ hle
  | pi hA _ ihB => exact SubType.pi (hA.rename ξ) (ihB (liftRen ξ))
  | comp _ ih => exact SubType.comp (ih ξ)
  | eqTy _ hx hy ihA => exact SubType.eqTy (ihA ξ) (hx.rename ξ) (hy.rename ξ)
  | trans _ _ ih₁ ih₂ => exact SubType.trans (ih₁ ξ) (ih₂ ξ)

theorem SubType.psubst_right {σ : Nat → Term} {A B : Term} (h : SubType A B) :
    SubType (Core.psubst σ A) (Core.psubst σ B) := by
  induction h generalizing σ with
  | conv hc => exact SubType.conv hc.psubst_right
  | univ hle => exact SubType.univ hle
  | pi hA _ ihB => exact SubType.pi hA.psubst_right (ihB (σ := liftSub σ))
  | comp _ ih => exact SubType.comp (ih (σ := σ))
  | eqTy _ hx hy ihA => exact SubType.eqTy (ihA (σ := σ)) hx.psubst_right hy.psubst_right
  | trans _ _ ih₁ ih₂ => exact SubType.trans (ih₁ (σ := σ)) (ih₂ (σ := σ))

theorem SubType.subst0 {u₁ u₂ A B : Term} (hu : Conv u₁ u₂) (h : SubType A B) :
    SubType (Core.subst0 u₁ A) (Core.subst0 u₂ B) :=
  SubType.trans (SubType.conv (Conv.subst0 hu (Conv.refl A))) (h.psubst_right)

/-- Rigid type heads admit no proper subtyping beyond definitional conversion `Conv`. -/
def TypeHeadTag.isRigid : TypeHeadTag → Bool
  | .univ _ | .pi _ | .comp | .eqTy => false
  | _ => true

theorem subType_rigid_left {A B H : Term} {tag : TypeHeadTag}
    (hsub : SubType A B) (hH : typeHead? H = some tag) (hrigid : tag.isRigid = true)
    (hc : Conv A H) : Conv B H := by
  induction hsub with
  | conv h => exact h.symm.trans hc
  | univ _ =>
    have heq := conv_typeHead_eq hc rfl hH; subst heq; cases hrigid
  | pi _ _ =>
    have heq := conv_typeHead_eq hc rfl hH; subst heq; cases hrigid
  | comp _ =>
    have heq := conv_typeHead_eq hc rfl hH; subst heq; cases hrigid
  | eqTy _ _ _ =>
    have heq := conv_typeHead_eq hc rfl hH; subst heq; cases hrigid
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hc)

theorem subType_rigid_right {A B H : Term} {tag : TypeHeadTag}
    (hsub : SubType A B) (hH : typeHead? H = some tag) (hrigid : tag.isRigid = true)
    (hc : Conv B H) : Conv A H := by
  induction hsub with
  | conv h => exact h.trans hc
  | univ _ =>
    have heq := conv_typeHead_eq hc rfl hH; subst heq; cases hrigid
  | pi _ _ =>
    have heq := conv_typeHead_eq hc rfl hH; subst heq; cases hrigid
  | comp _ =>
    have heq := conv_typeHead_eq hc rfl hH; subst heq; cases hrigid
  | eqTy _ _ _ =>
    have heq := conv_typeHead_eq hc rfl hH; subst heq; cases hrigid
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hc)

theorem subType_from_univ {A B : Term} {l₁ : Nat}
    (hsub : SubType A B) (hc : Conv A (.univ l₁)) :
    ∃ l₂, Conv B (.univ l₂) ∧ l₁ ≤ l₂ := by
  induction hsub generalizing l₁ with
  | conv h => exact ⟨l₁, h.symm.trans hc, Nat.le_refl l₁⟩
  | @univ l₁' l₂' hle =>
    have heq := univ_inj hc
    subst heq
    exact ⟨l₂', Conv.refl _, hle⟩
  | pi _ _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | comp _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | eqTy _ _ _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨lm, hcm, hle₁⟩ := ih₁ hc
    obtain ⟨l₂, hc₂, hle₂⟩ := ih₂ hcm
    exact ⟨l₂, hc₂, Nat.le_trans hle₁ hle₂⟩

theorem subType_to_univ {A B : Term} {l₂ : Nat}
    (hsub : SubType A B) (hc : Conv B (.univ l₂)) :
    ∃ l₁, Conv A (.univ l₁) ∧ l₁ ≤ l₂ := by
  induction hsub generalizing l₂ with
  | conv h => exact ⟨l₂, h.trans hc, Nat.le_refl l₂⟩
  | @univ l₁' l₂' hle =>
    have heq := univ_inj hc
    subst heq
    exact ⟨l₁', Conv.refl _, hle⟩
  | pi _ _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | comp _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | eqTy _ _ _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨lm, hcm, hle₂⟩ := ih₂ hc
    obtain ⟨l₁, hc₁, hle₁⟩ := ih₁ hcm
    exact ⟨l₁, hc₁, Nat.le_trans hle₁ hle₂⟩

theorem subType_from_pi {A B : Term} {q : Grade} {A₁ B₁ : Term}
    (hsub : SubType A B) (hc : Conv A (.pi q A₁ B₁)) :
    ∃ A₂ B₂, Conv B (.pi q A₂ B₂) ∧ Conv A₁ A₂ ∧ SubType B₁ B₂ := by
  induction hsub generalizing A₁ B₁ with
  | conv h => exact ⟨A₁, B₁, h.symm.trans hc, Conv.refl _, SubType.refl _⟩
  | univ _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | @pi q' A₁' A₂' B₁' B₂' hA hB =>
    obtain ⟨rfl, hAeq, hBeq⟩ := pi_inj hc
    exact ⟨A₂', B₂', Conv.refl _, hAeq.symm.trans hA, SubType.trans (SubType.conv hBeq.symm) hB⟩
  | comp _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | eqTy _ _ _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨Am, Bm, hcm, hA₁, hB₁⟩ := ih₁ hc
    obtain ⟨A₂, B₂, hc₂, hA₂, hB₂⟩ := ih₂ hcm
    exact ⟨A₂, B₂, hc₂, hA₁.trans hA₂, SubType.trans hB₁ hB₂⟩

theorem subType_from_comp {A B : Term} {A₁ : Term}
    (hsub : SubType A B) (hc : Conv A (.comp A₁)) :
    ∃ A₂, Conv B (.comp A₂) ∧ SubType A₁ A₂ := by
  induction hsub generalizing A₁ with
  | conv h => exact ⟨A₁, h.symm.trans hc, SubType.refl _⟩
  | univ _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | pi _ _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | comp hA =>
    have hAeq := comp_inj hc
    exact ⟨_, Conv.refl _, SubType.trans (SubType.conv hAeq.symm) hA⟩
  | eqTy _ _ _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨Am, hcm, hA₁⟩ := ih₁ hc
    obtain ⟨A₂, hc₂, hA₂⟩ := ih₂ hcm
    exact ⟨A₂, hc₂, SubType.trans hA₁ hA₂⟩

theorem subType_to_comp {A B : Term} {A₂ : Term}
    (hsub : SubType A B) (hc : Conv B (.comp A₂)) :
    ∃ A₁, Conv A (.comp A₁) ∧ SubType A₁ A₂ := by
  induction hsub generalizing A₂ with
  | conv h => exact ⟨A₂, h.trans hc, SubType.refl _⟩
  | univ _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | pi _ _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | comp hA =>
    have hAeq := comp_inj hc
    exact ⟨_, Conv.refl _, SubType.trans hA (SubType.conv hAeq)⟩
  | eqTy _ _ _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨Am, hcm, hA₂⟩ := ih₂ hc
    obtain ⟨A₁, hc₁, hA₁⟩ := ih₁ hcm
    exact ⟨A₁, hc₁, SubType.trans hA₁ hA₂⟩

theorem subType_from_eqTy {A B A₁ x₁ y₁ : Term}
    (hsub : SubType A B) (hc : Conv A (.eqTy A₁ x₁ y₁)) :
    ∃ A₂ x₂ y₂, Conv B (.eqTy A₂ x₂ y₂) ∧ SubType A₁ A₂ ∧ Conv x₁ x₂ ∧ Conv y₁ y₂ := by
  induction hsub generalizing A₁ x₁ y₁ with
  | conv h => exact ⟨A₁, x₁, y₁, h.symm.trans hc, SubType.refl _, Conv.refl _, Conv.refl _⟩
  | univ _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | pi _ _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | comp _ => exact nomatch conv_typeHead_eq hc rfl rfl
  | eqTy hA hx hy =>
    obtain ⟨hAeq, hxeq, hyeq⟩ := eqTy_inj hc
    exact ⟨_, _, _, Conv.refl _, SubType.trans (SubType.conv hAeq.symm) hA,
      hxeq.symm.trans hx, hyeq.symm.trans hy⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨Am, xm, ym, hcm, hA₁, hx₁, hy₁⟩ := ih₁ hc
    obtain ⟨A₂, x₂, y₂, hc₂, hA₂, hx₂, hy₂⟩ := ih₂ hcm
    exact ⟨A₂, x₂, y₂, hc₂, SubType.trans hA₁ hA₂, hx₁.trans hx₂, hy₁.trans hy₂⟩

theorem subType_univ_inv {l₁ l₂ : Nat} (h : SubType (.univ l₁) (.univ l₂)) : l₁ ≤ l₂ := by
  obtain ⟨l₂', hc, hle⟩ := subType_from_univ h (Conv.refl _)
  have heq := univ_inj hc
  subst heq
  exact hle

theorem subType_pi_inv {q₁ q₂ : Grade} {A₁ B₁ A₂ B₂ : Term}
    (h : SubType (.pi q₁ A₁ B₁) (.pi q₂ A₂ B₂)) :
    q₁ = q₂ ∧ Conv A₁ A₂ ∧ SubType B₁ B₂ := by
  obtain ⟨A₂', B₂', hc, hA, hB⟩ := subType_from_pi h (Conv.refl _)
  obtain ⟨rfl, hA', hB'⟩ := pi_inj hc
  exact ⟨rfl, hA.trans hA'.symm, SubType.trans hB (SubType.conv hB'.symm)⟩

theorem subType_sigma_inv {q₁ q₂ : Grade} {A₁ B₁ A₂ B₂ : Term}
    (h : SubType (.sigma q₁ A₁ B₁) (.sigma q₂ A₂ B₂)) :
    q₁ = q₂ ∧ Conv A₁ A₂ ∧ Conv B₁ B₂ :=
  sigma_inj (subType_rigid_left h rfl rfl (Conv.refl _)).symm

theorem subType_sumTy_inv {A₁ B₁ A₂ B₂ : Term}
    (h : SubType (.sumTy A₁ B₁) (.sumTy A₂ B₂)) :
    Conv A₁ A₂ ∧ Conv B₁ B₂ :=
  sumTy_inj (subType_rigid_left h rfl rfl (Conv.refl _)).symm

theorem subType_isect_inv {A₁ B₁ A₂ B₂ : Term}
    (h : SubType (.isect A₁ B₁) (.isect A₂ B₂)) :
    Conv A₁ A₂ ∧ Conv B₁ B₂ :=
  isect_inj (subType_rigid_left h rfl rfl (Conv.refl _)).symm

theorem subType_comp_inv {A₁ A₂ : Term} (h : SubType (.comp A₁) (.comp A₂)) : SubType A₁ A₂ := by
  obtain ⟨A₂', hc, hA⟩ := subType_from_comp h (Conv.refl _)
  exact SubType.trans hA (SubType.conv (comp_inj hc).symm)

theorem subType_eqTy_inv {A₁ x₁ y₁ A₂ x₂ y₂ : Term}
    (h : SubType (.eqTy A₁ x₁ y₁) (.eqTy A₂ x₂ y₂)) :
    SubType A₁ A₂ ∧ Conv x₁ x₂ ∧ Conv y₁ y₂ := by
  obtain ⟨A₂', x₂', y₂', hc, hA, hx, hy⟩ := subType_from_eqTy h (Conv.refl _)
  obtain ⟨hA', hx', hy'⟩ := eqTy_inj hc
  exact ⟨SubType.trans hA (SubType.conv hA'.symm), hx.trans hx'.symm, hy.trans hy'.symm⟩

theorem subType_box_inv {P₁ P₂ : PPolyDesc} {A₁ A₂ : Term}
    (h : SubType (.box P₁ A₁) (.box P₂ A₂)) : P₁ = P₂ ∧ Conv A₁ A₂ :=
  box_inj (subType_rigid_left h rfl rfl (Conv.refl _)).symm

theorem subType_nuBox_inv {P₁ P₂ : PPolyDesc} {A₁ A₂ : Term}
    (h : SubType (.nuBox P₁ A₁) (.nuBox P₂ A₂)) : P₁ = P₂ ∧ Conv A₁ A₂ :=
  nuBox_inj (subType_rigid_left h rfl rfl (Conv.refl _)).symm

theorem subType_ibox_inv {I₁ I₂ : PPolyDesc} {D₁ D₂ : IPolyDesc} {A₁ A₂ i₁ i₂ : Term}
    (h : SubType (.ibox I₁ D₁ A₁ i₁) (.ibox I₂ D₂ A₂ i₂)) :
    I₁ = I₂ ∧ D₁ = D₂ ∧ Conv A₁ A₂ ∧ Conv i₁ i₂ :=
  ibox_inj (subType_rigid_left h rfl rfl (Conv.refl _)).symm

/-- Subtyping preserves all non-universe canonical type head tags. -/
theorem subType_typeHead_compat {A B : Term} {h₁ h₂ : TypeHeadTag}
    (hsub : SubType A B) (ht₁ : typeHead? A = some h₁) (ht₂ : typeHead? B = some h₂) :
    h₁ = h₂ ∨ ∃ l₁ l₂, h₁ = .univ l₁ ∧ h₂ = .univ l₂ ∧ l₁ ≤ l₂ := by
  cases h₁ with
  | univ l₁ =>
    have hA : A = .univ l₁ := by cases A <;> simp [typeHead?] at ht₁; subst ht₁; rfl
    subst hA
    obtain ⟨l₂, hc, hle⟩ := subType_from_univ hsub (Conv.refl _)
    have heq := conv_typeHead_eq hc ht₂ rfl
    exact Or.inr ⟨l₁, l₂, rfl, heq, hle⟩
  | pi q =>
    cases A <;> simp [typeHead?] at ht₁
    subst ht₁
    obtain ⟨_, _, hc, _, _⟩ := subType_from_pi hsub (Conv.refl _)
    exact Or.inl (conv_typeHead_eq hc ht₂ rfl).symm
  | comp =>
    cases A <;> simp [typeHead?] at ht₁
    obtain ⟨_, hc, _⟩ := subType_from_comp hsub (Conv.refl _)
    exact Or.inl (conv_typeHead_eq hc ht₂ rfl).symm
  | eqTy =>
    cases A <;> simp [typeHead?] at ht₁
    obtain ⟨_, _, _, hc, _, _, _⟩ := subType_from_eqTy hsub (Conv.refl _)
    exact Or.inl (conv_typeHead_eq hc ht₂ rfl).symm
  | sigma _ | empty | unitTy | sumTy | box _ | nuBox _ | ibox _ _ | isect =>
    have hc := subType_rigid_left hsub ht₁ rfl (Conv.refl _)
    exact Or.inl (conv_typeHead_eq hc ht₂ ht₁).symm

theorem subType_not_comp_down {A T : Term} (hsub : SubType A T)
    (hnc : ∀ D, ¬ SubType T (.comp D)) : ∀ D, ¬ SubType A (.comp D) := by
  intro D hAc
  obtain ⟨A₀, hAeq, _⟩ := subType_to_comp hAc (Conv.refl _)
  obtain ⟨T₀, hTeq, _⟩ := subType_from_comp hsub hAeq
  exact hnc T₀ (SubType.conv hTeq)

/-! ## Pure Erased Parallel Reduction & Conversion (`RParRed`, `RConv`) -/

/-- Pure parallel reduction on erased runtime terms `RTerm`, keeping general recursion (`rFix`)
and unguarded structural eliminators (`rIndBox`, `rIndIBox`) opaque while contracting β/ι redexes
and productive coinductive `rOutNu`/`rUnfoldNu` unfoldings. Used for `isectIntro` erasure
conversion (`RConv (erase w) (erase p)`). -/
inductive RParRed : RTerm → RTerm → Prop where
  | rVar (i : Nat) : RParRed (.rVar i) (.rVar i)
  | rUnit : RParRed .rUnit .rUnit
  | rLetUnitCong {u u' b b' : RTerm} :
      RParRed u u' → RParRed b b' → RParRed (.rLetUnit u b) (.rLetUnit u' b')
  | rLetUnitBeta {b b' : RTerm} :
      RParRed b b' → RParRed (.rLetUnit .rUnit b) b'
  | rLam {b b' : RTerm} : RParRed b b' → RParRed (.rLam b) (.rLam b')
  | rAppCong {f f' a a' : RTerm} :
      RParRed f f' → RParRed a a' → RParRed (.rApp f a) (.rApp f' a')
  | rAppBeta {b b' a a' : RTerm} :
      RParRed b b' → RParRed a a' → RParRed (.rApp (.rLam b) a) (rSubst0 a' b')
  | rPair {a a' b b' : RTerm} :
      RParRed a a' → RParRed b b' → RParRed (.rPair a b) (.rPair a' b')
  | rLetPairCong {s s' b b' : RTerm} :
      RParRed s s' → RParRed b b' → RParRed (.rLetPair s b) (.rLetPair s' b')
  | rLetPairBeta {a a' b b' body body' : RTerm} :
      RParRed a a' → RParRed b b' → RParRed body body' →
      RParRed (.rLetPair (.rPair a b) body) (rSubst2 a' b' body')
  | rLetCong {s s' b b' : RTerm} :
      RParRed s s' → RParRed b b' → RParRed (.rLet s b) (.rLet s' b')
  | rLetBeta {s s' b b' : RTerm} :
      RParRed s s' → RParRed b b' → RParRed (.rLet s b) (rSubst0 s' b')
  | rInl {a a' : RTerm} : RParRed a a' → RParRed (.rInl a) (.rInl a')
  | rInr {b b' : RTerm} : RParRed b b' → RParRed (.rInr b) (.rInr b')
  | rCaseSumCong {s s' l l' b b' : RTerm} :
      RParRed s s' → RParRed l l' → RParRed b b' →
      RParRed (.rCaseSum s l b) (.rCaseSum s' l' b')
  | rCaseSumInl {a a' l l' b : RTerm} :
      RParRed a a' → RParRed l l' → RParRed (.rCaseSum (.rInl a) l b) (rSubst0 a' l')
  | rCaseSumInr {a a' l b b' : RTerm} :
      RParRed a a' → RParRed b b' → RParRed (.rCaseSum (.rInr a) l b) (rSubst0 a' b')
  | rIndBoxCong {P : PPolyDesc} {step step' s s' : RTerm} :
      RParRed step step' → RParRed s s' → RParRed (.rIndBox P step s) (.rIndBox P step' s')
  | rUnfoldNuCong {P : PPolyDesc} {c c' s s' : RTerm} :
      RParRed c c' → RParRed s s' → RParRed (.rUnfoldNu P c s) (.rUnfoldNu P c' s')
  | rOutNuCong {P : PPolyDesc} {t t' : RTerm} :
      RParRed t t' → RParRed (.rOutNu P t) (.rOutNu P t')
  | rOutNuBeta {P : PPolyDesc} {c c' s s' : RTerm} :
      RParRed c c' → RParRed s s' →
      RParRed (.rOutNu P (.rUnfoldNu P c s))
        (rMapPoly P (.rLam (.rUnfoldNu P (rRename (· + 1) c') (.rVar 0))) (.rApp c' s'))
  | rIndIBoxCong {D : IPolyDesc} {step step' s s' : RTerm} :
      RParRed step step' → RParRed s s' → RParRed (.rIndIBox D step s) (.rIndIBox D step' s')
  | rRet {e e' : RTerm} : RParRed e e' → RParRed (.rRet e) (.rRet e')
  | rBindCong {m m' k k' : RTerm} :
      RParRed m m' → RParRed k k' → RParRed (.rBind m k) (.rBind m' k')
  | rBindRet {v v' k k' : RTerm} :
      RParRed v v' → RParRed k k' → RParRed (.rBind (.rRet v) k) (rSubst0 v' k')
  | rFixCong {b b' : RTerm} : RParRed b b' → RParRed (.rFix b) (.rFix b')

theorem RParRed.refl (r : RTerm) : RParRed r r := by
  induction r with
  | rVar i => exact .rVar i
  | rUnit => exact .rUnit
  | rLetUnit _ _ ihu ihb => exact .rLetUnitCong ihu ihb
  | rLam _ ih => exact .rLam ih
  | rApp _ _ ihf iha => exact .rAppCong ihf iha
  | rPair _ _ iha ihb => exact .rPair iha ihb
  | rLetPair _ _ ihs ihb => exact .rLetPairCong ihs ihb
  | rLet _ _ ihs ihb => exact .rLetCong ihs ihb
  | rInl _ ih => exact .rInl ih
  | rInr _ ih => exact .rInr ih
  | rCaseSum _ _ _ ihs ihl ihb => exact .rCaseSumCong ihs ihl ihb
  | rIndBox _ _ _ ihst ihs => exact .rIndBoxCong ihst ihs
  | rUnfoldNu _ _ _ ihc ihs => exact .rUnfoldNuCong ihc ihs
  | rOutNu _ _ iht => exact .rOutNuCong iht
  | rIndIBox _ _ _ ihst ihs => exact .rIndIBoxCong ihst ihs
  | rRet _ ih => exact .rRet ih
  | rBind _ _ ihm ihk => exact .rBindCong ihm ihk
  | rFix _ ih => exact .rFixCong ih

theorem RParRed.rRename {r r' : RTerm} (ξ : Nat → Nat) (h : RParRed r r') :
    RParRed (Core.rRename ξ r) (Core.rRename ξ r') := by
  induction h generalizing ξ with
  | rVar i => exact .rVar (ξ i)
  | rUnit => exact .rUnit
  | rLetUnitCong _ _ ihu ihb => exact .rLetUnitCong (ihu ξ) (ihb ξ)
  | rLetUnitBeta _ ihb => exact .rLetUnitBeta (ihb ξ)
  | rLam _ ih => exact .rLam (ih (liftRen ξ))
  | rAppCong _ _ ihf iha => exact .rAppCong (ihf ξ) (iha ξ)
  | rAppBeta _ _ ihb iha => rw [rRename_rSubst0_comm]; exact .rAppBeta (ihb (liftRen ξ)) (iha ξ)
  | rPair _ _ iha ihb => exact .rPair (iha ξ) (ihb ξ)
  | rLetPairCong _ _ ihs ihb => exact .rLetPairCong (ihs ξ) (ihb (liftRen (liftRen ξ)))
  | rLetPairBeta _ _ _ iha ihb ihbody =>
    rw [rRename_rSubst2_comm]; exact .rLetPairBeta (iha ξ) (ihb ξ) (ihbody (liftRen (liftRen ξ)))
  | rLetCong _ _ ihs ihb => exact .rLetCong (ihs ξ) (ihb (liftRen ξ))
  | rLetBeta _ _ ihs ihb => rw [rRename_rSubst0_comm]; exact .rLetBeta (ihs ξ) (ihb (liftRen ξ))
  | rInl _ ih => exact .rInl (ih ξ)
  | rInr _ ih => exact .rInr (ih ξ)
  | rCaseSumCong _ _ _ ihs ihl ihb =>
    exact .rCaseSumCong (ihs ξ) (ihl (liftRen ξ)) (ihb (liftRen ξ))
  | rCaseSumInl _ _ iha ihl => rw [rRename_rSubst0_comm]; exact .rCaseSumInl (iha ξ) (ihl (liftRen ξ))
  | rCaseSumInr _ _ iha ihb => rw [rRename_rSubst0_comm]; exact .rCaseSumInr (iha ξ) (ihb (liftRen ξ))
  | rIndBoxCong _ _ ihst ihs => exact .rIndBoxCong (ihst ξ) (ihs ξ)
  | rUnfoldNuCong _ _ ihc ihs => exact .rUnfoldNuCong (ihc ξ) (ihs ξ)
  | rOutNuCong _ iht => exact .rOutNuCong (iht ξ)
  | @rOutNuBeta P c c' s s' _ _ ihc ihs =>
    simp only [Core.rRename, rRename_rMapPoly, liftRen, rLiftRen1_add]
    exact .rOutNuBeta (ihc ξ) (ihs ξ)
  | rIndIBoxCong _ _ ihst ihs => exact .rIndIBoxCong (ihst ξ) (ihs ξ)
  | rRet _ ih => exact .rRet (ih ξ)
  | rBindCong _ _ ihm ihk => exact .rBindCong (ihm ξ) (ihk (liftRen ξ))
  | rBindRet _ _ ihv ihk => rw [rRename_rSubst0_comm]; exact .rBindRet (ihv ξ) (ihk (liftRen ξ))
  | rFixCong _ ih => exact .rFixCong (ih (liftRen ξ))

theorem RParRed.rLiftSub {σ σ' : Nat → RTerm} (h : ∀ i, RParRed (σ i) (σ' i)) :
    ∀ i, RParRed (Core.rLiftSub σ i) (Core.rLiftSub σ' i)
  | 0     => .rVar 0
  | i + 1 => RParRed.rRename (· + 1) (h i)

theorem RParRed.rPsubst {σ σ' : Nat → RTerm} {r r' : RTerm}
    (hσ : ∀ i, RParRed (σ i) (σ' i)) (hr : RParRed r r') :
    RParRed (Core.rPsubst σ r) (Core.rPsubst σ' r') := by
  induction hr generalizing σ σ' with
  | rVar i => exact hσ i
  | rUnit => exact .rUnit
  | rLetUnitCong _ _ ihu ihb => exact .rLetUnitCong (ihu hσ) (ihb hσ)
  | rLetUnitBeta _ ihb => exact .rLetUnitBeta (ihb hσ)
  | rLam _ ih => exact .rLam (ih (RParRed.rLiftSub hσ))
  | rAppCong _ _ ihf iha => exact .rAppCong (ihf hσ) (iha hσ)
  | rAppBeta _ _ ihb iha => rw [rPsubst_rSubst0_comm]; exact .rAppBeta (ihb (RParRed.rLiftSub hσ)) (iha hσ)
  | rPair _ _ iha ihb => exact .rPair (iha hσ) (ihb hσ)
  | rLetPairCong _ _ ihs ihb =>
    exact .rLetPairCong (ihs hσ) (ihb (RParRed.rLiftSub (RParRed.rLiftSub hσ)))
  | rLetPairBeta _ _ _ iha ihb ihbody =>
    rw [rPsubst_rSubst2_comm]
    exact .rLetPairBeta (iha hσ) (ihb hσ) (ihbody (RParRed.rLiftSub (RParRed.rLiftSub hσ)))
  | rLetCong _ _ ihs ihb => exact .rLetCong (ihs hσ) (ihb (RParRed.rLiftSub hσ))
  | rLetBeta _ _ ihs ihb => rw [rPsubst_rSubst0_comm]; exact .rLetBeta (ihs hσ) (ihb (RParRed.rLiftSub hσ))
  | rInl _ ih => exact .rInl (ih hσ)
  | rInr _ ih => exact .rInr (ih hσ)
  | rCaseSumCong _ _ _ ihs ihl ihb =>
    exact .rCaseSumCong (ihs hσ) (ihl (RParRed.rLiftSub hσ)) (ihb (RParRed.rLiftSub hσ))
  | rCaseSumInl _ _ iha ihl =>
    rw [rPsubst_rSubst0_comm]; exact .rCaseSumInl (iha hσ) (ihl (RParRed.rLiftSub hσ))
  | rCaseSumInr _ _ iha ihb =>
    rw [rPsubst_rSubst0_comm]; exact .rCaseSumInr (iha hσ) (ihb (RParRed.rLiftSub hσ))
  | rIndBoxCong _ _ ihst ihs => exact .rIndBoxCong (ihst hσ) (ihs hσ)
  | rUnfoldNuCong _ _ ihc ihs => exact .rUnfoldNuCong (ihc hσ) (ihs hσ)
  | rOutNuCong _ iht => exact .rOutNuCong (iht hσ)
  | @rOutNuBeta P c c' s s' _ _ ihc ihs =>
    simp only [Core.rPsubst, rPsubst_rMapPoly, rLiftSub1_add]
    exact .rOutNuBeta (ihc hσ) (ihs hσ)
  | rIndIBoxCong _ _ ihst ihs => exact .rIndIBoxCong (ihst hσ) (ihs hσ)
  | rRet _ ih => exact .rRet (ih hσ)
  | rBindCong _ _ ihm ihk => exact .rBindCong (ihm hσ) (ihk (RParRed.rLiftSub hσ))
  | rBindRet _ _ ihv ihk =>
    rw [rPsubst_rSubst0_comm]; exact .rBindRet (ihv hσ) (ihk (RParRed.rLiftSub hσ))
  | rFixCong _ ih => exact .rFixCong (ih (RParRed.rLiftSub hσ))

theorem RParRed.rSubst0 {u u' r r' : RTerm} (hu : RParRed u u') (hr : RParRed r r') :
    RParRed (Core.rSubst0 u r) (Core.rSubst0 u' r') :=
  RParRed.rPsubst (fun | 0 => hu | i + 1 => .rVar i) hr

theorem RParRed.rSubst2 {a a' b b' r r' : RTerm}
    (ha : RParRed a a') (hb : RParRed b b') (hr : RParRed r r') :
    RParRed (Core.rSubst2 a b r) (Core.rSubst2 a' b' r') :=
  RParRed.rPsubst (fun | 0 => hb | 1 => ha | i + 2 => .rVar i) hr

theorem RParRed.rMapPoly (P : PPolyDesc) {f f' v v' : RTerm}
    (hf : RParRed f f') (hv : RParRed v v') :
    RParRed (Core.rMapPoly P f v) (Core.rMapPoly P f' v') := by
  induction P generalizing f f' v v' with
  | void | unit | param => exact hv
  | recVar => exact .rAppCong hf hv
  | sum P₁ P₂ ih₁ ih₂ =>
    exact .rCaseSumCong hv
      (.rInl (ih₁ (RParRed.rRename (· + 1) hf) (.rVar 0)))
      (.rInr (ih₂ (RParRed.rRename (· + 1) hf) (.rVar 0)))
  | prod P₁ P₂ ih₁ ih₂ =>
    exact .rLetPairCong hv
      (.rPair
        (ih₁ (RParRed.rRename (· + 2) hf) (.rVar 1))
        (ih₂ (RParRed.rRename (· + 2) hf) (.rVar 0)))

/-- Complete parallel development on `RTerm` for `RParRed` (`rFix`, `rIndBox`, `rIndIBox` opaque). -/
def rCompleteDev : RTerm → RTerm
  | .rVar i => .rVar i
  | .rUnit => .rUnit
  | .rLetUnit .rUnit b => rCompleteDev b
  | .rLetUnit u b => .rLetUnit (rCompleteDev u) (rCompleteDev b)
  | .rLam b => .rLam (rCompleteDev b)
  | .rApp (.rLam b) a => rSubst0 (rCompleteDev a) (rCompleteDev b)
  | .rApp f a => .rApp (rCompleteDev f) (rCompleteDev a)
  | .rPair a b => .rPair (rCompleteDev a) (rCompleteDev b)
  | .rLetPair (.rPair a b) body => rSubst2 (rCompleteDev a) (rCompleteDev b) (rCompleteDev body)
  | .rLetPair s body => .rLetPair (rCompleteDev s) (rCompleteDev body)
  | .rLet s body => rSubst0 (rCompleteDev s) (rCompleteDev body)
  | .rInl a => .rInl (rCompleteDev a)
  | .rInr b => .rInr (rCompleteDev b)
  | .rCaseSum (.rInl a) l _ => rSubst0 (rCompleteDev a) (rCompleteDev l)
  | .rCaseSum (.rInr a) _ b => rSubst0 (rCompleteDev a) (rCompleteDev b)
  | .rCaseSum s l b => .rCaseSum (rCompleteDev s) (rCompleteDev l) (rCompleteDev b)
  | .rIndBox P step s => .rIndBox P (rCompleteDev step) (rCompleteDev s)
  | .rUnfoldNu P c s => .rUnfoldNu P (rCompleteDev c) (rCompleteDev s)
  | .rOutNu P (.rUnfoldNu P' c s) =>
      if P = P' then
        rMapPoly P (.rLam (.rUnfoldNu P (rRename (· + 1) (rCompleteDev c)) (.rVar 0)))
          (.rApp (rCompleteDev c) (rCompleteDev s))
      else
        .rOutNu P (.rUnfoldNu P' (rCompleteDev c) (rCompleteDev s))
  | .rOutNu P t => .rOutNu P (rCompleteDev t)
  | .rIndIBox D step s => .rIndIBox D (rCompleteDev step) (rCompleteDev s)
  | .rRet e => .rRet (rCompleteDev e)
  | .rBind (.rRet v) k => rSubst0 (rCompleteDev v) (rCompleteDev k)
  | .rBind m k => .rBind (rCompleteDev m) (rCompleteDev k)
  | .rFix b => .rFix (rCompleteDev b)

theorem rParRed_triangle {r r' : RTerm} (h : RParRed r r') : RParRed r' (rCompleteDev r) := by
  induction h with
  | rVar i => exact .rVar i
  | rUnit => exact .rUnit
  | @rLetUnitCong u _ _ _ hu _ ihu ihb =>
    cases u with
    | rUnit => cases hu; exact .rLetUnitBeta ihb
    | _ => exact .rLetUnitCong ihu ihb
  | rLetUnitBeta _ ihb => exact ihb
  | rLam _ ih => exact .rLam ih
  | @rAppCong f _ _ _ hf _ ihf iha =>
    cases f with
    | rLam _ =>
      cases hf
      cases ihf with
      | rLam ihb => exact .rAppBeta ihb iha
    | _ => exact .rAppCong ihf iha
  | rAppBeta _ _ ihb iha => exact RParRed.rSubst0 iha ihb
  | rPair _ _ iha ihb => exact .rPair iha ihb
  | @rLetPairCong s _ _ _ hs _ ihs ihb =>
    cases s with
    | rPair _ _ =>
      cases hs
      cases ihs with
      | rPair iha ihb' => exact .rLetPairBeta iha ihb' ihb
    | _ => exact .rLetPairCong ihs ihb
  | rLetPairBeta _ _ _ iha ihb ihbody => exact RParRed.rSubst2 iha ihb ihbody
  | rLetCong _ _ ihs ihb => exact .rLetBeta ihs ihb
  | rLetBeta _ _ ihs ihb => exact RParRed.rSubst0 ihs ihb
  | rInl _ ih => exact .rInl ih
  | rInr _ ih => exact .rInr ih
  | @rCaseSumCong s _ _ _ _ _ hs _ _ ihs ihl ihb =>
    cases s with
    | rInl _ => cases hs; cases ihs with | rInl iha => exact .rCaseSumInl iha ihl
    | rInr _ => cases hs; cases ihs with | rInr iha => exact .rCaseSumInr iha ihb
    | _ => exact .rCaseSumCong ihs ihl ihb
  | rCaseSumInl _ _ iha ihl => exact RParRed.rSubst0 iha ihl
  | rCaseSumInr _ _ iha ihb => exact RParRed.rSubst0 iha ihb
  | rIndBoxCong _ _ ihst ihs => exact .rIndBoxCong ihst ihs
  | rUnfoldNuCong _ _ ihc ihs => exact .rUnfoldNuCong ihc ihs
  | @rOutNuCong P t _ ht iht =>
    cases t with
    | rUnfoldNu P' c s =>
      cases ht with
      | rUnfoldNuCong _ _ =>
        by_cases hP : P = P'
        · subst hP
          simp only [rCompleteDev, ite_true]
          cases iht with
          | rUnfoldNuCong ihc ihs => exact .rOutNuBeta ihc ihs
        · simp only [rCompleteDev, hP, ite_false]
          exact .rOutNuCong iht
    | _ => exact .rOutNuCong iht
  | @rOutNuBeta P c c' s s' _ _ ihc ihs =>
    simp only [rCompleteDev, ite_true]
    exact RParRed.rMapPoly P
      (.rLam (.rUnfoldNuCong (RParRed.rRename (· + 1) ihc) (.rVar 0)))
      (.rAppCong ihc ihs)
  | rIndIBoxCong _ _ ihst ihs => exact .rIndIBoxCong ihst ihs
  | rRet _ ih => exact .rRet ih
  | @rBindCong m _ _ _ hm _ ihm ihk =>
    cases m with
    | rRet _ => cases hm; cases ihm with | rRet ihv => exact .rBindRet ihv ihk
    | _ => exact .rBindCong ihm ihk
  | rBindRet _ _ ihv ihk => exact RParRed.rSubst0 ihv ihk
  | rFixCong _ ih => exact .rFixCong ih

theorem rParRed_diamond {r r₁ r₂ : RTerm} (h₁ : RParRed r r₁) (h₂ : RParRed r r₂) :
    ∃ u, RParRed r₁ u ∧ RParRed r₂ u :=
  ⟨rCompleteDev r, rParRed_triangle h₁, rParRed_triangle h₂⟩

/-- Multi-step pure parallel reduction on `RTerm`. -/
inductive RParSteps : RTerm → RTerm → Prop where
  | refl (r : RTerm) : RParSteps r r
  | step {r₁ r₂ r₃ : RTerm} : RParRed r₁ r₂ → RParSteps r₂ r₃ → RParSteps r₁ r₃

theorem RParSteps.trans {r₁ r₂ r₃ : RTerm} (h₁ : RParSteps r₁ r₂) (h₂ : RParSteps r₂ r₃) :
    RParSteps r₁ r₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hp _ ih => exact .step hp (ih h₂)

theorem rParRed_strip {r r₁ r₂ : RTerm} (h₁ : RParRed r r₁) (h₂ : RParSteps r r₂) :
    ∃ u, RParSteps r₁ u ∧ RParRed r₂ u := by
  induction h₂ generalizing r₁ with
  | refl _ => exact ⟨r₁, .refl r₁, h₁⟩
  | step hp _ ih =>
    obtain ⟨w, hw₁, hw₂⟩ := rParRed_diamond h₁ hp
    obtain ⟨u, hu₁, hu₂⟩ := ih hw₂
    exact ⟨u, .step hw₁ hu₁, hu₂⟩

theorem rParSteps_confluence {r r₁ r₂ : RTerm} (h₁ : RParSteps r r₁) (h₂ : RParSteps r r₂) :
    ∃ u, RParSteps r₁ u ∧ RParSteps r₂ u := by
  induction h₁ generalizing r₂ with
  | refl _ => exact ⟨r₂, h₂, .refl r₂⟩
  | step hp _ ih =>
    obtain ⟨w, hw₁, hw₂⟩ := rParRed_strip hp h₂
    obtain ⟨u, hu₁, hu₂⟩ := ih hw₁
    exact ⟨u, hu₁, .step hw₂ hu₂⟩

/-- Pure erased conversion (`RConv`) generated by `RParRed`, used in `isectIntro` to allow
zero-cost erasure equality up to pure β/ι/unfold conversion. -/
inductive RConv : RTerm → RTerm → Prop where
  | refl (r : RTerm) : RConv r r
  | par {r₁ r₂ : RTerm} : RParRed r₁ r₂ → RConv r₁ r₂
  | symm {r₁ r₂ : RTerm} : RConv r₁ r₂ → RConv r₂ r₁
  | trans {r₁ r₂ r₃ : RTerm} : RConv r₁ r₂ → RConv r₂ r₃ → RConv r₁ r₃

theorem rParSteps_to_rConv {r₁ r₂ : RTerm} (h : RParSteps r₁ r₂) : RConv r₁ r₂ := by
  induction h with
  | refl r => exact .refl r
  | step hp _ ih => exact .trans (.par hp) ih

theorem rConv_confluence {r₁ r₂ : RTerm} (h : RConv r₁ r₂) :
    ∃ u, RParSteps r₁ u ∧ RParSteps r₂ u := by
  induction h with
  | refl r => exact ⟨r, .refl r, .refl r⟩
  | par hp => exact ⟨_, .step hp (.refl _), .refl _⟩
  | symm _ ih => obtain ⟨u, h₁, h₂⟩ := ih; exact ⟨u, h₂, h₁⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨u₁, ha₁, ha₂⟩ := ih₁
    obtain ⟨u₂, hb₁, hb₂⟩ := ih₂
    obtain ⟨w, hw₁, hw₂⟩ := rParSteps_confluence ha₂ hb₁
    exact ⟨w, ha₁.trans hw₁, hb₂.trans hw₂⟩

theorem RConv.rRename {r₁ r₂ : RTerm} (ξ : Nat → Nat) (h : RConv r₁ r₂) :
    RConv (Core.rRename ξ r₁) (Core.rRename ξ r₂) := by
  induction h with
  | refl r => exact .refl (Core.rRename ξ r)
  | par hp => exact .par (RParRed.rRename ξ hp)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem RConv.rPsubst_right {σ : Nat → RTerm} {r₁ r₂ : RTerm} (h : RConv r₁ r₂) :
    RConv (Core.rPsubst σ r₁) (Core.rPsubst σ r₂) := by
  induction h with
  | refl r => exact .refl (Core.rPsubst σ r)
  | par hp => exact .par (RParRed.rPsubst (fun i => RParRed.refl (σ i)) hp)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

end DisplayedSelf.Core
