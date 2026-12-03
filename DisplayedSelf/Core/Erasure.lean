/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Preservation

/-!
# Runtime Erasure & Simulation Soundness (`DisplayedSelf.Core.Erasure`)

This module mechanizes:
1. Untyped runtime operational semantics (`RStep`, `RSteps`) for all 18 `RTerm` constructors,
   including coinductive `rUnfoldNu`/`rOutNu` and indexed `rIndIBox`.
2. Zero-grade variable absence (`erase_unused_of_zero_grade`) and substitution invariance at
   erased positions (`erase_psubst_agree_of_usage`).
3. Full parallel reduction (`RFullParRed`) and Church–Rosser conversion (`RFullConv`,
   `rFullConv_confluence`) on `RTerm`, extending pure `RParRed` with `rIndBoxBeta`,
   `rIndIBoxBeta`, and `rFixBeta`.
4. Single-step and multi-step erasure simulation (`erase_step_simulation`, `erase_simulation`)
   up to `RFullConv` (supporting `RConv (erase w) (erase p)` in `isectIntro`), and end-to-end
   confluent erasure soundness for pure `Nat` programs and partial `Comp Nat` computations
   (`erasure_soundness`, `erasure_soundness_comp`, delivering `RFullParSteps`).
5. The mechanized open-context erasure boundary (`omegaTerm_wellTyped`,
   `erase_omegaTerm_eq_rOmega`, `rOmega_loops`): in an open context containing an equality
   `Eq U₀ boolTy (boolTy →_ω boolTy)`, a `ParRed`-normalizing well-typed term erases literally
   to the untyped looping combinator `Ω = (λ x. x x) (λ x. x x)`.
-/

namespace DisplayedSelf.Core

open DisplayedSelf.Core.Grades

/-! ## Untyped Runtime Small-Step Semantics (`RStep`, `RSteps`) -/

/-- Non-deterministic small-step operational semantics of erased runtime terms `RTerm`
(`letBeta`, `indBoxBeta`, and `indIBoxBeta` fire on arbitrary scrutinees once `0`-graded pairs
and `roll`/`iroll` wrappers erase away, matching simulation of source `Step`). -/
inductive RStep : RTerm → RTerm → Prop where
  | appFun {f f' a : RTerm} : RStep f f' → RStep (.rApp f a) (.rApp f' a)
  | appBeta {body a : RTerm} : RStep (.rApp (.rLam body) a) (rSubst0 a body)
  | letUnitScrut {u u' body : RTerm} : RStep u u' → RStep (.rLetUnit u body) (.rLetUnit u' body)
  | letUnitBeta {body : RTerm} : RStep (.rLetUnit .rUnit body) body
  | letPairScrut {s s' body : RTerm} : RStep s s' → RStep (.rLetPair s body) (.rLetPair s' body)
  | letPairBeta {a b body : RTerm} : RStep (.rLetPair (.rPair a b) body) (rSubst2 a b body)
  | letScrut {s s' body : RTerm} : RStep s s' → RStep (.rLet s body) (.rLet s' body)
  | letBeta {v body : RTerm} : RStep (.rLet v body) (rSubst0 v body)
  | caseSumScrut {s s' l b : RTerm} : RStep s s' → RStep (.rCaseSum s l b) (.rCaseSum s' l b)
  | caseSumInl {a l b : RTerm} : RStep (.rCaseSum (.rInl a) l b) (rSubst0 a l)
  | caseSumInr {a l b : RTerm} : RStep (.rCaseSum (.rInr a) l b) (rSubst0 a b)
  | indBoxScrut {P : PPolyDesc} {step s s' : RTerm} :
      RStep s s' → RStep (.rIndBox P step s) (.rIndBox P step s')
  | indBoxBeta {P : PPolyDesc} {step v : RTerm} :
      RStep (.rIndBox P step v)
        (.rApp step (rLiftAllPoly P (.rLam (.rIndBox P (rRename (· + 1) step) (.rVar 0))) v))
  | outNuScrut {P : PPolyDesc} {t t' : RTerm} :
      RStep t t' → RStep (.rOutNu P t) (.rOutNu P t')
  | outNuBeta {P : PPolyDesc} {coalg seed : RTerm} :
      RStep (.rOutNu P (.rUnfoldNu P coalg seed))
        (rMapPoly P (.rLam (.rUnfoldNu P (rRename (· + 1) coalg) (.rVar 0))) (.rApp coalg seed))
  | indIBoxScrut {D : IPolyDesc} {step s s' : RTerm} :
      RStep s s' → RStep (.rIndIBox D step s) (.rIndIBox D step s')
  | indIBoxBeta {D : IPolyDesc} {step v : RTerm} :
      RStep (.rIndIBox D step v)
        (.rApp step (rLiftAllIPoly D (.rLam (.rIndIBox D (rRename (· + 1) step) (.rVar 0))) v))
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

/-! ## Unused-Variable & Free-Variable Invariance Lemmas on `RTerm` -/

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
  | rUnit => rfl
  | rLetUnit _ _ ihu ihb =>
    simp only [rPsubst]
    rw [ihu (fun i hi => h i (by simp [rFreeIn, hi])),
      ihb (fun i hi => h i (by simp [rFreeIn, hi]))]
  | rLam body ih =>
    exact congrArg RTerm.rLam (ih (hlift (fun i hi => h i hi)))
  | rApp _ _ ihf iha =>
    simp only [rPsubst]
    rw [ihf (fun i hi => h i (by simp [rFreeIn, hi])),
      iha (fun i hi => h i (by simp [rFreeIn, hi]))]
  | rPair _ _ iha ihb =>
    simp only [rPsubst]
    rw [iha (fun i hi => h i (by simp [rFreeIn, hi])),
      ihb (fun i hi => h i (by simp [rFreeIn, hi]))]
  | rLetPair _ body ihs ihb =>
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
  | rLet _ _ ihs ihb =>
    simp only [rPsubst]
    rw [ihs (fun i hi => h i (by simp [rFreeIn, hi])),
      ihb (hlift (fun i hi => h i (by simp [rFreeIn, hi])))]
  | rInl _ iha => exact congrArg RTerm.rInl (iha h)
  | rInr _ ihb => exact congrArg RTerm.rInr (ihb h)
  | rCaseSum _ l b ihs ihl ihb =>
    simp only [rPsubst]
    rw [ihs (fun i hi => h i (by simp [rFreeIn, hi])),
      ihl (hlift (fun i hi => h i (by simp [rFreeIn, hi]))),
      ihb (hlift (fun i hi => h i (by simp [rFreeIn, hi])))]
  | rIndBox _ _ _ ihst ihs =>
    simp only [rPsubst]
    rw [ihst (fun i hi => h i (by simp [rFreeIn, hi])),
      ihs (fun i hi => h i (by simp [rFreeIn, hi]))]
  | rUnfoldNu _ _ _ ihc ihs =>
    simp only [rPsubst]
    rw [ihc (fun i hi => h i (by simp [rFreeIn, hi])),
      ihs (fun i hi => h i (by simp [rFreeIn, hi]))]
  | rOutNu _ _ iht => exact congrArg (RTerm.rOutNu _) (iht h)
  | rIndIBox _ _ _ ihst ihs =>
    simp only [rPsubst]
    rw [ihst (fun i hi => h i (by simp [rFreeIn, hi])),
      ihs (fun i hi => h i (by simp [rFreeIn, hi]))]
  | rRet _ ihe => exact congrArg RTerm.rRet (ihe h)
  | rBind _ body ihm ihk =>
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
  induction r generalizing ξ k with
  | rVar i =>
    simp only [rRename, rFreeIn]
    by_cases heq : ξ i = k
    · exact absurd heq (hno i (by simp [rFreeIn]))
    · simp [heq]
  | rUnit => rfl
  | rLetUnit _ _ ihu ihb =>
    simp only [rRename, rFreeIn]
    rw [ihu ξ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihb ξ k (fun i hi => hno i (by simp [rFreeIn, hi]))]; rfl
  | rLam _ ih =>
    apply ih
    intro i hi heq
    cases i with
    | zero => cases heq
    | succ i => simp only [liftRen, Nat.succ.injEq] at heq; exact hno i hi heq
  | rApp _ _ ihf iha =>
    simp only [rRename, rFreeIn]
    rw [ihf ξ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      iha ξ k (fun i hi => hno i (by simp [rFreeIn, hi]))]; rfl
  | rPair _ _ iha ihb =>
    simp only [rRename, rFreeIn]
    rw [iha ξ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihb ξ k (fun i hi => hno i (by simp [rFreeIn, hi]))]; rfl
  | rLetPair _ _ ihs ihb =>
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
  | rLet _ _ ihs ihb =>
    simp only [rRename, rFreeIn]
    have hs0 := ihs ξ k (fun i hi => hno i (by simp [rFreeIn, hi]))
    have hb0 := ihb (liftRen ξ) (k + 1) (by
      intro i hi heq; cases i with
      | zero => cases heq
      | succ i => simp only [liftRen, Nat.succ.injEq] at heq; exact hno i (by simp [rFreeIn, hi]) heq)
    rw [hs0, hb0]; rfl
  | rInl _ iha => exact iha ξ k hno
  | rInr _ ihb => exact ihb ξ k hno
  | rCaseSum _ _ _ ihs ihl ihb =>
    simp only [rRename, rFreeIn]
    have hs0 := ihs ξ k (fun i hi => hno i (by simp [rFreeIn, hi]))
    have hl0 := ihl (liftRen ξ) (k + 1) (by
      intro i hi heq; cases i with
      | zero => cases heq
      | succ i => simp only [liftRen, Nat.succ.injEq] at heq; exact hno i (by simp [rFreeIn, hi]) heq)
    have hb0 := ihb (liftRen ξ) (k + 1) (by
      intro i hi heq; cases i with
      | zero => cases heq
      | succ i => simp only [liftRen, Nat.succ.injEq] at heq; exact hno i (by simp [rFreeIn, hi]) heq)
    rw [hs0, hl0, hb0]; rfl
  | rIndBox _ _ _ ihst ihs =>
    simp only [rRename, rFreeIn]
    rw [ihst ξ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihs ξ k (fun i hi => hno i (by simp [rFreeIn, hi]))]; rfl
  | rUnfoldNu _ _ _ ihc ihs =>
    simp only [rRename, rFreeIn]
    rw [ihc ξ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihs ξ k (fun i hi => hno i (by simp [rFreeIn, hi]))]; rfl
  | rOutNu _ _ iht => exact iht ξ k hno
  | rIndIBox _ _ _ ihst ihs =>
    simp only [rRename, rFreeIn]
    rw [ihst ξ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihs ξ k (fun i hi => hno i (by simp [rFreeIn, hi]))]; rfl
  | rRet _ ihe => exact ihe ξ k hno
  | rBind _ _ ihm ihk =>
    simp only [rRename, rFreeIn]
    have hm0 := ihm ξ k (fun i hi => hno i (by simp [rFreeIn, hi]))
    have hk0 := ihk (liftRen ξ) (k + 1) (by
      intro i hi heq; cases i with
      | zero => cases heq
      | succ i => simp only [liftRen, Nat.succ.injEq] at heq; exact hno i (by simp [rFreeIn, hi]) heq)
    rw [hm0, hk0]; rfl
  | rFix _ ihb =>
    apply ihb
    intro i hi heq; cases i with
    | zero => cases heq
    | succ i => simp only [liftRen, Nat.succ.injEq] at heq; exact hno i hi heq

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
      have hn' : m = n := by omega
      subst hn'
      rw [hb j hj] at hn; cases hn
  induction r generalizing σ k with
  | rVar i => exact hno i (by simp [rFreeIn])
  | rUnit => rfl
  | rLetUnit _ _ ihu ihb =>
    simp only [rPsubst, rFreeIn]
    rw [ihu σ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihb σ k (fun i hi => hno i (by simp [rFreeIn, hi]))]; rfl
  | rLam body ih => exact ih (rLiftSub σ) (k + 1) (hlift σ body k (fun i hi => hno i hi))
  | rApp _ _ ihf iha =>
    simp only [rPsubst, rFreeIn]
    rw [ihf σ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      iha σ k (fun i hi => hno i (by simp [rFreeIn, hi]))]; rfl
  | rPair _ _ iha ihb =>
    simp only [rPsubst, rFreeIn]
    rw [iha σ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihb σ k (fun i hi => hno i (by simp [rFreeIn, hi]))]; rfl
  | rLetPair _ _ ihs ihb =>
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
            rw [hno j (by simp [rFreeIn, hj])] at hm; cases hm
          rw [hinner] at hn; cases hn)
    rw [hs0, hb0]; rfl
  | rLet _ body ihs ihb =>
    simp only [rPsubst, rFreeIn]
    rw [ihs σ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihb (rLiftSub σ) (k + 1) (hlift σ body k (fun i hi => hno i (by simp [rFreeIn, hi])))]
    rfl
  | rInl _ iha => exact iha σ k hno
  | rInr _ ihb => exact ihb σ k hno
  | rCaseSum _ l b ihs ihl ihb =>
    simp only [rPsubst, rFreeIn]
    rw [ihs σ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihl (rLiftSub σ) (k + 1) (hlift σ l k (fun i hi => hno i (by simp [rFreeIn, hi]))),
      ihb (rLiftSub σ) (k + 1) (hlift σ b k (fun i hi => hno i (by simp [rFreeIn, hi])))]
    rfl
  | rIndBox _ _ _ ihst ihs =>
    simp only [rPsubst, rFreeIn]
    rw [ihst σ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihs σ k (fun i hi => hno i (by simp [rFreeIn, hi]))]; rfl
  | rUnfoldNu _ _ _ ihc ihs =>
    simp only [rPsubst, rFreeIn]
    rw [ihc σ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihs σ k (fun i hi => hno i (by simp [rFreeIn, hi]))]; rfl
  | rOutNu _ _ iht => exact iht σ k hno
  | rIndIBox _ _ _ ihst ihs =>
    simp only [rPsubst, rFreeIn]
    rw [ihst σ k (fun i hi => hno i (by simp [rFreeIn, hi])),
      ihs σ k (fun i hi => hno i (by simp [rFreeIn, hi]))]; rfl
  | rRet _ ihe => exact ihe σ k hno
  | rBind _ body ihm ihk =>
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

theorem rFreeIn_rDropFst {r : RTerm} {i : Nat} (h : rFreeIn (i + 2) r = false) :
    rFreeIn (i + 1) (rDropFst r) = false := by
  apply rFreeIn_rPsubst
  intro j hj
  cases j with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [rConsSub, rFreeIn]
      by_cases heq : j = i
      · subst heq
        rw [h] at hj; cases hj
      · simp [heq]

theorem lookupCtx_some_lt {α : Type} {xs : List α} {i : Nat} {v : α}
    (h : lookupCtx xs i = some v) : i < xs.length := by
  induction xs generalizing i with
  | nil => cases h
  | cons _ _ ih =>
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
  | @var _ _ idx _ _ hlk _ _ =>
    subst hm; intro i hi
    have hlt := lookupCtx_some_lt hlk
    simp only [erase, rFreeIn]
    by_cases heq : idx = i
    · subst heq; rw [lookupGrade_unitVec_self hlt Mode.one.toGrade] at hi; cases hi
    · simp [heq]
  | univ _ | pi _ _ | sigma _ _
  | eqTy _ _ _ | refl _ _ | emptyTy | unitTy | star | sumTy _ _
  | box | nuBox | ibox _ _ | isect _ _ | compTy _ =>
    intro _ _; rfl
  | @lam _ _ _ q _ _ _ _ _ _ _ _ _ _ ihb =>
    subst hm; intro i hi
    cases q with
    | zero => exact rFreeIn_rSubst0_unit (ihb rfl (i + 1) hi)
    | one | omega => exact ihb rfl (i + 1) hi
  | @app _ _ γ₁ γ₂ q _ _ _ _ hf ha ihf iha =>
    subst hm; intro i hi
    have hl : γ₁.length = (scaleVec (Grade.mul Mode.one.toGrade q) γ₂).length := by
      simp [hasQTypeM_length hf, hasQTypeM_length ha]
    rw [lookupGrade_addVec _ _ hl i] at hi
    obtain ⟨hi₁, hi₂⟩ := Grade.add_eq_zero_iff.mp hi
    cases q with
    | zero => exact ihf rfl i hi₁
    | one =>
      simp only [Mode.toGrade, Grade.one_mul, scaleVec_one] at hi₂
      simp only [erase, rFreeIn]; rw [ihf rfl i hi₁, iha rfl i hi₂]; rfl
    | omega =>
      simp only [Mode.toGrade, Grade.one_mul, lookupGrade_scaleVec] at hi₂
      have hi₂' := Grade.mul_eq_zero_of_ne_zero (by decide) hi₂
      simp only [erase, rFreeIn]; rw [ihf rfl i hi₁, iha rfl i hi₂']; rfl
  | @pair _ _ γ₁ γ₂ q _ _ _ _ _ _ _ _ ha hb _ _ iha ihb =>
    subst hm; intro i hi
    have hl : (scaleVec (Grade.mul Mode.one.toGrade q) γ₁).length = γ₂.length := by
      simp [hasQTypeM_length ha, hasQTypeM_length hb]
    rw [lookupGrade_addVec _ _ hl i] at hi
    obtain ⟨hi₁, hi₂⟩ := Grade.add_eq_zero_iff.mp hi
    cases q with
    | zero => exact ihb rfl i hi₂
    | one =>
      simp only [Mode.toGrade, Grade.one_mul, scaleVec_one] at hi₁
      simp only [erase, rFreeIn]; rw [iha rfl i hi₁, ihb rfl i hi₂]; rfl
    | omega =>
      simp only [Mode.toGrade, Grade.one_mul, lookupGrade_scaleVec] at hi₁
      have hi₁' := Grade.mul_eq_zero_of_ne_zero (by decide) hi₁
      simp only [erase, rFreeIn]; rw [iha rfl i hi₁', ihb rfl i hi₂]; rfl
  | @letPair _ Δ γ_s γ_b q r _ _ _ _ _ _ _ _ hr _ _ _ hs hbody _ _ _ ihs ihb =>
    subst hm; intro i hi
    have hl_b : γ_b.length = Δ.length := by
      have := hasQTypeM_length hbody
      simp only [List.length_cons, Nat.succ.injEq] at this; exact this
    have hl : (scaleVec (Grade.mul Mode.one.toGrade r) γ_s).length = γ_b.length := by
      simp [hasQTypeM_length hs, hl_b]
    rw [lookupGrade_addVec _ _ hl i, lookupGrade_scaleVec] at hi
    obtain ⟨hi_s, hi_b⟩ := Grade.add_eq_zero_iff.mp hi
    have hr_nz : Grade.mul Mode.one.toGrade r ≠ .zero := by
      simpa [Mode.toGrade, Grade.one_mul] using hr
    cases q with
    | zero =>
      simp only [erase, rFreeIn]
      rw [ihs rfl i (Grade.mul_eq_zero_of_ne_zero hr_nz hi_s),
        rFreeIn_rDropFst (ihb rfl (i + 2) hi_b)]
      rfl
    | one | omega =>
      simp only [erase, rFreeIn]
      rw [ihs rfl i (Grade.mul_eq_zero_of_ne_zero hr_nz hi_s), ihb rfl (i + 2) hi_b]; rfl
  | eqElim _ _ _ _ _ _ _ _ ihr _ _ _ => subst hm; intro i hi; exact ihr rfl i hi
  | absurd _ _ _ ihe => subst hm; intro i hi; exact ihe rfl i hi
  | @unitElim _ _ γ_u γ_b _ _ _ _ _ hu hb _ ihu ihb =>
    subst hm; intro i hi
    have hl : γ_u.length = γ_b.length := (hasQTypeM_length hu).trans (hasQTypeM_length hb).symm
    rw [lookupGrade_addVec _ _ hl i] at hi
    obtain ⟨hi_u, hi_b⟩ := Grade.add_eq_zero_iff.mp hi
    simp only [erase, rFreeIn]
    rw [ihu rfl i hi_u, ihb rfl i hi_b]; rfl
  | inl _ _ _ _ _ iha => subst hm; intro i hi; exact iha rfl i hi
  | inr _ _ _ _ _ ihb => subst hm; intro i hi; exact ihb rfl i hi
  | @caseSum _ Δ γ_s γ_br r _ _ _ _ _ _ _ _ _ hr _ _ _ hs hl _ _ _ _ ihs ihl ihr =>
    subst hm; intro i hi
    have hl_br : γ_br.length = Δ.length := by
      have := hasQTypeM_length hl
      simp only [List.length_cons, Nat.succ.injEq] at this; exact this
    have hl_eq : (scaleVec (Grade.mul Mode.one.toGrade r) γ_s).length = γ_br.length := by
      simp [hasQTypeM_length hs, hl_br]
    rw [lookupGrade_addVec _ _ hl_eq i, lookupGrade_scaleVec] at hi
    obtain ⟨hi_s, hi_br⟩ := Grade.add_eq_zero_iff.mp hi
    have hr_nz : Grade.mul Mode.one.toGrade r ≠ .zero := by
      simpa [Mode.toGrade, Grade.one_mul] using hr
    simp only [erase, rFreeIn]
    rw [ihs rfl i (Grade.mul_eq_zero_of_ne_zero hr_nz hi_s),
      ihl rfl (i + 1) hi_br, ihr rfl (i + 1) hi_br]; rfl
  | roll _ _ _ iha => subst hm; intro i hi; exact iha rfl i hi
  | @indBox _ _ γ_s γ_n _ _ _ _ _ _ _ hlen_s _ _ _ hs _ _ ihst ihs =>
    subst hm; intro i hi
    have hl_eq : (scaleVec (Grade.mul Mode.one.toGrade .omega) γ_s).length = γ_n.length := by
      simp [hlen_s, hasQTypeM_length hs]
    rw [lookupGrade_addVec _ _ hl_eq i] at hi
    obtain ⟨hi_st, hi_s⟩ := Grade.add_eq_zero_iff.mp hi
    simp only [erase, rFreeIn]
    rw [ihst rfl i hi_st, ihs rfl i hi_s]; rfl
  | @unfoldNu _ _ γ_c γ_s _ _ _ _ _ _ _ hlen_c _ _ _ hs _ _ ihc ihs =>
    subst hm; intro i hi
    have hl_eq : (scaleVec (Grade.mul Mode.one.toGrade .omega) γ_c).length = γ_s.length := by
      simp [hlen_c, hasQTypeM_length hs]
    rw [lookupGrade_addVec _ _ hl_eq i] at hi
    obtain ⟨hi_c, hi_s⟩ := Grade.add_eq_zero_iff.mp hi
    simp only [erase, rFreeIn]
    rw [ihc rfl i hi_c, ihs rfl i hi_s]; rfl
  | outNu _ _ _ iht => subst hm; intro i hi; exact iht rfl i hi
  | iroll _ _ _ _ _ _ iha => subst hm; intro i hi; exact iha rfl i hi
  | @indIBox _ _ γ_s γ_n _ _ _ _ _ _ _ _ _ hlen_s _ _ _ _ _ hs _ _ ihst _ ihs =>
    subst hm; intro i hi
    have hl_eq : (scaleVec (Grade.mul Mode.one.toGrade .omega) γ_s).length = γ_n.length := by
      simp [hlen_s, hasQTypeM_length hs]
    rw [lookupGrade_addVec _ _ hl_eq i] at hi
    obtain ⟨hi_st, hi_s⟩ := Grade.add_eq_zero_iff.mp hi
    simp only [erase, rFreeIn]
    rw [ihst rfl i hi_st, ihs rfl i hi_s]; rfl
  | isectIntro _ _ _ _ _ _ _ ihw _ => subst hm; intro i hi; exact ihw rfl i hi
  | isectBase _ ihm => subst hm; intro i hi; exact ihm rfl i hi
  | isectFiber _ ihm => subst hm; intro i hi; exact ihm rfl i hi
  | ret _ _ _ ihe => subst hm; intro i hi; exact ihe rfl i hi
  | @bindComp _ Δ γ_m γ_k q _ _ _ _ _ _ hq _ _ hm_ty hk _ _ ihm ihk =>
    subst hm; intro i hi
    have hl_k : γ_k.length = Δ.length := by
      have := hasQTypeM_length hk
      simp only [List.length_cons, Nat.succ.injEq] at this; exact this
    have hl : (scaleVec (Grade.mul Mode.one.toGrade q) γ_m).length = γ_k.length := by
      simp [hasQTypeM_length hm_ty, hl_k]
    rw [lookupGrade_addVec _ _ hl i, lookupGrade_scaleVec] at hi
    obtain ⟨hi_m, hi_k⟩ := Grade.add_eq_zero_iff.mp hi
    have hq_nz : Grade.mul Mode.one.toGrade q ≠ .zero := by
      simpa [Mode.toGrade, Grade.one_mul] using hq
    simp only [erase, rFreeIn]
    rw [ihm rfl i (Grade.mul_eq_zero_of_ne_zero hq_nz hi_m), ihk rfl (i + 1) hi_k]; rfl
  | fixComp _ _ _ _ ihb => subst hm; intro i hi; exact ihb rfl (i + 1) hi
  | subUsage _ hsub ih =>
    intro i hi
    have hle := lookupGrade_subUsage hsub i
    rw [hi] at hle
    exact ih rfl i (Grade.subGrade_zero_inv hle)
  | subType _ _ _ ih _ => intro i hi; exact ih hm i hi

/-- Runtime instantiation depends only on the erased values supplied at nonzero usage.
The substitutions can differ at every erased variable simultaneously. -/
theorem erase_psubst_agree_of_usage {Γ : Ctx} {γ : Usage} {t A : Term}
    (ht : HasQType Γ γ t A) {θ η : Nat → Term}
    (agree : ∀ i, lookupGrade γ i ≠ .zero → erase (θ i) = erase (η i)) :
    erase (psubst θ t) = erase (psubst η t) := by
  rw [erase_psubst, erase_psubst]
  apply rPsubst_agree_of_freeIn
  intro i hi
  exact agree i fun hz => Bool.noConfusion (hi.symm.trans (erase_unused_of_zero_grade ht i hz))

/-! ## Multi-Step `RSteps` Congruences -/

theorem RSteps.appFun {f f' a : RTerm} (h : RSteps f f') :
    RSteps (.rApp f a) (.rApp f' a) := by
  induction h with
  | refl _ => exact RSteps.refl _
  | step hs _ ih => exact RSteps.step (RStep.appFun hs) ih

theorem RSteps.letUnitScrut {u u' body : RTerm} (h : RSteps u u') :
    RSteps (.rLetUnit u body) (.rLetUnit u' body) := by
  induction h with
  | refl _ => exact RSteps.refl _
  | step hs _ ih => exact RSteps.step (RStep.letUnitScrut hs) ih

theorem RSteps.letPairScrut {s s' body : RTerm} (h : RSteps s s') :
    RSteps (.rLetPair s body) (.rLetPair s' body) := by
  induction h with
  | refl _ => exact RSteps.refl _
  | step hs _ ih => exact RSteps.step (RStep.letPairScrut hs) ih

theorem RSteps.letScrut {s s' body : RTerm} (h : RSteps s s') :
    RSteps (.rLet s body) (.rLet s' body) := by
  induction h with
  | refl _ => exact RSteps.refl _
  | step hs _ ih => exact RSteps.step (RStep.letScrut hs) ih

theorem RSteps.caseSumScrut {s s' l b : RTerm} (h : RSteps s s') :
    RSteps (.rCaseSum s l b) (.rCaseSum s' l b) := by
  induction h with
  | refl _ => exact RSteps.refl _
  | step hs _ ih => exact RSteps.step (RStep.caseSumScrut hs) ih

theorem RSteps.indBoxScrut {P : PPolyDesc} {step s s' : RTerm} (h : RSteps s s') :
    RSteps (.rIndBox P step s) (.rIndBox P step s') := by
  induction h with
  | refl _ => exact RSteps.refl _
  | step hs _ ih => exact RSteps.step (RStep.indBoxScrut hs) ih

theorem RSteps.outNuScrut {P : PPolyDesc} {t t' : RTerm} (h : RSteps t t') :
    RSteps (.rOutNu P t) (.rOutNu P t') := by
  induction h with
  | refl _ => exact RSteps.refl _
  | step hs _ ih => exact RSteps.step (RStep.outNuScrut hs) ih

theorem RSteps.indIBoxScrut {D : IPolyDesc} {step s s' : RTerm} (h : RSteps s s') :
    RSteps (.rIndIBox D step s) (.rIndIBox D step s') := by
  induction h with
  | refl _ => exact RSteps.refl _
  | step hs _ ih => exact RSteps.step (RStep.indIBoxScrut hs) ih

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

/-! ## Full Untyped Parallel Reduction & Church–Rosser Confluence (`RFullParRed`, `RFullConv`) -/

/-- Full untyped parallel reduction on `RTerm`, extending pure `RParRed` with `rIndBoxBeta`,
`rIndIBoxBeta`, and `rFixBeta`. Confluent via Takahashi complete development `rCompleteDevFull`. -/
inductive RFullParRed : RTerm → RTerm → Prop where
  | rVar (i : Nat) : RFullParRed (.rVar i) (.rVar i)
  | rUnit : RFullParRed .rUnit .rUnit
  | rLetUnitCong {u u' b b' : RTerm} :
      RFullParRed u u' → RFullParRed b b' → RFullParRed (.rLetUnit u b) (.rLetUnit u' b')
  | rLetUnitBeta {b b' : RTerm} :
      RFullParRed b b' → RFullParRed (.rLetUnit .rUnit b) b'
  | rLam {b b' : RTerm} : RFullParRed b b' → RFullParRed (.rLam b) (.rLam b')
  | rAppCong {f f' a a' : RTerm} :
      RFullParRed f f' → RFullParRed a a' → RFullParRed (.rApp f a) (.rApp f' a')
  | rAppBeta {b b' a a' : RTerm} :
      RFullParRed b b' → RFullParRed a a' → RFullParRed (.rApp (.rLam b) a) (rSubst0 a' b')
  | rPair {a a' b b' : RTerm} :
      RFullParRed a a' → RFullParRed b b' → RFullParRed (.rPair a b) (.rPair a' b')
  | rLetPairCong {s s' b b' : RTerm} :
      RFullParRed s s' → RFullParRed b b' → RFullParRed (.rLetPair s b) (.rLetPair s' b')
  | rLetPairBeta {a a' b b' body body' : RTerm} :
      RFullParRed a a' → RFullParRed b b' → RFullParRed body body' →
      RFullParRed (.rLetPair (.rPair a b) body) (rSubst2 a' b' body')
  | rLetCong {s s' b b' : RTerm} :
      RFullParRed s s' → RFullParRed b b' → RFullParRed (.rLet s b) (.rLet s' b')
  | rLetBeta {s s' b b' : RTerm} :
      RFullParRed s s' → RFullParRed b b' → RFullParRed (.rLet s b) (rSubst0 s' b')
  | rInl {a a' : RTerm} : RFullParRed a a' → RFullParRed (.rInl a) (.rInl a')
  | rInr {b b' : RTerm} : RFullParRed b b' → RFullParRed (.rInr b) (.rInr b')
  | rCaseSumCong {s s' l l' b b' : RTerm} :
      RFullParRed s s' → RFullParRed l l' → RFullParRed b b' →
      RFullParRed (.rCaseSum s l b) (.rCaseSum s' l' b')
  | rCaseSumInl {a a' l l' b : RTerm} :
      RFullParRed a a' → RFullParRed l l' → RFullParRed (.rCaseSum (.rInl a) l b) (rSubst0 a' l')
  | rCaseSumInr {a a' l b b' : RTerm} :
      RFullParRed a a' → RFullParRed b b' → RFullParRed (.rCaseSum (.rInr a) l b) (rSubst0 a' b')
  | rIndBoxCong {P : PPolyDesc} {step step' s s' : RTerm} :
      RFullParRed step step' → RFullParRed s s' → RFullParRed (.rIndBox P step s) (.rIndBox P step' s')
  | rIndBoxBeta {P : PPolyDesc} {step step' v v' : RTerm} :
      RFullParRed step step' → RFullParRed v v' →
      RFullParRed (.rIndBox P step v)
        (.rApp step' (rLiftAllPoly P (.rLam (.rIndBox P (rRename (· + 1) step') (.rVar 0))) v'))
  | rUnfoldNuCong {P : PPolyDesc} {c c' s s' : RTerm} :
      RFullParRed c c' → RFullParRed s s' → RFullParRed (.rUnfoldNu P c s) (.rUnfoldNu P c' s')
  | rOutNuCong {P : PPolyDesc} {t t' : RTerm} :
      RFullParRed t t' → RFullParRed (.rOutNu P t) (.rOutNu P t')
  | rOutNuBeta {P : PPolyDesc} {c c' s s' : RTerm} :
      RFullParRed c c' → RFullParRed s s' →
      RFullParRed (.rOutNu P (.rUnfoldNu P c s))
        (rMapPoly P (.rLam (.rUnfoldNu P (rRename (· + 1) c') (.rVar 0))) (.rApp c' s'))
  | rIndIBoxCong {D : IPolyDesc} {step step' s s' : RTerm} :
      RFullParRed step step' → RFullParRed s s' → RFullParRed (.rIndIBox D step s) (.rIndIBox D step' s')
  | rIndIBoxBeta {D : IPolyDesc} {step step' v v' : RTerm} :
      RFullParRed step step' → RFullParRed v v' →
      RFullParRed (.rIndIBox D step v)
        (.rApp step' (rLiftAllIPoly D (.rLam (.rIndIBox D (rRename (· + 1) step') (.rVar 0))) v'))
  | rRet {e e' : RTerm} : RFullParRed e e' → RFullParRed (.rRet e) (.rRet e')
  | rBindCong {m m' k k' : RTerm} :
      RFullParRed m m' → RFullParRed k k' → RFullParRed (.rBind m k) (.rBind m' k')
  | rBindRet {v v' k k' : RTerm} :
      RFullParRed v v' → RFullParRed k k' → RFullParRed (.rBind (.rRet v) k) (rSubst0 v' k')
  | rFixCong {b b' : RTerm} : RFullParRed b b' → RFullParRed (.rFix b) (.rFix b')
  | rFixBeta {b b' : RTerm} :
      RFullParRed b b' → RFullParRed (.rFix b) (rSubst0 (.rFix b') b')

theorem RFullParRed.refl (r : RTerm) : RFullParRed r r := by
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

theorem RFullParRed.rRename {r r' : RTerm} (ξ : Nat → Nat) (h : RFullParRed r r') :
    RFullParRed (Core.rRename ξ r) (Core.rRename ξ r') := by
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
  | rIndBoxBeta _ _ ihst ihv =>
    simp only [Core.rRename, rRename_rLiftAllPoly, liftRen, rLiftRen1_add]
    exact .rIndBoxBeta (ihst ξ) (ihv ξ)
  | rUnfoldNuCong _ _ ihc ihs => exact .rUnfoldNuCong (ihc ξ) (ihs ξ)
  | rOutNuCong _ iht => exact .rOutNuCong (iht ξ)
  | rOutNuBeta _ _ ihc ihs =>
    simp only [Core.rRename, rRename_rMapPoly, liftRen, rLiftRen1_add]
    exact .rOutNuBeta (ihc ξ) (ihs ξ)
  | rIndIBoxCong _ _ ihst ihs => exact .rIndIBoxCong (ihst ξ) (ihs ξ)
  | rIndIBoxBeta _ _ ihst ihv =>
    simp only [Core.rRename, rRename_rLiftAllIPoly, liftRen, rLiftRen1_add]
    exact .rIndIBoxBeta (ihst ξ) (ihv ξ)
  | rRet _ ih => exact .rRet (ih ξ)
  | rBindCong _ _ ihm ihk => exact .rBindCong (ihm ξ) (ihk (liftRen ξ))
  | rBindRet _ _ ihv ihk => rw [rRename_rSubst0_comm]; exact .rBindRet (ihv ξ) (ihk (liftRen ξ))
  | rFixCong _ ih => exact .rFixCong (ih (liftRen ξ))
  | rFixBeta _ ih => rw [rRename_rSubst0_comm]; exact .rFixBeta (ih (liftRen ξ))

theorem RFullParRed.rLiftSub {σ σ' : Nat → RTerm} (h : ∀ i, RFullParRed (σ i) (σ' i)) :
    ∀ i, RFullParRed (Core.rLiftSub σ i) (Core.rLiftSub σ' i)
  | 0     => .rVar 0
  | i + 1 => RFullParRed.rRename (· + 1) (h i)

theorem RFullParRed.rPsubst {σ σ' : Nat → RTerm} {r r' : RTerm}
    (hσ : ∀ i, RFullParRed (σ i) (σ' i)) (hr : RFullParRed r r') :
    RFullParRed (Core.rPsubst σ r) (Core.rPsubst σ' r') := by
  induction hr generalizing σ σ' with
  | rVar i => exact hσ i
  | rUnit => exact .rUnit
  | rLetUnitCong _ _ ihu ihb => exact .rLetUnitCong (ihu hσ) (ihb hσ)
  | rLetUnitBeta _ ihb => exact .rLetUnitBeta (ihb hσ)
  | rLam _ ih => exact .rLam (ih (RFullParRed.rLiftSub hσ))
  | rAppCong _ _ ihf iha => exact .rAppCong (ihf hσ) (iha hσ)
  | rAppBeta _ _ ihb iha => rw [rPsubst_rSubst0_comm]; exact .rAppBeta (ihb (RFullParRed.rLiftSub hσ)) (iha hσ)
  | rPair _ _ iha ihb => exact .rPair (iha hσ) (ihb hσ)
  | rLetPairCong _ _ ihs ihb =>
    exact .rLetPairCong (ihs hσ) (ihb (RFullParRed.rLiftSub (RFullParRed.rLiftSub hσ)))
  | rLetPairBeta _ _ _ iha ihb ihbody =>
    rw [rPsubst_rSubst2_comm]
    exact .rLetPairBeta (iha hσ) (ihb hσ) (ihbody (RFullParRed.rLiftSub (RFullParRed.rLiftSub hσ)))
  | rLetCong _ _ ihs ihb => exact .rLetCong (ihs hσ) (ihb (RFullParRed.rLiftSub hσ))
  | rLetBeta _ _ ihs ihb => rw [rPsubst_rSubst0_comm]; exact .rLetBeta (ihs hσ) (ihb (RFullParRed.rLiftSub hσ))
  | rInl _ ih => exact .rInl (ih hσ)
  | rInr _ ih => exact .rInr (ih hσ)
  | rCaseSumCong _ _ _ ihs ihl ihb =>
    exact .rCaseSumCong (ihs hσ) (ihl (RFullParRed.rLiftSub hσ)) (ihb (RFullParRed.rLiftSub hσ))
  | rCaseSumInl _ _ iha ihl =>
    rw [rPsubst_rSubst0_comm]; exact .rCaseSumInl (iha hσ) (ihl (RFullParRed.rLiftSub hσ))
  | rCaseSumInr _ _ iha ihb =>
    rw [rPsubst_rSubst0_comm]; exact .rCaseSumInr (iha hσ) (ihb (RFullParRed.rLiftSub hσ))
  | rIndBoxCong _ _ ihst ihs => exact .rIndBoxCong (ihst hσ) (ihs hσ)
  | rIndBoxBeta _ _ ihst ihv =>
    simp only [Core.rPsubst, rPsubst_rLiftAllPoly, rLiftSub1_add]
    exact .rIndBoxBeta (ihst hσ) (ihv hσ)
  | rUnfoldNuCong _ _ ihc ihs => exact .rUnfoldNuCong (ihc hσ) (ihs hσ)
  | rOutNuCong _ iht => exact .rOutNuCong (iht hσ)
  | rOutNuBeta _ _ ihc ihs =>
    simp only [Core.rPsubst, rPsubst_rMapPoly, rLiftSub1_add]
    exact .rOutNuBeta (ihc hσ) (ihs hσ)
  | rIndIBoxCong _ _ ihst ihs => exact .rIndIBoxCong (ihst hσ) (ihs hσ)
  | rIndIBoxBeta _ _ ihst ihv =>
    simp only [Core.rPsubst, rPsubst_rLiftAllIPoly, rLiftSub1_add]
    exact .rIndIBoxBeta (ihst hσ) (ihv hσ)
  | rRet _ ih => exact .rRet (ih hσ)
  | rBindCong _ _ ihm ihk => exact .rBindCong (ihm hσ) (ihk (RFullParRed.rLiftSub hσ))
  | rBindRet _ _ ihv ihk =>
    rw [rPsubst_rSubst0_comm]; exact .rBindRet (ihv hσ) (ihk (RFullParRed.rLiftSub hσ))
  | rFixCong _ ih => exact .rFixCong (ih (RFullParRed.rLiftSub hσ))
  | rFixBeta _ ih => rw [rPsubst_rSubst0_comm]; exact .rFixBeta (ih (RFullParRed.rLiftSub hσ))

theorem RFullParRed.rSubst0 {u u' r r' : RTerm} (hu : RFullParRed u u') (hr : RFullParRed r r') :
    RFullParRed (Core.rSubst0 u r) (Core.rSubst0 u' r') :=
  RFullParRed.rPsubst (fun | 0 => hu | i + 1 => .rVar i) hr

theorem RFullParRed.rSubst2 {a a' b b' r r' : RTerm}
    (ha : RFullParRed a a') (hb : RFullParRed b b') (hr : RFullParRed r r') :
    RFullParRed (Core.rSubst2 a b r) (Core.rSubst2 a' b' r') :=
  RFullParRed.rPsubst (fun | 0 => hb | 1 => ha | i + 2 => .rVar i) hr

theorem RFullParRed.rMapPoly (P : PPolyDesc) {f f' v v' : RTerm}
    (hf : RFullParRed f f') (hv : RFullParRed v v') :
    RFullParRed (Core.rMapPoly P f v) (Core.rMapPoly P f' v') := by
  induction P generalizing f f' v v' with
  | void | unit | param => exact hv
  | recVar => exact .rAppCong hf hv
  | sum P₁ P₂ ih₁ ih₂ =>
    exact .rCaseSumCong hv
      (.rInl (ih₁ (RFullParRed.rRename (· + 1) hf) (.rVar 0)))
      (.rInr (ih₂ (RFullParRed.rRename (· + 1) hf) (.rVar 0)))
  | prod P₁ P₂ ih₁ ih₂ =>
    exact .rLetPairCong hv
      (.rPair
        (ih₁ (RFullParRed.rRename (· + 2) hf) (.rVar 1))
        (ih₂ (RFullParRed.rRename (· + 2) hf) (.rVar 0)))

theorem RFullParRed.rLiftAllPoly (P : PPolyDesc) {f f' v v' : RTerm}
    (hf : RFullParRed f f') (hv : RFullParRed v v') :
    RFullParRed (Core.rLiftAllPoly P f v) (Core.rLiftAllPoly P f' v') := by
  induction P generalizing f f' v v' with
  | void | param => exact hv
  | unit => exact .rLetUnitCong hv .rUnit
  | recVar => exact .rAppCong hf hv
  | sum P₁ P₂ ih₁ ih₂ =>
    exact .rCaseSumCong hv
      (.rInl (ih₁ (RFullParRed.rRename (· + 1) hf) (.rVar 0)))
      (.rInr (ih₂ (RFullParRed.rRename (· + 1) hf) (.rVar 0)))
  | prod P₁ P₂ ih₁ ih₂ =>
    exact .rLetPairCong hv
      (.rPair
        (ih₁ (RFullParRed.rRename (· + 2) hf) (.rVar 1))
        (ih₂ (RFullParRed.rRename (· + 2) hf) (.rVar 0)))

theorem RFullParRed.rLiftAllIPoly (D : IPolyDesc) {f f' v v' : RTerm}
    (hf : RFullParRed f f') (hv : RFullParRed v v') :
    RFullParRed (Core.rLiftAllIPoly D f v) (Core.rLiftAllIPoly D f' v') := by
  induction D generalizing f f' v v' with
  | void | constBox _ | param => exact hv
  | unit => exact .rLetUnitCong hv .rUnit
  | recVar _ => exact .rAppCong hf hv
  | existsIdx _ D ih | guardEq _ _ D ih =>
    exact .rLetCong hv (ih (RFullParRed.rRename (· + 1) hf) (.rVar 0))
  | sum D₁ D₂ ih₁ ih₂ =>
    exact .rCaseSumCong hv
      (.rInl (ih₁ (RFullParRed.rRename (· + 1) hf) (.rVar 0)))
      (.rInr (ih₂ (RFullParRed.rRename (· + 1) hf) (.rVar 0)))
  | prod D₁ D₂ ih₁ ih₂ =>
    exact .rLetPairCong hv
      (.rPair
        (ih₁ (RFullParRed.rRename (· + 2) hf) (.rVar 1))
        (ih₂ (RFullParRed.rRename (· + 2) hf) (.rVar 0)))

/-- Complete parallel development for full runtime reduction `RFullParRed`. -/
def rCompleteDevFull : RTerm → RTerm
  | .rVar i => .rVar i
  | .rUnit => .rUnit
  | .rLetUnit .rUnit b => rCompleteDevFull b
  | .rLetUnit u b => .rLetUnit (rCompleteDevFull u) (rCompleteDevFull b)
  | .rLam b => .rLam (rCompleteDevFull b)
  | .rApp (.rLam b) a => rSubst0 (rCompleteDevFull a) (rCompleteDevFull b)
  | .rApp f a => .rApp (rCompleteDevFull f) (rCompleteDevFull a)
  | .rPair a b => .rPair (rCompleteDevFull a) (rCompleteDevFull b)
  | .rLetPair (.rPair a b) body =>
      rSubst2 (rCompleteDevFull a) (rCompleteDevFull b) (rCompleteDevFull body)
  | .rLetPair s body => .rLetPair (rCompleteDevFull s) (rCompleteDevFull body)
  | .rLet s body => rSubst0 (rCompleteDevFull s) (rCompleteDevFull body)
  | .rInl a => .rInl (rCompleteDevFull a)
  | .rInr b => .rInr (rCompleteDevFull b)
  | .rCaseSum (.rInl a) l _ => rSubst0 (rCompleteDevFull a) (rCompleteDevFull l)
  | .rCaseSum (.rInr a) _ b => rSubst0 (rCompleteDevFull a) (rCompleteDevFull b)
  | .rCaseSum s l b => .rCaseSum (rCompleteDevFull s) (rCompleteDevFull l) (rCompleteDevFull b)
  | .rIndBox P step s =>
      let st := rCompleteDevFull step
      .rApp st (rLiftAllPoly P (.rLam (.rIndBox P (rRename (· + 1) st) (.rVar 0))) (rCompleteDevFull s))
  | .rUnfoldNu P c s => .rUnfoldNu P (rCompleteDevFull c) (rCompleteDevFull s)
  | .rOutNu P (.rUnfoldNu P' c s) =>
      if P = P' then
        let c' := rCompleteDevFull c
        rMapPoly P (.rLam (.rUnfoldNu P (rRename (· + 1) c') (.rVar 0)))
          (.rApp c' (rCompleteDevFull s))
      else
        .rOutNu P (.rUnfoldNu P' (rCompleteDevFull c) (rCompleteDevFull s))
  | .rOutNu P t => .rOutNu P (rCompleteDevFull t)
  | .rIndIBox D step s =>
      let st := rCompleteDevFull step
      .rApp st (rLiftAllIPoly D (.rLam (.rIndIBox D (rRename (· + 1) st) (.rVar 0))) (rCompleteDevFull s))
  | .rRet e => .rRet (rCompleteDevFull e)
  | .rBind (.rRet v) k => rSubst0 (rCompleteDevFull v) (rCompleteDevFull k)
  | .rBind m k => .rBind (rCompleteDevFull m) (rCompleteDevFull k)
  | .rFix b =>
      let b' := rCompleteDevFull b
      rSubst0 (.rFix b') b'

theorem rFullParRed_triangle {r r' : RTerm} (h : RFullParRed r r') :
    RFullParRed r' (rCompleteDevFull r) := by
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
  | rAppBeta _ _ ihb iha => exact RFullParRed.rSubst0 iha ihb
  | rPair _ _ iha ihb => exact .rPair iha ihb
  | @rLetPairCong s _ _ _ hs _ ihs ihb =>
    cases s with
    | rPair _ _ =>
      cases hs
      cases ihs with
      | rPair iha ihb' => exact .rLetPairBeta iha ihb' ihb
    | _ => exact .rLetPairCong ihs ihb
  | rLetPairBeta _ _ _ iha ihb ihbody => exact RFullParRed.rSubst2 iha ihb ihbody
  | rLetCong _ _ ihs ihb => exact .rLetBeta ihs ihb
  | rLetBeta _ _ ihs ihb => exact RFullParRed.rSubst0 ihs ihb
  | rInl _ ih => exact .rInl ih
  | rInr _ ih => exact .rInr ih
  | @rCaseSumCong s _ _ _ _ _ hs _ _ ihs ihl ihb =>
    cases s with
    | rInl _ => cases hs; cases ihs with | rInl iha => exact .rCaseSumInl iha ihl
    | rInr _ => cases hs; cases ihs with | rInr iha => exact .rCaseSumInr iha ihb
    | _ => exact .rCaseSumCong ihs ihl ihb
  | rCaseSumInl _ _ iha ihl => exact RFullParRed.rSubst0 iha ihl
  | rCaseSumInr _ _ iha ihb => exact RFullParRed.rSubst0 iha ihb
  | rIndBoxCong _ _ ihst ihs => exact .rIndBoxBeta ihst ihs
  | @rIndBoxBeta P _ _ _ _ _ _ ihst ihv =>
    exact .rAppCong ihst
      (RFullParRed.rLiftAllPoly P (.rLam (.rIndBoxCong (RFullParRed.rRename (· + 1) ihst) (.rVar 0))) ihv)
  | rUnfoldNuCong _ _ ihc ihs => exact .rUnfoldNuCong ihc ihs
  | @rOutNuCong P t _ ht iht =>
    cases t with
    | rUnfoldNu P' c s =>
      cases ht with
      | rUnfoldNuCong _ _ =>
        by_cases hP : P = P'
        · subst hP
          simp only [rCompleteDevFull, ite_true]
          cases iht with
          | rUnfoldNuCong ihc ihs => exact .rOutNuBeta ihc ihs
        · simp only [rCompleteDevFull, hP, ite_false]
          exact .rOutNuCong iht
    | _ => exact .rOutNuCong iht
  | @rOutNuBeta P c c' s s' _ _ ihc ihs =>
    simp only [rCompleteDevFull, ite_true]
    exact RFullParRed.rMapPoly P
      (.rLam (.rUnfoldNuCong (RFullParRed.rRename (· + 1) ihc) (.rVar 0)))
      (.rAppCong ihc ihs)
  | rIndIBoxCong _ _ ihst ihs => exact .rIndIBoxBeta ihst ihs
  | @rIndIBoxBeta D _ _ _ _ _ _ ihst ihv =>
    exact .rAppCong ihst
      (RFullParRed.rLiftAllIPoly D (.rLam (.rIndIBoxCong (RFullParRed.rRename (· + 1) ihst) (.rVar 0))) ihv)
  | rRet _ ih => exact .rRet ih
  | @rBindCong m _ _ _ hm _ ihm ihk =>
    cases m with
    | rRet _ => cases hm; cases ihm with | rRet ihv => exact .rBindRet ihv ihk
    | _ => exact .rBindCong ihm ihk
  | rBindRet _ _ ihv ihk => exact RFullParRed.rSubst0 ihv ihk
  | rFixCong _ ih => exact .rFixBeta ih
  | rFixBeta _ ih => exact RFullParRed.rSubst0 (.rFixCong ih) ih

theorem rFullParRed_diamond {r r₁ r₂ : RTerm} (h₁ : RFullParRed r r₁) (h₂ : RFullParRed r r₂) :
    ∃ u, RFullParRed r₁ u ∧ RFullParRed r₂ u :=
  ⟨rCompleteDevFull r, rFullParRed_triangle h₁, rFullParRed_triangle h₂⟩

/-- Multi-step full parallel reduction on `RTerm`. -/
inductive RFullParSteps : RTerm → RTerm → Prop where
  | refl (r : RTerm) : RFullParSteps r r
  | step {r₁ r₂ r₃ : RTerm} : RFullParRed r₁ r₂ → RFullParSteps r₂ r₃ → RFullParSteps r₁ r₃

theorem RFullParSteps.single {r₁ r₂ : RTerm} (h : RFullParRed r₁ r₂) : RFullParSteps r₁ r₂ :=
  .step h (.refl r₂)

theorem RFullParSteps.trans {r₁ r₂ r₃ : RTerm}
    (h₁ : RFullParSteps r₁ r₂) (h₂ : RFullParSteps r₂ r₃) : RFullParSteps r₁ r₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hp _ ih => exact .step hp (ih h₂)

theorem rFullParRed_strip {r r₁ r₂ : RTerm}
    (h₁ : RFullParRed r r₁) (h₂ : RFullParSteps r r₂) :
    ∃ u, RFullParSteps r₁ u ∧ RFullParRed r₂ u := by
  induction h₂ generalizing r₁ with
  | refl _ => exact ⟨r₁, .refl r₁, h₁⟩
  | step hp _ ih =>
    obtain ⟨w, hw₁, hw₂⟩ := rFullParRed_diamond h₁ hp
    obtain ⟨u, hu₁, hu₂⟩ := ih hw₂
    exact ⟨u, .step hw₁ hu₁, hu₂⟩

theorem rFullParSteps_confluence {r r₁ r₂ : RTerm}
    (h₁ : RFullParSteps r r₁) (h₂ : RFullParSteps r r₂) :
    ∃ u, RFullParSteps r₁ u ∧ RFullParSteps r₂ u := by
  induction h₁ generalizing r₂ with
  | refl _ => exact ⟨r₂, h₂, .refl r₂⟩
  | step hp _ ih =>
    obtain ⟨w, hw₁, hw₂⟩ := rFullParRed_strip hp h₂
    obtain ⟨u, hu₁, hu₂⟩ := ih hw₁
    exact ⟨u, hu₁, .step hw₂ hu₂⟩

/-- Full untyped conversion (`RFullConv`) generated by `RFullParRed`. -/
inductive RFullConv : RTerm → RTerm → Prop where
  | refl (r : RTerm) : RFullConv r r
  | par {r₁ r₂ : RTerm} : RFullParRed r₁ r₂ → RFullConv r₁ r₂
  | symm {r₁ r₂ : RTerm} : RFullConv r₁ r₂ → RFullConv r₂ r₁
  | trans {r₁ r₂ r₃ : RTerm} : RFullConv r₁ r₂ → RFullConv r₂ r₃ → RFullConv r₁ r₃

theorem rFullParSteps_to_rFullConv {r₁ r₂ : RTerm} (h : RFullParSteps r₁ r₂) :
    RFullConv r₁ r₂ := by
  induction h with
  | refl r => exact .refl r
  | step hp _ ih => exact .trans (.par hp) ih

/-- **Church–Rosser Confluence of Full Runtime Conversion (`rFullConv_confluence`)**. -/
theorem rFullConv_confluence {r₁ r₂ : RTerm} (h : RFullConv r₁ r₂) :
    ∃ u, RFullParSteps r₁ u ∧ RFullParSteps r₂ u := by
  induction h with
  | refl r => exact ⟨r, .refl r, .refl r⟩
  | par hp => exact ⟨_, .step hp (.refl _), .refl _⟩
  | symm _ ih => obtain ⟨u, h₁, h₂⟩ := ih; exact ⟨u, h₂, h₁⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨u₁, ha₁, ha₂⟩ := ih₁
    obtain ⟨u₂, hb₁, hb₂⟩ := ih₂
    obtain ⟨w, hw₁, hw₂⟩ := rFullParSteps_confluence ha₂ hb₁
    exact ⟨w, ha₁.trans hw₁, hb₂.trans hw₂⟩

theorem RFullConv.map {f : RTerm → RTerm}
    (hf : ∀ {x y}, RFullParRed x y → RFullParRed (f x) (f y))
    {a b : RTerm} (hc : RFullConv a b) : RFullConv (f a) (f b) := by
  induction hc with
  | refl _ => exact .refl _
  | par hp => exact .par (hf hp)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-! ## Embeddings Between `RParRed` / `RStep` and `RFullParRed` -/

theorem rParRed_to_rFullParRed {r₁ r₂ : RTerm} (h : RParRed r₁ r₂) : RFullParRed r₁ r₂ := by
  induction h with
  | rVar i => exact .rVar i
  | rUnit => exact .rUnit
  | rLetUnitCong _ _ ihu ihb => exact .rLetUnitCong ihu ihb
  | rLetUnitBeta _ ihb => exact .rLetUnitBeta ihb
  | rLam _ ih => exact .rLam ih
  | rAppCong _ _ ihf iha => exact .rAppCong ihf iha
  | rAppBeta _ _ ihb iha => exact .rAppBeta ihb iha
  | rPair _ _ iha ihb => exact .rPair iha ihb
  | rLetPairCong _ _ ihs ihb => exact .rLetPairCong ihs ihb
  | rLetPairBeta _ _ _ iha ihb ihbody => exact .rLetPairBeta iha ihb ihbody
  | rLetCong _ _ ihs ihb => exact .rLetCong ihs ihb
  | rLetBeta _ _ ihs ihb => exact .rLetBeta ihs ihb
  | rInl _ ih => exact .rInl ih
  | rInr _ ih => exact .rInr ih
  | rCaseSumCong _ _ _ ihs ihl ihb => exact .rCaseSumCong ihs ihl ihb
  | rCaseSumInl _ _ iha ihl => exact .rCaseSumInl iha ihl
  | rCaseSumInr _ _ iha ihb => exact .rCaseSumInr iha ihb
  | rIndBoxCong _ _ ihst ihs => exact .rIndBoxCong ihst ihs
  | rUnfoldNuCong _ _ ihc ihs => exact .rUnfoldNuCong ihc ihs
  | rOutNuCong _ iht => exact .rOutNuCong iht
  | rOutNuBeta _ _ ihc ihs => exact .rOutNuBeta ihc ihs
  | rIndIBoxCong _ _ ihst ihs => exact .rIndIBoxCong ihst ihs
  | rRet _ ih => exact .rRet ih
  | rBindCong _ _ ihm ihk => exact .rBindCong ihm ihk
  | rBindRet _ _ ihv ihk => exact .rBindRet ihv ihk
  | rFixCong _ ih => exact .rFixCong ih

theorem rParSteps_to_rFullParSteps {r₁ r₂ : RTerm} (h : RParSteps r₁ r₂) : RFullParSteps r₁ r₂ := by
  induction h with
  | refl r => exact .refl r
  | step hp _ ih => exact .step (rParRed_to_rFullParRed hp) ih

theorem rConv_to_rFullConv {r₁ r₂ : RTerm} (h : RConv r₁ r₂) : RFullConv r₁ r₂ := by
  induction h with
  | refl r => exact .refl r
  | par hp => exact .par (rParRed_to_rFullParRed hp)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem rStep_to_rFullParRed {r₁ r₂ : RTerm} (h : RStep r₁ r₂) : RFullParRed r₁ r₂ := by
  induction h with
  | appFun _ ih => exact .rAppCong ih (.refl _)
  | appBeta => exact .rAppBeta (.refl _) (.refl _)
  | letUnitScrut _ ih => exact .rLetUnitCong ih (.refl _)
  | letUnitBeta => exact .rLetUnitBeta (.refl _)
  | letPairScrut _ ih => exact .rLetPairCong ih (.refl _)
  | letPairBeta => exact .rLetPairBeta (.refl _) (.refl _) (.refl _)
  | letScrut _ ih => exact .rLetCong ih (.refl _)
  | letBeta => exact .rLetBeta (.refl _) (.refl _)
  | caseSumScrut _ ih => exact .rCaseSumCong ih (.refl _) (.refl _)
  | caseSumInl => exact .rCaseSumInl (.refl _) (.refl _)
  | caseSumInr => exact .rCaseSumInr (.refl _) (.refl _)
  | indBoxScrut _ ih => exact .rIndBoxCong (.refl _) ih
  | indBoxBeta => exact .rIndBoxBeta (.refl _) (.refl _)
  | outNuScrut _ ih => exact .rOutNuCong ih
  | outNuBeta => exact .rOutNuBeta (.refl _) (.refl _)
  | indIBoxScrut _ ih => exact .rIndIBoxCong (.refl _) ih
  | indIBoxBeta => exact .rIndIBoxBeta (.refl _) (.refl _)
  | retCong _ ih => exact .rRet ih
  | bindLeft _ ih => exact .rBindCong ih (.refl _)
  | bindRet => exact .rBindRet (.refl _) (.refl _)
  | fixUnfold => exact .rFixBeta (.refl _)

theorem rSteps_to_rFullParSteps {r₁ r₂ : RTerm} (h : RSteps r₁ r₂) : RFullParSteps r₁ r₂ := by
  induction h with
  | refl r => exact .refl r
  | step hs _ ih => exact .step (rStep_to_rFullParRed hs) ih

/-! ## Canonical Value Rigidity Under `RFullParSteps` -/

theorem rFullParRed_rNat_inv : ∀ (n : Nat) {u : RTerm}, RFullParRed (rNat n) u → u = rNat n
  | 0, _, h => by
    cases h with
    | rInl h' => cases h'; rfl
  | n + 1, _, h => by
    cases h with
    | rInr h' => exact congrArg RTerm.rInr (rFullParRed_rNat_inv n h')

theorem rFullParSteps_rNat_inv (n : Nat) {u : RTerm} (h : RFullParSteps (rNat n) u) :
    u = rNat n := by
  have aux : ∀ {r u : RTerm}, RFullParSteps r u → r = rNat n → u = rNat n := by
    intro r u hs heq
    induction hs with
    | refl _ => exact heq
    | step hp _ ih =>
      subst heq
      exact ih (rFullParRed_rNat_inv n hp)
  exact aux h rfl

theorem rFullParRed_rRet_rNat_inv (n : Nat) {u : RTerm} (h : RFullParRed (.rRet (rNat n)) u) :
    u = .rRet (rNat n) := by
  cases h with
  | rRet h' => exact congrArg RTerm.rRet (rFullParRed_rNat_inv n h')

theorem rFullParSteps_rRet_rNat_inv (n : Nat) {u : RTerm} (h : RFullParSteps (.rRet (rNat n)) u) :
    u = .rRet (rNat n) := by
  have aux : ∀ {r u : RTerm}, RFullParSteps r u → r = .rRet (rNat n) → u = .rRet (rNat n) := by
    intro r u hs heq
    induction hs with
    | refl _ => exact heq
    | step hp _ ih =>
      subst heq
      exact ih (rFullParRed_rRet_rNat_inv n hp)
  exact aux h rfl

/-! ## Erasure Simulation & Confluent Erasure Soundness -/

/-- Well-typed Kopylov–Stump dependent intersection introductions erase convertibly (`RConv`)
to their self-fiber witness `p`. -/
theorem erase_isectIntro_rConv_erase_fiber {σ : Mode} {Γ : Ctx} {γ : Usage} {A B w p T : Term}
    (ht : HasQTypeM σ Γ γ (.isectIntro A B w p) T) :
    RConv (erase (.isectIntro A B w p)) (erase p) := by
  obtain ⟨_, _, _, _, _, _, _, _, her, _⟩ := isectIntro_typing_invM ht
  exact her

private theorem rSubst0_unit_rRename2 (r : RTerm) :
    rPsubst (rLiftSub (rConsSub .rUnit rVarSub)) (rRename (· + 2) r) = rRename (· + 1) r := by
  rw [rPsubst_rename, rRename_eq_rPsubst]
  rfl

/-- **Single-Step Erasure Simulation (`erase_step_simulation`)**:
Every operational step on a runtime-typed `λ_GDS` term is simulated up to `RFullConv`
(in `0` or `1` `RFullParRed` steps on all constructors, and via pure `RConv` on `isectFiberBeta`). -/
theorem erase_step_simulation {Γ : Ctx} {γ : Usage} {t t' A : Term}
    (ht : HasQType Γ γ t A) (hstep : Step t t') :
    RFullConv (erase t) (erase t') := by
  dsimp only [HasQType] at ht
  generalize hm : Mode.one = m at ht
  induction ht generalizing t' with
  | var | univ | pi | lam | sigma | pair
  | eqTy | refl | emptyTy | unitTy | star | sumTy | inl | inr
  | box | roll | nuBox | unfoldNu | ibox | iroll | isect | isectIntro
  | compTy => cases hstep
  | subUsage _ _ ih => exact ih hstep rfl
  | subType _ _ _ ih _ => exact ih hstep hm
  | @app _ _ _ _ q _ _ f a hf _ ihf _ =>
    subst hm
    cases hstep with
    | appFun hfs =>
      cases q with
      | zero => simp only [erase]; exact ihf hfs rfl
      | one | omega => exact RFullConv.map (fun h => .rAppCong h (.refl _)) (ihf hfs rfl)
    | @appBeta _ _ body _ =>
      cases q with
      | zero =>
        obtain ⟨_, _, _, _, _, _, _, hbody, _⟩ := lam_typing_inv hf
        have hunused := erase_unused_of_zero_grade hbody 0 rfl
        simp only [erase]
        rw [erase_subst0, rSubst0_unused hunused .rUnit (erase a)]
        exact .refl _
      | one | omega =>
        simp only [erase]; rw [erase_subst0]
        exact .par (.rAppBeta (.refl _) (.refl _))
  | @letPair _ _ _ _ q _ _ _ _ _ body _ _ _ _ _ _ _ _ hbody _ _ _ ihs _ =>
    subst hm
    cases hstep with
    | letPairScrut hss =>
      cases q with
      | zero => exact RFullConv.map (fun h => .rLetCong h (.refl _)) (ihs hss rfl)
      | one | omega => exact RFullConv.map (fun h => .rLetPairCong h (.refl _)) (ihs hss rfl)
    | @letPairBeta _ _ _ _ _ a b _ =>
      cases q with
      | zero =>
        simp only [Mode.toGrade, Grade.one_mul, Grade.mul_zero] at hbody
        have hunused1 := erase_unused_of_zero_grade hbody 1 rfl
        simp only [erase]
        rw [erase_subst2, ← rSubst2_unused_fst hunused1 .rUnit (erase a) (erase b),
          ← rSubst0_rDropFst (erase b) (erase body)]
        exact .par (.rLetBeta (.refl _) (.refl _))
      | one | omega =>
        simp only [erase]; rw [erase_subst2]
        exact .par (.rLetPairBeta (.refl _) (.refl _) (.refl _))
  | eqElim _ _ _ _ _ _ _ _ _ _ _ _ =>
    subst hm
    cases hstep with
    | eqElimScrut _ => exact .refl _
    | eqElimBeta => exact .refl _
  | absurd _ _ _ ihe =>
    subst hm
    cases hstep with
    | absurdScrut hes => simp only [erase]; exact ihe hes rfl
  | unitElim _ _ _ _ ihu _ =>
    subst hm
    cases hstep with
    | unitElimScrut hus => exact RFullConv.map (fun h => .rLetUnitCong h (.refl _)) (ihu hus rfl)
    | unitElimBeta => exact .par (.rLetUnitBeta (.refl _))
  | caseSum _ _ _ _ _ _ _ _ _ _ ihs _ _ =>
    subst hm
    cases hstep with
    | caseSumScrut hss =>
      exact RFullConv.map (fun h => .rCaseSumCong h (.refl _) (.refl _)) (ihs hss rfl)
    | caseSumInl =>
      simp only [erase]; rw [erase_subst0]; exact .par (.rCaseSumInl (.refl _) (.refl _))
    | caseSumInr =>
      simp only [erase]; rw [erase_subst0]; exact .par (.rCaseSumInr (.refl _) (.refl _))
  | indBox _ _ _ _ _ _ _ _ ihs =>
    subst hm
    cases hstep with
    | indBoxScrut hss => exact RFullConv.map (fun h => .rIndBoxCong (.refl _) h) (ihs hss rfl)
    | indBoxBeta =>
      simp only [erase, erase_liftAllPoly, erase_rename]
      exact .par (.rIndBoxBeta (.refl _) (.refl _))
  | outNu _ _ _ iht =>
    subst hm
    cases hstep with
    | outNuScrut hts => exact RFullConv.map (fun h => .rOutNuCong h) (iht hts rfl)
    | outNuBeta =>
      simp only [erase, erase_mapPoly, erase_rename]
      exact .par (.rOutNuBeta (.refl _) (.refl _))
  | indIBox _ _ _ _ _ _ _ _ _ _ _ ihs =>
    subst hm
    cases hstep with
    | indIBoxScrut hss => exact RFullConv.map (fun h => .rIndIBoxCong (.refl _) h) (ihs hss rfl)
    | indIBoxBeta =>
      simp only [erase, erase_liftAllIPoly, erase_rename, rSubst0, rPsubst, rSubst0_unit_rRename2]
      exact .par (.rIndIBoxBeta (.refl _) (.refl _))
  | isectBase _ ihm =>
    subst hm
    cases hstep with
    | isectBaseCong hms => simp only [erase]; exact ihm hms rfl
    | isectBaseBeta => exact .refl _
  | @isectFiber _ _ _ _ _ m hm_ty ihm =>
    subst hm
    cases hstep with
    | isectFiberCong hms => simp only [erase]; exact ihm hms rfl
    | @isectFiberBeta A₀ B₀ w _ =>
      change RFullConv (erase (.isectIntro A₀ B₀ w t')) (erase t')
      exact rConv_to_rFullConv (erase_isectIntro_rConv_erase_fiber hm_ty)
  | ret _ _ _ ihe =>
    subst hm
    cases hstep with
    | retCong hes => exact RFullConv.map (fun h => .rRet h) (ihe hes rfl)
  | bindComp _ _ _ _ _ _ _ ihm _ =>
    subst hm
    cases hstep with
    | bindLeft hms => exact RFullConv.map (fun h => .rBindCong h (.refl _)) (ihm hms rfl)
    | bindRet =>
      simp only [erase]; rw [erase_subst0]; exact .par (.rBindRet (.refl _) (.refl _))
  | fixComp _ _ _ _ _ =>
    subst hm
    cases hstep with
    | fixUnfold =>
      simp only [erase]; rw [erase_subst0]; exact .par (.rFixBeta (.refl _))

/-- **Multi-Step Erasure Simulation (`erase_simulation`)**. -/
theorem erase_simulation {Γ : Ctx} {γ : Usage} {t t' A : Term}
    (ht : HasQType Γ γ t A) (hsteps : Steps t t') :
    RFullConv (erase t) (erase t') := by
  induction hsteps with
  | refl _ => exact .refl _
  | step hs _ ih =>
    exact .trans (erase_step_simulation ht hs) (ih (subject_reduction ht hs))

/-- **Erasure Soundness for Pure `Nat` Programs (`erasure_soundness`)**:
By Church–Rosser confluence of `RFullParRed` and rigidity of `rNat n`, any well-typed
program evaluating to `natLit n` erases to a runtime term reducing via `RFullParSteps`
directly to `rNat n`. -/
theorem erasure_soundness {Γ : Ctx} {γ : Usage} {t : Term} {n : Nat}
    (ht : HasQType Γ γ t natTy) (hsteps : Steps t (natLit n)) :
    RFullParSteps (erase t) (rNat n) := by
  have hsim := erase_simulation ht hsteps
  rw [erase_natLit n] at hsim
  obtain ⟨u, h₁, h₂⟩ := rFullConv_confluence hsim
  exact (rFullParSteps_rNat_inv n h₂) ▸ h₁

/-- **Erasure Soundness for Partial `Comp Nat` Computations (`erasure_soundness_comp`)**. -/
theorem erasure_soundness_comp {Γ : Ctx} {γ : Usage} {t : Term} {n : Nat}
    (ht : HasQType Γ γ t (.comp natTy)) (hsteps : Steps t (.ret (natLit n))) :
    RFullParSteps (erase t) (.rRet (rNat n)) := by
  have hsim := erase_simulation ht hsteps
  simp only [erase, erase_natLit] at hsim
  obtain ⟨u, h₁, h₂⟩ := rFullConv_confluence hsim
  exact (rFullParSteps_rRet_rNat_inv n h₂) ▸ h₁

/-! ## Concrete Closed Witnesses Exercising Polymorphism & Erasure -/

/-- Closed polymorphic linear identity `polyId = λ (X :^0 U₀). λ (x :^1 X). x` applied
to `natTy` and `natLit 7`, erasing directly to `(λ x. x) (rNat 7)` and evaluating to `rNat 7`. -/
def polyIdAppSeven : Term :=
  let polyId := Term.lam .zero (.univ 0) (.lam .one (.var 0) (.var 0))
  .app .one (.app .zero polyId natTy) (natLit 7)

theorem polyIdAppSeven_erases_without_type_abstraction :
    erase polyIdAppSeven = .rApp (.rLam (.rVar 0)) (rNat 7) := rfl

theorem polyIdAppSeven_typed_and_simulated :
    HasQType [] [] polyIdAppSeven natTy ∧
    Steps polyIdAppSeven (natLit 7) ∧
    RFullParSteps (erase polyIdAppSeven) (rNat 7) := by
  have hU0 : HasZeroType [] (.univ 0) (.univ 1) := HasQTypeM.univ 0
  have hX : HasZeroType [.univ 0] (.var 0) (.univ 0) :=
    HasQTypeM.var (σ := .zero) (Γ := [.univ 0]) (i := 0) (A₀ := .univ 0) rfl (HasQTypeM.univ 0)
  have hX2 : HasZeroType [.var 0, .univ 0] (.var 1) (.univ 0) :=
    HasQTypeM.var (σ := .zero) (Γ := [.var 0, .univ 0]) (i := 1) (A₀ := .univ 0) rfl (HasQTypeM.univ 0)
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
  have hNat0 : HasZeroType [] natTy (.univ 0) := HasQTypeM.natTy_wf
  have happ0 : HasQType [] []
      (.app .zero (.lam .zero (.univ 0) (.lam .one (.var 0) (.var 0))) natTy)
      (.pi .one natTy natTy) :=
    HasQTypeM.app hpoly hNat0
  have h7 : HasQType [] [] (natLit 7) natTy := HasQTypeM.natLit_typed 7
  have hfull : HasQType [] [] polyIdAppSeven natTy :=
    HasQTypeM.app happ0 h7
  have hsteps : Steps polyIdAppSeven (natLit 7) :=
    Steps.step (Step.appFun Step.appBeta)
      (Steps.step Step.appBeta (Steps.refl _))
  exact ⟨hfull, hsteps, erasure_soundness hfull hsteps⟩

/-- Closed `0`-graded existential package `(natTy :^0 U₀, (refl 7 :^0 Eq natTy 7 7, 7))` unpacked
via `letPair .zero`, demonstrating completely unboxed `0`-graded `Σ` erasure (`0` `.rPair`
allocations) and single-step `.rLet` simulation. -/
def zeroSigmaPkg : Term :=
  .pair .zero (.univ 0) (.var 0) natTy (natLit 7)

def zeroSigmaUnpack : Term :=
  .letPair .zero .one natTy
    (.pair .zero (.eqTy natTy (natLit 7) (natLit 7)) natTy (.refl (natLit 7)) (natLit 7))
    (.var 0)

/-- **Unboxed `0`-Graded `Σ` Erasure (`zero_sigma_unboxed_erasure`)**. -/
theorem zero_sigma_unboxed_erasure :
    (∀ (A B a b : Term), erase (.pair .zero A B a b) = erase b) ∧
    HasQType [] [] zeroSigmaPkg (.sigma .zero (.univ 0) (.var 0)) ∧
    erase zeroSigmaPkg = rNat 7 ∧
    HasQType [] [] zeroSigmaUnpack natTy ∧
    erase zeroSigmaUnpack = .rLet (rNat 7) (.rVar 0) ∧
    Steps zeroSigmaUnpack (natLit 7) ∧
    RFullParSteps (erase zeroSigmaUnpack) (rNat 7) := by
  have h7 : HasQType [] [] (natLit 7) natTy := HasQTypeM.natLit_typed 7
  have hX : HasZeroType [.univ 0] (.var 0) (.univ 0) :=
    HasQTypeM.var (σ := .zero) (Γ := [.univ 0]) (i := 0) (A₀ := .univ 0) rfl (HasQTypeM.univ 0)
  have hpkg : HasQType [] [] zeroSigmaPkg (.sigma .zero (.univ 0) (.var 0)) :=
    HasQTypeM.pair (σ := .one) (q := .zero) (HasQTypeM.univ 0) hX HasQTypeM.natTy_wf h7
  have hEqWf : HasZeroType [] (.eqTy natTy (natLit 7) (natLit 7)) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.natTy_wf (demote_to_zero h7) (demote_to_zero h7)
  have hEqPair : HasQType [] []
      (.pair .zero (.eqTy natTy (natLit 7) (natLit 7)) natTy (.refl (natLit 7)) (natLit 7))
      (.sigma .zero (.eqTy natTy (natLit 7) (natLit 7)) natTy) :=
    HasQTypeM.pair (σ := .one) (q := .zero) hEqWf HasQTypeM.natTy_wf
      (HasQTypeM.refl HasQTypeM.natTy_wf (demote_to_zero h7)) h7
  have hv0 : HasQType [natTy, .eqTy natTy (natLit 7) (natLit 7)] [.one, .zero] (.var 0) natTy :=
    HasQTypeM.var (σ := .one) (Γ := [natTy, .eqTy natTy (natLit 7) (natLit 7)])
      (i := 0) (A₀ := natTy) rfl HasQTypeM.natTy_wf
  have hunpack : HasQType [] [] zeroSigmaUnpack natTy :=
    HasQTypeM.letPair (σ := .one) (q := .zero) (r := .one) (by decide)
      hEqWf HasQTypeM.natTy_wf HasQTypeM.natTy_wf hEqPair hv0
  have hsteps : Steps zeroSigmaUnpack (natLit 7) :=
    Steps.single Step.letPairBeta
  exact ⟨fun _ _ _ _ => rfl, hpkg, rfl, hunpack, rfl, hsteps, erasure_soundness hunpack hsteps⟩

/-! ## Open-Context Erased-`Ω` Obstruction (Sharpness of `RConv` Decidability Boundary) -/

/-- Well-formed open context `[p :^0 Eq U₀ boolTy (boolTy →_ω boolTy)]`. -/
def badEqCtx : Ctx := [.eqTy (.univ 0) boolTy (.pi .omega boolTy boolTy)]

/-- Self-application `ω_lam := λ (x :^ω boolTy). (eqElim U₀ (var 0) x boolTy (boolTy →_ω boolTy) p) x`. -/
def omegaLam : Term :=
  .lam .omega boolTy
    (.app .omega
      (.eqElim (.univ 0) (.var 0) (.var 0) boolTy (.pi .omega boolTy boolTy) (.var 1))
      (.var 0))

/-- Symmetrized proof `p⁻¹ : Eq U₀ (boolTy →_ω boolTy) boolTy` via `eqElim` on `p`. -/
def pSym : Term :=
  .eqElim (.univ 0) (.eqTy (.univ 0) (.var 0) boolTy) (.refl boolTy)
    boolTy (.pi .omega boolTy boolTy) (.var 0)

/-- Well-typed open term `ω_term := (λ x. (cast x) x) (cast⁻¹ (λ x. (cast x) x)) : boolTy`
whose `ParRed` reduction terminates in 1 step (stuck at `eqElim`), yet whose erasure is `Ω`. -/
def omegaTerm : Term :=
  .app .omega omegaLam
    (.eqElim (.univ 0) (.var 0) omegaLam (.pi .omega boolTy boolTy) boolTy pSym)

/-- Untyped divergent combinator `Ω := (λ x. x x) (λ x. x x)`. -/
def rOmega : RTerm :=
  .rApp (.rLam (.rApp (.rVar 0) (.rVar 0))) (.rLam (.rApp (.rVar 0) (.rVar 0)))

theorem erase_omegaTerm_eq_rOmega : erase omegaTerm = rOmega := rfl

theorem rOmega_loops : RStep rOmega rOmega := RStep.appBeta

theorem rOmega_loops_par : RParRed rOmega rOmega :=
  RParRed.rAppBeta (.refl _) (.refl _)

/-- **Open-Context Erased-`Ω` Sharpness Theorem (`omegaTerm_wellTyped`)**:
Even without `fixComp`, an open context with a neutral type equality `Eq U₀ Bool (Bool →_ω Bool)`
types a `ParRed`-normalizing term whose erasure is literally `Ω`, demonstrating why open
`RConv` decidability for `isectIntro` is inherently restricted to `RParRed`-normalizing erasures
(in particular, all closed well-typed pure terms). -/
theorem omegaTerm_wellTyped : HasQType badEqCtx [.zero] omegaTerm boolTy := by
  have hBool : ∀ Γ, HasZeroType Γ boolTy (.univ 0) := fun _ => HasQTypeM.boolTy_wf
  have hArr : ∀ Γ, HasZeroType Γ (.pi .omega boolTy boolTy) (.univ 0) :=
    fun Γ => HasQTypeM.pi (hBool Γ) (hBool _)
  have hEqWf : ∀ Γ, HasZeroType Γ (.eqTy (.univ 0) boolTy (.pi .omega boolTy boolTy)) (.univ 1) :=
    fun Γ => HasQTypeM.eqTy (HasQTypeM.univ 0) (hBool Γ) (hArr Γ)
  have hp0 : HasZeroType badEqCtx (.var 0) (.eqTy (.univ 0) boolTy (.pi .omega boolTy boolTy)) :=
    HasQTypeM.var (σ := .zero) (Γ := badEqCtx) (i := 0)
      (A₀ := .eqTy (.univ 0) boolTy (.pi .omega boolTy boolTy)) rfl (hEqWf badEqCtx)
  have hC_id : ∀ Γ, HasZeroType (.univ 0 :: Γ) (.var 0) (.univ 0) := fun Γ =>
    HasQTypeM.var (σ := .zero) (Γ := .univ 0 :: Γ) (i := 0) (A₀ := .univ 0) rfl (HasQTypeM.univ 0)
  have hlam : HasQType badEqCtx [.zero] omegaLam (.pi .omega boolTy boolTy) := by
    let Γ₁ := boolTy :: badEqCtx
    have hp1 : HasZeroType Γ₁ (.var 1) (.eqTy (.univ 0) boolTy (.pi .omega boolTy boolTy)) :=
      HasQTypeM.var (σ := .zero) (Γ := Γ₁) (i := 1)
        (A₀ := .eqTy (.univ 0) boolTy (.pi .omega boolTy boolTy)) rfl (hEqWf Γ₁)
    have hx : HasQType Γ₁ [.one, .zero] (.var 0) boolTy :=
      HasQTypeM.var (σ := .one) (Γ := Γ₁) (i := 0) (A₀ := boolTy) rfl (hBool Γ₁)
    have hcast : HasQType Γ₁ [.one, .zero]
        (.eqElim (.univ 0) (.var 0) (.var 0) boolTy (.pi .omega boolTy boolTy) (.var 1))
        (.pi .omega boolTy boolTy) :=
      HasQTypeM.eqElim (HasQTypeM.univ 0) (hC_id Γ₁) hx (hBool Γ₁) (hArr Γ₁) hp1
    have happ := HasQTypeM.app (σ := .one) (q := .omega) hcast hx
    exact HasQTypeM.lam (hBool badEqCtx) (hBool Γ₁) happ
  have hpSym : HasZeroType badEqCtx pSym (.eqTy (.univ 0) (.pi .omega boolTy boolTy) boolTy) := by
    have hCsym : HasZeroType (.univ 0 :: badEqCtx) (.eqTy (.univ 0) (.var 0) boolTy) (.univ 1) :=
      HasQTypeM.eqTy (HasQTypeM.univ 0) (hC_id badEqCtx) (hBool _)
    exact HasQTypeM.eqElim (HasQTypeM.univ 0) hCsym
      (HasQTypeM.refl (HasQTypeM.univ 0) (hBool badEqCtx))
      (hBool badEqCtx) (hArr badEqCtx) hp0
  have harg : HasQType badEqCtx [.zero]
      (.eqElim (.univ 0) (.var 0) omegaLam (.pi .omega boolTy boolTy) boolTy pSym) boolTy :=
    HasQTypeM.eqElim (HasQTypeM.univ 0) (hC_id badEqCtx) hlam (hArr badEqCtx) (hBool badEqCtx) hpSym
  exact HasQTypeM.app (σ := .one) (q := .omega) hlam harg

end DisplayedSelf.Core
