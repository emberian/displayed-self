/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Preservation

/-!
# Runtime Erasure & Simulation Soundness (`DisplayedSelf.Core.Erasure`)

This module mechanizes untyped runtime operational semantics (`RStep`, `RSteps`), zero-grade
variable absence (`erase_unused_of_zero_grade`), single-step and multi-step erasure simulation
(`erase_step_simulation`, `erase_simulation`), and end-to-end erasure soundness for pure `Nat`
programs and partial `Comp Nat` computations (`erasure_soundness`, `erasure_soundness_comp`).

Notably, `0`-graded β-redexes, `eqElim` steps, `roll` wrappers, and Kopylov–Stump dependent
intersection projections (`isectBase`, `isectFiber`) all erase with **zero** runtime step or
allocation overhead (`RSteps.refl`), while `0`-graded `Σ` pairs erase completely unboxed
(`erase (.pair .zero _ _ _ b) = erase b`) with `letPair .zero` lowering to a plain single-binder
`.rLet` without allocating any heap pair cell.
-/

namespace DisplayedSelf.Core

open DisplayedSelf.Core.Grades
open DisplayedSelf.Functorial.Dilemma (PolyDesc)

/-! ## Untyped Runtime Small-Step Semantics (`RStep`, `RSteps`) -/

/-- Non-deterministic small-step operational semantics of erased runtime terms `RTerm`
(`letBeta` and `indBoxBeta` fire on arbitrary scrutinees once `0`-graded pairs and `roll` wrappers
erase away, matching simulation of source `Step`). -/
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
  | indBoxScrut {P : PolyDesc} {step s s' : RTerm} :
      RStep s s' → RStep (.rIndBox P step s) (.rIndBox P step s')
  | indBoxBeta {P : PolyDesc} {step v : RTerm} :
      RStep (.rIndBox P step v)
        (.rApp step (rLiftAllPoly P (.rLam (.rIndBox P (rRename (· + 1) step) (.rVar 0))) v))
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
  | box | isect _ _ | compTy _ =>
    intro _ _; rfl
  | cumul _ ih => exact ih hm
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
  | roll _ iha => subst hm; intro i hi; exact iha rfl i hi
  | @indBox _ _ γ_s γ_n _ _ _ _ _ hlen_s _ _ hs _ ihst ihs =>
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
  | conv _ _ _ ih _ => intro i hi; exact ih hm i hi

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

/-! ## Multi-Step `RSteps` Congruences & Simulation Soundness -/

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

theorem RSteps.indBoxScrut {P : PolyDesc} {step s s' : RTerm} (h : RSteps s s') :
    RSteps (.rIndBox P step s) (.rIndBox P step s') := by
  induction h with
  | refl _ => exact RSteps.refl _
  | step hs _ ih => exact RSteps.step (RStep.indBoxScrut hs) ih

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

/-- Well-typed Kopylov–Stump dependent intersection introductions erase identically to both
their base witness `w` and self-fiber witness `p` (`erase (.isectIntro A B w p) = erase p`). -/
theorem erase_isectIntro_eq_erase_fiber {σ : Mode} {Γ : Ctx} {γ : Usage} {A B w p T : Term}
    (ht : HasQTypeM σ Γ γ (.isectIntro A B w p) T) :
    erase (.isectIntro A B w p) = erase p := by
  obtain ⟨_, _, _, _, _, _, _, _, her, _⟩ := isectIntro_typing_invM ht
  exact her

/-- **Single-Step Erasure Simulation (`erase_step_simulation`)**:
Every operational step on a runtime-typed `λ_GDS` term is simulated in zero or one
runtime `RTerm` steps (`0` steps on `0`-graded β-redexes, `eqElim`, and `isectBase`/`isectFiber`
projections; `1` step on runtime β/ι/catamorphism/monadic/`fixComp` redexes). -/
theorem erase_step_simulation {Γ : Ctx} {γ : Usage} {t t' A : Term}
    (ht : HasQType Γ γ t A) (hstep : Step t t') :
    RSteps (erase t) (erase t') := by
  dsimp only [HasQType] at ht
  generalize hm : Mode.one = m at ht
  induction ht generalizing t' with
  | var | univ | pi | lam | sigma | pair
  | eqTy | refl | emptyTy | unitTy | star | sumTy | inl | inr | box | roll | isect | isectIntro
  | compTy => cases hstep
  | cumul _ ih => exact ih hstep hm
  | subUsage _ _ ih => exact ih hstep rfl
  | conv _ _ _ ih _ => exact ih hstep hm
  | @app _ _ _ _ q _ _ f a hf _ ihf _ =>
    subst hm
    cases hstep with
    | appFun hfs =>
      cases q with
      | zero => simp only [erase]; exact ihf hfs rfl
      | one | omega => exact RSteps.appFun (ihf hfs rfl)
    | @appBeta _ _ body _ =>
      cases q with
      | zero =>
        obtain ⟨_, _, _, _, _, _, _, hbody, _⟩ := lam_typing_inv hf
        have hunused := erase_unused_of_zero_grade hbody 0 rfl
        simp only [erase]
        rw [erase_subst0, rSubst0_unused hunused .rUnit (erase a)]
        exact RSteps.refl _
      | one | omega =>
        simp only [erase]; rw [erase_subst0]
        exact RSteps.single RStep.appBeta
  | @letPair _ _ _ _ q _ _ _ _ _ body _ _ _ _ _ _ _ _ hbody _ _ _ ihs _ =>
    subst hm
    cases hstep with
    | letPairScrut hss =>
      cases q with
      | zero => exact RSteps.letScrut (ihs hss rfl)
      | one | omega => exact RSteps.letPairScrut (ihs hss rfl)
    | @letPairBeta _ _ _ _ _ a b _ =>
      cases q with
      | zero =>
        simp only [Mode.toGrade, Grade.one_mul, Grade.mul_zero] at hbody
        have hunused1 := erase_unused_of_zero_grade hbody 1 rfl
        simp only [erase]
        rw [erase_subst2, ← rSubst2_unused_fst hunused1 .rUnit (erase a) (erase b),
          ← rSubst0_rDropFst (erase b) (erase body)]
        exact RSteps.single RStep.letBeta
      | one | omega =>
        simp only [erase]; rw [erase_subst2]
        exact RSteps.single RStep.letPairBeta
  | eqElim _ _ _ _ _ _ _ _ _ _ _ _ =>
    subst hm
    cases hstep with
    | eqElimScrut _ => exact RSteps.refl _
    | eqElimBeta => exact RSteps.refl _
  | absurd _ _ _ ihe =>
    subst hm
    cases hstep with
    | absurdScrut hes => simp only [erase]; exact ihe hes rfl
  | unitElim _ _ _ _ ihu _ =>
    subst hm
    cases hstep with
    | unitElimScrut hus => exact RSteps.letUnitScrut (ihu hus rfl)
    | unitElimBeta => exact RSteps.single RStep.letUnitBeta
  | caseSum _ _ _ _ _ _ _ _ _ _ ihs _ _ =>
    subst hm
    cases hstep with
    | caseSumScrut hss => exact RSteps.caseSumScrut (ihs hss rfl)
    | caseSumInl =>
      simp only [erase]; rw [erase_subst0]; exact RSteps.single RStep.caseSumInl
    | caseSumInr =>
      simp only [erase]; rw [erase_subst0]; exact RSteps.single RStep.caseSumInr
  | indBox _ _ _ _ _ _ ihs =>
    subst hm
    cases hstep with
    | indBoxScrut hss => exact RSteps.indBoxScrut (ihs hss rfl)
    | indBoxBeta =>
      simp only [erase, erase_liftAllPoly, erase_rename]
      exact RSteps.single RStep.indBoxBeta
  | isectBase _ ihm =>
    subst hm
    cases hstep with
    | isectBaseCong hms => simp only [erase]; exact ihm hms rfl
    | isectBaseBeta => exact RSteps.refl _
  | @isectFiber _ _ _ _ _ m hm_ty ihm =>
    subst hm
    cases hstep with
    | isectFiberCong hms => simp only [erase]; exact ihm hms rfl
    | @isectFiberBeta A₀ B₀ w _ =>
      change RSteps (erase (.isectIntro A₀ B₀ w t')) (erase t')
      rw [erase_isectIntro_eq_erase_fiber hm_ty]
      exact RSteps.refl _
  | ret _ _ _ ihe =>
    subst hm
    cases hstep with
    | retCong hes => exact RSteps.retCong (ihe hes rfl)
  | bindComp _ _ _ _ _ _ _ ihm _ =>
    subst hm
    cases hstep with
    | bindLeft hms => exact RSteps.bindLeft (ihm hms rfl)
    | bindRet =>
      simp only [erase]; rw [erase_subst0]; exact RSteps.single RStep.bindRet
  | fixComp _ _ _ _ _ =>
    subst hm
    cases hstep with
    | fixUnfold =>
      simp only [erase]; rw [erase_subst0]; exact RSteps.single RStep.fixUnfold

/-- **Multi-Step Erasure Simulation (`erase_simulation`)**. -/
theorem erase_simulation {Γ : Ctx} {γ : Usage} {t t' A : Term}
    (ht : HasQType Γ γ t A) (hsteps : Steps t t') :
    RSteps (erase t) (erase t') := by
  induction hsteps with
  | refl _ => exact RSteps.refl _
  | step hs _ ih =>
    exact RSteps.trans (erase_step_simulation ht hs) (ih (subject_reduction ht hs))

/-- **Erasure Soundness for Pure `Nat` Programs (`erasure_soundness`)**. -/
theorem erasure_soundness {Γ : Ctx} {γ : Usage} {t : Term} {n : Nat}
    (ht : HasQType Γ γ t natTy) (hsteps : Steps t (natLit n)) :
    RSteps (erase t) (rNat n) := by
  rw [← erase_natLit n]
  exact erase_simulation ht hsteps

/-- **Erasure Soundness for Partial `Comp Nat` Computations (`erasure_soundness_comp`)**. -/
theorem erasure_soundness_comp {Γ : Ctx} {γ : Usage} {t : Term} {n : Nat}
    (ht : HasQType Γ γ t (.comp natTy)) (hsteps : Steps t (.ret (natLit n))) :
    RSteps (erase t) (.rRet (rNat n)) := by
  simpa only [erase, erase_natLit] using erase_simulation ht hsteps

/-! ## Concrete Closed Witness Exercising Polymorphism & Erasure -/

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
    RSteps (erase polyIdAppSeven) (rNat 7) := by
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

/-- **Unboxed `0`-Graded `Σ` Erasure (`zero_sigma_unboxed_erasure`)**:
1. Every `0`-graded pair erases directly to its second component (`erase (.pair .zero A B a b) = erase b`),
   incurring zero runtime pair allocation.
2. `zeroSigmaPkg : Σ (X :^0 U₀), X` is well-typed and erases directly to `rNat 7`.
3. `zeroSigmaUnpack : natTy` unpacks a `0`-graded proof-bearing `Σ` without allocating any `.rPair`,
   erasing to `.rLet (rNat 7) (.rVar 0)` and simulating to `rNat 7` in one `RStep.letBeta`. -/
theorem zero_sigma_unboxed_erasure :
    (∀ (A B a b : Term), erase (.pair .zero A B a b) = erase b) ∧
    HasQType [] [] zeroSigmaPkg (.sigma .zero (.univ 0) (.var 0)) ∧
    erase zeroSigmaPkg = rNat 7 ∧
    HasQType [] [] zeroSigmaUnpack natTy ∧
    erase zeroSigmaUnpack = .rLet (rNat 7) (.rVar 0) ∧
    Steps zeroSigmaUnpack (natLit 7) ∧
    RSteps (erase zeroSigmaUnpack) (rNat 7) := by
  have h7 : HasQType [] [] (natLit 7) natTy := HasQTypeM.natLit_typed 7
  have hX : HasZeroType [.univ 0] (.var 0) (.univ 0) :=
    HasQTypeM.var (σ := .zero) (Γ := [.univ 0]) (i := 0) (A₀ := .univ 0) rfl (HasQTypeM.univ 0)
  have hpkg : HasQType [] [] zeroSigmaPkg (.sigma .zero (.univ 0) (.var 0)) := by
    have hp := HasQTypeM.pair (σ := .one) (q := .zero) (HasQTypeM.univ 0) hX HasQTypeM.natTy_wf h7
    exact hp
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
  have hunpack : HasQType [] [] zeroSigmaUnpack natTy := by
    have hl := HasQTypeM.letPair (σ := .one) (q := .zero) (r := .one) (by decide)
      hEqWf HasQTypeM.natTy_wf HasQTypeM.natTy_wf hEqPair hv0
    exact hl
  have hsteps : Steps zeroSigmaUnpack (natLit 7) :=
    Steps.single Step.letPairBeta
  exact ⟨fun _ _ _ _ => rfl, hpkg, rfl, hunpack, rfl, hsteps, erasure_soundness hunpack hsteps⟩

end DisplayedSelf.Core
