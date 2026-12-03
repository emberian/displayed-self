/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.EvalCheck
import DisplayedSelf.Core.Checker

/-!
# Erased `Ω` Obstruction for Relaxed `isectIntro`

In the open context `[p :^0 Eq U₀ Bool (Bool →_ω Bool)]` the well-typed term `omegaTerm` is a
`ParRed`-normal form, yet it erases literally to the untyped divergent combinator
`Ω = (λ x. x x) (λ x. x x)`. Hence an unconstrained `RConv (erase w) (erase p)` premise in
`isectIntro` is undecidable in arbitrary open contexts, which is why the checker's completeness
theorems carry the `RNormalizingIsect` side condition. Section 4 shows the condition is needed even
for closed terms, using the sharper `D₃ = (λ x. x x x)(λ x. x x x)`.
-/

namespace DisplayedSelf.Core.OpenErasure

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

/-! ## 3. Erased `Ω` Obstruction in an Open Context with `Eq U₀ Bool (Bool →_ω Bool)` -/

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
whose `ParRed` reduction terminates in 1 step (stuck at `eqElim`), yet whose `erase` is `Ω`! -/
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

theorem omegaTerm_wellTyped : HasQType badEqCtx [.zero] omegaTerm boolTy := by
  have hBool : ∀ Γ, HasZeroType Γ boolTy (.univ 0) := fun _ => HasQTypeM.boolTy_wf
  have hArr : ∀ Γ, HasZeroType Γ (.pi .omega boolTy boolTy) (.univ 0) :=
    fun Γ => HasQTypeM.pi (hBool Γ) (hBool _)
  have hEqWf : ∀ Γ, HasZeroType Γ (.eqTy (.univ 0) boolTy (.pi .omega boolTy boolTy)) (.univ 1) :=
    fun Γ => HasQTypeM.eqTy (HasQTypeM.univ 0) (hBool Γ) (hArr Γ)
  have hp0 : HasZeroType badEqCtx (.var 0) (.eqTy (.univ 0) boolTy (.pi .omega boolTy boolTy)) :=
    HasZeroType.varAt rfl rfl (hEqWf badEqCtx)
  have hC_id : ∀ Γ, HasZeroType (.univ 0 :: Γ) (.var 0) (.univ 0) :=
    fun Γ => HasZeroType.varAt rfl rfl (HasQTypeM.univ 0)
  have hlam : HasQType badEqCtx [.zero] omegaLam (.pi .omega boolTy boolTy) := by
    let Γ₁ := boolTy :: badEqCtx
    have hp1 : HasZeroType Γ₁ (.var 1) (.eqTy (.univ 0) boolTy (.pi .omega boolTy boolTy)) :=
      HasZeroType.varAt rfl rfl (hEqWf Γ₁)
    have hx : HasQType Γ₁ [.one, .zero] (.var 0) boolTy :=
      HasQType.varAt rfl rfl (hBool Γ₁)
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

/-! ## 4. Closed Sharpness: `(λ x. x x x)(λ x. x x x)`

`rOmega` is a fixed point of one parallel step, so the erased conversion check on it terminates.
`rD3` is not: every complete development appends one more copy of `L = λ x. x x x`, so the iterates
never repeat and `rConvCheck` is `false` at every fuel, although `RConv` holds in one step. A closed,
well-typed `isectIntro` whose two erased components are `rD3` and its development is therefore
rejected by the checker at every fuel. -/

/-- `L := λ x. x x x`. -/
def rL : RTerm := .rLam (.rApp (.rApp (.rVar 0) (.rVar 0)) (.rVar 0))

/-- `D₃ := L L`. -/
def rD3 : RTerm := .rApp rL rL

theorem rCompleteDev_rL : rCompleteDev rL = rL := rfl

theorem rCompleteDev_rD3 : rCompleteDev rD3 = .rApp rD3 rL := rfl

theorem rD3_step : RParRed rD3 (.rApp rD3 rL) := RParRed.rAppBeta (.refl _) (.refl _)

theorem rConv_rD3 : RConv rD3 (.rApp rD3 rL) := RConv.par rD3_step

/-- Application depth, counting `rApp` nodes along both spines. -/
def rAppSize : RTerm → Nat
  | .rApp f a => rAppSize f + rAppSize a + 1
  | _ => 0

theorem rAppSize_ne (X : RTerm) : X ≠ .rApp X rL := by
  intro h
  have h1 := congrArg rAppSize h
  have h2 : rAppSize rL = 0 := rfl
  simp only [rAppSize] at h1
  omega

private theorem rCdIter_succ_eq (k : Nat) : ∀ r, rCdIter (k + 1) r = rCompleteDev (rCdIter k r) := by
  induction k with
  | zero => intro r; rfl
  | succ k ih => intro r; exact ih (rCompleteDev r)

private theorem rCompleteDev_app_rL (Y : RTerm) (hY : ∀ b, Y ≠ .rLam b) :
    rCompleteDev (.rApp Y rL) = .rApp (rCompleteDev Y) rL := by
  cases Y with
  | rLam b => exact absurd rfl (hY b)
  | _ => rfl

private theorem rCdIter_rD3_aux : ∀ n : Nat,
    rCdIter (n + 1) rD3 = .rApp (rCdIter n rD3) rL ∧ ∃ f a, rCdIter n rD3 = .rApp f a
  | 0 => ⟨rfl, _, _, rfl⟩
  | n + 1 => by
      obtain ⟨ih, f, a, hfa⟩ := rCdIter_rD3_aux n
      have hX : rCdIter (n + 2) rD3 = .rApp (rCdIter (n + 1) rD3) rL := by
        have hY : ∀ b, rCdIter n rD3 ≠ .rLam b := by
          rw [hfa]; intro b h; cases h
        calc rCdIter (n + 2) rD3 = rCompleteDev (rCdIter (n + 1) rD3) := rCdIter_succ_eq (n + 1) _
          _ = rCompleteDev (.rApp (rCdIter n rD3) rL) := by rw [ih]
          _ = .rApp (rCompleteDev (rCdIter n rD3)) rL := rCompleteDev_app_rL _ hY
          _ = .rApp (rCdIter (n + 1) rD3) rL := by rw [rCdIter_succ_eq n]
      exact ⟨hX, _, _, ih⟩

/-- The iterates of complete development on `D₃` are left-nested applications of `L`: each one
appends a further copy. -/
theorem rCdIter_rD3_succ (n : Nat) : rCdIter (n + 1) rD3 = .rApp (rCdIter n rD3) rL :=
  (rCdIter_rD3_aux n).1

/-- **`rConvCheck` rejects `D₃ ~ D₃ L` at every fuel**, although the two are one `RParRed` step
apart (`rConv_rD3`). The check is therefore incomplete on its own, and weak normalization of the
compared erasures (`RWNorm`) cannot be dropped. -/
theorem rConvCheck_rD3_false_all_fuel (c : Nat) : Checker.rConvCheck c rD3 (.rApp rD3 rL) = false := by
  have e : rCdIter c (.rApp rD3 rL) = rCdIter (c + 1) rD3 := by
    rw [← rCompleteDev_rD3]; rfl
  unfold Checker.rConvCheck
  rw [e, rCdIter_rD3_succ c]
  exact decide_eq_false (rAppSize_ne _)

/-- The equality hypothesis `Eq U₀ Bool (Bool →_ω Bool)` of `badEqCtx`. -/
def d3Eq : Term := .eqTy (.univ 0) boolTy (.pi .omega boolTy boolTy)

/-- Cast `Bool ⇝ Bool →_ω Bool` along the hypothesis `var k`; erases to the cast term. -/
def castUp (k : Nat) (t : Term) : Term :=
  .eqElim (.univ 0) (.var 0) t boolTy (.pi .omega boolTy boolTy) (.var k)

/-- `λ (x :^ω Bool). (cast ((cast x) x)) x` in context `[p : d3Eq]`; erases to `L = λ x. x x x`. -/
def d3Lam : Term :=
  .lam .omega boolTy
    (.app .omega (castUp 1 (.app .omega (castUp 1 (.var 0)) (.var 0))) (.var 0))

/-- `Bool`-typed term erasing to `L`, via the symmetrized hypothesis. -/
def d3Arg : Term :=
  .eqElim (.univ 0) (.var 0) d3Lam (.pi .omega boolTy boolTy) boolTy pSym

/-- `Bool`-typed term erasing to `D₃ = L L`. -/
def d3Term : Term := .app .omega d3Lam d3Arg

/-- `Bool`-typed term erasing to `(L L) L`, the complete development of `D₃`. -/
def d3Dev : Term :=
  .app .omega (castUp 0 (.app .omega (castUp 0 d3Arg) d3Arg)) d3Arg

theorem erase_d3Term : erase d3Term = rD3 := rfl

theorem erase_d3Dev : erase d3Dev = .rApp (.rApp rL rL) rL := rfl

/-- The closed term `λ (p :^0 d3Eq). isectIntro (_ : Bool) . Bool [d3Term | d3Dev]`. -/
def closedD3Isect : Term :=
  .lam .zero d3Eq (.isectIntro boolTy boolTy d3Term d3Dev)

theorem closedD3Isect_typed :
    HasQType [] [] closedD3Isect (.pi .zero d3Eq (.isect boolTy boolTy)) := by
  have hBool : ∀ Γ, HasZeroType Γ boolTy (.univ 0) := fun _ => HasQTypeM.boolTy_wf
  have hArr : ∀ Γ, HasZeroType Γ (.pi .omega boolTy boolTy) (.univ 0) :=
    fun Γ => HasQTypeM.pi (hBool Γ) (hBool _)
  have hEqWf : ∀ Γ, HasZeroType Γ d3Eq (.univ 1) :=
    fun Γ => HasQTypeM.eqTy (HasQTypeM.univ 0) (hBool Γ) (hArr Γ)
  have hC_id : ∀ Γ, HasZeroType (.univ 0 :: Γ) (.var 0) (.univ 0) :=
    fun Γ => HasZeroType.varAt rfl rfl (HasQTypeM.univ 0)
  let Γ₀ : Ctx := [d3Eq]
  have hp0 : HasZeroType Γ₀ (.var 0) d3Eq := HasZeroType.varAt rfl rfl (hEqWf Γ₀)
  -- cast of a `Bool` term to `Bool →_ω Bool`
  have hUp : ∀ {Γ : Ctx} {γ : Usage} {k : Nat} {t : Term},
      HasZeroType Γ (.var k) d3Eq → HasQType Γ γ t boolTy →
      HasQType Γ γ (castUp k t) (.pi .omega boolTy boolTy) :=
    fun hp ht => HasQTypeM.eqElim (HasQTypeM.univ 0) (hC_id _) ht (hBool _) (hArr _) hp
  have hlam : HasQType Γ₀ [.zero] d3Lam (.pi .omega boolTy boolTy) := by
    let Γ₁ := boolTy :: Γ₀
    have hp1 : HasZeroType Γ₁ (.var 1) d3Eq := HasZeroType.varAt rfl rfl (hEqWf Γ₁)
    have hx : HasQType Γ₁ [.one, .zero] (.var 0) boolTy := HasQType.varAt rfl rfl (hBool Γ₁)
    have h1 := HasQTypeM.app (σ := .one) (q := .omega) (hUp hp1 hx) hx
    have h2 := HasQTypeM.app (σ := .one) (q := .omega) (hUp hp1 h1) hx
    exact HasQTypeM.lam (hBool Γ₀) (hBool Γ₁) h2
  have hSym : HasZeroType Γ₀ pSym (.eqTy (.univ 0) (.pi .omega boolTy boolTy) boolTy) := by
    have hCsym : HasZeroType (.univ 0 :: Γ₀) (.eqTy (.univ 0) (.var 0) boolTy) (.univ 1) :=
      HasQTypeM.eqTy (HasQTypeM.univ 0) (hC_id Γ₀) (hBool _)
    exact HasQTypeM.eqElim (HasQTypeM.univ 0) hCsym
      (HasQTypeM.refl (HasQTypeM.univ 0) (hBool Γ₀)) (hBool Γ₀) (hArr Γ₀) hp0
  have hArg : HasQType Γ₀ [.zero] d3Arg boolTy :=
    HasQTypeM.eqElim (HasQTypeM.univ 0) (hC_id Γ₀) hlam (hArr Γ₀) (hBool Γ₀) hSym
  have hw : HasQType Γ₀ [.zero] d3Term boolTy :=
    HasQTypeM.app (σ := .one) (q := .omega) hlam hArg
  have hp : HasQType Γ₀ [.zero] d3Dev boolTy := by
    have h1 := HasQTypeM.app (σ := .one) (q := .omega) (hUp hp0 hArg) hArg
    exact HasQTypeM.app (σ := .one) (q := .omega) (hUp hp0 h1) hArg
  have hiso : HasQType Γ₀ [.zero] (.isectIntro boolTy boolTy d3Term d3Dev) (.isect boolTy boolTy) := by
    refine HasQTypeM.isectIntro (hBool Γ₀) (hBool _) hw hp ?_
    rw [erase_d3Term, erase_d3Dev]
    exact (rConv_rD3 : RConv rD3 (.rApp rD3 rL))
  exact HasQTypeM.lam (hEqWf []) (HasQTypeM.isect (hBool [d3Eq]) (hBool _)) hiso

open DisplayedSelf.Core.Checker in
private theorem infer_isectIntro_none (convFuel : Nat) (σ : Mode) (Γ : Ctx) (A B w p : Term)
    (h : rConvCheck convFuel (erase w) (erase p) = false) :
    ∀ fuel, (checkerAt fuel convFuel).infer σ Γ (.isectIntro A B w p) = none
  | 0 => rfl
  | f + 1 => by simp [checkerAt, inferStep, h]

open DisplayedSelf.Core.Checker in
private theorem infer_lam_none (convFuel : Nat) (σ : Mode) (Γ : Ctx) (q : Grade) (A body : Term)
    (hbody : ∀ fuel Γ', (checkerAt fuel convFuel).infer σ Γ' body = none) :
    ∀ fuel, (checkerAt fuel convFuel).infer σ Γ (.lam q A body) = none
  | 0 => rfl
  | f + 1 => by
      simp only [checkerAt, inferStep]
      split
      · rw [hbody f]
      · rfl

open DisplayedSelf.Core.Checker in
/-- **`RNormalizingIsect` is indispensable, even on closed terms.** The closed pure term
`closedD3Isect` is typable (`HasQType [] []`), yet `inferTypeM` returns `none` at every fuel, because
the erased conversion check on its `isectIntro` components `D₃` and `(L L) L` never succeeds. -/
theorem closed_isectIntro_completeness_fails :
    HasQType [] [] closedD3Isect (.pi .zero d3Eq (.isect boolTy boolTy)) ∧
    ∀ fuel convFuel, inferTypeM fuel convFuel .one [] closedD3Isect = none := by
  refine ⟨closedD3Isect_typed, fun fuel convFuel => ?_⟩
  have hc : rConvCheck convFuel (erase d3Term) (erase d3Dev) = false := by
    rw [erase_d3Term, erase_d3Dev]
    exact rConvCheck_rD3_false_all_fuel convFuel
  have hbody := infer_isectIntro_none convFuel .one [] boolTy boolTy d3Term d3Dev hc
  simp only [inferTypeM]
  split
  · exact infer_lam_none convFuel .one [] .zero d3Eq _ (fun fuel Γ' => infer_isectIntro_none convFuel .one Γ' boolTy boolTy d3Term d3Dev hc fuel) fuel
  · rfl

end DisplayedSelf.Core.OpenErasure
