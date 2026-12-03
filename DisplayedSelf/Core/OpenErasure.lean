/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.EvalCheck

/-!
# Erased `Ω` Obstruction for Relaxed `isectIntro`

In the open context `[p :^0 Eq U₀ Bool (Bool →_ω Bool)]` the well-typed term `omegaTerm` is a
`ParRed`-normal form, yet it erases literally to the untyped divergent combinator
`Ω = (λ x. x x) (λ x. x x)`. Hence an unconstrained `RConv (erase w) (erase p)` premise in
`isectIntro` is undecidable in arbitrary open contexts, which is why the checker's completeness
theorems carry the `RNormalizingIsect` side condition.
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

end DisplayedSelf.Core.OpenErasure
