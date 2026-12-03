/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm
import DisplayedSelf.Core.CheckerComplete

/-!
# Checker completeness over open normalization

Discharges `NormHyps` from `OpenNorm.open_normalization` and `OpenNorm.head_normalization`, so the
completeness theorems of `CheckerComplete` hold without normalization hypotheses.
-/

namespace DisplayedSelf.Core.CheckerComplete

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.Checker

/-- A valid type that parallel-reduces to a canonical type former reaches that head by weak-head
reduction. -/
def HeadNormalization : Prop :=
  ∀ {Γ : Ctx} {T H : Term} {l : Nat} {tag : TypeHeadTag},
    WfCtx Γ → HasZeroType Γ T (.univ l) → ParSteps T H → typeHead? H = some tag →
    ∃ n, typeHead? (pureRunSteps n T) = some tag

theorem headNormalization : HeadNormalization :=
  fun hΓ hT hs hH => OpenNorm.head_normalization hΓ hT hs hH

/-- The normalization hypotheses of the completeness theorems hold. -/
theorem normHyps : NormHyps :=
  NormHyps.ofInterface (isNf := OpenNorm.isNf)
    (fun h s => OpenNorm.parSteps_eq_of_isNf h s)
    (fun hΓ ht => OpenNorm.open_normalization hΓ ht) headNormalization

theorem inferTypeM_complete' {σ : Mode} {Γ : Ctx} {γ : Usage}
    {t A : Term} (hΓ : WfCtx Γ) (ht : HasQTypeM σ Γ γ t A) (hrn : RNormalizingIsect t)
    (hmode : ModeOk t false) (hctx : CtxOk Γ) :
    ∃ fuel convFuel γ_min T_min,
      inferTypeM fuel convFuel σ Γ t = some (γ_min, T_min) ∧ SubUsageM σ γ_min γ ∧
      SubType T_min A :=
  inferTypeM_complete normHyps hΓ ht hrn hmode hctx

theorem checkQType_complete' {Γ : Ctx} {γ : Usage} {t A : Term}
    (hΓ : WfCtx Γ) (ht : HasQType Γ γ t A) (hrn : RNormalizingIsect t)
    (hmode : ModeOk t true) (hctx : CtxOk Γ)
    (hA : RNormalizingIsect A ∧ ModeOk A false) :
    ∃ fuel convFuel, checkQType fuel convFuel Γ γ t A = true :=
  checkQType_complete normHyps hΓ ht hrn hmode hctx hA

/-- `CtxOk` from the decidable syntactic condition on every context entry. -/
theorem ctxOk_of_syntactic {Γ : Ctx} (h : ∀ B, B ∈ Γ → syntacticIsect B = true ∧ ModeOk B false) :
    CtxOk Γ :=
  fun B hB => ⟨rNormalizingIsect_of_syntacticIsect B (h B hB).1, (h B hB).2⟩

/-- Completeness of `inferTypeM` with the decidable side condition `syntacticIsect`, which holds by
`rfl`/`decide` on every `isectIntro`-free term. -/
theorem inferTypeM_complete_syntactic {σ : Mode} {Γ : Ctx} {γ : Usage}
    {t A : Term} (hΓ : WfCtx Γ) (ht : HasQTypeM σ Γ γ t A) (hrn : syntacticIsect t = true)
    (hmode : ModeOk t false)
    (hctx : ∀ B, B ∈ Γ → syntacticIsect B = true ∧ ModeOk B false) :
    ∃ fuel convFuel γ_min T_min,
      inferTypeM fuel convFuel σ Γ t = some (γ_min, T_min) ∧ SubUsageM σ γ_min γ ∧
      SubType T_min A :=
  inferTypeM_complete' hΓ ht (rNormalizingIsect_of_syntacticIsect t hrn) hmode (ctxOk_of_syntactic hctx)

theorem checkQType_complete_syntactic {Γ : Ctx} {γ : Usage} {t A : Term}
    (hΓ : WfCtx Γ) (ht : HasQType Γ γ t A) (hrn : syntacticIsect t = true)
    (hmode : ModeOk t true)
    (hctx : ∀ B, B ∈ Γ → syntacticIsect B = true ∧ ModeOk B false)
    (hA : syntacticIsect A = true ∧ ModeOk A false) :
    ∃ fuel convFuel, checkQType fuel convFuel Γ γ t A = true :=
  checkQType_complete' hΓ ht (rNormalizingIsect_of_syntacticIsect t hrn) hmode
    (ctxOk_of_syntactic hctx) ⟨rNormalizingIsect_of_syntacticIsect A hA.1, hA.2⟩

end DisplayedSelf.Core.CheckerComplete
