/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.FundOut
import DisplayedSelf.Core.Checker

/-!
# Fundamental lemma of the open Kripke logical relation, and open normalization
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.Checker (WfCtx)

/-- Every typing derivation is semantic: under every semantic environment, the instantiated term
belongs to the interpretation of the instantiated type. -/
theorem fundamental {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (h : HasQTypeM σ Γ γ t A) : Fund Γ t A := by
  induction h with
  | var hlk _ _ => exact fund_var hlk
  | univ l => exact fund_univ _ l
  | pi _ _ ihA ihB => exact fund_pi ihA ihB
  | lam _ _ _ ihA ihB ihb => exact fund_lam ihA ihB ihb
  | app _ _ ihf iha => exact fund_app ihf iha
  | sigma _ _ ihA ihB => exact fund_sigma ihA ihB
  | pair _ _ _ _ ihA ihB iha ihb => exact fund_pair ihA ihB iha ihb
  | letPair _ _ _ _ _ _ ihA ihB ihC ihs ihb => exact fund_letPair ihA ihB ihC ihs ihb
  | eqTy _ _ _ ihA ihx ihy => exact fund_eqTy ihA ihx ihy
  | refl _ _ ihA ihx => exact fund_refl ihA ihx
  | eqElim _ _ _ _ _ _ ihA ihC ihr ihx ihy ihp => exact fund_eqElim ihA ihC ihr ihx ihy ihp
  | emptyTy => exact fund_empty _
  | absurd _ _ ihA ihe => exact fund_absurd ihA ihe
  | unitTy => exact fund_unitTy _
  | star => exact fund_star _
  | unitElim _ _ _ ihC ihu ihb => exact fund_unitElim ihC ihu ihb
  | sumTy _ _ ihA ihB => exact fund_sumTy ihA ihB
  | inl _ _ _ ihA ihB iha => exact fund_inl ihA ihB iha
  | inr _ _ _ ihA ihB ihb => exact fund_inr ihA ihB ihb
  | caseSum _ _ _ _ _ _ _ ihA ihB ihC ihs ihl ihr => exact fund_caseSum ihA ihB ihC ihs ihl ihr
  | box _ ihPa => exact fund_box ihPa
  | roll _ _ ihPa iharg => exact fund_roll ihPa iharg
  | indBox _ _ _ _ _ ihPa ihM ihst ihs => exact fund_indBox ihPa ihM ihst ihs
  | nuBox _ ihPa => exact fund_nuBox ihPa
  | unfoldNu _ _ _ _ _ ihPa ihS ihc ihs => exact fund_unfoldNu ihPa ihS ihc ihs
  | outNu _ _ ihPa iht => exact fund_outNu ihPa iht
  | ibox _ _ _ ihPa ihidx => exact fund_ibox ihPa ihidx
  | iroll hwf _ _ _ ihPa ihidx iharg => exact fund_iroll hwf ihPa ihidx iharg
  | indIBox _ hwf _ _ _ _ _ ihPa ihM ihst ihidx ihs => exact fund_indIBox hwf ihPa ihM ihst ihidx ihs
  | isect _ _ ihA ihB => exact fund_isect ihA ihB
  | isectIntro _ _ _ _ _ ihA ihB ihw ihp => exact fund_isectIntro ihA ihB ihw ihp
  | isectBase _ ihm => exact fund_isectBase ihm
  | isectFiber _ ihm => exact fund_isectFiber ihm
  | compTy _ ihA => exact fund_comp ihA
  | ret _ _ ihA ihe => exact fund_ret ihA ihe
  | bindComp _ _ _ _ _ ihA ihB ihm ihk => exact fund_bindComp ihA ihB ihm ihk
  | fixComp _ _ _ ihA ihb => exact fund_fixComp ihA ihb
  | subUsage _ _ ih => exact ih
  | subType _ _ hsub ih ihB => exact fund_subType ih ihB hsub

/-- The identity substitution is a semantic environment for every well-formed context. -/
theorem kSemEnv_id {Γ : Ctx} (hΓ : WfCtx Γ) : KSemEnv Γ varSub := by
  induction hΓ with
  | nil => exact kSemEnv_nil _
  | cons _ hA ih =>
    obtain ⟨Q, hQ⟩ := ih_ty (fundamental hA) ih
    have h := kSemEnv_lift ih ⟨_, hQ⟩
    rwa [liftSub_varSub] at h

/-- **Open normalization**: every well-typed term, in every well-formed context, is weakly
normalizing under parallel reduction. -/
theorem open_normalization {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (hΓ : WfCtx Γ) (ht : HasQTypeM σ Γ γ t A) : WN t := by
  obtain ⟨_, c⟩ := fundamental ht varSub (kSemEnv_id hΓ)
  have hw := c.wn
  rwa [psubst_varSub] at hw

/-- The `ParRed`-normal form of a well-typed term. -/
def normalizeWellTyped {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (hΓ : WfCtx Γ) (ht : HasQTypeM σ Γ γ t A) :
    { nf : Term // ParSteps t nf ∧ isNf nf = true } :=
  normalizeOfWN (open_normalization hΓ ht)

/-- Definitional conversion of well-typed terms is decidable, without choice. -/
def decidable_conv_wellTyped {σ₁ σ₂ : Mode} {Γ : Ctx} {γ₁ γ₂ : Usage} {t₁ t₂ A₁ A₂ : Term}
    (hΓ : WfCtx Γ) (ht₁ : HasQTypeM σ₁ Γ γ₁ t₁ A₁) (ht₂ : HasQTypeM σ₂ Γ γ₂ t₂ A₂) :
    Decidable (Conv t₁ t₂) :=
  decidableConvOfWN (open_normalization hΓ ht₁) (open_normalization hΓ ht₂)

end DisplayedSelf.Core.OpenNorm
