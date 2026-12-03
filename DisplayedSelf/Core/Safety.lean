/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Consistency

/-!
# Progress, observation and computational effects

Progress and preservation apply in both typing modes. The logical relation supplies
finite pure evaluations for closed data. The computation results describe where
fixed-point unfolding can occur and which observations survive arbitrary substitutions.
-/

namespace DisplayedSelf.Core.Safety

open Grades Consistency
open DisplayedSelf.Functorial.Dilemma (PolyDesc)
open DisplayedSelf.Functorial.Desc (Mu)
open FunctorialBox (reifyMu reifyMu_typed)

/-- Operational values. Evaluation continues under a return until its payload is a value. -/
def IsValue : Term → Prop
  | .univ _ | .pi .. | .lam .. | .sigma .. | .pair .. | .eqTy .. | .refl _
  | .empty | .unitTy | .star | .sumTy .. | .inl .. | .inr .. | .box ..
  | .roll .. | .nuBox .. | .unfoldNu .. | .ibox .. | .iroll .. | .isect .. | .isectIntro .. | .comp _ => True
  | .ret e => IsValue e
  | _ => False

theorem value_no_step {t : Term} (hv : IsValue t) (t' : Term) : ¬ Step t t' := by
  intro hs
  induction hs <;> first | exact False.elim hv | solve_by_elim

/-- Introduction forms indexed by the head constructor of their type. Annotations may
have changed by conversion, while grades and polynomial descriptions are preserved. -/
def CanonicalForm : TypeHeadTag → Term → Prop
  | .univ _, v => ∃ h, typeHead? v = some h
  | .pi q, v => ∃ A b, v = .lam q A b
  | .sigma q, v => ∃ A B a b, v = .pair q A B a b
  | .eqTy, v => ∃ z, v = .refl z
  | .empty, _ => False
  | .unitTy, v => v = .star
  | .sumTy, v => (∃ A B a, v = .inl A B a) ∨ (∃ A B b, v = .inr A B b)
  | .box P, v => ∃ Pb a, v = .roll P Pb a
  | .nuBox P, v => ∃ Pb S c s, v = .unfoldNu P Pb S c s
  | .ibox I D, v => ∃ Pb i a, v = .iroll I D Pb i a
  | .isect, v => ∃ A B w p, v = .isectIntro A B w p
  | .comp, v => ∃ w, v = .ret w ∧ IsValue w

private theorem canonical_of_conv {σ Γ γ v T} (ht : HasQTypeM σ Γ γ v T)
    (hv : IsValue v) {U h} (hc : SubType T U) (hh : typeHead? U = some h) :
    CanonicalForm h v := by
  induction ht generalizing U h with
  | subUsage _ _ ih => exact ih hv hc hh
  | subType _ _ hsub ih _ => exact ih hv (SubType.trans hsub hc) hh
  | _ =>
    first
    | exact False.elim hv
    | rcases subType_typeHead_compat hc rfl hh with rfl | ⟨_, _, h1, rfl, _⟩ <;>
      first
      | (exfalso; cases h1; done)
      | exact ⟨_, rfl⟩
      | exact ⟨_, _, rfl⟩
      | exact ⟨_, _, _, rfl⟩
      | exact ⟨_, _, _, _, rfl⟩
      | exact Or.inl ⟨_, _, _, rfl⟩
      | exact Or.inr ⟨_, _, _, rfl⟩
      | exact ⟨_, rfl, hv⟩
      | rfl

theorem closed_canonical_values {σ γ v T h} (hv : IsValue v)
    (ht : HasQTypeM σ [] γ v T) (hh : typeHead? T = some h) : CanonicalForm h v :=
  canonical_of_conv ht hv (SubType.refl _) hh

/-- Both typing modes progress in the empty context, including erased equality proofs. -/
theorem progress {σ γ t A} (ht : HasQTypeM σ [] γ t A) :
    IsValue t ∨ ∃ u, Step t u := by
  generalize hΓ : ([] : Ctx) = Γ at ht
  induction ht with
  | var hlk _ => subst_vars; cases hlk
  | app hf _ ih _ =>
    subst_vars
    rcases ih rfl with hv | ⟨_, hs⟩
    · obtain ⟨_, _, rfl⟩ := closed_canonical_values hv hf rfl
      exact .inr ⟨_, .appBeta⟩
    · exact .inr ⟨_, .appFun hs⟩
  | letPair _ _ _ _ hs _ _ _ _ ih _ =>
    subst_vars
    rcases ih rfl with hv | ⟨_, h⟩
    · obtain ⟨_, _, _, _, rfl⟩ := closed_canonical_values hv hs rfl
      exact .inr ⟨_, .letPairBeta⟩
    · exact .inr ⟨_, .letPairScrut h⟩
  | eqElim _ _ _ _ _ hp _ _ _ _ _ ih =>
    subst_vars
    rcases ih rfl with hv | ⟨_, h⟩
    · obtain ⟨_, rfl⟩ := closed_canonical_values hv hp rfl
      exact .inr ⟨_, .eqElimBeta⟩
    · exact .inr ⟨_, .eqElimScrut h⟩
  | absurd _ he _ _ => subst_vars; exact (logical_consistency _ _ _ he).elim
  | unitElim _ hu _ _ ih _ =>
    subst_vars
    rcases ih rfl with hv | ⟨_, h⟩
    · obtain rfl := closed_canonical_values hv hu rfl
      exact .inr ⟨_, .unitElimBeta⟩
    · exact .inr ⟨_, .unitElimScrut h⟩
  | caseSum _ _ _ _ hs _ _ _ _ _ ih _ _ =>
    subst_vars
    rcases ih rfl with hv | ⟨_, h⟩
    · rcases closed_canonical_values hv hs rfl with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · exact .inr ⟨_, .caseSumInl⟩
      · exact .inr ⟨_, .caseSumInr⟩
    · exact .inr ⟨_, .caseSumScrut h⟩
  | indBox _ _ _ _ hs _ _ _ ih =>
    subst_vars
    rcases ih rfl with hv | ⟨_, h⟩
    · obtain ⟨_, _, rfl⟩ := closed_canonical_values hv hs rfl
      exact .inr ⟨_, .indBoxBeta⟩
    · exact .inr ⟨_, .indBoxScrut h⟩
  | outNu _ ht _ ih =>
    subst_vars
    rcases ih rfl with hv | ⟨_, h⟩
    · obtain ⟨_, _, _, _, rfl⟩ := closed_canonical_values hv ht rfl
      exact .inr ⟨_, .outNuBeta⟩
    · exact .inr ⟨_, .outNuScrut h⟩
  | indIBox _ _ _ _ _ _ hs _ _ _ _ ih =>
    subst_vars
    rcases ih rfl with hv | ⟨_, h⟩
    · obtain ⟨_, _, _, rfl⟩ := closed_canonical_values hv hs rfl
      exact .inr ⟨_, .indIBoxBeta⟩
    · exact .inr ⟨_, .indIBoxScrut h⟩
  | isectBase hm ih | isectFiber hm ih =>
    subst_vars
    rcases ih rfl with hv | ⟨_, h⟩
    · obtain ⟨_, _, _, _, rfl⟩ := closed_canonical_values hv hm rfl
      first | exact .inr ⟨_, .isectBaseBeta⟩ | exact .inr ⟨_, .isectFiberBeta⟩
    · first | exact .inr ⟨_, .isectBaseCong h⟩ | exact .inr ⟨_, .isectFiberCong h⟩
  | ret _ _ _ ih =>
    rcases ih hΓ with hv | ⟨_, h⟩
    · exact .inl hv
    · exact .inr ⟨_, .retCong h⟩
  | bindComp _ _ _ hm _ _ _ ih _ =>
    subst_vars
    rcases ih rfl with hv | ⟨_, h⟩
    · obtain ⟨_, rfl, _⟩ := closed_canonical_values hv hm rfl
      exact .inr ⟨_, .bindRet⟩
    · exact .inr ⟨_, .bindLeft h⟩
  | fixComp => exact .inr ⟨_, .fixUnfold⟩
  | subUsage _ _ ih | subType _ _ _ ih _ => exact ih hΓ
  | _ => exact .inl trivial

theorem type_safety {σ γ t t' A} (ht : HasQTypeM σ [] γ t A) (hs : Steps t t') :
    IsValue t' ∨ ∃ u, Step t' u :=
  progress (subject_reductionM_steps ht hs)

/-! ## Closed weak-head evaluation -/

/-- Heads whose interpretations expose a data constructor by pure reduction. -/
def DataHead : TypeHeadTag → Prop
  | .unitTy | .empty | .eqTy | .sumTy | .sigma _ | .box _ | .ibox .. => True
  | _ => False

private theorem closed_semantics {σ γ t T} (ht : HasQTypeM σ [] γ t T) :
    ∃ P, SemType (fun _ => none) T P ∧ P t := by
  obtain ⟨P, hP, hv⟩ := fundamental_lemma (Φ := fun _ => none) (fun _ _ h => nomatch h)
    ht (semEnv_nil _ varSub)
  exact ⟨P, (psubst_varSub T) ▸ hP, (psubst_varSub t) ▸ hv⟩

/-- Closed data evaluate to their canonical head using only pure steps. -/
theorem closed_value_type_whnf {σ γ t T h} (ht : HasQTypeM σ [] γ t T)
    (hh : typeHead? T = some h) (hd : DataHead h) :
    ∃ v, PureSteps t v ∧ IsValue v ∧ CanonicalForm h v := by
  suffices hn : ∃ v, PureSteps t v ∧ IsValue v by
    obtain ⟨v, hs, hv⟩ := hn
    exact ⟨v, hs, hv, closed_canonical_values hv
      (subject_reductionM_steps ht (pureSteps_to_steps hs)) hh⟩
  obtain ⟨_, ⟨_, hP⟩, hv⟩ := closed_semantics ht
  cases hP with
  | tvar _ hor _ => cases hor
  | univ _ hc _ | comp hc _ | pi hc _ _ _ | isect hc _ _ _ | nuBox hc _ _ =>
    cases conv_typeHead_eq hc hh rfl
    exact hd.elim
  | empty _ he => exact ((he _).mp hv).elim
  | unit _ he => exact ⟨_, (he _).mp hv, trivial⟩
  | eqTy _ he =>
    obtain ⟨_, hs, _, _⟩ := (he _).mp hv
    exact ⟨_, hs, trivial⟩
  | sumTy _ _ _ he =>
    rcases (he _).mp hv with ⟨_, _, _, hs, _, _, _⟩ | ⟨_, _, _, hs, _, _, _⟩ <;>
      exact ⟨_, hs, trivial⟩
  | sigma _ _ _ he =>
    obtain ⟨_, _, _, _, hs, _, _, _, _⟩ := (he _).mp hv
    exact ⟨_, hs, trivial⟩
  | box _ _ he =>
    obtain ⟨n, hn⟩ := (he _).mp hv
    cases n with
    | zero => exact hn.elim
    | succ _ => obtain ⟨_, _, hs, _⟩ := hn; exact ⟨_, hs, trivial⟩
  | ibox _ _ he =>
    obtain ⟨n, hn⟩ := (he _).mp hv
    cases n with
    | zero => exact hn.elim
    | succ _ => obtain ⟨_, _, _, hs, _⟩ := hn; exact ⟨_, hs, trivial⟩

/-- A function whose application exposes a value must itself expose a lambda. -/
theorem pi_whnf_of_application {q f a v} (hs : PureSteps (.app q f a) v) (hv : IsValue v) :
    ∃ A b, PureSteps f (.lam q A b) := by
  generalize he : Term.app q f a = u at hs
  induction hs generalizing f with
  | refl => subst_vars; exact False.elim hv
  | step h _ ih =>
    subst_vars
    cases h with
    | appBeta => exact ⟨_, _, .refl _⟩
    | appFun h =>
      obtain ⟨_, _, hrest⟩ := ih hv rfl
      exact ⟨_, _, .step h hrest⟩

private def project (fiber : Bool) (t : Term) : Term :=
  if fiber then .isectFiber t else .isectBase t

private theorem projection_whnf {t v} (fiber : Bool) (hs : PureSteps (project fiber t) v)
    (hv : IsValue v) : ∃ A B w p, PureSteps t (.isectIntro A B w p) := by
  generalize he : project fiber t = u at hs
  induction hs generalizing t with
  | refl => subst_vars; cases fiber <;> exact False.elim hv
  | step h _ ih =>
    subst_vars
    cases fiber <;> cases h
    all_goals first
      | exact ⟨_, _, _, _, .refl _⟩
      | obtain ⟨_, _, _, _, hrest⟩ := ih hv rfl
        exact ⟨_, _, _, _, .step (by assumption) hrest⟩

/-- A closed type can be observed by reaching data through applications or projections. -/
inductive Observable : Term → Prop where
  | data {T h} : typeHead? T = some h → DataHead h → Observable T
  | pi {q A B a} : HasQType [] [] a A → Observable (subst0 a B) → Observable (.pi q A B)
  | isect {A B} : Observable A → Observable (.isect A B)
  | fiber {A B} : (∀ t, Observable (subst0 (.isectBase t) B)) → Observable (.isect A B)
  | conv {T U} : Conv T U → ValidType [] U → Observable U → Observable T

theorem observable_whnf {T} (hT : Observable T) {σ γ t} (ht : HasQTypeM σ [] γ t T) :
    ∃ v, PureSteps t v ∧ IsValue v := by
  induction hT generalizing σ γ t with
  | data hh hd =>
    obtain ⟨_, hs, hv, _⟩ := closed_value_type_whnf ht hh hd
    exact ⟨_, hs, hv⟩
  | @pi q A B a ha _ ih =>
    have arg (m : Mode) : HasQTypeM m [] [] a A := by
      cases m with
      | zero => exact demote_to_zero ha
      | one => exact ha
    obtain ⟨_, hs, hv⟩ := ih (HasQTypeM.app ht (arg _))
    obtain ⟨_, _, hl⟩ := pi_whnf_of_application hs hv
    exact ⟨_, hl, trivial⟩
  | isect _ ih =>
    obtain ⟨_, hs, hv⟩ := ih (HasQTypeM.isectBase ht)
    obtain ⟨_, _, _, _, hh⟩ := projection_whnf false hs hv
    exact ⟨_, hh, trivial⟩
  | fiber _ ih =>
    obtain ⟨_, hs, hv⟩ := ih t (HasQTypeM.isectFiber ht)
    obtain ⟨_, _, _, _, hh⟩ := projection_whnf true hs hv
    exact ⟨_, hh, trivial⟩
  | conv hc hU _ ih => obtain ⟨_, hw⟩ := hU; exact ih (ht.conv hw hc)

theorem pure_closed_whnf {σ γ t T} (ht : HasQTypeM σ [] γ t T) (hT : Observable T) :
    ∃ v, Steps t v ∧ IsValue v := by
  obtain ⟨_, hs, hv⟩ := observable_whnf hT ht
  exact ⟨_, pureSteps_to_steps hs, hv⟩

/-- The universe interpretation identifies a type constructor by parallel reduction. -/
theorem closed_universe_head {σ γ t l} (ht : HasQTypeM σ [] γ t (.univ l)) :
    ∃ u h, ParSteps t u ∧ typeHead? u = some h := by
  obtain ⟨_, hU, ht'⟩ := closed_semantics ht
  obtain ⟨_, hT⟩ := univ_semType_extract l hU ht'
  cases hT with
  | tvar _ hor _ => cases hor
  | univ _ hc _ | empty hc _ | unit hc _ | eqTy hc _ | box hc _ _ | nuBox hc _ _ | ibox hc _ _
  | comp hc _ | sumTy hc _ _ _ | pi hc _ _ _ | sigma hc _ _ _ | isect hc _ _ _ =>
    obtain ⟨_, h₁, h₂⟩ := conv_confluence hc
    exact ⟨_, _, h₁, parSteps_preserves_typeHead h₂ rfl⟩

/-! ## Computation types -/

/-- Unfolding a fixed point, even inside an evaluation context, requires a computation result type. -/
theorem step_pure_or_comp {σ Γ γ t T u} (ht : HasQTypeM σ Γ γ t T) (hs : Step t u) :
    PureStep t u ∨ ∃ A, Conv (.comp A) T := by
  induction ht generalizing u with
  | subUsage _ _ ih => exact ih hs
  | subType _ _ hsub ih _ =>
    rcases ih hs with hp | ⟨_, h⟩
    · exact .inl hp
    · obtain ⟨A₂, hc, _⟩ := subType_from_comp hsub h.symm
      exact .inr ⟨A₂, hc.symm⟩
  | ret | bindComp | fixComp => exact .inr ⟨_, .refl _⟩
  | app _ _ ih _ | letPair _ _ _ _ _ _ _ _ _ ih _ | eqElim _ _ _ _ _ _ _ _ _ _ _ ih
  | absurd _ _ _ ih | unitElim _ _ _ _ ih _ | caseSum _ _ _ _ _ _ _ _ _ _ ih _ _
  | indBox _ _ _ _ _ _ _ _ ih | outNu _ _ _ ih | indIBox _ _ _ _ _ _ _ _ _ _ _ ih
  | isectBase _ ih | isectFiber _ ih =>
    cases hs <;> left <;> constructor
    all_goals
      rcases ih (by assumption) with hp | ⟨_, hc⟩
      · exact hp
      · exact False.elim (nomatch conv_typeHead_eq hc rfl rfl)
  | _ => cases hs

theorem pure_steps_of_type {σ Γ γ t T u} (ht : HasQTypeM σ Γ γ t T)
    (hT : ∀ A, ¬ Conv (.comp A) T) (hs : Steps t u) : PureSteps t u := by
  induction hs with
  | refl => exact .refl _
  | step h _ ih =>
    rcases step_pure_or_comp ht h with hp | ⟨_, hc⟩
    · exact .step hp (ih (subject_reductionM ht h))
    · exact (hT _ hc).elim

/-- The fixed point that returns immediately to its recursive call. -/
def omegaComp (A : Term) : Term := .fixComp A (.var 0)

theorem omegaComp_typed {A l} (hA : HasZeroType [] A (.univ l)) :
    HasQType [] [] (omegaComp A) (.comp A) := by
  apply HasQTypeM.fixComp (γ := []) rfl hA
  apply HasQTypeM.subUsage (γ' := [.one])
  · exact HasQTypeM.var (i := 0) (A₀ := .comp A) rfl
      (HasQTypeM.compTy (hasQTypeM_weaken0 (W := .comp A) hA))
  · exact .cons .one_omega .nil

theorem omegaComp_steps_eq {A u} (hs : Steps (omegaComp A) u) : u = omegaComp A := by
  suffices ∀ {t u}, Steps t u → t = omegaComp A → u = omegaComp A from this hs rfl
  intro t u h
  induction h with
  | refl => exact id
  | step h _ ih => rintro rfl; cases h; exact ih rfl

theorem omegaComp_typed_and_diverges :
    HasQType [] [] (omegaComp .empty) (.comp .empty) ∧
    Step (omegaComp .empty) (omegaComp .empty) ∧
    (∀ u, Steps (omegaComp .empty) u → u = omegaComp .empty) ∧
    (∀ v, ¬ Steps (omegaComp .empty) (.ret v)) :=
  ⟨omegaComp_typed HasQTypeM.emptyTy, .fixUnfold, fun _ => omegaComp_steps_eq,
    fun _ h => nomatch omegaComp_steps_eq h⟩

/-- Instantiation at the empty type excludes an escape map at every argument grade. -/
theorem comp_no_escape (l : Nat) (q : Grade) (t : Term) {σ γ} :
    ¬ HasQTypeM σ [] γ t (.pi .zero (.univ l) (.pi q (.comp (.var 0)) (.var 1))) := by
  intro ht
  have h := HasQTypeM.app ht (HasQTypeM.cumul_zero l HasQTypeM.emptyTy)
  have hω (m : Mode) : HasQTypeM m [] [] (omegaComp .empty) (.comp .empty) := by
    cases m with
    | zero => exact demote_to_zero (omegaComp_typed HasQTypeM.emptyTy)
    | one => exact omegaComp_typed HasQTypeM.emptyTy
  exact logical_consistency _ _ _ (HasQTypeM.app h (hω _))

private theorem typed_scoped {σ Γ γ t A} (ht : HasQTypeM σ Γ γ t A) :
    scopedBelow Γ.length t = true := by
  induction ht with
  | var hlk _ => exact decide_eq_true (lookupCtx_some_lt hlk)
  | _ => simp_all only [scopedBelow, List.length_cons, Bool.and_eq_true, and_self]

/-- Every application of a closed box-valued observer has the same reification.
The input may be open, ill-typed, or divergent. -/
theorem comp_observer_constant {σ γ} {A f : Term} {q : Grade} {P : PolyDesc}
    (hf : HasQTypeM σ [] γ f (.pi q (.comp A) (.box (ofPolyDesc P) .unitTy))) :
    ∃ m : Mu P.toDesc, ∀ a : Term, Conv (.app q f a) (reifyMu P m) := by
  obtain ⟨_, hF, hv⟩ := closed_semantics hf
  have hPi : SemType (fun _ => none) (.pi q (.comp A) (.box (ofPolyDesc P) .unitTy))
      (fun g => ∀ a : Term, True → SemBox (ofPolyDesc P) .unitTy starPred (.app q g a)) :=
    ⟨0, InterpLayer.pi (.refl _) (InterpLayer.comp (.refl _) (fun _ => Iff.rfl))
      (FB := fun _ => SemBox (ofPolyDesc P) .unitTy starPred)
      (fun _ _ => interpLevel_boxUnit _ 0 _) (fun _ => Iff.rfl)⟩
  obtain ⟨n, hn⟩ := (semType_det hF hPi (.refl _) _).mp hv (.var 0) trivial
  obtain ⟨m, hm⟩ := semBoxAt_to_mu P n _ hn
  refine ⟨m, fun a => ?_⟩
  have h := Conv.psubst_right (σ := consSub a varSub) hm
  simpa only [psubst, consSub, psubst_closed _ (typed_scoped hf),
    psubst_closed _ (typed_scoped (reifyMu_typed P m))] using h

theorem comp_observer_noninterference {σ γ} {A f : Term} {q : Grade} {P : PolyDesc}
    (hf : HasQTypeM σ [] γ f (.pi q (.comp A) (.box (ofPolyDesc P) .unitTy))) (a b : Term) :
    Conv (.app q f a) (.app q f b) := by
  obtain ⟨_, h⟩ := comp_observer_constant hf
  exact (h a).trans (h b).symm

theorem comp_observer_ret_diverge {σ γ} {q : Grade} {P : PolyDesc} {f : Term}
    (hf : HasQTypeM σ [] γ f (.pi q (.comp boolTy) (.box (ofPolyDesc P) .unitTy))) :
    Conv (.app q f (.ret trueB)) (.app q f (omegaComp boolTy)) :=
  comp_observer_noninterference hf _ _

end DisplayedSelf.Core.Safety
