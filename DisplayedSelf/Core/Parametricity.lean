/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Consistency

/-!
# Linear polymorphism and polynomial naturals

Neutral type variables classify observations of polymorphic programs. Subject
reduction preserves the exact linear budget of every intermediate application and pair.
Polynomial naturals also support arity-indexed type computation by induction.
-/

namespace DisplayedSelf.Core.Parametricity

open Grades Consistency
open FunctorialBox (dupBox elimBoxTerm)

/-- Interpret one neutral type variable by a predicate on its inhabitants. -/
private def assign (Φ : Nat → Option (Term → Prop)) (i : Nat) (P : Term → Prop)
    (j : Nat) := if j = i then some P else Φ j

private abbrev ClosedOracle (Φ : Nat → Option (Term → Prop)) :=
  ∀ i P, Φ i = some P → PredStepClosed P

private theorem assign_closed {Φ i P} (hΦ : ClosedOracle Φ) (hP : PredStepClosed P) :
    ClosedOracle (assign Φ i P) := by
  intro j Q hj
  unfold assign at hj
  split at hj
  · cases hj; exact hP
  · exact hΦ j Q hj

private abbrev noTypes : Nat → Option (Term → Prop) := fun _ => none

private theorem noTypes_closed : ClosedOracle noTypes := fun _ _ h => nomatch h

private theorem atVariable {Φ i P} (l : Nat) (hi : Φ i = some P) :
    InterpLevel Φ l (.var i) P :=
  InterpLayer.tvar (.refl _) hi (fun _ => Iff.rfl)

private theorem interpret {Φ Γ σ γ t T P l} (hΦ : ClosedOracle Φ)
    (hΓ : SemEnv Φ Γ varSub) (ht : HasQTypeM σ Γ γ t T) (hT : InterpLevel Φ l T P) :
    P t := by
  simpa only [psubst_varSub] using realizes_subst hΦ hΓ ht (P := P) (by
    rw [psubst_varSub]; exact ⟨l, hT⟩)

private theorem var_usage {Γ γ i T} (h : HasQType Γ γ (.var i) T) :
    SubUsage (unitVec Γ.length i .one) γ := by
  unfold HasQType at h
  generalize hm : Mode.one = m at h
  generalize he : Term.var i = t at h
  induction h with
  | var => cases he; cases hm; exact subUsage_refl _
  | subUsage _ hs ih => exact subUsage_trans (ih rfl he) hs
  | subType _ _ _ ih _ => exact ih hm he
  | _ => cases he

private theorem linear_app_usage {Γ γ f a T} (h : HasQType Γ γ (.app .one f a) T) :
    ∃ γf γa A B, HasQType Γ γf f (.pi .one A B) ∧ HasQType Γ γa a A ∧
      SubUsage (addVec γf γa) γ := by
  unfold HasQType at h
  generalize hm : Mode.one = m at h
  generalize he : Term.app .one f a = t at h
  induction h with
  | app hf ha => cases he; cases hm; exact ⟨_, _, _, _, hf, ha, by simp [Mode.toGrade, subUsage_refl]⟩
  | subUsage _ hs ih =>
    obtain ⟨_, _, _, _, hf, ha, hb⟩ := ih rfl he
    exact ⟨_, _, _, _, hf, ha, subUsage_trans hb hs⟩
  | subType _ _ _ ih _ => exact ih hm he
  | _ => cases he

private theorem variable_type (Γ : Ctx) (i l : Nat) (h : lookupCtx Γ i = some (.univ l)) :
    HasZeroType Γ (.var i) (.univ l) := by
  have hv := HasQTypeM.var (σ := .zero) (i := i) h (HasQTypeM.univ l)
  simpa only [HasZeroType, rename, Mode.toGrade, unitVec_zero_eq_zeroVec] using hv

/-! ## Linear Church numerals -/

/-- The linear Church type at universe level `l`. -/
abbrev linearChurch (l : Nat) : Term :=
  .pi .zero (.univ l) (.pi .one (.pi .one (.var 0) (.var 1)) (.pi .one (.var 1) (.var 2)))

/-- Apply a closed term to three fresh variables, outermost binder first. -/
def applyThree (t : Term) : Term :=
  .app .one (.app .one (.app .zero (rename (· + 3) t) (.var 2)) (.var 1)) (.var 0)

private abbrev churchCtx (l : Nat) : Ctx :=
  [.var 1, .pi .one (.var 0) (.var 1), .univ l]

private theorem church_variables (l : Nat) :
    HasQType (churchCtx l) [.zero, .one, .zero] (.var 1) (.pi .one (.var 2) (.var 3)) ∧
    HasQType (churchCtx l) [.one, .zero, .zero] (.var 0) (.var 2) :=
  ⟨HasQTypeM.var (i := 1) (A₀ := .pi .one (.var 0) (.var 1)) rfl
      (HasQTypeM.pi (variable_type _ 2 l rfl) (variable_type _ 3 l rfl)),
   HasQTypeM.var (i := 0) (A₀ := .var 1) rfl (variable_type _ 2 l rfl)⟩

private theorem church_application_typed {l t} (ht : HasQType [] [] t (linearChurch l)) :
    HasQType (churchCtx l) [.one, .one, .zero] (applyThree t) (.var 2) := by
  obtain ⟨hf, hx⟩ := church_variables l
  exact HasQTypeM.app (HasQTypeM.app (HasQTypeM.app (hasQTypeM_weaken_prefix (churchCtx l) ht)
    (variable_type _ 2 l rfl)) hf) hx

/-- A neutral iterate exposes each application before the argument is observed. -/
private inductive Iterate : Term → Prop where
  | zero {w} : PureSteps w (.var 0) → Iterate w
  | succ {w a} : PureSteps w (.app .one (.var 1) a) → Iterate a → Iterate w

private theorem iterate_closed : PredStepClosed Iterate := by
  intro _ _ hs hi
  cases hi with
  | zero h => exact .zero (hs.trans h)
  | succ h ha => exact .succ (hs.trans h) ha

private abbrev churchOracle := assign noTypes 2 Iterate

private theorem church_env (l : Nat) : SemEnv churchOracle (churchCtx l) varSub := by
  have hX := atVariable (Φ := churchOracle) (i := 2) (P := Iterate) l rfl
  intro i A h
  match i with
  | 0 =>
    cases h
    exact ⟨_, ⟨l, hX⟩, .zero (.refl _)⟩
  | 1 =>
    cases h
    refine ⟨fun f => ∀ a, Iterate a → Iterate (.app .one f a), ⟨l, ?_⟩,
      fun a ha => Iterate.succ (.refl _) ha⟩
    exact InterpLayer.pi (.refl _) hX (FB := fun _ => Iterate) (fun _ _ => hX) (fun _ => Iff.rfl)
  | 2 => cases h; exact ⟨_, ⟨_, interpLevel_univ _ l⟩, ⟨_, hX⟩⟩
  | _ + 3 => cases h

private theorem abstract_body {Γ γ l A B b q} (hA : HasZeroType Γ A (.univ l))
    (hb : HasQType (A :: Γ) (q :: γ) b B) : HasQType Γ γ (.lam q A b) (.pi q A B) := by
  obtain ⟨_, hB⟩ := qtt_type_regularity hb
  exact .lam hA hB (by simpa only [Mode.toGrade, Grade.one_mul] using hb)

private def churchProgram (l : Nat) (body : Term) : Term :=
  .lam .zero (.univ l) (.lam .one (.pi .one (.var 0) (.var 1)) (.lam .one (.var 1) body))

private theorem churchProgram_typed {l body}
    (h : HasQType (churchCtx l) [.one, .one, .zero] body (.var 2)) :
    HasQType [] [] (churchProgram l body) (linearChurch l) :=
  abstract_body (HasQTypeM.univ l)
    (abstract_body (HasQTypeM.pi (variable_type _ 0 l rfl) (variable_type _ 1 l rfl))
      (abstract_body (variable_type _ 1 l rfl) h))

def churchOne (l : Nat) : Term := churchProgram l (.app .one (.var 1) (.var 0))

theorem churchOne_typed (l : Nat) : HasQType [] [] (churchOne l) (linearChurch l) :=
  churchProgram_typed (HasQTypeM.app (church_variables l).1 (church_variables l).2)

private theorem neutral_arg_bound {Γ γ i a T} (hi : i < (Γ : Ctx).length)
    (ht : HasQType Γ γ (.app .one (.var i) a) T) :
    ∃ γa A, HasQType Γ γa a A ∧
      Grade.SubGrade (Grade.add .one (lookupGrade γa i)) (lookupGrade γ i) := by
  obtain ⟨γf, γa, _, _, hf, ha, hb⟩ := linear_app_usage ht
  have h := lookupGrade_subUsage (subUsage_trans
    (addVec_mono (var_usage hf) (subUsage_refl γa)) hb) i
  rw [lookupGrade_addVec _ _ (by simp [hasQTypeM_length ha]), lookupGrade_unitVec_self hi] at h
  exact ⟨_, _, ha, h⟩

private theorem argument_unused {g : Grade} (h : Grade.SubGrade (Grade.add .one g) .one) :
    g = .zero := by cases g <;> cases h; rfl

private theorem application_uses_function (g : Grade) : ¬ Grade.SubGrade (Grade.add .one g) .zero := by
  cases g <;> intro h <;> cases h

/-- Weak-head evaluation stops at the neutral function. Its argument reduces separately. -/
theorem linear_church_numeral_collapse {l t} (ht : HasQType [] [] t (linearChurch l)) :
    (∃ a, Steps (applyThree t) (.app .one (.var 1) a) ∧ Steps a (.var 0)) ∧
      Conv (applyThree t) (.app .one (.var 1) (.var 0)) := by
  have hu := church_application_typed ht
  have hi : Iterate (applyThree t) := interpret (assign_closed noTypes_closed iterate_closed)
    (church_env l) hu (atVariable l rfl)
  cases hi with
  | zero hs =>
    have h := lookupGrade_subUsage (var_usage (subject_reductionM_steps hu (pureSteps_to_steps hs))) 1
    cases h
  | succ hs ha =>
    obtain ⟨_, _, harg, hbound⟩ := neutral_arg_bound (by decide : 1 < 3)
      (subject_reductionM_steps hu (pureSteps_to_steps hs))
    have hz := argument_unused hbound
    cases ha with
    | zero hx =>
      exact ⟨⟨_, pureSteps_to_steps hs, pureSteps_to_steps hx⟩,
        (pureSteps_to_conv hs).trans (Conv.app_right _ (pureSteps_to_conv hx))⟩
    | succ hs' _ =>
      obtain ⟨_, _, _, h⟩ := neutral_arg_bound (by decide : 1 < 3)
        (subject_reductionM_steps harg (pureSteps_to_steps hs'))
      rw [hz] at h
      exact (application_uses_function _ h).elim

/-- Polynomial naturals have distinct numerals, linear duplication and dependent induction. -/
theorem box_vs_linear_church_separation (l : Nat) :
    (∀ t, HasQType [] [] t (linearChurch l) → Conv (applyThree t) (.app .one (.var 1) (.var 0))) ∧
    HasQType [] [] (churchOne l) (linearChurch l) ∧ HasZeroType [] natTy (.univ 0) ∧
    (∀ n, HasQType [] [] (natLit n) natTy) ∧
    (∀ m n : Nat, m ≠ n → ¬ Conv (natLit m) (natLit n)) ∧
    HasQType [] [] (dupBox ppolyNat) (.pi .one natTy (.sigma .one natTy natTy)) ∧
    (∀ n, Steps (.app .one (dupBox ppolyNat) (natLit n)) (.pair .one natTy natTy (natLit n) (natLit n))) ∧
    (∀ {k M s}, HasZeroType [natTy] M (.univ k) → HasQType [] [] s (indBoxStepTy ppolyNat .unitTy M) →
      HasQType [] [] (elimBoxTerm ppolyNat .unitTy M s) (.pi .one natTy M)) :=
  ⟨fun _ ht => (linear_church_numeral_collapse ht).2, churchOne_typed l, .natTy_wf, HasQTypeM.natLit_typed,
    fun m n h c => h ((natLit_conv_iff m n).mp c), FunctorialBox.linear_dup_box _,
    FunctorialBox.dupBox_polyNat_steps, FunctorialBox.internal_displayed_induction _ HasQTypeM.unitTy⟩

/-- The same equation holds after any simultaneous instantiation of the neutral variables. -/
theorem linear_church_apply {l t} (ht : HasQType [] [] t (linearChurch l)) (X f x : Term) :
    Conv (.app .one (.app .one (.app .zero t X) f) x) (.app .one f x) := by
  let θ := consSub x (consSub f (consSub X varSub))
  have hc := Conv.psubst_right (σ := θ) (linear_church_numeral_collapse ht).2
  have hcancel : psubst θ (rename (· + 3) t) = t :=
    (psubst_rename θ _ t).trans (psubst_varSub t)
  simpa only [applyThree, psubst, hcancel, θ, consSub] using hc

/-- A linear Church term can leave a beta redex in the argument of its neutral head. -/
theorem church_head_bound_is_sharp (l : Nat) :
    ∃ t, HasQType [] [] t (linearChurch l) ∧
      ¬ Steps (applyThree t) (.app .one (.var 1) (.var 0)) := by
  let t := churchProgram l (.app .one (.var 1) (.app .one (.lam .one (.var 2) (.var 0)) (.var 0)))
  refine ⟨t, churchProgram_typed ?_, ?_⟩
  · obtain ⟨hf, hx⟩ := church_variables l
    have hid : HasQType (churchCtx l) [.zero, .zero, .zero] (.lam .one (.var 2) (.var 0))
        (.pi .one (.var 2) (.var 3)) := abstract_body (variable_type _ 2 l rfl)
      (HasQTypeM.var (i := 0) (A₀ := .var 2) rfl (variable_type _ 3 l rfl))
    exact HasQTypeM.app hf (HasQTypeM.app hid hx)
  · intro hs
    repeat first | cases ‹Step _ _› | cases ‹Steps _ _›

/-! ## Linear products -/

private abbrev Reaches (i : Nat) (w : Term) := PureSteps w (.var i)

private theorem reaches_closed (i : Nat) : PredStepClosed (Reaches i) := fun hs ht => hs.trans ht

private theorem tensor_sem {Φ l A B PA PB} (hA : InterpLevel Φ l A PA)
    (hB : InterpLevel Φ l B PB) :
    InterpLevel Φ l (.sigma .one A (rename (· + 1) B))
      (fun s => ∃ A' B' a b, PureSteps s (.pair .one A' B' a b) ∧
        Conv A' A ∧ Conv B' (rename (· + 1) B) ∧ PA a ∧ PB b) :=
  InterpLayer.sigma (.refl _) hA (FB := fun _ => PB)
    (fun a _ => by rw [subst0_rename_one]; exact hB) (fun _ => Iff.rfl)

/-- The head and both fields are observed separately. Conversion also identifies
the entire pair, including its type annotations. -/
def PairResult (u A B x y : Term) : Prop :=
  (∃ A' B' a b, Steps u (.pair .one A' B' a b) ∧ Steps a x ∧ Steps b y) ∧
    Conv u (.pair .one A B x y)

/-- Pair observations specialize to arbitrary terms, including open arguments. -/
theorem PairResult.psubst {u A B x y} (h : PairResult u A B x y) (θ : Nat → Term) :
    PairResult (Core.psubst θ u) (Core.psubst θ A) (Core.psubst (liftSub θ) B)
      (Core.psubst θ x) (Core.psubst θ y) := by
  obtain ⟨⟨_, _, _, _, hs, hx, hy⟩, hc⟩ := h
  exact ⟨⟨_, _, _, _, hs.psubst θ, hx.psubst θ, hy.psubst θ⟩, Conv.psubst_right hc⟩

private theorem pair_result {u A' B' a b A B x y}
    (hu : PureSteps u (.pair .one A' B' a b)) (hA : Conv A' A) (hB : Conv B' B)
    (ha : PureSteps a x) (hb : PureSteps b y) : PairResult u A B x y :=
  ⟨⟨_, _, _, _, pureSteps_to_steps hu, pureSteps_to_steps ha, pureSteps_to_steps hb⟩,
    (pureSteps_to_conv hu).trans (Conv.pair_cong hA hB (pureSteps_to_conv ha) (pureSteps_to_conv hb))⟩

abbrev linearSwap (l : Nat) : Term :=
  .pi .zero (.univ l) (.pi .zero (.univ l)
    (.pi .one (.sigma .one (.var 1) (.var 1)) (.sigma .one (.var 1) (.var 3))))

/-- The four neutral variables in scope are `y, x, Y, X`, in de Bruijn order. -/
def applySwap (t : Term) : Term :=
  .app .one (.app .zero (.app .zero (rename (· + 4) t) (.var 3)) (.var 2))
    (.pair .one (.var 3) (.var 3) (.var 1) (.var 0))

private abbrev swapCtx (l : Nat) : Ctx := [.var 1, .var 1, .univ l, .univ l]
private abbrev swapOracle := assign (assign noTypes 3 (Reaches 1)) 2 (Reaches 0)

private theorem swap_env (l : Nat) : SemEnv swapOracle (swapCtx l) varSub := by
  have hY := atVariable (Φ := swapOracle) (i := 2) (P := Reaches 0) l rfl
  have hX := atVariable (Φ := swapOracle) (i := 3) (P := Reaches 1) l rfl
  intro i A h
  match i with
  | 0 => cases h; exact ⟨_, ⟨l, hY⟩, .refl _⟩
  | 1 => cases h; exact ⟨_, ⟨l, hX⟩, .refl _⟩
  | 2 => cases h; exact ⟨_, ⟨_, interpLevel_univ _ l⟩, ⟨_, hY⟩⟩
  | 3 => cases h; exact ⟨_, ⟨_, interpLevel_univ _ l⟩, ⟨_, hX⟩⟩
  | _ + 4 => cases h

private theorem swap_application_typed {l t} (ht : HasQType [] [] t (linearSwap l)) :
    HasQType (swapCtx l) [.one, .one, .zero, .zero] (applySwap t) (.sigma .one (.var 2) (.var 4)) := by
  have hX : HasZeroType (swapCtx l) (.var 3) (.univ l) :=
    variable_type _ 3 l rfl
  have hY : HasZeroType (swapCtx l) (.var 2) (.univ l) :=
    variable_type _ 2 l rfl
  have hY' : HasZeroType (.var 3 :: swapCtx l) (.var 3) (.univ l) :=
    variable_type _ 3 l rfl
  have hx : HasQType (swapCtx l) [.zero, .one, .zero, .zero] (.var 1) (.var 3) :=
    HasQTypeM.var (i := 1) (A₀ := .var 1) rfl hX
  have hy : HasQType (swapCtx l) [.one, .zero, .zero, .zero] (.var 0) (.var 2) :=
    HasQTypeM.var (i := 0) (A₀ := .var 1) rfl hY
  exact HasQTypeM.app (HasQTypeM.app (HasQTypeM.app (hasQTypeM_weaken_prefix (swapCtx l) ht) hX) hY)
    (HasQTypeM.pair (q := .one) hX hY' hx hy)

/-- Distinct interpretations of the two type variables force the swapped fields. -/
theorem linear_swap_free_theorem {l t} (ht : HasQType [] [] t (linearSwap l)) :
    PairResult (applySwap t) (.var 2) (.var 4) (.var 0) (.var 1) := by
  have hY := atVariable (Φ := swapOracle) (i := 2) (P := Reaches 0) l rfl
  have hX := atVariable (Φ := swapOracle) (i := 3) (P := Reaches 1) l rfl
  obtain ⟨_, _, _, _, hu, hA, hB, ha, hb⟩ := interpret
    (assign_closed (assign_closed noTypes_closed (reaches_closed 1)) (reaches_closed 0))
    (swap_env l) (swap_application_typed ht) (tensor_sem hY hX)
  exact pair_result hu hA hB ha hb

theorem linear_swap_apply {l t} (ht : HasQType [] [] t (linearSwap l)) (X Y x y : Term) :
    PairResult (.app .one (.app .zero (.app .zero t X) Y) (.pair .one X (rename (· + 1) Y) x y))
      Y (rename (· + 1) X) y x := by
  let θ := consSub y (consSub x (consSub Y (consSub X varSub)))
  have hcancel : psubst θ (rename (· + 4) t) = t :=
    (psubst_rename θ _ t).trans (psubst_varSub t)
  simpa only [applySwap, psubst, hcancel, θ, consSub, liftSub] using (linear_swap_free_theorem ht).psubst θ

abbrev linearPair (l : Nat) : Term :=
  .pi .zero (.univ l) (.pi .one (.var 0) (.pi .one (.var 1) (.sigma .one (.var 2) (.var 3))))

private abbrev pairCtx (l : Nat) : Ctx := [.var 1, .var 0, .univ l]
private abbrev EitherInput (w : Term) : Prop := Reaches 1 w ∨ Reaches 0 w
private abbrev pairOracle := assign noTypes 2 EitherInput

private theorem either_closed : PredStepClosed EitherInput :=
  fun hs h => h.elim (fun hx => .inl (hs.trans hx)) (fun hy => .inr (hs.trans hy))

private theorem pair_env (l : Nat) : SemEnv pairOracle (pairCtx l) varSub := by
  have hX := atVariable (Φ := pairOracle) (i := 2) (P := EitherInput) l rfl
  intro i A h
  match i with
  | 0 => cases h; exact ⟨_, ⟨l, hX⟩, .inr (.refl _)⟩
  | 1 => cases h; exact ⟨_, ⟨l, hX⟩, .inl (.refl _)⟩
  | 2 => cases h; exact ⟨_, ⟨_, interpLevel_univ _ l⟩, ⟨_, hX⟩⟩
  | _ + 3 => cases h

private theorem pair_application_typed {l t} (ht : HasQType [] [] t (linearPair l)) :
    HasQType (pairCtx l) [.one, .one, .zero] (applyThree t) (.sigma .one (.var 2) (.var 3)) := by
  have hX : HasZeroType (pairCtx l) (.var 2) (.univ l) :=
    variable_type _ 2 l rfl
  have hx : HasQType (pairCtx l) [.zero, .one, .zero] (.var 1) (.var 2) :=
    HasQTypeM.var (i := 1) (A₀ := .var 0) rfl hX
  have hy : HasQType (pairCtx l) [.one, .zero, .zero] (.var 0) (.var 2) :=
    HasQTypeM.var (i := 0) (A₀ := .var 1) rfl hX
  exact HasQTypeM.app (HasQTypeM.app (HasQTypeM.app (hasQTypeM_weaken_prefix (pairCtx l) ht) hX) hx) hy

private theorem pair_uses_both {Γ γ A B a b T i j}
    (ht : HasQType Γ γ (.pair .one A B a b) T)
    (hx : Reaches i a) (hy : Reaches j b) :
    SubUsage (addVec (unitVec Γ.length i .one) (unitVec Γ.length j .one)) γ := by
  obtain ⟨_, _, _, _, hs, _, _, ha, hb, _⟩ := pair_typing_inv ht
  rw [scaleVec_one] at hs
  exact subUsage_trans (addVec_mono (var_usage (subject_reductionM_steps ha (pureSteps_to_steps hx)))
    (var_usage (subject_reductionM_steps hb (pureSteps_to_steps hy)))) hs

/-- A linear two-input combinator returns one of the two permutations. -/
theorem linear_pair_combinators_s2 {l t} (ht : HasQType [] [] t (linearPair l)) :
    PairResult (applyThree t) (.var 2) (.var 3) (.var 1) (.var 0) ∨
    PairResult (applyThree t) (.var 2) (.var 3) (.var 0) (.var 1) := by
  have hu := pair_application_typed ht
  have hX := atVariable (Φ := pairOracle) (i := 2) (P := EitherInput) l rfl
  obtain ⟨_, _, _, _, hs, hA, hB, ha, hb⟩ :=
    interpret (assign_closed noTypes_closed either_closed) (pair_env l) hu (tensor_sem hX hX)
  have hp := subject_reductionM_steps hu (pureSteps_to_steps hs)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · cases lookupGrade_subUsage (pair_uses_both hp ha hb) 1
  · exact .inl (pair_result hs hA hB ha hb)
  · exact .inr (pair_result hs hA hB ha hb)
  · cases lookupGrade_subUsage (pair_uses_both hp ha hb) 0

/-- The order is chosen once by the program and applies at every instantiation. -/
theorem linear_pair_uniform {l t} (ht : HasQType [] [] t (linearPair l)) :
    ∃ swap : Bool, ∀ X x y : Term,
      PairResult (.app .one (.app .one (.app .zero t X) x) y)
        X (rename (· + 1) X) (if swap then y else x) (if swap then x else y) := by
  have ho : ∃ swap : Bool, PairResult (applyThree t) (.var 2) (.var 3)
      (.var (if swap then 0 else 1)) (.var (if swap then 1 else 0)) := by
    rcases linear_pair_combinators_s2 ht with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨swap, h⟩ := ho
  refine ⟨swap, fun X x y => ?_⟩
  let θ := consSub y (consSub x (consSub X varSub))
  have hcancel : psubst θ (rename (· + 3) t) = t := (psubst_rename θ _ t).trans (psubst_varSub t)
  cases swap <;> simpa [applyThree, psubst, hcancel, θ, consSub, liftSub] using h.psubst θ

/-- Both permutations are realized by closed terms. -/
def pairPermutation (l : Nat) (swap : Bool) : Term :=
  .lam .zero (.univ l) (.lam .one (.var 0) (.lam .one (.var 1)
    (.pair .one (.var 2) (.var 3) (.var (if swap then 0 else 1)) (.var (if swap then 1 else 0)))))

theorem pairPermutation_typed (l : Nat) (swap : Bool) :
    HasQType [] [] (pairPermutation l swap) (linearPair l) := by
  apply abstract_body (HasQTypeM.univ l)
  apply abstract_body (variable_type _ 0 l rfl)
  apply abstract_body (variable_type _ 1 l rfl)
  have hX := variable_type (pairCtx l) 2 l rfl
  have hX' := variable_type (.var 2 :: pairCtx l) 3 l rfl
  have hx : HasQType (pairCtx l) [.zero, .one, .zero] (.var 1) (.var 2) :=
    HasQTypeM.var (i := 1) (A₀ := .var 0) rfl hX
  have hy : HasQType (pairCtx l) [.one, .zero, .zero] (.var 0) (.var 2) :=
    HasQTypeM.var (i := 0) (A₀ := .var 1) rfl hX
  cases swap with
  | false => exact HasQTypeM.pair (σ := .one) (q := .one) hX hX' hx hy
  | true => exact HasQTypeM.pair (σ := .one) (q := .one) hX hX' hy hx

theorem pairPermutation_beta (l : Nat) (swap : Bool) :
    PureSteps (applyThree (pairPermutation l swap)) (.pair .one (.var 2) (.var 3)
      (.var (if swap then 0 else 1)) (.var (if swap then 1 else 0))) := by
  cases swap <;> exact pureSteps_of_pureRunSteps (k := 3) rfl

/-- The two neutral observations belong to distinct conversion classes. -/
theorem pair_results_disjoint {u : Term} :
    ¬ (PairResult u (.var 2) (.var 3) (.var 1) (.var 0) ∧
       PairResult u (.var 2) (.var 3) (.var 0) (.var 1)) := by
  rintro ⟨⟨_, hx⟩, ⟨_, hy⟩⟩
  have hv := (pair_components_inj (hx.symm.trans hy)).1
  have hc := Conv.psubst_right (σ := consSub .empty (consSub .unitTy varSub)) hv
  exact nomatch conv_typeHead_eq hc rfl rfl

/-! ## Arity-indexed linear functions

Jenkins, Marmaduke and Stump's *Simulating Large Eliminations in Cedille*
uses arity-indexed functions to illustrate type computation. Here polynomial
induction yields equations in the calculus's own definitional conversion.
-/

private abbrev U := Term.univ 0
private abbrev family := Term.pi .omega U (.pi .omega U U)
private abbrev layer := Term.sumTy .unitTy family

/-- A tail-recursive algebra builds the arrow chain while using its recursive function once. -/
private def naryStep : Term :=
  .lam .one layer (.caseSum .one family .unitTy family (.var 0)
    (.unitElim family (.var 0) (.lam .omega U (.lam .omega U (.var 0))))
    (.lam .omega U (.lam .omega U
      (.app .omega (.app .omega (.var 2) (.var 1)) (.pi .one (.var 1) (.var 1))))))

private def naryFrom (n A R : Term) : Term :=
  .app .omega (.app .omega (foldBox ppolyNat .unitTy family naryStep n) A) R

/-- The type of an `n`-argument linear function on `A`, defined by polynomial induction. -/
def naryTy (n A : Term) : Term := naryFrom n A A

def nary : Term := .lam .one natTy (.lam .omega U (naryTy (.var 1) (.var 0)))

private abbrev arrow (A R : Term) : Term := .pi .one A (rename (· + 1) R)

private theorem family_wf (Γ : Ctx) : HasZeroType Γ family (.univ 1) :=
  .pi (.univ _) (.pi (.univ _) (.univ _))

private theorem layer_wf (Γ : Ctx) : HasZeroType Γ layer (.univ 1) :=
  .sumTy .unitTy (family_wf _)

private theorem naryStep_typed : HasQType [] [] naryStep (.pi .one layer family) := by
  let Δ : Ctx := [layer]
  have h0 : HasQType Δ [.one] (.var 0) layer :=
    HasQTypeM.var (i := 0) (A₀ := layer) rfl (layer_wf _)
  have hbase : HasQType (.unitTy :: Δ) [.one, .zero]
      (.unitElim family (.var 0) (.lam .omega U (.lam .omega U (.var 0)))) family := by
    have hr : HasQType [U, U, .unitTy, layer] [.omega, .omega, .zero, .zero] (.var 0) U :=
      .subUsage (HasQTypeM.var (i := 0) (A₀ := U) rfl (.univ 0))
        (.cons .one_omega (.cons .zero_omega (subUsage_refl _)))
    exact HasQTypeM.unitElim (family_wf _)
      (HasQTypeM.var (i := 0) (A₀ := .unitTy) rfl .unitTy)
      (HasQTypeM.lam (.univ _) (.pi (.univ _) (.univ _)) (.lam (.univ _) (.univ _) hr))
  have hsucc : HasQType (family :: Δ) [.one, .zero]
      (.lam .omega U (.lam .omega U
        (.app .omega (.app .omega (.var 2) (.var 1)) (.pi .one (.var 1) (.var 1))))) family := by
    let Ξ : Ctx := [U, U, family, layer]
    have hrec : HasQType Ξ [.zero, .zero, .one, .zero] (.var 2) family :=
      HasQTypeM.var (i := 2) (A₀ := family) rfl (family_wf _)
    have hA : HasQType Ξ [.zero, .one, .zero, .zero] (.var 1) U :=
      HasQTypeM.var (i := 1) (A₀ := U) rfl (.univ 0)
    have hR : HasZeroType (.var 1 :: Ξ) (.var 1) U :=
      HasQTypeM.var (i := 1) (A₀ := U) rfl (.univ 0)
    have hbody := HasQTypeM.app (HasQTypeM.app hrec hA)
      (HasQTypeM.pi (q := .one) (σ := .one) (demote_to_zero hA) hR)
    exact HasQTypeM.lam (.univ _) (.pi (.univ _) (.univ _)) (.lam (.univ _) (.univ _)
      (.subUsage hbody (.cons .zero_omega (subUsage_refl _))))
  exact HasQTypeM.lam (layer_wf _) (family_wf _)
    (HasQTypeM.caseSum (by decide : Grade.one ≠ .zero) .unitTy (family_wf _)
      (family_wf _) h0 hbase hsucc)

theorem nary_typed : HasQType [] [] nary (.pi .one natTy (.pi .omega (.univ 0) (.univ 0))) := by
  let Γ : Ctx := [U, natTy]
  have hn : HasQType Γ [.zero, .one] (.var 1) natTy :=
    HasQTypeM.var (i := 1) (A₀ := natTy) rfl HasQTypeM.natTy_wf
  have hA : HasQType Γ [.one, .zero] (.var 0) U :=
    HasQTypeM.var (i := 0) (A₀ := U) rfl (.univ 0)
  have hf := foldBox_typed (P := ppolyNat) (γ_s := [.zero, .zero]) rfl HasQTypeM.unitTy (family_wf Γ)
    (show HasQType Γ [.zero, .zero] naryStep (.pi .one layer family) from
      hasQTypeM_weaken_prefix Γ naryStep_typed) hn
  exact HasQTypeM.lam HasQTypeM.natTy_wf (.pi (.univ _) (.univ _)) (.lam (.univ _) (.univ _) (.app (.app hf hA) hA))

/-- The internal type family computes the same expression at arbitrary open arguments. -/
theorem nary_applied (n A : Term) :
    PureSteps (.app .omega (.app .one nary n) A) (naryTy n A) := by
  have h : PureSteps (.app .omega (.app .one nary (.var 1)) (.var 0)) (naryTy (.var 1) (.var 0)) :=
    pureSteps_of_pureRunSteps (k := 2) rfl
  have hs := h.psubst (consSub A (consSub n varSub))
  simpa only [naryTy, naryFrom, psubst, psubst_foldBox, consSub,
    psubst_closed _ (show scopedBelow 0 nary = true from rfl),
    psubst_closed _ (show scopedBelow 0 naryStep = true from rfl)] using hs

theorem naryTy_typed {Γ γn γA n A} (hn : HasQType Γ γn n natTy)
    (hA : HasQType Γ γA A (.univ 0)) :
    HasQType Γ (addVec γn (scaleVec .omega γA)) (naryTy n A) (.univ 0) := by
  have hf : HasQType Γ (zeroVec Γ.length) nary (.pi .one natTy (.pi .omega U U)) := by
    simpa only [List.append_nil, rename_closed _ (show scopedBelow 0 nary = true from rfl),
      rename_closed _ (show scopedBelow 0 (.pi .one natTy (.pi .omega U U)) = true from rfl)] using
        hasQTypeM_weaken_prefix Γ nary_typed
  have h := HasQTypeM.app (HasQTypeM.app hf hn) hA
  have ht := subject_reductionM_steps h (pureSteps_to_steps (nary_applied n A))
  simpa only [Mode.toGrade, Grade.one_mul, scaleVec_one, ← hasQTypeM_length hn, zero_addVec, subst0, psubst] using ht

private theorem naryFrom_zero (A R : Term) : PureSteps (naryFrom zeroNat A R) R := by
  have h : PureSteps (naryFrom zeroNat (.var 1) (.var 0)) (.var 0) :=
    pureSteps_of_pureRunSteps (k := 14) rfl
  have hs := h.psubst (consSub R (consSub A varSub))
  simpa only [naryFrom, psubst_foldBox, naryStep, zeroNat, succNat, rename, psubst, liftSub, consSub] using hs

private theorem naryFrom_succ (n A R : Term) :
    PureSteps (naryFrom (succNat n) A R) (naryFrom n A (arrow A R)) := by
  have h : PureSteps (naryFrom (succNat (.var 2)) (.var 1) (.var 0))
      (naryFrom (.var 2) (.var 1) (arrow (.var 1) (.var 0))) :=
    pureSteps_of_pureRunSteps (k := 12) rfl
  have hs := h.psubst (consSub R (consSub A (consSub n varSub)))
  simpa only [naryFrom, psubst_foldBox, naryStep, zeroNat, succNat, rename, psubst, liftSub, consSub] using hs

/-- A right-associated chain of linear arguments with result type `R`. -/
def arrows : Nat → Term → Term → Term
  | 0, _, R => R
  | k + 1, A, R => arrow A (arrows k A R)

private theorem arrows_acc (k : Nat) (A R : Term) :
    arrows k A (arrow A R) = arrow A (arrows k A R) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (arrow A) ih

private theorem naryFrom_literal (k : Nat) (A R : Term) :
    PureSteps (naryFrom (natLit k) A R) (arrows k A R) := by
  induction k generalizing R with
  | zero => exact naryFrom_zero A R
  | succ k ih =>
    apply (naryFrom_succ _ A R).trans
    change PureSteps _ (arrow A (arrows k A R))
    rw [← arrows_acc]
    exact ih (arrow A R)

theorem nary_literal (k : Nat) (A : Term) : PureSteps (naryTy (natLit k) A) (arrows k A A) :=
  naryFrom_literal k A A

private theorem arrow_congr (A : Term) {R S : Term} (hc : Conv R S) :
    Conv (arrow A R) (arrow A S) :=
  Conv.map (fun h => ParRed.pi (.refl _) (h.rename (· + 1))) hc

theorem nary_zero (A : Term) : Conv (naryTy (natLit 0) A) A := pureSteps_to_conv (naryFrom_zero A A)

theorem nary_succ (k : Nat) (A : Term) :
    Conv (naryTy (natLit (k + 1)) A) (.pi .one A (rename (· + 1) (naryTy (natLit k) A))) :=
  (pureSteps_to_conv (naryFrom_literal (k + 1) A A)).trans
    (arrow_congr A (pureSteps_to_conv (naryFrom_literal k A A)).symm)

theorem naryTy_wf {Γ A n} (hn : HasZeroType Γ n natTy) (hA : HasZeroType Γ A (.univ 0)) :
    HasZeroType Γ (naryTy n A) (.univ 0) := by
  have hstep : HasZeroType Γ naryStep (.pi .one layer family) := by
    have hw := demote_to_zero (hasQTypeM_weaken_prefix Γ naryStep_typed)
    simpa only [List.append_nil, rename_closed _ (show scopedBelow 0 naryStep = true from rfl),
      rename_closed _ (show scopedBelow 0 (.pi .one layer family) = true from rfl)] using hw
  have hf := foldBox_typed (P := ppolyNat) (γ_s := zeroVec Γ.length) (zeroVec_length _)
    HasQTypeM.unitTy (family_wf Γ) (by rw [scaleVec_zeroVec]; exact hstep) hn
  have ha := HasQTypeM.app (σ := .zero) (HasQTypeM.app (σ := .zero) hf hA) hA
  simpa only [naryTy, naryFrom, HasZeroType, Mode.toGrade, Grade.zero_mul, scaleVec_zero, zeroVec_length,
    addVec_zeroVec, subst0, psubst] using ha

/-- The linear identity inhabits the computed unary function type. -/
def naryId (A : Term) : Term := .lam .one A (.var 0)

theorem naryId_typed {A} (hA : HasZeroType [] A (.univ 0)) :
    HasQType [] [] (naryId A) (naryTy (natLit 1) A) := by
  have hA' := hasQTypeM_weaken0 (W := A) hA
  have hi : HasQType [] [] (naryId A) (arrow A A) :=
    HasQTypeM.lam hA hA' (HasQTypeM.var (i := 0) (A₀ := A) rfl hA')
  exact hi.conv (naryTy_wf (.natLit_typed _) hA) (pureSteps_to_conv (nary_literal 1 A)).symm

/-- A single application lowers the arity by one, using ordinary type conversion. -/
theorem naryApply {Γ γf γa f a A} (k : Nat) (hA : HasZeroType Γ A (.univ 0))
    (hf : HasQType Γ γf f (naryTy (natLit (k + 1)) A)) (ha : HasQType Γ γa a A) :
    HasQType Γ (addVec γf γa) (.app .one f a) (naryTy (natLit k) A) := by
  have hR := naryTy_wf (HasQTypeM.natLit_typed k) hA
  have hfun := hf.conv (HasQTypeM.pi hA (hasQTypeM_weaken0 (W := A) hR)) (nary_succ k A)
  simpa only [Mode.toGrade, Grade.one_mul, scaleVec_one, subst0_rename_one] using HasQTypeM.app hfun ha

theorem naryId_beta (A a : Term) : PureSteps (.app .one (naryId A) a) a :=
  .single .appBeta

end DisplayedSelf.Core.Parametricity
