/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Audit
import DisplayedSelf.Functorial
import DisplayedSelf.Core
import DisplayedSelf.Mixin

/-!
# Cross-Part Synthesis Bridge (`DisplayedSelf.Bridge`)

The five theorems connect the audit, polynomial descriptions, graded core, and dependent
object model: Sections 1 and 5 derive cross-part transport theorems (`evalAuditGrade_*`,
`framed_box_field_canonicity`, `selfTrue_field_base`, `ledger_init_after_hook`), while
Sections 2–4 act as typed synthesis junctions inheriting their component hypotheses.

* `graded_regularity_bridge` relates grade evaluation and exact formation to QTT regularity.
* `self_reduction_vs_isect_bridge` relates contextual self-type counterexamples to graded
  preservation and universe-polymorphic Stump induction.
* `nbe_divergence_vs_box_consistency_bridge` includes `internal_displayed_induction_open`,
  operational canonicity for both eliminators, and `closed_nat_eq_iff`.
* `functorial_adequacy_dilemma_bridge` connects `closed_box_canonicity_unique` and duplication
  to function-space non-surjectivity, `QueryTree.no_section`, and `no_peano_of_list_enumerable`.
* `full_stack_open_mixin_bridge` includes `framed_box_field_canonicity`, `selfTrue_field_base`,
  and `ledger_init_after_hook` alongside source and runtime two-way dispatch.
-/

namespace DisplayedSelf.Bridge

open DisplayedSelf.Audit
open DisplayedSelf.Functorial
open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

/-! ## 1. Semiring Evaluation Homomorphism & Graded Regularity Bridge -/

/-- Evaluates closed grade expressions from `Audit.GradedMLTT.Term` into `{0, 1, ω}`. -/
def evalAuditGrade : GradedMLTT.Term → Option Grade
  | .zero    => some .zero
  | .one     => some .one
  | .add g h => Option.bind (evalAuditGrade g) fun q₁ => Option.map (Grade.add q₁) (evalAuditGrade h)
  | .mul g h => Option.bind (evalAuditGrade g) fun q₁ => Option.map (Grade.mul q₁) (evalAuditGrade h)
  | _        => none

/-- Quotient semiring projection `ℕ → {0, 1, ω}` (`0 ↦ 0`, `1 ↦ 1`, `n + 2 ↦ ω`). -/
def ofNatGrade : Nat → Grade
  | 0     => .zero
  | 1     => .one
  | _ + 2 => .omega

theorem ofNatGrade_add : (m n : Nat) → ofNatGrade (m + n) = Grade.add (ofNatGrade m) (ofNatGrade n)
  | 0, 0 | 0, 1 | 0, _ + 2 | 1, 0 | 1, 1 | 1, _ + 2 | _ + 2, 0 | _ + 2, 1 | _ + 2, _ + 2 => rfl

theorem ofNatGrade_mul : (m n : Nat) → ofNatGrade (m * n) = Grade.mul (ofNatGrade m) (ofNatGrade n)
  | 0, _ | 1, 0 | 1, 1 | 1, _ + 2 | _ + 2, 0 | _ + 2, 1 => by simp [ofNatGrade, Grade.mul]
  | _ + 2, _ + 2 => by simp only [Nat.mul_succ, Nat.add_succ]; rfl

/-- Semiring homomorphism laws for `evalAuditGrade` (`0 ↦ 0`, `1 ↦ 1`, `1 + 1 ↦ ω`, preserving `+` and `·`). -/
theorem evalAuditGrade_hom :
    evalAuditGrade .zero = some .zero ∧
    evalAuditGrade .one = some .one ∧
    evalAuditGrade (.add .one .one) = some .omega ∧
    (∀ g h q₁ q₂,
      evalAuditGrade g = some q₁ → evalAuditGrade h = some q₂ →
      evalAuditGrade (.add g h) = some (Grade.add q₁ q₂) ∧
      evalAuditGrade (.mul g h) = some (Grade.mul q₁ q₂)) :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ hg hh => by simp [evalAuditGrade, hg, hh]⟩

theorem evalAuditGrade_factors_through_nat {g : GradedMLTT.Term} {q : Grade}
    (h : evalAuditGrade g = some q) : q = ofNatGrade (GradedMLTT.evalGrade g) := by
  induction g generalizing q with
  | zero => simp [evalAuditGrade] at h; subst h; rfl
  | one  => simp [evalAuditGrade] at h; subst h; rfl
  | add g₁ g₂ ih₁ ih₂ =>
    match hg₁ : evalAuditGrade g₁, hg₂ : evalAuditGrade g₂ with
    | some q₁, some q₂ =>
      simp only [evalAuditGrade, hg₁, hg₂, Option.bind_some, Option.map_some, Option.some.injEq] at h
      subst h; simp [GradedMLTT.evalGrade, ofNatGrade_add, ih₁ hg₁, ih₂ hg₂]
    | none, _ | some _, none => simp [evalAuditGrade, hg₁, hg₂] at h
  | mul g₁ g₂ ih₁ ih₂ =>
    match hg₁ : evalAuditGrade g₁, hg₂ : evalAuditGrade g₂ with
    | some q₁, some q₂ =>
      simp only [evalAuditGrade, hg₁, hg₂, Option.bind_some, Option.map_some, Option.some.injEq] at h
      subst h; simp [GradedMLTT.evalGrade, ofNatGrade_mul, ih₁ hg₁, ih₂ hg₂]
    | none, _ | some _, none => simp [evalAuditGrade, hg₁, hg₂] at h
  | _ => simp [evalAuditGrade] at h

/-- Directed algebraic reduction steps on `Audit.GradedMLTT` grade expressions. -/
inductive AuditGradeStep : GradedMLTT.Term → GradedMLTT.Term → Prop where
  | addZeroL (g : GradedMLTT.Term) : AuditGradeStep (.add .zero g) g
  | addZeroR (g : GradedMLTT.Term) : AuditGradeStep (.add g .zero) g
  | mulZeroL (g : GradedMLTT.Term) : AuditGradeStep (.mul .zero g) .zero
  | mulZeroR (g : GradedMLTT.Term) : AuditGradeStep (.mul g .zero) .zero
  | mulOneL  (g : GradedMLTT.Term) : AuditGradeStep (.mul .one g) g
  | mulOneR  (g : GradedMLTT.Term) : AuditGradeStep (.mul g .one) g
  | addAssoc (g₁ g₂ g₃ : GradedMLTT.Term) : AuditGradeStep (.add (.add g₁ g₂) g₃) (.add g₁ (.add g₂ g₃))
  | mulAssoc (g₁ g₂ g₃ : GradedMLTT.Term) : AuditGradeStep (.mul (.mul g₁ g₂) g₃) (.mul g₁ (.mul g₂ g₃))
  | distribL (g₁ g₂ g₃ : GradedMLTT.Term) : AuditGradeStep (.mul g₁ (.add g₂ g₃)) (.add (.mul g₁ g₂) (.mul g₁ g₃))
  | distribR (g₁ g₂ g₃ : GradedMLTT.Term) : AuditGradeStep (.mul (.add g₁ g₂) g₃) (.add (.mul g₁ g₃) (.mul g₂ g₃))
  | congAddL {g₁ g₁' g₂ : GradedMLTT.Term} : AuditGradeStep g₁ g₁' → AuditGradeStep (.add g₁ g₂) (.add g₁' g₂)
  | congAddR {g₁ g₂ g₂' : GradedMLTT.Term} : AuditGradeStep g₂ g₂' → AuditGradeStep (.add g₁ g₂) (.add g₁ g₂')
  | congMulL {g₁ g₁' g₂ : GradedMLTT.Term} : AuditGradeStep g₁ g₁' → AuditGradeStep (.mul g₁ g₂) (.mul g₁' g₂)
  | congMulR {g₁ g₂ g₂' : GradedMLTT.Term} : AuditGradeStep g₂ g₂' → AuditGradeStep (.mul g₁ g₂) (.mul g₁ g₂')

theorem evalAuditGrade_preserves_step {g g' : GradedMLTT.Term} {q : Grade}
    (heval : evalAuditGrade g = some q) (hstep : AuditGradeStep g g') :
    evalAuditGrade g' = some q := by
  induction hstep generalizing q with
  | addZeroL b | addZeroR b | mulZeroL b | mulZeroR b | mulOneL b | mulOneR b =>
    cases hb : evalAuditGrade b <;> simp [evalAuditGrade, hb] at heval ⊢; exact heval
  | addAssoc a b c =>
    cases ha : evalAuditGrade a <;> cases hb : evalAuditGrade b <;> cases hc : evalAuditGrade c <;>
      simp [evalAuditGrade, ha, hb, hc, Grade.add_assoc] at heval ⊢; exact heval
  | mulAssoc a b c =>
    cases ha : evalAuditGrade a <;> cases hb : evalAuditGrade b <;> cases hc : evalAuditGrade c <;>
      simp [evalAuditGrade, ha, hb, hc, Grade.mul_assoc] at heval ⊢; exact heval
  | distribL a b c =>
    cases ha : evalAuditGrade a <;> cases hb : evalAuditGrade b <;> cases hc : evalAuditGrade c <;>
      simp [evalAuditGrade, ha, hb, hc, Grade.left_distrib] at heval ⊢; exact heval
  | distribR a b c =>
    cases ha : evalAuditGrade a <;> cases hb : evalAuditGrade b <;> cases hc : evalAuditGrade c <;>
      simp [evalAuditGrade, ha, hb, hc, Grade.right_distrib] at heval ⊢; exact heval
  | @congAddL g₁ _ g₂ _ ih =>
    cases h1 : evalAuditGrade g₁ <;> cases h2 : evalAuditGrade g₂ <;>
      simp [evalAuditGrade, h1, h2] at heval; simp [evalAuditGrade, ih h1, h2, heval]
  | @congAddR g₁ g₂ _ _ ih =>
    cases h1 : evalAuditGrade g₁ <;> cases h2 : evalAuditGrade g₂ <;>
      simp [evalAuditGrade, h1, h2] at heval; simp [evalAuditGrade, h1, ih h2, heval]
  | @congMulL g₁ _ g₂ _ ih =>
    cases h1 : evalAuditGrade g₁ <;> cases h2 : evalAuditGrade g₂ <;>
      simp [evalAuditGrade, h1, h2] at heval; simp [evalAuditGrade, ih h1, h2, heval]
  | @congMulR g₁ g₂ _ _ ih =>
    cases h1 : evalAuditGrade g₁ <;> cases h2 : evalAuditGrade g₂ <;>
      simp [evalAuditGrade, h1, h2] at heval; simp [evalAuditGrade, h1, ih h2, heval]

theorem evalAuditGrade_eq_of_gradeEq {g₁ g₂ : GradedMLTT.Term} {q₁ q₂ : Grade}
    (heq : GradedMLTT.GradeEq g₁ g₂) (h₁ : evalAuditGrade g₁ = some q₁)
    (h₂ : evalAuditGrade g₂ = some q₂) : q₁ = q₂ := by
  rw [evalAuditGrade_factors_through_nat h₁, evalAuditGrade_factors_through_nat h₂, heq.eval_eq]

/-- Grade evaluation factors through natural-number semantics. Exact formation grades in the audit
calculus explain its regularity counterexample, while both modes of the graded core satisfy regularity. -/
theorem graded_regularity_bridge :
    (type_of% @evalAuditGrade_hom) ∧
    (type_of% @evalAuditGrade_factors_through_nat) ∧
    (type_of% @evalAuditGrade_preserves_step) ∧
    (type_of% @evalAuditGrade_eq_of_gradeEq) ∧
    (type_of% @GradedMLTT.formation_grade_exact) ∧
    (type_of% @GradedMLTT.regularity_refuted_of_grade_ne_two) ∧
    (type_of% @GradedMLTT.regularity_refuted_any_type) ∧
    (type_of% @qtt_type_regularity) ∧
    (type_of% @zero_grade_double_occurrence_regular) :=
  ⟨@evalAuditGrade_hom,
   @evalAuditGrade_factors_through_nat,
   @evalAuditGrade_preserves_step,
   @evalAuditGrade_eq_of_gradeEq,
   @GradedMLTT.formation_grade_exact,
   @GradedMLTT.regularity_refuted_of_grade_ne_two,
   @GradedMLTT.regularity_refuted_any_type,
   @qtt_type_regularity,
   @zero_grade_double_occurrence_regular⟩

/-! ## 2. Self-Type `HeadStep` Failures vs. Zero-Cost Dependent Intersections Bridge -/

/-- Concrete preservation and zero-step erasure witness on `.isectBase selfTrue`. -/
theorem isectBase_selfTrue_preserves_and_erases_zero_steps :
    HasQType [] [] (.isectBase DependentIsect.selfTrue) boolTy ∧
    Step (.isectBase DependentIsect.selfTrue) trueB ∧
    HasQType [] [] trueB boolTy ∧
    erase (.isectBase DependentIsect.selfTrue) = erase trueB := by
  have hbase : HasQType [] [] (.isectBase DependentIsect.selfTrue) boolTy :=
    HasQTypeM.isectBase DependentIsect.isect_zero_cost_erasure.2.1
  have hstep : Step (.isectBase DependentIsect.selfTrue) trueB := Step.isectBaseBeta
  exact ⟨hbase, hstep, subject_reduction hbase hstep, rfl⟩

/-- The self-let fails after a head step in every context. Core multistep preservation covers both
modes, including the zero-cost projections and the universe-polymorphic induction principle. -/
theorem self_reduction_vs_isect_bridge :
    (type_of% @SelfTypesAreGreat.subject_reduction_fails_selfLet_in_context) ∧
    (type_of% @SelfTypesAreGreat.subject_reduction_fails_propagating_app_headStep) ∧
    (type_of% @subject_reductionM_steps) ∧
    (type_of% @DependentIsect.isect_zero_cost_erasure) ∧
    (type_of% @isectBase_selfTrue_preserves_and_erases_zero_steps) ∧
    (type_of% @DependentIsect.stump_isect_induction) ∧
    (type_of% @DependentIsect.indCNat_toNat_all) :=
  ⟨@SelfTypesAreGreat.subject_reduction_fails_selfLet_in_context,
   @SelfTypesAreGreat.subject_reduction_fails_propagating_app_headStep,
   @subject_reductionM_steps,
   @DependentIsect.isect_zero_cost_erasure,
   @isectBase_selfTrue_preserves_and_erases_zero_steps,
   @DependentIsect.stump_isect_induction,
   @DependentIsect.indCNat_toNat_all⟩

/-! ## 3. Deadlock, NbE Divergence, & Curry Paradox vs. WHNF `box P`, `indBox`, & Consistency -/

/-- No closed term (in mode `0` or `1`) inhabits `Eq (box ppolyNat) (natLit 0) (natLit 1)`. -/
theorem no_closed_eq_box_zero_one (σ : Mode) (γ : Usage) (p : Term) :
    ¬ HasQTypeM σ [] γ p (.eqTy natTy (natLit 0) (natLit 1)) := by
  intro hp
  have hneq : HasQTypeM σ [] (zeroVec 0) FunctorialBox.directBoxZeroNeOne
      (.pi .omega (.eqTy natTy (natLit 0) (natLit 1)) .empty) := by
    cases σ with
    | zero => exact demote_to_zero FunctorialBox.direct_indBox_zero_ne_one
    | one  => exact FunctorialBox.direct_indBox_zero_ne_one
  have hp' : HasQTypeM (σ.mul (Mode.ofGrade .omega)) [] γ p
      (.eqTy natTy (natLit 0) (natLit 1)) := by cases σ <;> exact hp
  exact Consistency.logical_consistency σ _ _ (HasQTypeM.app hneq hp')

/-- The audit records divergence and the stable guarded paradox. In the core, polynomial boxes are
weak-head types, their eliminators compute on every closed input, and closed equality separates numerals. -/
theorem nbe_divergence_vs_box_consistency_bridge :
    (type_of% @PiSigmaSelf.bootstrap_deadlock_checkNone_unconditional) ∧
    (type_of% @PiSigmaSelf.displayed_unit_nbe_diverges_for_all_fuel) ∧
    (type_of% @PiSigmaSelf.curry_paradox_lambda_guarded) ∧
    (type_of% @PiSigmaSelf.curry_paradox_lambda_guarded_stable) ∧
    (type_of% @FunctorialBox.box_is_whnf_and_unit_id_checks) ∧
    (type_of% @FunctorialBox.internal_displayed_induction_open) ∧
    (type_of% @FunctorialBox.elimBox_roll_beta) ∧
    (type_of% @Consistency.closed_indBox_canonicity_steps) ∧
    (type_of% @Consistency.closed_foldBox_canonicity_steps) ∧
    (type_of% @FunctorialBox.direct_indBox_zero_ne_one) ∧
    (type_of% @Consistency.logical_consistency) ∧
    (type_of% @Consistency.closed_nat_eq_iff) :=
  ⟨@PiSigmaSelf.bootstrap_deadlock_checkNone_unconditional,
   @PiSigmaSelf.displayed_unit_nbe_diverges_for_all_fuel,
   @PiSigmaSelf.curry_paradox_lambda_guarded,
   @PiSigmaSelf.curry_paradox_lambda_guarded_stable,
   @FunctorialBox.box_is_whnf_and_unit_id_checks,
   @FunctorialBox.internal_displayed_induction_open,
   @FunctorialBox.elimBox_roll_beta,
   @Consistency.closed_indBox_canonicity_steps,
   @Consistency.closed_foldBox_canonicity_steps,
   @FunctorialBox.direct_indBox_zero_ne_one,
   @Consistency.logical_consistency,
   @Consistency.closed_nat_eq_iff⟩

/-! ## 4. Functorial Adequacy, Universal Linearity, & Function-Space Dilemma Bridge -/

/-- Finite tries and polynomial duplication coexist with universe-polymorphic linearity. Reification
classifies closed boxes up to conversion, transferring the diagonal obstruction to their evaluators. -/
theorem functorial_adequacy_dilemma_bridge :
    (∀ (A : Desc.BaseCode) (D : Desc.Desc),
        Nonempty (Desc.Equiv (Desc.evalBase A → Desc.Mu D) (Desc.Mu (Dilemma.trieDesc A D)))) ∧
    (type_of% @Dilemma.dupFinDomFunc_diag) ∧
    (type_of% @FunctorialBox.linear_dup_box) ∧
    (type_of% @Consistency.universal_linear_metatheory_summary) ∧
    (type_of% @FunctorialBox.reifyMu_typed) ∧
    (type_of% @FunctorialBox.dupBox_reifyMu_pureSteps) ∧
    (type_of% @Consistency.closed_box_duplication_steps) ∧
    (type_of% @FunctorialBox.reifyMu_conv_iff) ∧
    (type_of% @Consistency.closed_box_canonicity_unique) ∧
    (type_of% @Dilemma.no_surjection_desc_adt_to_fun) ∧
    (type_of% @Consistency.no_surjection_closed_box_to_fun) ∧
    (type_of% @Dilemma.QueryTree.no_section) ∧
    (type_of% @Dilemma.no_peano_of_list_enumerable) :=
  ⟨fun A D => ⟨Dilemma.finTrie_iso A D⟩,
   @Dilemma.dupFinDomFunc_diag,
   @FunctorialBox.linear_dup_box,
   @Consistency.universal_linear_metatheory_summary,
   @FunctorialBox.reifyMu_typed,
   @FunctorialBox.dupBox_reifyMu_pureSteps,
   @Consistency.closed_box_duplication_steps,
   @FunctorialBox.reifyMu_conv_iff,
   @Consistency.closed_box_canonicity_unique,
   @Dilemma.no_surjection_desc_adt_to_fun,
   @Consistency.no_surjection_closed_box_to_fun,
   @Dilemma.QueryTree.no_section,
   @Dilemma.no_peano_of_list_enumerable⟩

/-! ## 5. Full-Stack Open-Mixin + Core + Functorial Integration Bridge -/

/-- A field of polynomial box type keeps both its instantiated value and its unique
initial-algebra representative through every sequence of disjoint overrides. -/
theorem framed_box_field_canonicity {T : Mixin.Tele} {obj : Mixin.ObjVal} {label : String}
    {q : Grade} {v : Term} {P : Dilemma.PolyDesc} {cone : List String} (layers : List Mixin.MixinLayer)
    (hw : Mixin.WellTypedObj T obj) (hl : Mixin.lookupInstField T obj label = some (q, v, .box (ofPolyDesc P) .unitTy))
    (hc : Mixin.fieldObligationCone T obj label = some cone)
    (hd : ∀ M ∈ layers, ∀ l ∈ cone, Mixin.Telescope.findOverride M.overrides l = none) :
    Mixin.lookupInstField (layers.foldl Mixin.extendTele T) (layers.foldl Mixin.applyMixin obj) label =
      some (q, v, .box (ofPolyDesc P) .unitTy) ∧
    ∃ m : Desc.Mu P.toDesc, Conv v (FunctorialBox.reifyMu P m) ∧
      ∀ m', Conv v (FunctorialBox.reifyMu P m') → m' = m := by
  obtain ⟨_, _, _, before, after, typed⟩ := Mixin.dependent_mixin_frame_layers layers hw hc hd
  rw [hl] at before
  cases before
  exact ⟨after, Consistency.closed_box_canonicity_unique .zero [] P v
    (Mixin.Telescope.wellTypedField_to_zero typed)⟩

/-- Reading the base of any closed, well-typed refined flag yields true up to conversion. -/
theorem selfTrue_field_base {T : Mixin.Tele} {obj : Mixin.ObjVal} {label : String} {q : Grade} {v : Term}
    (hw : Mixin.WellTypedObj T obj) (hl : Mixin.lookupInstField T obj label = some (q, v, DependentIsect.SelfTrueBool)) :
    Conv (.isectBase v) trueB :=
  Consistency.closed_selfTrue_base (Mixin.Telescope.wellTypedField_to_zero (Mixin.Telescope.wellTypedObj_lookup hw hl))

/-- The ledger's initial state retains its unique representation when the hook changes. -/
theorem ledger_init_after_hook :
    Mixin.lookupInstField Mixin.ledgerTele (Mixin.applyMixin Mixin.baseLedger Mixin.overrideGenHookMixin) "init" =
      some (.one, natLit 2, natTy) ∧
    ∃ m : Desc.Mu Dilemma.polyNat.toDesc, Conv (natLit 2) (FunctorialBox.reifyMu Dilemma.polyNat m) ∧
      ∀ m', Conv (natLit 2) (FunctorialBox.reifyMu Dilemma.polyNat m') → m' = m := by
  apply framed_box_field_canonicity (T := Mixin.ledgerTele) (obj := Mixin.baseLedger) (P := Dilemma.polyNat)
    (cone := ["init", "State"]) [Mixin.overrideGenHookMixin] Mixin.baseLedger_wellTyped rfl rfl
  intro M hM l hl
  obtain rfl : M = Mixin.overrideGenHookMixin := List.mem_singleton.mp hM
  rcases List.mem_cons.mp hl with rfl | hl
  · rfl
  · obtain rfl := List.mem_singleton.mp hl; rfl

/-- Linear method calls, late-bound overrides, dependent framing, runtime erasure, and polynomial
canonicity meet in one ledger. Either side of a mutually recursive suite observes the other’s override. -/
theorem full_stack_open_mixin_bridge :
    (type_of% @Mixin.baseLedger_reifies_to_sigma) ∧
    (type_of% @Mixin.override_hook_late_binds_entry_and_frames_init_ok) ∧
    (type_of% @Mixin.ledger_entry_steps) ∧
    (type_of% @Mixin.baseLedger_erasure_unboxed) ∧
    (type_of% @Mixin.eraseObj_frame_layers) ∧
    (type_of% @Mixin.mutual_override_typed) ∧
    (type_of% @Mixin.mutual_override_dispatch) ∧
    (type_of% @Mixin.mutual_override_erasure) ∧
    (type_of% @framed_box_field_canonicity) ∧
    (type_of% @selfTrue_field_base) ∧
    (type_of% @ledger_init_after_hook) :=
  ⟨@Mixin.baseLedger_reifies_to_sigma,
   @Mixin.override_hook_late_binds_entry_and_frames_init_ok,
   @Mixin.ledger_entry_steps,
   @Mixin.baseLedger_erasure_unboxed,
   @Mixin.eraseObj_frame_layers,
   @Mixin.mutual_override_typed,
   @Mixin.mutual_override_dispatch,
   @Mixin.mutual_override_erasure,
   @framed_box_field_canonicity,
   @selfTrue_field_base,
   @ledger_init_after_hook⟩

/-- Cross-part results displayed by the project executable. -/
def summary : List (String × String) :=
  [ ("Bridge.graded_regularity_bridge",
     "Grade evaluation preserves reduction and grade equality. Exact formation grades account for the audited regularity counterexamples alongside QTT type regularity.")
  , ("Bridge.self_reduction_vs_isect_bridge",
     "The contextual and application-head failures for self types accompany multistep preservation in the graded core. Dependent intersections erase their evidence and support induction at every motive universe.")
  , ("Bridge.nbe_divergence_vs_box_consistency_bridge",
     "The bootstrap deadlock, evaluation divergence and guarded Curry witness accompany open displayed induction, operational fold and induction equations, consistency, and equality reflection for numerals.")
  , ("Bridge.functorial_adequacy_dilemma_bridge",
     "Every closed polynomial box has a unique reified value and duplicates operationally. Finite-domain tries, function-space non-surjectivity, and the absence of query-tree sections describe the limits of duplication.")
  , ("Bridge.full_stack_open_mixin_bridge",
     "Framed box fields retain their unique values and refined boolean fields project to true. Linear ledger dispatch and two-way self calls expose the effects of overriding a method before and after erasure.")
  ]

end DisplayedSelf.Bridge
