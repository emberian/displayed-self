/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.Box

/-!
# Indexed inductive families: interpretation of `interpIPoly`, `iroll`, and `indIBox`
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

variable {Pa : Term} {l : Nat}

/-- The recursive position of `ibox I D Pa`, interpreting the parameter canonically at level `l`. -/
abbrev SIB (I : PPolyDesc) (D : IPolyDesc) (l : Nat) (Pa : Term) : Term → Term → Prop :=
  SemIBoxOpen I D Pa (Canon l Pa)

/-- Height-bounded recursive position of `ibox I D Pa`. -/
abbrev SIBAt (I : PPolyDesc) (D : IPolyDesc) (l h : Nat) (Pa : Term) : Term → Term → Prop :=
  SemIBoxAtOpen I D Pa (Canon l Pa) h

/-- Open interpretation of `interpIPoly I D_root D Pa env` with the canonical parameter predicate. -/
abbrev SIPoly (I : PPolyDesc) (D_root : IPolyDesc) (l : Nat) (D : IPolyDesc) (Pa : Term)
    (env : List Term) (PX : Term → Term → Prop) : Term → Prop :=
  SemIPolyOpen I D_root SemBoxU D Pa env (Canon l Pa) PX

theorem kinterp_unitU (l : Nat) : KInterpLevel l .unitTy SemUnit :=
  .unit (.refl _) (fun _ => Iff.rfl)

theorem kinterp_boxU (l : Nat) (Q : PPolyDesc) : KInterpLevel l (.box Q .unitTy) (SemBoxU Q) :=
  kinterp_box_gen l Q (kinterp_unitU l)

/-- `ibox I D Pa i` is interpreted by `SemIBoxOpen I D Pa PPa i` for an arbitrary interpretable
parameter. -/
theorem kinterp_ibox_gen (l : Nat) (I : PPolyDesc) (D : IPolyDesc) {Pa i : Term}
    {PPa : Term → Prop} (hPa : KInterpLevel l Pa PPa) (wi : WN i) :
    KInterpLevel l (.ibox I D Pa i) (SemIBoxOpen I D Pa PPa i) := by
  obtain ⟨Pa', sP, hn⟩ := kinterpLevel_wn_type hPa
  exact .ibox (parSteps_map (f := fun x => .ibox I D x i) (fun hp => ParRed.ibox hp (.refl _)) sP)
    hn (KInterpLayer.fwd hPa sP) wi
    (fun t => ⟨semIBox_convP I D (parSteps_to_conv sP) (fun _ x => x),
      semIBox_convP I D (parSteps_to_conv sP).symm (fun _ x => x)⟩)

/-! ## Height bounds and the `iroll` introduction -/

theorem semIPoly_semIBox_bounded (I : PPolyDesc) (D : IPolyDesc) {PC : PPolyDesc → Term → Prop}
    {Pa : Term} {PPa : Term → Prop}
    (D' : IPolyDesc) : ∀ (env : List Term) {v : Term},
      SemIPolyOpen I D PC D' Pa env PPa (SemIBoxOpen I D Pa PPa) v →
      ∃ h, SemIPolyOpen I D PC D' Pa env PPa (SemIBoxAtOpen I D Pa PPa h) v := by
  induction D' with
  | void => intro env v hv; exact ⟨0, hv⟩
  | unit => intro env v hv; exact ⟨0, hv⟩
  | constBox Q => intro env v hv; exact ⟨0, hv⟩
  | param => intro env v hv; exact ⟨0, hv⟩
  | recVar idx => intro env v hv; exact hv
  | existsIdx P_k D' ih =>
    intro env v hv
    rcases hv with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact ⟨0, .inl h⟩
    · obtain ⟨n, hb⟩ := ih _ hb; exact ⟨n, .inr ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩⟩
  | guardEq lhs rhs D' ih =>
    intro env v hv
    rcases hv with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact ⟨0, .inl h⟩
    · obtain ⟨n, hb⟩ := ih _ hb; exact ⟨n, .inr ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩⟩
  | sum D₁ D₂ ih₁ ih₂ =>
    intro env v hv
    rcases hv with h | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩ | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩
    · exact ⟨0, .inl h⟩
    · obtain ⟨n, ha⟩ := ih₁ _ ha; exact ⟨n, .inr (.inl ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩)⟩
    · obtain ⟨n, ha⟩ := ih₂ _ ha; exact ⟨n, .inr (.inr ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩)⟩
  | prod D₁ D₂ ih₁ ih₂ =>
    intro env v hv
    rcases hv with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact ⟨0, .inl h⟩
    · obtain ⟨n₁, ha⟩ := ih₁ _ ha; obtain ⟨n₂, hb⟩ := ih₂ _ hb
      exact ⟨Nat.max n₁ n₂, .inr ⟨A₀, B₀, a, b, h, wA, wB, cA, cB,
        semIPoly_mono D₁ Pa env (fun _ x => x) (fun _ _ => semIBoxAt_mono I D Pa PPa (Nat.le_max_left n₁ n₂)) ha,
        semIPoly_mono D₂ Pa env (fun _ x => x) (fun _ _ => semIBoxAt_mono I D Pa PPa (Nat.le_max_right n₁ n₂)) hb⟩⟩

theorem semIBox_iroll (I : PPolyDesc) (D : IPolyDesc) {Pa Pb : Term} {PPa : Term → Prop}
    (hPb : WN Pb) (hc : Conv Pb Pa) {i v : Term} (hi : SemBoxU I i)
    (hv : SemIPolyOpen I D SemBoxU D Pa [i] PPa (SemIBoxOpen I D Pa PPa) v) :
    SemIBoxOpen I D Pa PPa i (.iroll I D Pb i v) :=
  let ⟨h, hv⟩ := semIPoly_semIBox_bounded I D D [i] hv
  ⟨h + 1, .inr ⟨Pb, i, v, .refl _, hPb, hc, Conv.refl i, hi, hv⟩⟩

/-! ## Semantic index environments -/

/-- `env` supplies a semantic element of `box P` at every position declared by `penv`. -/
def SemIdxEnv (penv : List PPolyDesc) (env : List Term) : Prop :=
  ∀ k P, lookupCtx penv k = some P → ∃ e, lookupCtx env k = some e ∧ SemBoxU P e

theorem semIdxEnv_nil : SemIdxEnv [] [] := fun k _ h => by cases k <;> cases h

theorem semIdxEnv_cons {penv : List PPolyDesc} {env : List Term} {P : PPolyDesc} {e : Term}
    (he : SemBoxU P e) (h : SemIdxEnv penv env) : SemIdxEnv (P :: penv) (e :: env) := by
  intro k Q hk
  cases k with
  | zero => cases hk; exact ⟨e, rfl, he⟩
  | succ k => exact h k Q hk

theorem semIdxEnv_rename {penv : List PPolyDesc} {env : List Term} (ξ : Nat → Nat)
    (h : SemIdxEnv penv env) : SemIdxEnv penv (env.map (rename ξ)) := by
  intro k P hk
  obtain ⟨e, he, hs⟩ := h k P hk
  exact ⟨rename ξ e, by rw [lookupCtx_map, he]; rfl, semBoxU_rename P ξ hs⟩

theorem wn_interpPoly_box (Q P : PPolyDesc) : WN (interpPoly Q .unitTy (.box P .unitTy)) :=
  kinterpLevel_wn_type (kinterp_interpPoly Q (kinterp_unitU 0) (kinterp_boxU 0 P))

theorem sem_evalPoly {penv : List PPolyDesc} {env : List Term} (henv : SemIdxEnv penv env) :
    ∀ (e : PolyValExpr),
      (∀ P Q, checkPolyLayer penv P Q e = true →
        SemPolyOpen Q .unitTy (.box P .unitTy) SemUnit (SemBoxU P) (evalPolyValExpr env P e)) ∧
      (∀ P, checkPolyBox penv P e = true → SemBoxU P (evalPolyValExpr env P e)) := by
  intro e
  induction e with
  | ivar k =>
    have hb : ∀ P, checkPolyBox penv P (.ivar k) = true →
        SemBoxU P (evalPolyValExpr env P (.ivar k)) := by
      intro P h
      simp only [checkPolyBox, decide_eq_true_eq] at h
      obtain ⟨e, he, hs⟩ := henv k P h
      simp only [evalPolyValExpr, he, Option.getD]; exact hs
    refine ⟨fun P Q h => ?_, hb⟩
    cases Q with
    | recVar => exact hb P (by simpa only [checkPolyLayer] using h)
    | _ => simp [checkPolyLayer] at h
  | star =>
    refine ⟨fun P Q h => ?_, fun P h => by simp [checkPolyBox] at h⟩
    cases Q with
    | unit => exact .inr (.refl _)
    | param => exact .inr (.refl _)
    | recVar => simp [checkPolyLayer, checkPolyBox] at h
    | _ => simp [checkPolyLayer] at h
  | inl P₁ P₂ e ih =>
    refine ⟨fun P Q h => ?_, fun P h => by simp [checkPolyBox] at h⟩
    cases Q with
    | sum Q₁ Q₂ =>
      simp only [checkPolyLayer, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      exact .inr (.inl ⟨_, _, _, .refl _, wn_interpPoly_box _ _, wn_interpPoly_box _ _,
        Conv.refl _, Conv.refl _, ih.1 P _ h⟩)
    | recVar => simp [checkPolyLayer, checkPolyBox] at h
    | _ => simp [checkPolyLayer] at h
  | inr P₁ P₂ e ih =>
    refine ⟨fun P Q h => ?_, fun P h => by simp [checkPolyBox] at h⟩
    cases Q with
    | sum Q₁ Q₂ =>
      simp only [checkPolyLayer, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      exact .inr (.inr ⟨_, _, _, .refl _, wn_interpPoly_box _ _, wn_interpPoly_box _ _,
        Conv.refl _, Conv.refl _, ih.1 P _ h⟩)
    | recVar => simp [checkPolyLayer, checkPolyBox] at h
    | _ => simp [checkPolyLayer] at h
  | pair P₁ P₂ e₁ e₂ ih₁ ih₂ =>
    refine ⟨fun P Q h => ?_, fun P h => by simp [checkPolyBox] at h⟩
    cases Q with
    | prod Q₁ Q₂ =>
      simp only [checkPolyLayer, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩ := h
      exact .inr ⟨_, _, _, _, .refl _, wn_interpPoly_box _ _, (wn_interpPoly_box _ _).rename _,
        Conv.refl _, Conv.refl _, ih₁.1 P _ h₁, ih₂.1 P _ h₂⟩
    | recVar => simp [checkPolyLayer, checkPolyBox] at h
    | _ => simp [checkPolyLayer] at h
  | roll P' e ih =>
    have hb : ∀ P, checkPolyBox penv P (.roll P' e) = true →
        SemBoxU P (evalPolyValExpr env P (.roll P' e)) := by
      intro P h
      simp only [checkPolyBox, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact semBox_roll _ SemUnit (wn_of_isNf rfl) (Conv.refl _) (ih.1 _ _ h)
    refine ⟨fun P Q h => ?_, hb⟩
    cases Q with
    | recVar => exact hb P (by simpa only [checkPolyLayer] using h)
    | _ => simp [checkPolyLayer] at h

theorem sem_evalBox {penv : List PPolyDesc} {env : List Term} (henv : SemIdxEnv penv env)
    {P : PPolyDesc} {e : PolyValExpr} (h : checkPolyBox penv P e = true) :
    SemBoxU P (evalPolyValExpr env P e) := (sem_evalPoly henv e).2 P h

/-! ## Interpretation of `interpIPoly` -/

theorem map_rename_id (env : List Term) : env.map (rename id) = env := by
  induction env with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, ih, rename_id']

theorem map_subst0_lift_shiftEnv (ξ : Nat → Nat) (k : Term) (env : List Term) :
    ((shiftEnv 1 env).map (rename (liftRen ξ))).map (psubst (consSub k varSub)) =
      env.map (rename ξ) := by
  simp only [shiftEnv, List.map_map]
  apply List.map_congr_left; intro x _
  exact subst0_lift_shift ξ k x

theorem subst0_lift_interpIPoly_cons (ξ : Nat → Nat) (k : Term) (I : PPolyDesc) (D D' : IPolyDesc)
    (Pa : Term) (env : List Term) :
    subst0 k (rename (liftRen ξ) (interpIPoly I D D' (rename (· + 1) Pa) (.var 0 :: shiftEnv 1 env))) =
      interpIPoly I D D' (rename ξ Pa) (k :: env.map (rename ξ)) := by
  have e := subst0_lift_shift ξ k Pa
  simp only [subst0] at e ⊢
  rw [rename_interpIPoly, psubst_interpIPoly]
  simp only [List.map_cons]
  rw [map_subst0_lift_shiftEnv, e]; rfl

theorem subst0_lift_interpIPoly (ξ : Nat → Nat) (k : Term) (I : PPolyDesc) (D D' : IPolyDesc)
    (Pa : Term) (env : List Term) :
    subst0 k (rename (liftRen ξ) (interpIPoly I D D' (rename (· + 1) Pa) (shiftEnv 1 env))) =
      interpIPoly I D D' (rename ξ Pa) (env.map (rename ξ)) := by
  have e := subst0_lift_shift ξ k Pa
  simp only [subst0] at e ⊢
  rw [rename_interpIPoly, psubst_interpIPoly, map_subst0_lift_shiftEnv, e]

/-- `interpIPoly I D D' Pa env` is interpreted by `SIPoly` for every well-formed sub-descriptor
and every semantic index environment, when the parameter is interpretable. -/
theorem kinterp_interpIPoly (I : PPolyDesc) (D : IPolyDesc) (D' : IPolyDesc) {l : Nat} :
    ∀ (penv : List PPolyDesc) (Pa : Term) (env : List Term), (∃ P, KInterpLevel l Pa P) →
      wfIPolyDesc I penv D' = true → SemIdxEnv penv env →
      KInterpLevel l (interpIPoly I D D' Pa env) (SIPoly I D l D' Pa env (SIB I D l Pa)) := by
  induction D' with
  | void => intro penv Pa env _ _ _; exact .empty (.refl _) (fun _ => Iff.rfl)
  | unit => intro penv Pa env _ _ _; exact .unit (.refl _) (fun _ => Iff.rfl)
  | constBox Q => intro penv Pa env _ _ _; exact kinterp_boxU l Q
  | param =>
    intro penv Pa env hPa _ _
    obtain ⟨_, hP⟩ := hPa
    exact canon_spec hP
  | recVar idx =>
    intro penv Pa env hPa hwf henv
    obtain ⟨_, hP⟩ := hPa
    exact kinterp_ibox_gen l I D (canon_spec hP) (semBoxU_wn I (sem_evalBox henv hwf))
  | existsIdx P_k D' ih =>
    intro penv Pa env hPa hwf henv
    simp only [wfIPolyDesc] at hwf
    refine .sigma (q := .zero) (PA := fun _ => SemBoxU P_k)
      (FB := fun ξ k => SIPoly I D l D' (rename ξ Pa) (k :: env.map (rename ξ))
        (SIB I D l (rename ξ Pa)))
      (.refl _) (fun ξ => kinterp_boxU l P_k) (fun ξ k hk => ?_) (fun s => ?_)
    · rw [subst0_lift_interpIPoly_cons]
      exact ih _ _ _ (ex_rename hPa ξ) hwf (semIdxEnv_cons hk (semIdxEnv_rename ξ henv))
    · rw [map_rename_id, rename_id']; exact Iff.rfl
  | guardEq lhs rhs D' ih =>
    intro penv Pa env hPa hwf henv
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    have wl := semBoxU_wn I (sem_evalBox (env := env) henv hwf.1.1)
    have wr := semBoxU_wn I (sem_evalBox (env := env) henv hwf.1.2)
    refine .sigma (q := .zero)
      (PA := fun ξ => SemEqOpen (rename ξ (evalPolyValExpr env I lhs))
        (rename ξ (evalPolyValExpr env I rhs)))
      (FB := fun ξ _ => SIPoly I D l D' (rename ξ Pa) (env.map (rename ξ))
        (SIB I D l (rename ξ Pa)))
      (.refl _) (fun ξ => ?_) (fun ξ k _ => ?_) (fun s => ?_)
    · exact .eqTy (.refl _) (wn_of_isNf rfl) (wl.rename ξ) (wr.rename ξ) (fun _ => Iff.rfl)
    · rw [subst0_lift_interpIPoly]
      exact ih _ _ _ (ex_rename hPa ξ) hwf.2 (semIdxEnv_rename ξ henv)
    · rw [map_rename_id, rename_id', rename_id', rename_id']; exact Iff.rfl
  | sum D₁ D₂ ih₁ ih₂ =>
    intro penv Pa env hPa hwf henv
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    exact .sumTy (.refl _) (ih₁ _ _ _ hPa hwf.1 henv) (ih₂ _ _ _ hPa hwf.2 henv) (fun _ => Iff.rfl)
  | prod D₁ D₂ ih₁ ih₂ =>
    intro penv Pa env hPa hwf henv
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    refine .sigma (q := .one)
      (PA := fun ξ => SIPoly I D l D₁ (rename ξ Pa) (env.map (rename ξ)) (SIB I D l (rename ξ Pa)))
      (FB := fun ξ _ => SIPoly I D l D₂ (rename ξ Pa) (env.map (rename ξ))
        (SIB I D l (rename ξ Pa)))
      (.refl _) (fun ξ => ?_) (fun ξ k _ => ?_) (fun s => ?_)
    · rw [rename_interpIPoly]; exact ih₁ _ _ _ (ex_rename hPa ξ) hwf.1 (semIdxEnv_rename ξ henv)
    · rw [subst0_lift_shift, rename_interpIPoly]
      exact ih₂ _ _ _ (ex_rename hPa ξ) hwf.2 (semIdxEnv_rename ξ henv)
    · rw [map_rename_id, rename_id']; exact Iff.rfl

theorem kinterp_interpIPoly_root (I : PPolyDesc) (D : IPolyDesc) (hwf : wfIPolyDesc I [I] D = true)
    {l : Nat} {Pa i : Term} (hPa : ∃ P, KInterpLevel l Pa P) (hi : SemBoxU I i) :
    KInterpLevel l (interpIPoly I D D Pa [i]) (SIPoly I D l D Pa [i] (SIB I D l Pa)) :=
  kinterp_interpIPoly I D D [I] Pa [i] hPa hwf (semIdxEnv_cons hi semIdxEnv_nil)

/-! ## Substitution algebra relative to shifted environments -/

theorem psubst_shift_n (n : Nat) {τ ρ : Nat → Term} (h : ∀ j, τ (j + n) = ρ j) (x : Term) :
    psubst τ (rename (· + n) x) = psubst ρ x := by
  rw [psubst_rename]; exact psubst_ext x h

theorem map_psubst_shiftEnv (n : Nat) {τ ρ : Nat → Term} (h : ∀ j, τ (j + n) = ρ j)
    (env : List Term) : (shiftEnv n env).map (psubst τ) = env.map (psubst ρ) := by
  simp only [shiftEnv, List.map_map]
  apply List.map_congr_left; intro x _
  exact psubst_shift_n n h x

theorem psubst_lift2_shift (n : Nat) {τ ρ : Nat → Term} (h : ∀ j, τ (j + n) = ρ j) (M : Term) :
    psubst (liftSub (liftSub τ)) (rename (liftRen (liftRen (· + n))) M) =
      psubst (liftSub (liftSub ρ)) M := by
  rw [psubst_rename]; apply psubst_ext; intro j
  match j with
  | 0 => rfl
  | 1 => rfl
  | j + 2 =>
    show rename (· + 1) (rename (· + 1) (τ (j + n))) = rename (· + 1) (rename (· + 1) (ρ j))
    rw [h]

theorem psubst_cons2_shift (n : Nat) {τ ρ : Nat → Term} (h : ∀ j, τ (j + n) = ρ j)
    (t i M : Term) :
    psubst (consSub t (consSub i τ)) (rename (liftRen (liftRen (· + n))) M) =
      psubst (consSub t (consSub i ρ)) M := by
  rw [psubst_rename]; apply psubst_ext; intro j
  match j with
  | 0 => rfl
  | 1 => rfl
  | j + 2 => exact h j

theorem psubst_lift_shift_n (n : Nat) {τ ρ : Nat → Term} (h : ∀ j, τ (j + n) = ρ j) (X : Term) :
    psubst (liftSub τ) (rename (liftRen (· + n)) X) = psubst (liftSub ρ) X := by
  rw [psubst_rename]; apply psubst_ext; intro j
  cases j with
  | zero => rfl
  | succ j =>
    show rename (· + 1) (τ (j + n)) = rename (· + 1) (ρ j)
    rw [h]

theorem psubst_allIPoly_shift (n : Nat) {τ ρ : Nat → Term} (h : ∀ j, τ (j + n) = ρ j)
    (I : PPolyDesc) (D D' : IPolyDesc) (env : List Term) (M w : Term) :
    psubst τ (allIPoly I D D' (rename (· + n) Pa) (shiftEnv n env) (rename (liftRen (liftRen (· + n))) M) w) =
      allIPoly I D D' (psubst ρ Pa) (env.map (psubst ρ)) (psubst (liftSub (liftSub ρ)) M) (psubst τ w) := by
  rw [psubst_allIPoly, map_psubst_shiftEnv n h, psubst_lift2_shift n h, psubst_shift_n n h]

theorem psubst_subst2_cons (ρ : Nat → Term) (a b M : Term) :
    psubst ρ (subst2 a b M) = psubst (consSub (psubst ρ b) (consSub (psubst ρ a) ρ)) M := by
  simp only [subst2]; rw [psubst_psubst]; apply psubst_ext; intro j
  match j with
  | 0 => rfl
  | 1 => rfl
  | j + 2 => rfl

theorem map_psubst_rename (ξ : Nat → Nat) (ρ : Nat → Term) (env : List Term) :
    (env.map (psubst ρ)).map (rename ξ) = env.map (psubst (fun j => rename ξ (ρ j))) := by
  simp only [List.map_map]
  apply List.map_congr_left; intro x _
  exact rename_psubst ξ ρ x

theorem wn_sigma_inv {q : Grade} {A B : Term} (h : WN (.sigma q A B)) : WN A ∧ WN B := by
  obtain ⟨n, hs, hn⟩ := h
  obtain ⟨A', B', rfl, sA, sB⟩ := parSteps_sigma_inv hs
  simp only [isNf, Bool.and_eq_true] at hn
  exact ⟨⟨A', sA, hn.1⟩, ⟨B', sB, hn.2⟩⟩

/-! ## World sets of substitutions -/

/-- A set of substitutions closed under post-composition with renamings. -/
def RenS (S : (Nat → Term) → Prop) : Prop := ∀ ρ ξ, S ρ → S (fun j => rename ξ (ρ j))

/-- Extension of a world set by one binder whose instances satisfy `PA`. -/
def ExtBy (S : (Nat → Term) → Prop) (PA : (Nat → Term) → Term → Prop) (ρ' : Nat → Term) : Prop :=
  ∃ a ρ, S ρ ∧ PA ρ a ∧ ρ' = consSub a ρ

theorem rename_consSub (ξ : Nat → Nat) (a : Term) (ρ : Nat → Term) :
    (fun j => rename ξ (consSub a ρ j)) = consSub (rename ξ a) (fun j => rename ξ (ρ j)) :=
  funext fun j => by cases j <;> rfl

theorem renS_extBy {S : (Nat → Term) → Prop} {PA : (Nat → Term) → Term → Prop} (hS : RenS S)
    (hPA : ∀ ρ ξ a, S ρ → PA ρ a → PA (fun j => rename ξ (ρ j)) (rename ξ a)) :
    RenS (ExtBy S PA) := by
  rintro _ ξ ⟨a, ρ, hρ, ha, rfl⟩
  exact ⟨rename ξ a, _, hS ρ ξ hρ, hPA ρ ξ a hρ ha, rename_consSub ξ a ρ⟩

theorem lift_mem_extBy {S : (Nat → Term) → Prop} {PA : (Nat → Term) → Term → Prop} (hS : RenS S)
    (h0 : ∀ ρ, S ρ → PA ρ (.var 0)) {ρ : Nat → Term} (hρ : S ρ) : ExtBy S PA (liftSub ρ) :=
  ⟨.var 0, _, hS ρ (· + 1) hρ, h0 _ (hS ρ (· + 1) hρ), liftSub_eq_cons ρ⟩

theorem extBy_proj1 {S : (Nat → Term) → Prop} {PA : (Nat → Term) → Term → Prop} {ρ' : Nat → Term}
    (h : ExtBy S PA ρ') : ∃ ρ, S ρ ∧ ∀ j, ρ' (j + 1) = ρ j := by
  obtain ⟨a, ρ, hρ, -, rfl⟩ := h
  exact ⟨ρ, hρ, fun _ => rfl⟩

theorem extBy_proj2 {S : (Nat → Term) → Prop} {PA PB : (Nat → Term) → Term → Prop}
    {ρ' : Nat → Term} (h : ExtBy (ExtBy S PA) PB ρ') : ∃ ρ, S ρ ∧ ∀ j, ρ' (j + 2) = ρ j := by
  obtain ⟨b, _, ⟨a, ρ, hρ, -, rfl⟩, -, rfl⟩ := h
  exact ⟨ρ, hρ, fun _ => rfl⟩

theorem extBy_proj3 {S : (Nat → Term) → Prop} {PA PB PC : (Nat → Term) → Term → Prop}
    {ρ' : Nat → Term} (h : ExtBy (ExtBy (ExtBy S PA) PB) PC ρ') :
    ∃ ρ, S ρ ∧ ∀ j, ρ' (j + 3) = ρ j := by
  obtain ⟨c, _, ⟨b, _, ⟨a, ρ, hρ, -, rfl⟩, -, rfl⟩, -, rfl⟩ := h
  exact ⟨ρ, hρ, fun _ => rfl⟩

/-- The trivial binder predicate. -/
def PT : (Nat → Term) → Term → Prop := fun _ _ => True

/-- Binder predicate: instances are weakly normalizing. -/
def PWN : (Nat → Term) → Term → Prop := fun _ a => WN a

/-- Binder predicate: instances are semantic elements of `interpIPoly I D D' Pa env`. -/
def PIn (I : PPolyDesc) (D : IPolyDesc) (l : Nat) (Pa : Term) (PX : Term → Term → Term → Prop)
    (D' : IPolyDesc) (env : List Term) : (Nat → Term) → Term → Prop :=
  fun ρ a => SIPoly I D l D' (psubst ρ Pa) (env.map (psubst ρ)) (PX (psubst ρ Pa)) a

theorem pIn_ren {I : PPolyDesc} {D : IPolyDesc} {PX : Term → Term → Term → Prop} {D' : IPolyDesc}
    {env : List Term}
    (hPX : ∀ ξ Pa' i t, PX Pa' i t → PX (rename ξ Pa') (rename ξ i) (rename ξ t))
    (ρ : Nat → Term) (ξ : Nat → Nat) (a : Term) (h : PIn I D l Pa PX D' env ρ a) :
    PIn I D l Pa PX D' env (fun j => rename ξ (ρ j)) (rename ξ a) := by
  have e : rename ξ (psubst ρ Pa) = psubst (fun j => rename ξ (ρ j)) Pa := rename_psubst ξ ρ Pa
  have := semIPoly_rename ξ (fun h => semBoxU_rename _ ξ h) D' (psubst ρ Pa) (env.map (psubst ρ))
    (PPa' := Canon l (rename ξ (psubst ρ Pa))) (P₁ := PX (psubst ρ Pa))
    (P₂ := PX (rename ξ (psubst ρ Pa)))
    (fun t ht => canon_rename ξ ht) (fun i t h => hPX ξ _ i t h) h
  rw [map_psubst_rename, e] at this; exact this

theorem pIn_wn {I : PPolyDesc} {D : IPolyDesc} {D' : IPolyDesc} {env : List Term}
    {ρ : Nat → Term} {a : Term} (h : PIn I D l Pa (SIB I D l) D' env ρ a) : WN a :=
  semIPoly_wn (fun h => semBoxU_wn _ h) D' _ _ (fun h => Canon.wn h)
    (fun h => semIBox_wn I D _ (fun h' => Canon.wn h') h) h

theorem kinterp_psubst_interpIPoly (I : PPolyDesc) (D : IPolyDesc) (l : Nat) {D' : IPolyDesc}
    {penv : List PPolyDesc} {env : List Term} (hwf : wfIPolyDesc I penv D' = true)
    {ρ : Nat → Term} (henv : SemIdxEnv penv (env.map (psubst ρ)))
    (hPa : ∃ P, KInterpLevel l (psubst ρ Pa) P) :
    KInterpLevel l (psubst ρ (interpIPoly I D D' Pa env)) (PIn I D l Pa (SIB I D l) D' env ρ) := by
  rw [psubst_interpIPoly]
  exact kinterp_interpIPoly I D D' penv _ _ hPa hwf henv

theorem wn_psubst_interpIPoly (I : PPolyDesc) (D : IPolyDesc) {D' : IPolyDesc}
    {penv : List PPolyDesc} {env : List Term} (hwf : wfIPolyDesc I penv D' = true)
    {ρ : Nat → Term} (henv : SemIdxEnv penv (env.map (psubst ρ)))
    (hPa : ∃ P, KInterpLevel l (psubst ρ Pa) P) :
    WN (psubst ρ (interpIPoly I D D' Pa env)) :=
  kinterpLevel_wn_type (kinterp_psubst_interpIPoly I D l hwf henv hPa)

/-! ## Type formation over world sets -/

theorem sty_sigma {S : (Nat → Term) → Prop} (hS : RenS S) {l : Nat} {q : Grade} {A B : Term}
    (hA : ∀ ρ, S ρ → ∃ P, KInterpLevel l (psubst ρ A) P)
    (hB : ∀ ρ a, S ρ → Canon l (psubst ρ A) a → ∃ Q, KInterpLevel l (psubst (consSub a ρ) B) Q)
    (ρ : Nat → Term) (hρ : S ρ) : ∃ Q, KInterpLevel l (psubst ρ (.sigma q A B)) Q := by
  refine ⟨_, kinterp_sigma_intro (A := psubst ρ A) (B := psubst (liftSub ρ) B)
    (fun ξ => ?_) (fun ξ a ha => ?_)⟩
  · rw [rename_psubst]; exact hA _ (hS ρ ξ hρ)
  · rw [← psubst_cons_ren]; rw [rename_psubst] at ha; exact hB _ a (hS ρ ξ hρ) ha

/-- A telescope `Σ (a : A) (e : E), R` whose first binder is interpreted by `PA`. -/
theorem sty_guarded {S : (Nat → Term) → Prop} (hS : RenS S) {l : Nat} {q₁ q₂ : Grade}
    {A E R : Term} {PA : (Nat → Term) → Term → Prop}
    (hPA : ∀ ρ ξ a, S ρ → PA ρ a → PA (fun j => rename ξ (ρ j)) (rename ξ a))
    (hA : ∀ ρ, S ρ → KInterpLevel l (psubst ρ A) (PA ρ))
    (hE : ∀ ρ', ExtBy S PA ρ' → ∃ P, KInterpLevel l (psubst ρ' E) P)
    (hR : ∀ ρ'', ExtBy (ExtBy S PA) PT ρ'' → ∃ Q, KInterpLevel l (psubst ρ'' R) Q) :
    ∀ ρ, S ρ → ∃ Q, KInterpLevel l (psubst ρ (.sigma q₁ A (.sigma q₂ E R))) Q :=
  sty_sigma hS (fun ρ hρ => ⟨_, hA ρ hρ⟩) fun ρ a hρ ha =>
    sty_sigma (renS_extBy hS hPA) hE (fun ρ' e hρ' _ => hR _ ⟨e, ρ', hρ', trivial, rfl⟩)
      (consSub a ρ) ⟨a, ρ, hρ, (canon_iff (hA ρ hρ) a).mp ha, rfl⟩

theorem kinterp_sigma_eq_closed (l : Nat) {A x y C : Term} (wA : WN A) (wx : WN x) (wy : WN y)
    {PC : Term → Prop}
    (hC : ∀ (ξ : Nat → Nat) (a : Term), KInterpLevel l (subst0 a (rename (liftRen ξ) C)) PC) :
    ∃ Q, KInterpLevel l (.sigma .zero (.eqTy A x y) C) Q :=
  ⟨_, kinterp_sigma_intro
    (fun ξ => ⟨_, .eqTy (.refl _) (wA.rename ξ) (wx.rename ξ) (wy.rename ξ) (fun _ => Iff.rfl)⟩)
    (fun ξ a _ => ⟨_, hC ξ a⟩)⟩

/-! ## Hypotheses on the motive over a world set -/

/-- The parameter and index environment are semantic and the motive is interpretable at every
semantic index/scrutinee pair, in every world of `S`. -/
structure TyHyp (I : PPolyDesc) (D : IPolyDesc) (l : Nat) (Pa : Term) (S : (Nat → Term) → Prop)
    (penv : List PPolyDesc) (env : List Term) (M : Term) : Prop where
  ren : RenS S
  par : ∀ ρ, S ρ → ∃ P, KInterpLevel l (psubst ρ Pa) P
  env : ∀ ρ, S ρ → SemIdxEnv penv (env.map (psubst ρ))
  mot : ∀ ρ, S ρ → ∀ i t, SemBoxU I i → SIB I D l (psubst ρ Pa) i t →
    ∃ Q, KInterpLevel l (psubst (consSub t (consSub i ρ)) M) Q

theorem TyHyp.weaken {I : PPolyDesc} {D : IPolyDesc} {l : Nat} {Pa : Term}
    {S : (Nat → Term) → Prop}
    {penv : List PPolyDesc} {env : List Term} {M : Term} (H : TyHyp I D l Pa S penv env M) (n : Nat)
    {S' : (Nat → Term) → Prop} (hS' : RenS S')
    (proj : ∀ ρ', S' ρ' → ∃ ρ, S ρ ∧ ∀ j, ρ' (j + n) = ρ j) :
    TyHyp I D l (rename (· + n) Pa) S' penv (shiftEnv n env)
      (rename (liftRen (liftRen (· + n))) M) where
  ren := hS'
  par := fun ρ' hρ' => by
    obtain ⟨ρ, hρ, h⟩ := proj ρ' hρ'
    rw [psubst_shift_n n h]; exact H.par ρ hρ
  env := fun ρ' hρ' => by
    obtain ⟨ρ, hρ, h⟩ := proj ρ' hρ'
    rw [map_psubst_shiftEnv n h]; exact H.env ρ hρ
  mot := fun ρ' hρ' i t hi ht => by
    obtain ⟨ρ, hρ, h⟩ := proj ρ' hρ'
    rw [psubst_shift_n n h] at ht
    rw [psubst_cons2_shift n h]; exact H.mot ρ hρ i t hi ht

theorem TyHyp.consEnv {I : PPolyDesc} {D : IPolyDesc} {l : Nat} {Pa : Term}
    {S : (Nat → Term) → Prop}
    {penv : List PPolyDesc} {env : List Term} {M : Term} (H : TyHyp I D l Pa S penv env M)
    {P : PPolyDesc} {x : Term} (hx : ∀ ρ, S ρ → SemBoxU P (psubst ρ x)) :
    TyHyp I D l Pa S (P :: penv) (x :: env) M where
  ren := H.ren
  par := H.par
  env := fun ρ hρ => semIdxEnv_cons (hx ρ hρ) (H.env ρ hρ)
  mot := H.mot

theorem par_ext {S : (Nat → Term) → Prop} {PA : (Nat → Term) → Term → Prop} {Pa : Term}
    (hpar : ∀ ρ, S ρ → ∃ P, KInterpLevel l (psubst ρ Pa) P) :
    ∀ ρ', ExtBy S PA ρ' → ∃ P, KInterpLevel l (psubst ρ' (rename (· + 1) Pa)) P := by
  rintro _ ⟨a, ρ, hρ, -, rfl⟩
  rw [psubst_shift_n 1 (ρ := ρ) (fun _ => rfl)]; exact hpar ρ hρ

/-! ## Interpretability of `allIPoly` -/

section AllTy
variable {I : PPolyDesc} {D : IPolyDesc} {l : Nat}

theorem sib_rename (ξ : Nat → Nat) (Pa' i t : Term) (h : SIB I D l Pa' i t) :
    SIB I D l (rename ξ Pa') (rename ξ i) (rename ξ t) :=
  semIBox_rename I D Pa' ξ (fun _ ht => canon_rename ξ ht) h

theorem sibAt_rename (h : Nat) (ξ : Nat → Nat) (Pa' i t : Term) (hh : SIBAt I D l h Pa' i t) :
    SIBAt I D l h (rename ξ Pa') (rename ξ i) (rename ξ t) :=
  semIBoxAt_rename I D Pa' ξ (fun _ ht => canon_rename ξ ht) h hh

theorem pIn_ren_full {D' : IPolyDesc} {env : List Term} (ρ : Nat → Term) (ξ : Nat → Nat) (a : Term)
    (h : PIn I D l Pa (SIB I D l) D' env ρ a) :
    PIn I D l Pa (SIB I D l) D' env (fun j => rename ξ (ρ j)) (rename ξ a) :=
  pIn_ren (fun ξ Pa' i t h => sib_rename ξ Pa' i t h) ρ ξ a h

/-- One summand of `allIPoly (.sum D₁ D₂)`, uniformly in the injection. -/
theorem sty_sum_side {S : (Nat → Term) → Prop} {penv : List PPolyDesc} {env : List Term}
    {M v : Term} {D₁ D₂ Ds : IPolyDesc} (inj : Term → Term → Term → Term)
    (hinj : ∀ σ A B a, psubst σ (inj A B a) = inj (psubst σ A) (psubst σ B) (psubst σ a))
    (winj : ∀ A B a, WN A → WN B → WN a → WN (inj A B a))
    (hwf₁ : wfIPolyDesc I penv D₁ = true) (hwf₂ : wfIPolyDesc I penv D₂ = true)
    (hwfs : wfIPolyDesc I penv Ds = true)
    (H : TyHyp I D l Pa S penv env M) (wv : ∀ ρ, S ρ → WN (psubst ρ v))
    (ih : ∀ {S' : (Nat → Term) → Prop} {Pa' : Term} {env' : List Term} {M' v' : Term},
      TyHyp I D l Pa' S' penv env' M' →
      (∀ ρ, S' ρ → PIn I D l Pa' (SIB I D l) Ds env' ρ (psubst ρ v')) →
      ∀ ρ, S' ρ → ∃ Q, KInterpLevel l (psubst ρ (allIPoly I D Ds Pa' env' M' v')) Q) :
    ∀ ρ, S ρ → ∃ Q, KInterpLevel l (psubst ρ
      (.sigma .zero (interpIPoly I D Ds Pa env)
        (.sigma .zero
          (.eqTy (rename (· + 1) (.sumTy (interpIPoly I D D₁ Pa env) (interpIPoly I D D₂ Pa env)))
            (inj (rename (· + 1) (interpIPoly I D D₁ Pa env))
              (rename (· + 1) (interpIPoly I D D₂ Pa env)) (.var 0))
            (rename (· + 1) v))
          (allIPoly I D Ds (rename (· + 2) Pa) (shiftEnv 2 env) (rename (liftRen (liftRen (· + 2))) M) (.var 1))))) Q := by
  have hS₁ := renS_extBy (PA := PIn I D l Pa (SIB I D l) Ds env) H.ren
    (fun ρ ξ a _ h => pIn_ren_full ρ ξ a h)
  have hS₂ := renS_extBy (PA := PT) hS₁ (fun _ _ _ _ _ => trivial)
  refine sty_guarded H.ren (fun ρ ξ a _ h => pIn_ren_full ρ ξ a h)
    (fun ρ hρ => kinterp_psubst_interpIPoly I D l hwfs (H.env ρ hρ) (H.par ρ hρ)) ?_ ?_
  · rintro _ ⟨a, ρ, hρ, ha, rfl⟩
    have wS := wn_psubst_interpIPoly I D (D' := .sum D₁ D₂)
      (by simp only [wfIPolyDesc, hwf₁, hwf₂, Bool.and_self]) (H.env ρ hρ) (H.par ρ hρ)
    have w₁ := wn_psubst_interpIPoly I D hwf₁ (H.env ρ hρ) (H.par ρ hρ)
    have w₂ := wn_psubst_interpIPoly I D hwf₂ (H.env ρ hρ) (H.par ρ hρ)
    simp only [psubst, hinj, psubst_shift_cons, consSub]
    exact ⟨_, .eqTy (.refl _) wS (winj _ _ _ w₁ w₂ (pIn_wn ha)) (wv ρ hρ) (fun _ => Iff.rfl)⟩
  · refine ih (H.weaken 2 hS₂ fun _ h => extBy_proj2 h) ?_
    rintro _ ⟨e, _, ⟨a, ρ, hρ, ha, rfl⟩, -, rfl⟩
    show SIPoly I D l Ds (psubst _ (rename (· + 2) Pa)) ((shiftEnv 2 env).map (psubst _)) _ a
    rw [map_psubst_shiftEnv 2 (ρ := ρ) (fun _ => rfl)]; (try rw [psubst_shift_n 2 (ρ := ρ) (fun _ => rfl) Pa]); exact ha

/-- `allIPoly I D D' Pa env M v` is interpretable in every world, for semantic `v`. -/
theorem allIPoly_sty (D' : IPolyDesc) : ∀ {S : (Nat → Term) → Prop} {penv : List PPolyDesc}
    {Pa : Term} {env : List Term} {M v : Term}, wfIPolyDesc I penv D' = true →
    TyHyp I D l Pa S penv env M →
    (∀ ρ, S ρ → PIn I D l Pa (SIB I D l) D' env ρ (psubst ρ v)) →
    ∀ ρ, S ρ → ∃ Q, KInterpLevel l (psubst ρ (allIPoly I D D' Pa env M v)) Q := by
  induction D' with
  | void =>
    intro S penv Pa env M v _ _ _ ρ _
    exact ⟨_, .empty (.refl _) (fun _ => Iff.rfl)⟩
  | unit =>
    intro S penv Pa env M v _ _ hv ρ hρ
    exact kinterp_sigma_eq_closed l (wn_of_isNf rfl) (wn_of_isNf rfl) (pIn_wn (hv ρ hρ))
      (fun ξ a => .unit (.refl _) (fun _ => Iff.rfl))
  | param =>
    intro S penv Pa env M v _ H hv ρ hρ
    have hPa := H.par ρ hρ
    have wv : WN (psubst ρ v) := Canon.wn (hv ρ hρ)
    refine ⟨_, kinterp_isect_intro (A := psubst ρ Pa)
      (B := psubst (liftSub ρ) (.sigma .zero (.eqTy (rename (· + 1) Pa) (.var 0)
        (rename (· + 1) v)) (rename (· + 2) Pa)))
      (fun ξ => ex_rename hPa ξ) (fun ξ a ha => ?_)⟩
    have wa := ha.wn
    have h1 : psubst (liftSub ρ) (rename (· + 1) Pa) = rename (· + 1) (psubst ρ Pa) :=
      DisplayedSelf.Core.psubst_lift1_shift ρ Pa
    have h1v : psubst (liftSub ρ) (rename (· + 1) v) = rename (· + 1) (psubst ρ v) :=
      DisplayedSelf.Core.psubst_lift1_shift ρ v
    have h2 : psubst (liftSub (liftSub ρ)) (rename (· + 2) Pa) = rename (· + 2) (psubst ρ Pa) :=
      DisplayedSelf.Core.psubst_lift2_shift ρ Pa
    have e1 := subst0_lift_shift ξ a (psubst ρ Pa)
    have e2 := subst0_lift_shift ξ a (psubst ρ v)
    simp only [subst0] at e1 e2
    have hC : psubst (liftSub (consSub a varSub))
        (rename (liftRen (liftRen ξ)) (rename (· + 2) (psubst ρ Pa))) =
        rename (· + 1) (rename ξ (psubst ρ Pa)) := by
      rw [DisplayedSelf.Core.rename_lift2_shift, psubst_rename, rename_eq_psubst (· + 1)]
      exact psubst_ext _ (fun j => rfl)
    simp only [subst0, psubst, rename, h1, h1v, h2, e1, e2, hC]
    exact ⟨_, kinterp_sigma_intro (q := .zero)
      (A := Term.eqTy (rename ξ (psubst ρ Pa)) a (rename ξ (psubst ρ v)))
      (B := rename (· + 1) (rename ξ (psubst ρ Pa)))
      (fun ξ' => ⟨_, .eqTy (.refl _) ((ex_wn (ex_rename hPa ξ)).rename ξ') (wa.rename ξ')
        ((wv.rename ξ).rename ξ') (fun _ => Iff.rfl)⟩)
      (fun ξ' a' _ => by rw [subst0_lift_shift]; exact ex_rename (ex_rename hPa ξ) ξ')⟩
  | constBox Q =>
    intro S penv Pa env M v _ _ hv ρ hρ
    have wv : WN (psubst ρ v) := semBoxU_wn Q (hv ρ hρ)
    refine ⟨_, kinterp_isect_intro (A := .box Q .unitTy)
      (B := psubst (liftSub ρ) (.sigma .zero (.eqTy (.box Q .unitTy) (.var 0) (rename (· + 1) v)) (.box Q .unitTy)))
      (fun ξ => ⟨_, kinterp_boxU l Q⟩) (fun ξ a ha => ?_)⟩
    obtain ⟨P, hP, ha⟩ := ha
    have wa := kinterpLevel_wn hP ha
    show ∃ Q', KInterpLevel l (.sigma .zero (.eqTy (.box Q .unitTy) a
      (subst0 a (rename (liftRen ξ) (psubst (liftSub ρ) (rename (· + 1) v))))) (.box Q .unitTy)) Q'
    rw [psubst_shift_lift, subst0_lift_shift]
    exact kinterp_sigma_eq_closed l (wn_of_isNf rfl) wa (wv.rename ξ)
      (fun ξ a => kinterp_boxU l Q)
  | recVar idx =>
    intro S penv Pa env M v hwf H hv ρ hρ
    simp only [wfIPolyDesc] at hwf
    show ∃ Q, KInterpLevel l (psubst ρ (subst2 (evalPolyValExpr env I idx) v M)) Q
    rw [psubst_subst2_cons]
    refine H.mot ρ hρ _ _ ?_ ?_
    · rw [psubst_evalPolyValExpr]; exact sem_evalBox (H.env ρ hρ) hwf
    · rw [psubst_evalPolyValExpr]; exact hv ρ hρ
  | existsIdx P_k D' ih =>
    intro S penv Pa env M v hwf H hv ρ hρ
    have hwf' : wfIPolyDesc I (P_k :: penv) D' = true := by simpa only [wfIPolyDesc] using hwf
    have hS₁ := renS_extBy (PA := fun _ k => SemBoxU P_k k) H.ren
      (fun _ ξ _ _ h => semBoxU_rename P_k ξ h)
    have H₁ : TyHyp I D l (rename (· + 1) Pa) _ (P_k :: penv) (.var 0 :: shiftEnv 1 env) _ :=
      (H.weaken 1 hS₁ fun _ h => extBy_proj1 h).consEnv (x := .var 0) (by
        rintro _ ⟨k, ρ, _, hk, rfl⟩; exact hk)
    have hS₂ := renS_extBy (PA := PIn I D l (rename (· + 1) Pa) (SIB I D l) D' (.var 0 :: shiftEnv 1 env)) hS₁
      (fun ρ ξ a _ h => pIn_ren_full ρ ξ a h)
    have hS₃ := renS_extBy (PA := PT) hS₂ (fun _ _ _ _ _ => trivial)
    refine sty_sigma H.ren (fun _ _ => ⟨_, kinterp_boxU l P_k⟩) (fun ρ k hρ hk => ?_) ρ hρ
    have hk' : SemBoxU P_k k := (canon_iff (kinterp_boxU l P_k) k).mp hk
    refine sty_guarded hS₁ (fun ρ ξ a _ h => pIn_ren_full ρ ξ a h)
      (fun ρ₁ hρ₁ => kinterp_psubst_interpIPoly I D l hwf' (H₁.env ρ₁ hρ₁) (H₁.par ρ₁ hρ₁)) ?_ ?_
      (consSub k ρ) ⟨k, ρ, hρ, hk', rfl⟩
    · rintro _ ⟨b, _, ⟨k, ρ, hρ, hk, rfl⟩, hb, rfl⟩
      have wS := wn_psubst_interpIPoly I D (D' := .existsIdx P_k D')
        (by simpa only [wfIPolyDesc] using hwf') (H.env ρ hρ) (H.par ρ hρ)
      have wB := (wn_sigma_inv wS).2
      simp only [psubst, consSub,
        psubst_shift_n 2 (τ := consSub b (consSub k ρ)) (ρ := ρ) (fun _ => rfl),
        psubst_lift_shift_n 2 (τ := consSub b (consSub k ρ)) (ρ := ρ) (fun _ => rfl)]
      exact ⟨_, .eqTy (.refl _) wS (wn_pair (wn_of_isNf rfl) wB (semBoxU_wn _ hk) (pIn_wn hb))
        (pIn_wn (hv ρ hρ)) (fun _ => Iff.rfl)⟩
    · refine ih hwf' ((H.weaken 3 hS₃ fun _ h => extBy_proj3 h).consEnv (x := .var 2) ?_) ?_
      · rintro _ ⟨e, _, ⟨b, _, ⟨k, ρ, hρ, hk, rfl⟩, hb, rfl⟩, -, rfl⟩; exact hk
      · rintro _ ⟨e, _, ⟨b, _, ⟨k, ρ, hρ, hk, rfl⟩, hb, rfl⟩, -, rfl⟩
        simp only [PIn, List.map_cons] at hb ⊢
        rw [map_psubst_shiftEnv 3 (ρ := ρ) (fun _ => rfl)]; (try rw [psubst_shift_n 3 (ρ := ρ) (fun _ => rfl) Pa])
        rw [map_psubst_shiftEnv 1 (ρ := ρ) (fun _ => rfl)] at hb; (try rw [psubst_shift_n 1 (ρ := ρ) (fun _ => rfl) Pa] at hb)
        exact hb
  | guardEq lhs rhs D' ih =>
    intro S penv Pa env M v hwf H hv ρ hρ
    have hwf0 := hwf
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    have hS₁ := renS_extBy (PA := PWN) H.ren (fun _ ξ _ _ h => WN.rename ξ h)
    have H₁ := H.weaken 1 hS₁ fun _ h => extBy_proj1 h
    have hS₂ := renS_extBy (PA := PIn I D l (rename (· + 1) Pa) (SIB I D l) D' (shiftEnv 1 env)) hS₁
      (fun ρ ξ a _ h => pIn_ren_full ρ ξ a h)
    have hS₃ := renS_extBy (PA := PT) hS₂ (fun _ _ _ _ _ => trivial)
    have hEq : ∀ ρ, S ρ → ∃ P, KInterpLevel l (psubst ρ (.eqTy (.box I .unitTy)
        (evalPolyValExpr env I lhs) (evalPolyValExpr env I rhs))) P := fun ρ hρ => by
      have wl : WN (psubst ρ (evalPolyValExpr env I lhs)) := by
        rw [psubst_evalPolyValExpr]; exact semBoxU_wn I (sem_evalBox (H.env ρ hρ) hwf.1.1)
      have wr : WN (psubst ρ (evalPolyValExpr env I rhs)) := by
        rw [psubst_evalPolyValExpr]; exact semBoxU_wn I (sem_evalBox (H.env ρ hρ) hwf.1.2)
      exact ⟨_, .eqTy (.refl _) (wn_of_isNf rfl) wl wr (fun _ => Iff.rfl)⟩
    refine sty_sigma H.ren hEq (fun ρ e hρ he => ?_) ρ hρ
    have he' : WN e := let ⟨_, hP, h⟩ := he; kinterpLevel_wn hP h
    refine sty_guarded hS₁ (fun ρ ξ a _ h => pIn_ren_full ρ ξ a h)
      (fun ρ₁ hρ₁ => kinterp_psubst_interpIPoly I D l hwf.2 (H₁.env ρ₁ hρ₁) (H₁.par ρ₁ hρ₁)) ?_ ?_
      (consSub e ρ) ⟨e, ρ, hρ, he', rfl⟩
    · rintro _ ⟨b, _, ⟨e, ρ, hρ, he, rfl⟩, hb, rfl⟩
      have wS := wn_psubst_interpIPoly I D (D' := .guardEq lhs rhs D') hwf0 (H.env ρ hρ) (H.par ρ hρ)
      have wAB := wn_sigma_inv wS
      simp only [psubst, consSub,
        psubst_shift_n 2 (τ := consSub b (consSub e ρ)) (ρ := ρ) (fun _ => rfl),
        psubst_lift_shift_n 2 (τ := consSub b (consSub e ρ)) (ρ := ρ) (fun _ => rfl)]
      exact ⟨_, .eqTy (.refl _) wS (wn_pair wAB.1 wAB.2 he (pIn_wn hb))
        (pIn_wn (hv ρ hρ)) (fun _ => Iff.rfl)⟩
    · refine ih hwf.2 (H.weaken 3 hS₃ fun _ h => extBy_proj3 h) ?_
      rintro _ ⟨x, _, ⟨b, _, ⟨e, ρ, hρ, he, rfl⟩, hb, rfl⟩, -, rfl⟩
      simp only [PIn] at hb ⊢
      rw [map_psubst_shiftEnv 3 (ρ := ρ) (fun _ => rfl)]; (try rw [psubst_shift_n 3 (ρ := ρ) (fun _ => rfl) Pa])
      rw [map_psubst_shiftEnv 1 (ρ := ρ) (fun _ => rfl)] at hb; (try rw [psubst_shift_n 1 (ρ := ρ) (fun _ => rfl) Pa] at hb)
      exact hb
  | sum D₁ D₂ ih₁ ih₂ =>
    intro S penv Pa env M v hwf H hv ρ hρ
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    have wv : ∀ ρ, S ρ → WN (psubst ρ v) := fun ρ hρ => pIn_wn (hv ρ hρ)
    obtain ⟨QL, hL⟩ := sty_sum_side (D₁ := D₁) (D₂ := D₂) (fun A B a => .inl A B a)
      (fun _ _ _ _ => rfl) (fun _ _ _ => wn_inl) hwf.1 hwf.2 hwf.1 H wv
      (fun H' hv' => ih₁ hwf.1 H' hv') ρ hρ
    obtain ⟨QR, hR⟩ := sty_sum_side (D₁ := D₁) (D₂ := D₂) (fun A B a => .inr A B a)
      (fun _ _ _ _ => rfl) (fun _ _ _ => wn_inr) hwf.1 hwf.2 hwf.2 H wv
      (fun H' hv' => ih₂ hwf.2 H' hv') ρ hρ
    exact ⟨_, .sumTy (.refl _) hL hR (fun _ => Iff.rfl)⟩
  | prod D₁ D₂ ih₁ ih₂ =>
    intro S penv Pa env M v hwf H hv ρ hρ
    have hwf0 := hwf
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    have hS₁ := renS_extBy (PA := PIn I D l Pa (SIB I D l) D₁ env) H.ren
      (fun ρ ξ a _ h => pIn_ren_full ρ ξ a h)
    have H₁ := H.weaken 1 hS₁ fun _ h => extBy_proj1 h
    have hS₂ := renS_extBy (PA := PIn I D l (rename (· + 1) Pa) (SIB I D l) D₂ (shiftEnv 1 env)) hS₁
      (fun ρ ξ a _ h => pIn_ren_full ρ ξ a h)
    have hS₃ := renS_extBy (PA := PT) hS₂ (fun _ _ _ _ _ => trivial)
    have H₃ := H.weaken 3 hS₃ fun _ h => extBy_proj3 h
    refine sty_sigma H.ren (fun ρ hρ => ⟨_, kinterp_psubst_interpIPoly I D l hwf.1 (H.env ρ hρ) (H.par ρ hρ)⟩)
      (fun ρ a hρ ha => ?_) ρ hρ
    have ha' := (canon_iff (kinterp_psubst_interpIPoly I D l hwf.1 (H.env ρ hρ) (H.par ρ hρ)) a).mp ha
    refine sty_guarded hS₁ (A := rename (· + 1) (interpIPoly I D D₂ Pa env))
      (fun ρ ξ a _ h => pIn_ren_full ρ ξ a h)
      (fun ρ₁ hρ₁ => by
        rw [rename_interpIPoly]
        exact kinterp_psubst_interpIPoly I D l hwf.2 (H₁.env ρ₁ hρ₁) (H₁.par ρ₁ hρ₁)) ?_ ?_
      (consSub a ρ) ⟨a, ρ, hρ, ha', rfl⟩
    · rintro _ ⟨b, _, ⟨a, ρ, hρ, ha, rfl⟩, hb, rfl⟩
      have wS := wn_psubst_interpIPoly I D (D' := .prod D₁ D₂) hwf0 (H.env ρ hρ) (H.par ρ hρ)
      have wAB := wn_sigma_inv wS
      simp only [psubst, consSub,
        psubst_shift_n 2 (τ := consSub b (consSub a ρ)) (ρ := ρ) (fun _ => rfl),
        psubst_lift_shift_n 2 (τ := consSub b (consSub a ρ)) (ρ := ρ) (fun _ => rfl)]
      exact ⟨_, .eqTy (.refl _) wS (wn_pair wAB.1 wAB.2 (pIn_wn ha) (pIn_wn hb))
        (pIn_wn (hv ρ hρ)) (fun _ => Iff.rfl)⟩
    · refine sty_sigma hS₃ (ih₁ hwf.1 H₃ ?_) (fun ρ₃ x h _ => ?_)
      · rintro _ ⟨x, _, ⟨b, _, ⟨a, ρ, hρ, ha, rfl⟩, hb, rfl⟩, -, rfl⟩
        simp only [PIn] at ha ⊢
        rw [map_psubst_shiftEnv 3 (ρ := ρ) (fun _ => rfl)]; (try rw [psubst_shift_n 3 (ρ := ρ) (fun _ => rfl) Pa]); exact ha
      · rw [psubst_shift_cons]
        refine ih₂ hwf.2 H₃ ?_ ρ₃ h
        rintro _ ⟨x, _, ⟨b, _, ⟨a, ρ, hρ, ha, rfl⟩, hb, rfl⟩, -, rfl⟩
        simp only [PIn] at hb ⊢
        rw [map_psubst_shiftEnv 3 (ρ := ρ) (fun _ => rfl)]; (try rw [psubst_shift_n 3 (ρ := ρ) (fun _ => rfl) Pa])
        rw [map_psubst_shiftEnv 1 (ρ := ρ) (fun _ => rfl)] at hb; (try rw [psubst_shift_n 1 (ρ := ρ) (fun _ => rfl) Pa] at hb)
        exact hb

end AllTy

/-! ## Membership and elimination helpers -/

theorem mem_sigma {l : Nat} {q : Grade} {A B : Term} {Q : Term → Prop} {a b A₀ B₀ : Term}
    (h : KInterpLevel l (.sigma q A B) Q) (cA : Conv A₀ A) (cB : Conv B₀ B)
    (ha : ∀ P, KInterpLevel l A P → P a) (hb : ∀ P, KInterpLevel l (subst0 a B) P → P b) :
    Q (.pair q A₀ B₀ a b) := by
  obtain ⟨PA, FB, hA, hB, hiff⟩ := kinterp_sigma_inv h
  have hA0 : KInterpLevel l A (PA id) := by have := hA id; rwa [rename_id'] at this
  have ha' := ha _ hA0
  have hB0 : KInterpLevel l (subst0 a B) (FB id a) := by
    have := hB id a ha'; rwa [rename_liftRen_id] at this
  have w := wn_sigma_inv (kinterpLevel_wn_type h)
  exact (hiff _).mpr (.inr ⟨A₀, B₀, a, b, .refl _, w.1.conv cA.symm, w.2.conv cB.symm, cA, cB,
    ha', hb _ hB0⟩)

theorem mem_inl {l : Nat} {A B : Term} {Q : Term → Prop} {a A₀ B₀ : Term}
    (h : KInterpLevel l (.sumTy A B) Q) (cA : Conv A₀ A) (cB : Conv B₀ B)
    (ha : ∀ P, KInterpLevel l A P → P a) : Q (.inl A₀ B₀ a) := by
  obtain ⟨PA, PB, hA, hB, hiff⟩ := kinterp_sumTy_inv h
  have w := wn_sumTy_inv (kinterpLevel_wn_type h)
  exact (hiff _).mpr (.inr (.inl ⟨A₀, B₀, a, .refl _, w.1.conv cA.symm, w.2.conv cB.symm, cA, cB,
    ha _ hA⟩))

theorem mem_inr {l : Nat} {A B : Term} {Q : Term → Prop} {b A₀ B₀ : Term}
    (h : KInterpLevel l (.sumTy A B) Q) (cA : Conv A₀ A) (cB : Conv B₀ B)
    (hb : ∀ P, KInterpLevel l B P → P b) : Q (.inr A₀ B₀ b) := by
  obtain ⟨PA, PB, hA, hB, hiff⟩ := kinterp_sumTy_inv h
  have w := wn_sumTy_inv (kinterpLevel_wn_type h)
  exact (hiff _).mpr (.inr (.inr ⟨A₀, B₀, b, .refl _, w.1.conv cA.symm, w.2.conv cB.symm, cA, cB,
    hb _ hB⟩))

theorem mem_refl {l : Nat} {A x y : Term} {Q : Term → Prop} {z : Term}
    (h : KInterpLevel l (.eqTy A x y) Q) (wz : WN z) (cx : Conv x z) (cy : Conv y z) :
    Q (.refl z) :=
  (kinterp_eqTy_inv h _).mpr (.inr ⟨z, .refl _, wz, cx, cy⟩)

theorem elim_caseSum {l : Nat} {T : Term} {Q : Term → Prop} (hK : KInterpLevel l T Q)
    {r : Grade} {C A B s lb rb : Term} (wC : WN C) (wA : WN A) (wB : WN B) (wl : WN lb)
    (wr : WN rb)
    (hs : WNe s ∨ (∃ A₀ B₀ a, ParSteps s (.inl A₀ B₀ a) ∧ Q (subst0 a lb)) ∨
      (∃ A₀ B₀ b, ParSteps s (.inr A₀ B₀ b) ∧ Q (subst0 b rb))) :
    Q (.caseSum r C A B s lb rb) := by
  rcases hs with h | ⟨A₀, B₀, a, hs, hq⟩ | ⟨A₀, B₀, b, hs, hq⟩
  · exact kinterpLevel_ne hK (wne_caseSum wC wA wB h wl wr)
  · exact kinterpLevel_back hK ((parSteps_map (f := fun x => .caseSum r C A B x lb rb)
      (fun hp => ParRed.caseSumCong (.refl _) (.refl _) (.refl _) hp (.refl _) (.refl _)) hs).trans
      (parSteps_single (ParRed.caseSumInl (.refl _) (.refl _)))) hq
  · exact kinterpLevel_back hK ((parSteps_map (f := fun x => .caseSum r C A B x lb rb)
      (fun hp => ParRed.caseSumCong (.refl _) (.refl _) (.refl _) hp (.refl _) (.refl _)) hs).trans
      (parSteps_single (ParRed.caseSumInr (.refl _) (.refl _)))) hq

theorem elim_letPair {l : Nat} {T : Term} {Q : Term → Prop} (hK : KInterpLevel l T Q)
    {q r : Grade} {C s body : Term} (wC : WN C) (wb : WN body)
    (hs : WNe s ∨ ∃ A₀ B₀ a b, ParSteps s (.pair q A₀ B₀ a b) ∧ Q (subst2 a b body)) :
    Q (.letPair q r C s body) := by
  rcases hs with h | ⟨A₀, B₀, a, b, hs, hq⟩
  · exact kinterpLevel_ne hK (wne_letPair wC h wb)
  · exact kinterpLevel_back hK ((parSteps_map (f := fun x => .letPair q r C x body)
      (fun hp => ParRed.letPairCong (.refl _) hp (.refl _)) hs).trans
      (parSteps_single (ParRed.letPairBeta (.refl _) (.refl _) (.refl _)))) hq

theorem elim_unitElim {l : Nat} {T : Term} {Q : Term → Prop} (hK : KInterpLevel l T Q)
    {C u b : Term} (wC : WN C) (wb : WN b) (hu : WNe u ∨ (ParSteps u .star ∧ Q b)) :
    Q (.unitElim C u b) := by
  rcases hu with h | ⟨hs, hq⟩
  · exact kinterpLevel_ne hK (wne_unitElim wC h wb)
  · exact kinterpLevel_back hK ((parSteps_map (f := fun x => .unitElim C x b)
      (fun hp => ParRed.unitElimCong (.refl _) hp (.refl _)) hs).trans
      (parSteps_single (ParRed.unitElimBeta (.refl _)))) hq

theorem psubst_cons2_eq (ρ : Nat → Term) (a b t : Term) :
    psubst (consSub b (consSub a ρ)) t = subst2 a b (psubst (liftSub (liftSub ρ)) t) := by
  dsimp only [subst2]; rw [psubst_psubst]; apply psubst_ext; intro i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ j =>
      dsimp only [consSub, liftSub]; rw [rename_rename, psubst_rename]
      exact ((psubst_ext (ρ j) (fun _ => rfl)).trans (psubst_varSub (ρ j))).symm

theorem parRedEnv_refl : ∀ env : List Term, ParRedEnv env env
  | [] => .nil
  | x :: xs => .cons (.refl x) (parRedEnv_refl xs)

theorem conv_allIPoly (I : PPolyDesc) (D D' : IPolyDesc) (env : List Term) (M : Term)
    {v₁ v₂ : Term} (hc : Conv v₁ v₂) :
    Conv (allIPoly I D D' Pa env M v₁) (allIPoly I D D' Pa env M v₂) :=
  Conv.map (f := fun x => allIPoly I D D' Pa env M x)
    (fun hp => ParRed.allIPoly I D D' (.refl Pa) (parRedEnv_refl env) (.refl M) hp) hc

theorem conv_branch (n : Nat) {τ ρ : Nat → Term} (h : ∀ j, τ (j + n) = ρ j) (I : PPolyDesc)
    (D D' : IPolyDesc) (env : List Term) (M : Term) {w v : Term}
    (hc : Conv (psubst τ w) (psubst ρ v)) :
    Conv (psubst τ (allIPoly I D D' (rename (· + n) Pa) (shiftEnv n env) (rename (liftRen (liftRen (· + n))) M) w))
      (psubst ρ (allIPoly I D D' Pa env M v)) := by
  rw [psubst_allIPoly_shift n h, psubst_allIPoly]; exact conv_allIPoly _ _ _ _ _ hc

/-- Left branch of a `caseSum`. -/
def caseL : Term → Term
  | .caseSum _ _ _ _ _ l _ => l
  | t => t

/-- Right branch of a `caseSum`. -/
def caseR : Term → Term
  | .caseSum _ _ _ _ _ _ r => r
  | t => t

/-- Body of a `letPair`. -/
def letB : Term → Term
  | .letPair _ _ _ _ b => b
  | t => t

/-! ## Semantics of `liftAllIPoly` -/

/-- The recursor argument maps semantic scrutinees of height `h` into the motive. -/
def RecHyp (I : PPolyDesc) (D : IPolyDesc) (l h : Nat) (Pa : Term) (S : (Nat → Term) → Prop)
    (M f : Term) : Prop :=
  ∀ ρ, S ρ → ∀ i t, SemBoxU I i → SIBAt I D l h (psubst ρ Pa) i t →
    ∀ Q, KInterpLevel l (psubst (consSub t (consSub i ρ)) M) Q →
      Q (.app .one (.app .zero (psubst ρ f) i) t)

theorem RecHyp.weaken {I : PPolyDesc} {D : IPolyDesc} {l h : Nat} {Pa : Term}
    {S : (Nat → Term) → Prop}
    {M f : Term} (H : RecHyp I D l h Pa S M f) (n : Nat) {S' : (Nat → Term) → Prop}
    (proj : ∀ ρ', S' ρ' → ∃ ρ, S ρ ∧ ∀ j, ρ' (j + n) = ρ j) :
    RecHyp I D l h (rename (· + n) Pa) S' (rename (liftRen (liftRen (· + n))) M)
      (rename (· + n) f) := by
  intro ρ' hρ' i t hi ht Q hQ
  obtain ⟨ρ, hρ, hp⟩ := proj ρ' hρ'
  rw [psubst_shift_n n hp] at ht
  rw [psubst_cons2_shift n hp] at hQ
  rw [psubst_shift_n n hp]
  exact H ρ hρ i t hi ht Q hQ

section LiftSem
variable {I : PPolyDesc} {D : IPolyDesc} {l h : Nat}

theorem pIn_ren_at {D' : IPolyDesc} {env : List Term} (ρ : Nat → Term) (ξ : Nat → Nat) (a : Term)
    (hh : PIn I D l Pa (SIBAt I D l h) D' env ρ a) :
    PIn I D l Pa (SIBAt I D l h) D' env (fun j => rename ξ (ρ j)) (rename ξ a) :=
  pIn_ren (fun ξ Pa' i t h' => sibAt_rename h ξ Pa' i t h') ρ ξ a hh

theorem pIn_full {D' : IPolyDesc} {env : List Term} {ρ : Nat → Term} {a : Term}
    (hh : PIn I D l Pa (SIBAt I D l h) D' env ρ a) : PIn I D l Pa (SIB I D l) D' env ρ a :=
  semIPoly_mono D' _ _ (fun _ x => x) (fun _ _ h' => ⟨h, h'⟩) hh

theorem pIn_ne_at {D' : IPolyDesc} {env : List Term} {ρ : Nat → Term}
    (hPa : ∃ P, KInterpLevel l (psubst ρ Pa) P) :
    PIn I D l Pa (SIBAt I D l h) D' env ρ (.var 0) :=
  semIPoly_ne (fun h' => semBoxU_ne _ h') D' _ _ (fun h' => canon_ne hPa h')
    (fun h' => semIBoxAt_ne I D _ _ h h') (wne_var 0)

theorem pIn_ne_full {D' : IPolyDesc} {env : List Term} {ρ : Nat → Term}
    (hPa : ∃ P, KInterpLevel l (psubst ρ Pa) P) :
    PIn I D l Pa (SIB I D l) D' env ρ (.var 0) :=
  semIPoly_ne (fun h' => semBoxU_ne _ h') D' _ _ (fun h' => canon_ne hPa h')
    (fun h' => semIBox_ne I D _ _ h') (wne_var 0)

theorem motive_wn {D' : IPolyDesc} {S : (Nat → Term) → Prop} {penv : List PPolyDesc}
    {env : List Term} {M : Term} (hwf : wfIPolyDesc I penv D' = true)
    (H : TyHyp I D l Pa S penv env M) {ρ : Nat → Term} (hρ : S ρ) :
    WN (psubst (liftSub ρ) (allIPoly I D D' (rename (· + 1) Pa) (shiftEnv 1 env)
      (rename (liftRen (liftRen (· + 1))) M) (.var 0))) := by
  have hS₁ := renS_extBy (PA := PIn I D l Pa (SIB I D l) D' env) H.ren
    (fun ρ ξ a _ h => pIn_ren_full ρ ξ a h)
  obtain ⟨Q, hQ⟩ := allIPoly_sty D' hwf (H.weaken 1 hS₁ fun _ h => extBy_proj1 h) (v := .var 0)
    (by
      rintro _ ⟨a, ρ, hρ, ha, rfl⟩
      show SIPoly I D l D' (psubst _ (rename (· + 1) Pa)) ((shiftEnv 1 env).map (psubst _)) _ a
      rw [map_psubst_shiftEnv 1 (ρ := ρ) (fun _ => rfl)]; (try rw [psubst_shift_n 1 (ρ := ρ) (fun _ => rfl) Pa]); exact ha)
    (liftSub ρ) (lift_mem_extBy H.ren (fun ρ' h' => pIn_ne_full (H.par ρ' h')) hρ)
  exact kinterpLevel_wn_type hQ

/-- The `inl` branch of `liftAllIPoly (.sum D₁ D₂)` over the world extended by its payload. -/
theorem sum_branch_inl {S : (Nat → Term) → Prop} {penv : List PPolyDesc} {env : List Term}
    {M f v : Term} {D₁ D₂ : IPolyDesc}
    (hwf₁ : wfIPolyDesc I penv D₁ = true) (hwf₂ : wfIPolyDesc I penv D₂ = true)
    (H : TyHyp I D l Pa S penv env M) (Hr : RecHyp I D l h Pa S M f)
    (ih : ∀ {S' : (Nat → Term) → Prop} {Pa' : Term} {env' : List Term} {M' f' v' : Term},
      TyHyp I D l Pa' S' penv env' M' → RecHyp I D l h Pa' S' M' f' →
      (∀ ρ, S' ρ → PIn I D l Pa' (SIBAt I D l h) D₁ env' ρ (psubst ρ v')) →
      ∀ ρ, S' ρ → ∀ Q, KInterpLevel l (psubst ρ (allIPoly I D D₁ Pa' env' M' v')) Q →
        Q (psubst ρ (liftAllIPoly I D D₁ Pa' env' M' f' v'))) :
    ∀ ρ', ExtBy S (PIn I D l Pa (SIBAt I D l h) D₁ env) ρ' →
      (∃ Q', KInterpLevel l (psubst ρ' (allIPoly I D (.sum D₁ D₂) (rename (· + 1) Pa) (shiftEnv 1 env)
        (rename (liftRen (liftRen (· + 1))) M)
        (.inl (interpIPoly I D D₁ (rename (· + 1) Pa) (shiftEnv 1 env)) (interpIPoly I D D₂ (rename (· + 1) Pa) (shiftEnv 1 env))
          (.var 0)))) Q') ∧
      ∀ Q', KInterpLevel l (psubst ρ' (allIPoly I D (.sum D₁ D₂) (rename (· + 1) Pa) (shiftEnv 1 env)
        (rename (liftRen (liftRen (· + 1))) M)
        (.inl (interpIPoly I D D₁ (rename (· + 1) Pa) (shiftEnv 1 env)) (interpIPoly I D D₂ (rename (· + 1) Pa) (shiftEnv 1 env))
          (.var 0)))) Q' →
        Q' (psubst ρ' (caseL (liftAllIPoly I D (.sum D₁ D₂) Pa env M f v))) := by
  have hS' := renS_extBy (PA := PIn I D l Pa (SIBAt I D l h) D₁ env) H.ren
    (fun ρ ξ a _ hh => pIn_ren_at ρ ξ a hh)
  have H' := H.weaken 1 hS' fun _ hh => extBy_proj1 hh
  have Hr' := Hr.weaken 1 (S' := ExtBy S (PIn I D l Pa (SIBAt I D l h) D₁ env))
    fun _ hh => extBy_proj1 hh
  have hwf0 : wfIPolyDesc I penv (.sum D₁ D₂) = true := by
    simp only [wfIPolyDesc, hwf₁, hwf₂, Bool.and_self]
  have hv' : ∀ ρ', ExtBy S (PIn I D l Pa (SIBAt I D l h) D₁ env) ρ' →
      PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D₁ (shiftEnv 1 env) ρ' (psubst ρ' (.var 0)) := by
    rintro _ ⟨a, ρ, hρ, ha, rfl⟩
    show SIPoly I D l D₁ (psubst _ (rename (· + 1) Pa)) ((shiftEnv 1 env).map (psubst _)) _ a
    rw [map_psubst_shiftEnv 1 (ρ := ρ) (fun _ => rfl)]; (try rw [psubst_shift_n 1 (ρ := ρ) (fun _ => rfl) Pa]); exact ha
  intro ρ' hmem
  have henv := H'.env ρ' hmem
  have hpar := H'.par ρ' hmem
  have w₁ := wn_psubst_interpIPoly I D hwf₁ henv hpar
  have w₂ := wn_psubst_interpIPoly I D hwf₂ henv hpar
  have haF := pIn_full (hv' ρ' hmem)
  refine ⟨allIPoly_sty (.sum D₁ D₂) hwf0 H' (v := .inl _ _ (.var 0)) (fun ρ'' hm'' => ?_) ρ' hmem,
    fun Q' hQ' => ?_⟩
  · exact .inr (.inl ⟨_, _, _, .refl _, wn_psubst_interpIPoly I D hwf₁ (H'.env ρ'' hm'') (H'.par ρ'' hm''),
      wn_psubst_interpIPoly I D hwf₂ (H'.env ρ'' hm'') (H'.par ρ'' hm''),
      by rw [psubst_interpIPoly]; exact Conv.refl _, by rw [psubst_interpIPoly]; exact Conv.refl _,
      pIn_full (hv' ρ'' hm'')⟩)
  · obtain ⟨a, ρ, hρ, ha, rfl⟩ := hmem
    refine mem_inl hQ' (Conv.refl _) (Conv.refl _) (fun P hP => ?_)
    refine mem_sigma (a := a) hP (Conv.refl _) (Conv.refl _) (fun P₁ hP₁ => ?_) (fun P₂ hP₂ => ?_)
    · exact (KInterpLayer.det hP₁ (kinterp_psubst_interpIPoly I D l hwf₁ henv hpar) (Conv.refl _) a).mpr
        haF
    · rw [← psubst_cons_eq] at hP₂
      have e₁ := psubst_allIPoly_shift 1 (Pa := (rename (· + 1) Pa)) (τ := liftSub (consSub a ρ))
        (ρ := fun j => rename (· + 1) (consSub a ρ j)) (fun _ => rfl) I D D₁ (shiftEnv 1 env)
        (rename (liftRen (liftRen (· + 1))) M) (.var 1)
      have e₂ := psubst_allIPoly_shift 2 (Pa := (rename (· + 1) Pa)) (τ := liftSub (consSub a (consSub a ρ)))
        (ρ := fun j => rename (· + 1) (consSub a ρ j)) (fun _ => rfl) I D D₁ (shiftEnv 1 env)
        (rename (liftRen (liftRen (· + 1))) M) (.var 1)
      refine mem_sigma hP₂ ?_ (by rw [e₁, e₂]; exact Conv.refl _) (fun P₃ hP₃ => ?_)
        (fun P₄ hP₄ => ?_)
      · simp only [psubst, consSub, psubst_shift_cons]; exact Conv.refl _
      · simp only [psubst, consSub, psubst_shift_cons] at hP₃ ⊢
        exact mem_refl hP₃ (wn_inl w₁ w₂ (pIn_wn haF)) (Conv.refl _) (Conv.refl _)
      · rw [← psubst_cons_eq, psubst_allIPoly_shift 2
          (τ := consSub _ (consSub a (consSub a ρ))) (ρ := consSub a ρ) (fun _ => rfl)] at hP₄
        exact ih H' Hr' hv' _ ⟨a, ρ, hρ, ha, rfl⟩ P₄ (by rw [psubst_allIPoly]; exact hP₄)

/-- The `inr` branch of `liftAllIPoly (.sum D₁ D₂)` over the world extended by its payload. -/
theorem sum_branch_inr {S : (Nat → Term) → Prop} {penv : List PPolyDesc} {env : List Term}
    {M f v : Term} {D₁ D₂ : IPolyDesc}
    (hwf₁ : wfIPolyDesc I penv D₁ = true) (hwf₂ : wfIPolyDesc I penv D₂ = true)
    (H : TyHyp I D l Pa S penv env M) (Hr : RecHyp I D l h Pa S M f)
    (ih : ∀ {S' : (Nat → Term) → Prop} {Pa' : Term} {env' : List Term} {M' f' v' : Term},
      TyHyp I D l Pa' S' penv env' M' → RecHyp I D l h Pa' S' M' f' →
      (∀ ρ, S' ρ → PIn I D l Pa' (SIBAt I D l h) D₂ env' ρ (psubst ρ v')) →
      ∀ ρ, S' ρ → ∀ Q, KInterpLevel l (psubst ρ (allIPoly I D D₂ Pa' env' M' v')) Q →
        Q (psubst ρ (liftAllIPoly I D D₂ Pa' env' M' f' v'))) :
    ∀ ρ', ExtBy S (PIn I D l Pa (SIBAt I D l h) D₂ env) ρ' →
      (∃ Q', KInterpLevel l (psubst ρ' (allIPoly I D (.sum D₁ D₂) (rename (· + 1) Pa) (shiftEnv 1 env)
        (rename (liftRen (liftRen (· + 1))) M)
        (.inr (interpIPoly I D D₁ (rename (· + 1) Pa) (shiftEnv 1 env)) (interpIPoly I D D₂ (rename (· + 1) Pa) (shiftEnv 1 env))
          (.var 0)))) Q') ∧
      ∀ Q', KInterpLevel l (psubst ρ' (allIPoly I D (.sum D₁ D₂) (rename (· + 1) Pa) (shiftEnv 1 env)
        (rename (liftRen (liftRen (· + 1))) M)
        (.inr (interpIPoly I D D₁ (rename (· + 1) Pa) (shiftEnv 1 env)) (interpIPoly I D D₂ (rename (· + 1) Pa) (shiftEnv 1 env))
          (.var 0)))) Q' →
        Q' (psubst ρ' (caseR (liftAllIPoly I D (.sum D₁ D₂) Pa env M f v))) := by
  have hS' := renS_extBy (PA := PIn I D l Pa (SIBAt I D l h) D₂ env) H.ren
    (fun ρ ξ a _ hh => pIn_ren_at ρ ξ a hh)
  have H' := H.weaken 1 hS' fun _ hh => extBy_proj1 hh
  have Hr' := Hr.weaken 1 (S' := ExtBy S (PIn I D l Pa (SIBAt I D l h) D₂ env))
    fun _ hh => extBy_proj1 hh
  have hwf0 : wfIPolyDesc I penv (.sum D₁ D₂) = true := by
    simp only [wfIPolyDesc, hwf₁, hwf₂, Bool.and_self]
  have hv' : ∀ ρ', ExtBy S (PIn I D l Pa (SIBAt I D l h) D₂ env) ρ' →
      PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D₂ (shiftEnv 1 env) ρ' (psubst ρ' (.var 0)) := by
    rintro _ ⟨a, ρ, hρ, ha, rfl⟩
    show SIPoly I D l D₂ (psubst _ (rename (· + 1) Pa)) ((shiftEnv 1 env).map (psubst _)) _ a
    rw [map_psubst_shiftEnv 1 (ρ := ρ) (fun _ => rfl)]; (try rw [psubst_shift_n 1 (ρ := ρ) (fun _ => rfl) Pa]); exact ha
  intro ρ' hmem
  have henv := H'.env ρ' hmem
  have hpar := H'.par ρ' hmem
  have w₁ := wn_psubst_interpIPoly I D hwf₁ henv hpar
  have w₂ := wn_psubst_interpIPoly I D hwf₂ henv hpar
  have haF := pIn_full (hv' ρ' hmem)
  refine ⟨allIPoly_sty (.sum D₁ D₂) hwf0 H' (v := .inr _ _ (.var 0)) (fun ρ'' hm'' => ?_) ρ' hmem,
    fun Q' hQ' => ?_⟩
  · exact .inr (.inr ⟨_, _, _, .refl _, wn_psubst_interpIPoly I D hwf₁ (H'.env ρ'' hm'') (H'.par ρ'' hm''),
      wn_psubst_interpIPoly I D hwf₂ (H'.env ρ'' hm'') (H'.par ρ'' hm''),
      by rw [psubst_interpIPoly]; exact Conv.refl _, by rw [psubst_interpIPoly]; exact Conv.refl _,
      pIn_full (hv' ρ'' hm'')⟩)
  · obtain ⟨a, ρ, hρ, ha, rfl⟩ := hmem
    refine mem_inr hQ' (Conv.refl _) (Conv.refl _) (fun P hP => ?_)
    refine mem_sigma (a := a) hP (Conv.refl _) (Conv.refl _) (fun P₁ hP₁ => ?_) (fun P₂ hP₂ => ?_)
    · exact (KInterpLayer.det hP₁ (kinterp_psubst_interpIPoly I D l hwf₂ henv hpar) (Conv.refl _) a).mpr
        haF
    · rw [← psubst_cons_eq] at hP₂
      have e₁ := psubst_allIPoly_shift 1 (Pa := (rename (· + 1) Pa)) (τ := liftSub (consSub a ρ))
        (ρ := fun j => rename (· + 1) (consSub a ρ j)) (fun _ => rfl) I D D₂ (shiftEnv 1 env)
        (rename (liftRen (liftRen (· + 1))) M) (.var 1)
      have e₂ := psubst_allIPoly_shift 2 (Pa := (rename (· + 1) Pa)) (τ := liftSub (consSub a (consSub a ρ)))
        (ρ := fun j => rename (· + 1) (consSub a ρ j)) (fun _ => rfl) I D D₂ (shiftEnv 1 env)
        (rename (liftRen (liftRen (· + 1))) M) (.var 1)
      refine mem_sigma hP₂ ?_ (by rw [e₁, e₂]; exact Conv.refl _) (fun P₃ hP₃ => ?_)
        (fun P₄ hP₄ => ?_)
      · simp only [psubst, consSub, psubst_shift_cons]; exact Conv.refl _
      · simp only [psubst, consSub, psubst_shift_cons] at hP₃ ⊢
        exact mem_refl hP₃ (wn_inr w₁ w₂ (pIn_wn haF)) (Conv.refl _) (Conv.refl _)
      · rw [← psubst_cons_eq, psubst_allIPoly_shift 2
          (τ := consSub _ (consSub a (consSub a ρ))) (ρ := consSub a ρ) (fun _ => rfl)] at hP₄
        exact ih H' Hr' hv' _ ⟨a, ρ, hρ, ha, rfl⟩ P₄ (by rw [psubst_allIPoly]; exact hP₄)

/-- The body of `liftAllIPoly (.prod D₁ D₂)` over the world extended by both components. -/
theorem prod_branch {S : (Nat → Term) → Prop} {penv : List PPolyDesc} {env : List Term}
    {M f v : Term} {D₁ D₂ : IPolyDesc}
    (hwf₁ : wfIPolyDesc I penv D₁ = true) (hwf₂ : wfIPolyDesc I penv D₂ = true)
    (H : TyHyp I D l Pa S penv env M) (Hr : RecHyp I D l h Pa S M f)
    (ih₁ : ∀ {S' : (Nat → Term) → Prop} {Pa' : Term} {env' : List Term} {M' f' v' : Term},
      TyHyp I D l Pa' S' penv env' M' → RecHyp I D l h Pa' S' M' f' →
      (∀ ρ, S' ρ → PIn I D l Pa' (SIBAt I D l h) D₁ env' ρ (psubst ρ v')) →
      ∀ ρ, S' ρ → ∀ Q, KInterpLevel l (psubst ρ (allIPoly I D D₁ Pa' env' M' v')) Q →
        Q (psubst ρ (liftAllIPoly I D D₁ Pa' env' M' f' v')))
    (ih₂ : ∀ {S' : (Nat → Term) → Prop} {Pa' : Term} {env' : List Term} {M' f' v' : Term},
      TyHyp I D l Pa' S' penv env' M' → RecHyp I D l h Pa' S' M' f' →
      (∀ ρ, S' ρ → PIn I D l Pa' (SIBAt I D l h) D₂ env' ρ (psubst ρ v')) →
      ∀ ρ, S' ρ → ∀ Q, KInterpLevel l (psubst ρ (allIPoly I D D₂ Pa' env' M' v')) Q →
        Q (psubst ρ (liftAllIPoly I D D₂ Pa' env' M' f' v'))) :
    ∀ ρ', ExtBy (ExtBy S (PIn I D l Pa (SIBAt I D l h) D₁ env))
        (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D₂ (shiftEnv 1 env)) ρ' →
      (∃ Q', KInterpLevel l (psubst ρ' (allIPoly I D (.prod D₁ D₂) (rename (· + 2) Pa) (shiftEnv 2 env)
        (rename (liftRen (liftRen (· + 2))) M)
        (.pair .one (interpIPoly I D D₁ (rename (· + 2) Pa) (shiftEnv 2 env))
          (rename (· + 1) (interpIPoly I D D₂ (rename (· + 2) Pa) (shiftEnv 2 env))) (.var 1) (.var 0)))) Q') ∧
      ∀ Q', KInterpLevel l (psubst ρ' (allIPoly I D (.prod D₁ D₂) (rename (· + 2) Pa) (shiftEnv 2 env)
        (rename (liftRen (liftRen (· + 2))) M)
        (.pair .one (interpIPoly I D D₁ (rename (· + 2) Pa) (shiftEnv 2 env))
          (rename (· + 1) (interpIPoly I D D₂ (rename (· + 2) Pa) (shiftEnv 2 env))) (.var 1) (.var 0)))) Q' →
        Q' (psubst ρ' (letB (liftAllIPoly I D (.prod D₁ D₂) Pa env M f v))) := by
  have hS₁ := renS_extBy (PA := PIn I D l Pa (SIBAt I D l h) D₁ env) H.ren
    (fun ρ ξ a _ hh => pIn_ren_at ρ ξ a hh)
  have hS₂ := renS_extBy (PA := PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D₂ (shiftEnv 1 env)) hS₁
    (fun ρ ξ a _ hh => pIn_ren_at ρ ξ a hh)
  have H₂ := H.weaken 2 hS₂ fun _ hh => extBy_proj2 hh
  have Hr₂ := Hr.weaken 2 (S' := ExtBy (ExtBy S (PIn I D l Pa (SIBAt I D l h) D₁ env))
    (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D₂ (shiftEnv 1 env))) fun _ hh => extBy_proj2 hh
  have hwf0 : wfIPolyDesc I penv (.prod D₁ D₂) = true := by
    simp only [wfIPolyDesc, hwf₁, hwf₂, Bool.and_self]
  have hv₁ : ∀ ρ', ExtBy (ExtBy S (PIn I D l Pa (SIBAt I D l h) D₁ env))
      (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D₂ (shiftEnv 1 env)) ρ' →
      PIn I D l (rename (· + 2) Pa) (SIBAt I D l h) D₁ (shiftEnv 2 env) ρ' (psubst ρ' (.var 1)) := by
    rintro _ ⟨b, _, ⟨a, ρ, hρ, ha, rfl⟩, hb, rfl⟩
    show SIPoly I D l D₁ (psubst _ (rename (· + 2) Pa)) ((shiftEnv 2 env).map (psubst _)) _ a
    rw [map_psubst_shiftEnv 2 (ρ := ρ) (fun _ => rfl)]; (try rw [psubst_shift_n 2 (ρ := ρ) (fun _ => rfl) Pa]); exact ha
  have hv₂ : ∀ ρ', ExtBy (ExtBy S (PIn I D l Pa (SIBAt I D l h) D₁ env))
      (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D₂ (shiftEnv 1 env)) ρ' →
      PIn I D l (rename (· + 2) Pa) (SIBAt I D l h) D₂ (shiftEnv 2 env) ρ' (psubst ρ' (.var 0)) := by
    rintro _ ⟨b, _, ⟨a, ρ, hρ, ha, rfl⟩, hb, rfl⟩
    have hb' : SIPoly I D l D₂ (psubst (consSub a ρ) (rename (· + 1) Pa)) ((shiftEnv 1 env).map (psubst (consSub a ρ))) 
      (SIBAt I D l h (psubst (consSub a ρ) (rename (· + 1) Pa))) b := hb
    rw [map_psubst_shiftEnv 1 (ρ := ρ) (fun _ => rfl)] at hb'; (try rw [psubst_shift_n 1 (ρ := ρ) (fun _ => rfl) Pa] at hb')
    show SIPoly I D l D₂ (psubst _ (rename (· + 2) Pa)) ((shiftEnv 2 env).map (psubst _)) _ b
    rw [map_psubst_shiftEnv 2 (ρ := ρ) (fun _ => rfl)]; (try rw [psubst_shift_n 2 (ρ := ρ) (fun _ => rfl) Pa]); exact hb'
  intro ρ' hmem
  have henv := H₂.env ρ' hmem
  have hpar := H₂.par ρ' hmem
  have wAB := wn_sigma_inv (q := .one) (A := psubst ρ' (interpIPoly I D D₁ (rename (· + 2) Pa) (shiftEnv 2 env)))
    (B := psubst (liftSub ρ') (rename (· + 1) (interpIPoly I D D₂ (rename (· + 2) Pa) (shiftEnv 2 env))))
    (wn_psubst_interpIPoly I D (D' := .prod D₁ D₂) hwf0 henv hpar)
  have haF := pIn_full (hv₁ ρ' hmem)
  have hbF := pIn_full (hv₂ ρ' hmem)
  refine ⟨allIPoly_sty (.prod D₁ D₂) hwf0 H₂ (v := .pair .one _ _ (.var 1) (.var 0))
    (fun ρ'' hm'' => ?_) ρ' hmem, fun Q' hQ' => ?_⟩
  · have w'' := wn_sigma_inv (q := .one) (A := psubst ρ'' (interpIPoly I D D₁ (rename (· + 2) Pa) (shiftEnv 2 env)))
      (B := psubst (liftSub ρ'') (rename (· + 1) (interpIPoly I D D₂ (rename (· + 2) Pa) (shiftEnv 2 env))))
      (wn_psubst_interpIPoly I D (D' := .prod D₁ D₂) hwf0 (H₂.env ρ'' hm'') (H₂.par ρ'' hm''))
    exact .inr ⟨_, _, _, _, .refl _, w''.1, w''.2, by rw [psubst_interpIPoly]; exact Conv.refl _,
      by rw [psubst_shift_lift, psubst_interpIPoly]; exact Conv.refl _,
      pIn_full (hv₁ ρ'' hm''), pIn_full (hv₂ ρ'' hm'')⟩
  · obtain ⟨b, _, ⟨a, ρ, hρ, ha, rfl⟩, hb, rfl⟩ := hmem
    have hmem' : ExtBy (ExtBy S (PIn I D l Pa (SIBAt I D l h) D₁ env))
      (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D₂ (shiftEnv 1 env)) (consSub b (consSub a ρ)) :=
      ⟨b, _, ⟨a, ρ, hρ, ha, rfl⟩, hb, rfl⟩
    refine mem_sigma (a := a) hQ' (Conv.refl _) (Conv.refl _) (fun P₁ hP₁ => ?_) (fun P₂ hP₂ => ?_)
    · exact (KInterpLayer.det hP₁ (kinterp_psubst_interpIPoly I D l hwf₁ henv hpar) (Conv.refl _) a).mpr
        haF
    · rw [← psubst_cons_eq] at hP₂
      refine mem_sigma (a := b) hP₂ (by rw [psubst_shift_cons]; exact Conv.refl _) ?_
        (fun P hP => ?_) (fun P₃ hP₃ => ?_)
      · simp only [psubst,
          psubst_shift_lift (liftSub (liftSub (consSub b (consSub a ρ)))),
          psubst_shift_lift (liftSub (liftSub (consSub a (consSub b (consSub a ρ))))),
          psubst_shift_n 1 (τ := liftSub (consSub b (consSub a ρ)))
            (ρ := fun j => rename (· + 1) (consSub b (consSub a ρ) j)) (fun _ => rfl),
          psubst_shift_n 2 (τ := liftSub (consSub a (consSub b (consSub a ρ))))
            (ρ := fun j => rename (· + 1) (consSub b (consSub a ρ) j)) (fun _ => rfl),
          psubst_lift_shift_n 1 (τ := liftSub (consSub b (consSub a ρ)))
            (ρ := fun j => rename (· + 1) (consSub b (consSub a ρ) j)) (fun _ => rfl),
          psubst_lift_shift_n 2 (τ := liftSub (consSub a (consSub b (consSub a ρ))))
            (ρ := fun j => rename (· + 1) (consSub b (consSub a ρ) j)) (fun _ => rfl),
          psubst_allIPoly_shift 2 (τ := liftSub (liftSub (consSub b (consSub a ρ))))
            (ρ := fun j => rename (· + 1) (rename (· + 1) (consSub b (consSub a ρ) j)))
            (fun _ => rfl),
          psubst_allIPoly_shift 3 (τ := liftSub (liftSub (consSub a (consSub b (consSub a ρ)))))
            (ρ := fun j => rename (· + 1) (rename (· + 1) (consSub b (consSub a ρ) j)))
            (fun _ => rfl)]
        exact Conv.refl _
      · rw [psubst_shift_cons] at hP
        exact (KInterpLayer.det hP (kinterp_psubst_interpIPoly I D l hwf₂ henv hpar) (Conv.refl _) b).mpr
          hbF
      · rw [← psubst_cons_eq] at hP₃
        refine mem_sigma hP₃ ?_ ?_ (fun P hP => ?_) (fun P₄ hP₄ => ?_)
        · simp only [psubst,
            psubst_shift_n 2 (τ := consSub b (consSub a (consSub b (consSub a ρ))))
              (ρ := consSub b (consSub a ρ)) (fun _ => rfl),
            psubst_lift_shift_n 2 (τ := consSub b (consSub a (consSub b (consSub a ρ))))
              (ρ := consSub b (consSub a ρ)) (fun _ => rfl)]
          exact Conv.refl _
        · simp only [psubst,
            psubst_shift_lift (liftSub (consSub b (consSub a ρ))),
            psubst_shift_lift (liftSub (consSub b (consSub a (consSub b (consSub a ρ))))),
            psubst_allIPoly_shift 1 (τ := liftSub (consSub b (consSub a ρ)))
              (ρ := fun j => rename (· + 1) (consSub b (consSub a ρ) j)) (fun _ => rfl),
            psubst_allIPoly_shift 3
              (τ := liftSub (consSub b (consSub a (consSub b (consSub a ρ)))))
              (ρ := fun j => rename (· + 1) (consSub b (consSub a ρ) j)) (fun _ => rfl)]
          exact Conv.refl _
        · simp only [psubst,
            psubst_shift_n 2 (τ := consSub b (consSub a (consSub b (consSub a ρ))))
              (ρ := consSub b (consSub a ρ)) (fun _ => rfl),
            psubst_lift_shift_n 2 (τ := consSub b (consSub a (consSub b (consSub a ρ))))
              (ρ := consSub b (consSub a ρ)) (fun _ => rfl)] at hP ⊢
          exact mem_refl hP (wn_pair wAB.1 wAB.2 (pIn_wn haF) (pIn_wn hbF)) (Conv.refl _)
            (Conv.refl _)
        · rw [← psubst_cons_eq] at hP₄
          refine mem_sigma hP₄ ?_ ?_ (fun P hP => ?_) (fun P hP => ?_)
          · rw [psubst_allIPoly_shift 3
              (τ := consSub _ (consSub b (consSub a (consSub b (consSub a ρ)))))
              (ρ := consSub b (consSub a ρ)) (fun _ => rfl), psubst_allIPoly]
            exact Conv.refl _
          · rw [psubst_shift_lift, psubst_shift_lift, psubst_allIPoly_shift 3
              (τ := consSub _ (consSub b (consSub a (consSub b (consSub a ρ)))))
              (ρ := consSub b (consSub a ρ)) (fun _ => rfl), psubst_allIPoly]
            exact Conv.refl _
          · rw [psubst_allIPoly_shift 3
              (τ := consSub _ (consSub b (consSub a (consSub b (consSub a ρ)))))
              (ρ := consSub b (consSub a ρ)) (fun _ => rfl)] at hP
            exact ih₁ H₂ Hr₂ hv₁ _ hmem' P (by rw [psubst_allIPoly]; exact hP)
          · rw [psubst_shift_lift, subst0_rename_one, psubst_allIPoly_shift 3
              (τ := consSub _ (consSub b (consSub a (consSub b (consSub a ρ)))))
              (ρ := consSub b (consSub a ρ)) (fun _ => rfl)] at hP
            exact ih₂ H₂ Hr₂ hv₂ _ hmem' P (by rw [psubst_allIPoly]; exact hP)

/-- Binder predicate: instances are semantic elements of `box P`. -/
def PBox (P : PPolyDesc) : (Nat → Term) → Term → Prop := fun _ k => SemBoxU P k

/-- Binder predicate: instances are semantic proofs of the guard equation. -/
def PEqG (I : PPolyDesc) (lhs rhs : PolyValExpr) (env : List Term) : (Nat → Term) → Term → Prop :=
  fun ρ e => SemEqOpen (psubst ρ (evalPolyValExpr env I lhs)) (psubst ρ (evalPolyValExpr env I rhs)) e

theorem pEqG_ren {lhs rhs : PolyValExpr} {env : List Term} (ρ : Nat → Term) (ξ : Nat → Nat)
    (e : Term) (he : PEqG I lhs rhs env ρ e) :
    PEqG I lhs rhs env (fun j => rename ξ (ρ j)) (rename ξ e) := by
  have := semEq_rename ξ he
  rw [rename_psubst, rename_psubst] at this; exact this

/-- The body of `liftAllIPoly (.existsIdx P_k D')` over the world extended by index and payload. -/
theorem exists_branch {S : (Nat → Term) → Prop} {penv : List PPolyDesc} {env : List Term}
    {M f v : Term} {P_k : PPolyDesc} {D' : IPolyDesc}
    (hwf' : wfIPolyDesc I (P_k :: penv) D' = true)
    (H : TyHyp I D l Pa S penv env M) (Hr : RecHyp I D l h Pa S M f)
    (ih : ∀ {S' : (Nat → Term) → Prop} {Pa' : Term} {env' : List Term} {M' f' v' : Term},
      TyHyp I D l Pa' S' (P_k :: penv) env' M' → RecHyp I D l h Pa' S' M' f' →
      (∀ ρ, S' ρ → PIn I D l Pa' (SIBAt I D l h) D' env' ρ (psubst ρ v')) →
      ∀ ρ, S' ρ → ∀ Q, KInterpLevel l (psubst ρ (allIPoly I D D' Pa' env' M' v')) Q →
        Q (psubst ρ (liftAllIPoly I D D' Pa' env' M' f' v'))) :
    ∀ ρ', ExtBy (ExtBy S (PBox P_k))
        (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (.var 0 :: shiftEnv 1 env)) ρ' →
      (∃ Q', KInterpLevel l (psubst ρ' (allIPoly I D (.existsIdx P_k D') (rename (· + 2) Pa) (shiftEnv 2 env)
        (rename (liftRen (liftRen (· + 2))) M)
        (.pair .zero (.box P_k .unitTy) (interpIPoly I D D' (rename (· + 1) (rename (· + 2) Pa)) (.var 0 :: shiftEnv 1 (shiftEnv 2 env)))
          (.var 1) (.var 0)))) Q') ∧
      ∀ Q', KInterpLevel l (psubst ρ' (allIPoly I D (.existsIdx P_k D') (rename (· + 2) Pa) (shiftEnv 2 env)
        (rename (liftRen (liftRen (· + 2))) M)
        (.pair .zero (.box P_k .unitTy) (interpIPoly I D D' (rename (· + 1) (rename (· + 2) Pa)) (.var 0 :: shiftEnv 1 (shiftEnv 2 env)))
          (.var 1) (.var 0)))) Q' →
        Q' (psubst ρ' (letB (liftAllIPoly I D (.existsIdx P_k D') Pa env M f v))) := by
  have hS₁ := renS_extBy (PA := PBox P_k) H.ren (fun _ ξ _ _ hh => semBoxU_rename P_k ξ hh)
  have hS₂ := renS_extBy (PA := PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (.var 0 :: shiftEnv 1 env)) hS₁
    (fun ρ ξ a _ hh => pIn_ren_at ρ ξ a hh)
  have H₂ := H.weaken 2 hS₂ fun _ hh => extBy_proj2 hh
  have H₂' : TyHyp I D l (rename (· + 2) Pa) _ (P_k :: penv) (.var 1 :: shiftEnv 2 env) _ :=
    H₂.consEnv (x := .var 1) (by rintro _ ⟨b, _, ⟨k, ρ, hρ, hk, rfl⟩, hb, rfl⟩; exact hk)
  have Hr₂ := Hr.weaken 2 (S' := ExtBy (ExtBy S (PBox P_k))
    (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (.var 0 :: shiftEnv 1 env))) fun _ hh => extBy_proj2 hh
  have hwf0 : wfIPolyDesc I penv (.existsIdx P_k D') = true := by
    simpa only [wfIPolyDesc] using hwf'
  have hv₂ : ∀ ρ', ExtBy (ExtBy S (PBox P_k))
      (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (.var 0 :: shiftEnv 1 env)) ρ' →
      PIn I D l (rename (· + 2) Pa) (SIBAt I D l h) D' (.var 1 :: shiftEnv 2 env) ρ' (psubst ρ' (.var 0)) := by
    rintro _ ⟨b, _, ⟨k, ρ, hρ, hk, rfl⟩, hb, rfl⟩
    simp only [PIn, List.map_cons] at hb ⊢
    rw [map_psubst_shiftEnv 2 (ρ := ρ) (fun _ => rfl)]; (try rw [psubst_shift_n 2 (ρ := ρ) (fun _ => rfl) Pa])
    rw [map_psubst_shiftEnv 1 (ρ := ρ) (fun _ => rfl)] at hb; (try rw [psubst_shift_n 1 (ρ := ρ) (fun _ => rfl) Pa] at hb)
    exact hb
  have hk₂ : ∀ ρ', ExtBy (ExtBy S (PBox P_k))
      (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (.var 0 :: shiftEnv 1 env)) ρ' →
      SemBoxU P_k (psubst ρ' (.var 1)) := by
    rintro _ ⟨b, _, ⟨k, ρ, hρ, hk, rfl⟩, hb, rfl⟩; exact hk
  have wB₂ : ∀ ρ', ExtBy (ExtBy S (PBox P_k))
      (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (.var 0 :: shiftEnv 1 env)) ρ' →
      WN (psubst (liftSub ρ') (interpIPoly I D D' (rename (· + 1) (rename (· + 2) Pa)) (.var 0 :: shiftEnv 1 (shiftEnv 2 env)))) :=
    fun ρ' hm => (wn_sigma_inv (q := .zero) (A := .box P_k .unitTy)
      (wn_psubst_interpIPoly I D (D' := .existsIdx P_k D') hwf0 (H₂.env ρ' hm) (H₂.par ρ' hm))).2
  intro ρ' hmem
  refine ⟨allIPoly_sty (.existsIdx P_k D') hwf0 H₂ (v := .pair .zero (.box P_k .unitTy) _ (.var 1) (.var 0))
    (fun ρ'' hm'' => ?_) ρ' hmem, fun Q' hQ' => ?_⟩
  · refine .inr ⟨_, _, _, _, .refl _, wn_of_isNf rfl, wB₂ ρ'' hm'', Conv.refl _, ?_, hk₂ ρ'' hm'',
      pIn_full (hv₂ ρ'' hm'')⟩
    rw [psubst_interpIPoly]
    have e := shiftEnv_map_psubst 1 ρ'' (shiftEnv 2 env)
    simp only [liftSubN] at e
    simp only [List.map_cons, e, DisplayedSelf.Core.psubst_lift1_shift ρ'']
    exact Conv.refl _
  · have hbF := pIn_full (hv₂ ρ' hmem)
    have wB := wB₂ ρ' hmem
    obtain ⟨b, _, ⟨k, ρ, hρ, hk, rfl⟩, hb, rfl⟩ := hmem
    have hmem' : ExtBy (ExtBy S (PBox P_k))
        (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (.var 0 :: shiftEnv 1 env)) (consSub b (consSub k ρ)) :=
      ⟨b, _, ⟨k, ρ, hρ, hk, rfl⟩, hb, rfl⟩
    have cA₂ : Conv (psubst (consSub b (consSub k ρ)) (interpIPoly I D D' (rename (· + 2) Pa) (.var 1 :: shiftEnv 2 env)))
        (psubst (consSub k (consSub b (consSub k ρ)))
          (interpIPoly I D D' (rename (· + 1) (rename (· + 2) Pa)) (.var 0 :: shiftEnv 1 (shiftEnv 2 env)))) := by
      rw [psubst_interpIPoly, psubst_interpIPoly]
      simp only [List.map_cons, map_psubst_shiftEnv 1 (τ := consSub k (consSub b (consSub k ρ)))
        (ρ := consSub b (consSub k ρ)) (fun _ => rfl), psubst_shift_n 1 (τ := consSub k (consSub b (consSub k ρ)))
        (ρ := consSub b (consSub k ρ)) (fun _ => rfl)]
      exact Conv.refl _
    refine mem_sigma (a := k) hQ' (Conv.refl _) (Conv.refl _)
      (fun P₁ hP₁ => (kinterp_boxU_inv hP₁ k).mpr hk) (fun P₂ hP₂ => ?_)
    rw [← psubst_cons_eq] at hP₂
    refine mem_sigma (a := b) hP₂ cA₂ ?_ (fun P hP => ?_) (fun P₃ hP₃ => ?_)
    · simp only [psubst, psubst_allIPoly, List.map_cons,
        psubst_shift_n 1 (τ := liftSub (consSub b (consSub k ρ)))
          (ρ := fun j => rename (· + 1) (consSub b (consSub k ρ) j)) (fun _ => rfl),
        psubst_shift_n 2 (τ := liftSub (consSub k (consSub b (consSub k ρ))))
          (ρ := fun j => rename (· + 1) (consSub b (consSub k ρ) j)) (fun _ => rfl),
        psubst_lift_shift_n 1 (τ := liftSub (consSub b (consSub k ρ)))
          (ρ := fun j => rename (· + 1) (consSub b (consSub k ρ) j)) (fun _ => rfl),
        psubst_lift_shift_n 2 (τ := liftSub (consSub k (consSub b (consSub k ρ))))
          (ρ := fun j => rename (· + 1) (consSub b (consSub k ρ) j)) (fun _ => rfl),
        map_psubst_shiftEnv 2 (τ := liftSub (liftSub (consSub b (consSub k ρ))))
          (ρ := fun j => rename (· + 1) (rename (· + 1) (consSub b (consSub k ρ) j)))
          (fun _ => rfl), psubst_shift_n 2 (τ := liftSub (liftSub (consSub b (consSub k ρ))))
          (ρ := fun j => rename (· + 1) (rename (· + 1) (consSub b (consSub k ρ) j)))
          (fun _ => rfl),
        map_psubst_shiftEnv 3 (τ := liftSub (liftSub (consSub k (consSub b (consSub k ρ)))))
          (ρ := fun j => rename (· + 1) (rename (· + 1) (consSub b (consSub k ρ) j)))
          (fun _ => rfl), psubst_shift_n 3 (τ := liftSub (liftSub (consSub k (consSub b (consSub k ρ)))))
          (ρ := fun j => rename (· + 1) (rename (· + 1) (consSub b (consSub k ρ) j)))
          (fun _ => rfl),
        psubst_lift2_shift 2 (τ := liftSub (liftSub (consSub b (consSub k ρ))))
          (ρ := fun j => rename (· + 1) (rename (· + 1) (consSub b (consSub k ρ) j)))
          (fun _ => rfl),
        psubst_lift2_shift 3 (τ := liftSub (liftSub (consSub k (consSub b (consSub k ρ)))))
          (ρ := fun j => rename (· + 1) (rename (· + 1) (consSub b (consSub k ρ) j)))
          (fun _ => rfl)]
      exact Conv.refl _
    · exact (KInterpLayer.det hP (kinterp_psubst_interpIPoly I D l hwf' (H₂'.env _ hmem') (H₂'.par _ hmem'))
        cA₂.symm b).mpr hbF
    · rw [← psubst_cons_eq] at hP₃
      refine mem_sigma hP₃ ?_ ?_ (fun P hP => ?_) (fun P₄ hP₄ => ?_)
      · simp only [psubst,
          psubst_shift_n 2 (τ := consSub b (consSub k (consSub b (consSub k ρ))))
            (ρ := consSub b (consSub k ρ)) (fun _ => rfl),
          psubst_lift_shift_n 2 (τ := consSub b (consSub k (consSub b (consSub k ρ))))
            (ρ := consSub b (consSub k ρ)) (fun _ => rfl)]
        exact Conv.refl _
      · simp only [psubst_allIPoly, List.map_cons,
          map_psubst_shiftEnv 1 (τ := liftSub (consSub b (consSub k ρ)))
            (ρ := fun j => rename (· + 1) (consSub b (consSub k ρ) j)) (fun _ => rfl), psubst_shift_n 1 (τ := liftSub (consSub b (consSub k ρ)))
            (ρ := fun j => rename (· + 1) (consSub b (consSub k ρ) j)) (fun _ => rfl),
          map_psubst_shiftEnv 3 (τ := liftSub (consSub b (consSub k (consSub b (consSub k ρ)))))
            (ρ := fun j => rename (· + 1) (consSub b (consSub k ρ) j)) (fun _ => rfl), psubst_shift_n 3 (τ := liftSub (consSub b (consSub k (consSub b (consSub k ρ)))))
            (ρ := fun j => rename (· + 1) (consSub b (consSub k ρ) j)) (fun _ => rfl),
          psubst_lift2_shift 1 (τ := liftSub (consSub b (consSub k ρ)))
            (ρ := fun j => rename (· + 1) (consSub b (consSub k ρ) j)) (fun _ => rfl),
          psubst_lift2_shift 3 (τ := liftSub (consSub b (consSub k (consSub b (consSub k ρ)))))
            (ρ := fun j => rename (· + 1) (consSub b (consSub k ρ) j)) (fun _ => rfl)]
        exact Conv.refl _
      · simp only [psubst,
          psubst_shift_n 2 (τ := consSub b (consSub k (consSub b (consSub k ρ))))
            (ρ := consSub b (consSub k ρ)) (fun _ => rfl),
          psubst_lift_shift_n 2 (τ := consSub b (consSub k (consSub b (consSub k ρ))))
            (ρ := consSub b (consSub k ρ)) (fun _ => rfl)] at hP ⊢
        exact mem_refl hP (wn_pair (wn_of_isNf rfl) wB (semBoxU_wn _ hk) (pIn_wn hbF))
          (Conv.refl _) (Conv.refl _)
      · rw [← psubst_cons_eq, psubst_allIPoly] at hP₄
        simp only [List.map_cons,
          map_psubst_shiftEnv 3 (τ := consSub _ (consSub b (consSub k (consSub b (consSub k ρ)))))
            (ρ := consSub b (consSub k ρ)) (fun _ => rfl), psubst_shift_n 3 (τ := consSub _ (consSub b (consSub k (consSub b (consSub k ρ)))))
            (ρ := consSub b (consSub k ρ)) (fun _ => rfl),
          psubst_lift2_shift 3 (τ := consSub _ (consSub b (consSub k (consSub b (consSub k ρ)))))
            (ρ := consSub b (consSub k ρ)) (fun _ => rfl)] at hP₄
        exact ih H₂' Hr₂ hv₂ _ hmem' P₄ (by rw [psubst_allIPoly]; exact hP₄)

/-- The body of `liftAllIPoly (.guardEq lhs rhs D')` over the world extended by proof and payload. -/
theorem guard_branch {S : (Nat → Term) → Prop} {penv : List PPolyDesc} {env : List Term}
    {M f v : Term} {lhs rhs : PolyValExpr} {D' : IPolyDesc}
    (hwf0 : wfIPolyDesc I penv (.guardEq lhs rhs D') = true)
    (hwf₂ : wfIPolyDesc I penv D' = true)
    (H : TyHyp I D l Pa S penv env M) (Hr : RecHyp I D l h Pa S M f)
    (ih : ∀ {S' : (Nat → Term) → Prop} {Pa' : Term} {env' : List Term} {M' f' v' : Term},
      TyHyp I D l Pa' S' penv env' M' → RecHyp I D l h Pa' S' M' f' →
      (∀ ρ, S' ρ → PIn I D l Pa' (SIBAt I D l h) D' env' ρ (psubst ρ v')) →
      ∀ ρ, S' ρ → ∀ Q, KInterpLevel l (psubst ρ (allIPoly I D D' Pa' env' M' v')) Q →
        Q (psubst ρ (liftAllIPoly I D D' Pa' env' M' f' v'))) :
    ∀ ρ', ExtBy (ExtBy S (PEqG I lhs rhs env))
        (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (shiftEnv 1 env)) ρ' →
      (∃ Q', KInterpLevel l (psubst ρ' (allIPoly I D (.guardEq lhs rhs D') (rename (· + 2) Pa) (shiftEnv 2 env)
        (rename (liftRen (liftRen (· + 2))) M)
        (.pair .zero (.eqTy (.box I .unitTy) (evalPolyValExpr (shiftEnv 2 env) I lhs)
            (evalPolyValExpr (shiftEnv 2 env) I rhs))
          (interpIPoly I D D' (rename (· + 1) (rename (· + 2) Pa)) (shiftEnv 1 (shiftEnv 2 env))) (.var 1) (.var 0)))) Q') ∧
      ∀ Q', KInterpLevel l (psubst ρ' (allIPoly I D (.guardEq lhs rhs D') (rename (· + 2) Pa) (shiftEnv 2 env)
        (rename (liftRen (liftRen (· + 2))) M)
        (.pair .zero (.eqTy (.box I .unitTy) (evalPolyValExpr (shiftEnv 2 env) I lhs)
            (evalPolyValExpr (shiftEnv 2 env) I rhs))
          (interpIPoly I D D' (rename (· + 1) (rename (· + 2) Pa)) (shiftEnv 1 (shiftEnv 2 env))) (.var 1) (.var 0)))) Q' →
        Q' (psubst ρ' (letB (liftAllIPoly I D (.guardEq lhs rhs D') Pa env M f v))) := by
  have hS₁ := renS_extBy (PA := PEqG I lhs rhs env) H.ren (fun ρ ξ e _ he => pEqG_ren ρ ξ e he)
  have hS₂ := renS_extBy (PA := PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (shiftEnv 1 env)) hS₁
    (fun ρ ξ a _ hh => pIn_ren_at ρ ξ a hh)
  have H₂ := H.weaken 2 hS₂ fun _ hh => extBy_proj2 hh
  have Hr₂ := Hr.weaken 2 (S' := ExtBy (ExtBy S (PEqG I lhs rhs env))
    (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (shiftEnv 1 env))) fun _ hh => extBy_proj2 hh
  have hv₂ : ∀ ρ', ExtBy (ExtBy S (PEqG I lhs rhs env))
      (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (shiftEnv 1 env)) ρ' →
      PIn I D l (rename (· + 2) Pa) (SIBAt I D l h) D' (shiftEnv 2 env) ρ' (psubst ρ' (.var 0)) := by
    rintro _ ⟨b, _, ⟨e, ρ, hρ, he, rfl⟩, hb, rfl⟩
    simp only [PIn] at hb ⊢
    rw [map_psubst_shiftEnv 2 (ρ := ρ) (fun _ => rfl)]; (try rw [psubst_shift_n 2 (ρ := ρ) (fun _ => rfl) Pa])
    rw [map_psubst_shiftEnv 1 (ρ := ρ) (fun _ => rfl)] at hb; (try rw [psubst_shift_n 1 (ρ := ρ) (fun _ => rfl) Pa] at hb)
    exact hb
  have he₂ : ∀ ρ', ExtBy (ExtBy S (PEqG I lhs rhs env))
      (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (shiftEnv 1 env)) ρ' →
      SemEqOpen (psubst ρ' (evalPolyValExpr (shiftEnv 2 env) I lhs))
        (psubst ρ' (evalPolyValExpr (shiftEnv 2 env) I rhs)) (psubst ρ' (.var 1)) := by
    rintro _ ⟨b, _, ⟨e, ρ, hρ, he, rfl⟩, hb, rfl⟩
    have he' : SemEqOpen (psubst ρ (evalPolyValExpr env I lhs))
      (psubst ρ (evalPolyValExpr env I rhs)) e := he
    rw [psubst_evalPolyValExpr, psubst_evalPolyValExpr] at he'
    rw [psubst_evalPolyValExpr, psubst_evalPolyValExpr,
      map_psubst_shiftEnv 2 (ρ := ρ) (fun _ => rfl)]
    exact he'
  have wAB₂ : ∀ ρ', ExtBy (ExtBy S (PEqG I lhs rhs env))
      (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (shiftEnv 1 env)) ρ' →
      WN (psubst ρ' (.eqTy (.box I .unitTy) (evalPolyValExpr (shiftEnv 2 env) I lhs)
        (evalPolyValExpr (shiftEnv 2 env) I rhs))) ∧
      WN (psubst (liftSub ρ') (interpIPoly I D D' (rename (· + 1) (rename (· + 2) Pa)) (shiftEnv 1 (shiftEnv 2 env)))) :=
    fun ρ' hm => wn_sigma_inv (q := .zero)
      (wn_psubst_interpIPoly I D (D' := .guardEq lhs rhs D') hwf0 (H₂.env ρ' hm) (H₂.par ρ' hm))
  intro ρ' hmem
  refine ⟨allIPoly_sty (.guardEq lhs rhs D') hwf0 H₂ (v := .pair .zero _ _ (.var 1) (.var 0))
    (fun ρ'' hm'' => ?_) ρ' hmem, fun Q' hQ' => ?_⟩
  · refine .inr ⟨_, _, _, _, .refl _, (wAB₂ ρ'' hm'').1, (wAB₂ ρ'' hm'').2, ?_, ?_, ?_,
      pIn_full (hv₂ ρ'' hm'')⟩
    · show Conv (Term.eqTy (.box I .unitTy) (psubst ρ'' _) (psubst ρ'' _)) _
      rw [psubst_evalPolyValExpr, psubst_evalPolyValExpr]; exact Conv.refl _
    · rw [psubst_interpIPoly]
      have e := shiftEnv_map_psubst 1 ρ'' (shiftEnv 2 env)
      simp only [liftSubN] at e
      rw [e, DisplayedSelf.Core.psubst_lift1_shift ρ'']; exact Conv.refl _
    · have := he₂ ρ'' hm''
      rw [psubst_evalPolyValExpr, psubst_evalPolyValExpr] at this; exact this
  · have hbF := pIn_full (hv₂ ρ' hmem)
    have wAB := wAB₂ ρ' hmem
    have heq := he₂ ρ' hmem
    have henv := H₂.env ρ' hmem
    have hpar := H₂.par ρ' hmem
    obtain ⟨b, _, ⟨e, ρ, hρ, he, rfl⟩, hb, rfl⟩ := hmem
    have hmem' : ExtBy (ExtBy S (PEqG I lhs rhs env))
        (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (shiftEnv 1 env)) (consSub b (consSub e ρ)) :=
      ⟨b, _, ⟨e, ρ, hρ, he, rfl⟩, hb, rfl⟩
    have cA₂ : Conv (psubst (consSub b (consSub e ρ)) (interpIPoly I D D' (rename (· + 2) Pa) (shiftEnv 2 env)))
        (psubst (consSub e (consSub b (consSub e ρ)))
          (interpIPoly I D D' (rename (· + 1) (rename (· + 2) Pa)) (shiftEnv 1 (shiftEnv 2 env)))) := by
      rw [psubst_interpIPoly, psubst_interpIPoly,
        map_psubst_shiftEnv 1 (τ := consSub e (consSub b (consSub e ρ)))
          (ρ := consSub b (consSub e ρ)) (fun _ => rfl), psubst_shift_n 1 (τ := consSub e (consSub b (consSub e ρ)))
          (ρ := consSub b (consSub e ρ)) (fun _ => rfl)]
      exact Conv.refl _
    refine mem_sigma (a := e) hQ' (Conv.refl _) (Conv.refl _)
      (fun P₁ hP₁ => (kinterp_eqTy_inv hP₁ e).mpr heq) (fun P₂ hP₂ => ?_)
    rw [← psubst_cons_eq] at hP₂
    refine mem_sigma (a := b) hP₂ cA₂ ?_ (fun P hP => ?_) (fun P₃ hP₃ => ?_)
    · simp only [psubst,
        psubst_shift_n 1 (τ := liftSub (consSub b (consSub e ρ)))
          (ρ := fun j => rename (· + 1) (consSub b (consSub e ρ) j)) (fun _ => rfl),
        psubst_shift_n 2 (τ := liftSub (consSub e (consSub b (consSub e ρ))))
          (ρ := fun j => rename (· + 1) (consSub b (consSub e ρ) j)) (fun _ => rfl),
        psubst_lift_shift_n 1 (τ := liftSub (consSub b (consSub e ρ)))
          (ρ := fun j => rename (· + 1) (consSub b (consSub e ρ) j)) (fun _ => rfl),
        psubst_lift_shift_n 2 (τ := liftSub (consSub e (consSub b (consSub e ρ))))
          (ρ := fun j => rename (· + 1) (consSub b (consSub e ρ) j)) (fun _ => rfl),
        psubst_allIPoly_shift 2 (τ := liftSub (liftSub (consSub b (consSub e ρ))))
          (ρ := fun j => rename (· + 1) (rename (· + 1) (consSub b (consSub e ρ) j)))
          (fun _ => rfl),
        psubst_allIPoly_shift 3 (τ := liftSub (liftSub (consSub e (consSub b (consSub e ρ)))))
          (ρ := fun j => rename (· + 1) (rename (· + 1) (consSub b (consSub e ρ) j)))
          (fun _ => rfl)]
      exact Conv.refl _
    · exact (KInterpLayer.det hP (kinterp_psubst_interpIPoly I D l hwf₂ henv hpar) cA₂.symm b).mpr hbF
    · rw [← psubst_cons_eq] at hP₃
      refine mem_sigma hP₃ ?_ ?_ (fun P hP => ?_) (fun P₄ hP₄ => ?_)
      · simp only [psubst,
          psubst_shift_n 2 (τ := consSub b (consSub e (consSub b (consSub e ρ))))
            (ρ := consSub b (consSub e ρ)) (fun _ => rfl),
          psubst_lift_shift_n 2 (τ := consSub b (consSub e (consSub b (consSub e ρ))))
            (ρ := consSub b (consSub e ρ)) (fun _ => rfl)]
        exact Conv.refl _
      · rw [psubst_allIPoly_shift 1 (τ := liftSub (consSub b (consSub e ρ)))
            (ρ := fun j => rename (· + 1) (consSub b (consSub e ρ) j)) (fun _ => rfl),
          psubst_allIPoly_shift 3
            (τ := liftSub (consSub b (consSub e (consSub b (consSub e ρ)))))
            (ρ := fun j => rename (· + 1) (consSub b (consSub e ρ) j)) (fun _ => rfl)]
        exact Conv.refl _
      · simp only [psubst,
          psubst_shift_n 2 (τ := consSub b (consSub e (consSub b (consSub e ρ))))
            (ρ := consSub b (consSub e ρ)) (fun _ => rfl),
          psubst_lift_shift_n 2 (τ := consSub b (consSub e (consSub b (consSub e ρ))))
            (ρ := consSub b (consSub e ρ)) (fun _ => rfl)] at hP ⊢
        exact mem_refl hP (wn_pair wAB.1 wAB.2 (semEq_wn heq) (pIn_wn hbF))
          (Conv.refl _) (Conv.refl _)
      · rw [← psubst_cons_eq, psubst_allIPoly_shift 3
          (τ := consSub _ (consSub b (consSub e (consSub b (consSub e ρ)))))
          (ρ := consSub b (consSub e ρ)) (fun _ => rfl)] at hP₄
        exact ih H₂ Hr₂ hv₂ _ hmem' P₄ (by rw [psubst_allIPoly]; exact hP₄)

/-- **Semantics of the indexed lifting.** `liftAllIPoly I D D' Pa env M f v` belongs to every
interpretation of `allIPoly I D D' Pa env M v`, for `v` semantic at height `h` and `f` handling
height-`h` scrutinees. -/
theorem liftAllIPoly_sem (D' : IPolyDesc) : ∀ {S : (Nat → Term) → Prop} {penv : List PPolyDesc}
    {Pa : Term} {env : List Term} {M f v : Term}, wfIPolyDesc I penv D' = true →
    TyHyp I D l Pa S penv env M → RecHyp I D l h Pa S M f →
    (∀ ρ, S ρ → PIn I D l Pa (SIBAt I D l h) D' env ρ (psubst ρ v)) →
    ∀ ρ, S ρ → ∀ Q, KInterpLevel l (psubst ρ (allIPoly I D D' Pa env M v)) Q →
      Q (psubst ρ (liftAllIPoly I D D' Pa env M f v)) := by
  induction D' with
  | void =>
    intro S penv Pa env M f v _ _ _ hv ρ hρ Q hQ
    exact (kinterp_empty_inv hQ _).mpr (hv ρ hρ)
  | unit =>
    intro S penv Pa env M f v hwf H Hr hv ρ hρ Q hQ
    show Q (.unitElim (psubst (liftSub ρ) (allIPoly I D .unit (rename (· + 1) Pa) (shiftEnv 1 env)
      (rename (liftRen (liftRen (· + 1))) M) (.var 0))) (psubst ρ v)
      (.pair .zero (.eqTy .unitTy .star .star) .unitTy (.refl .star) .star))
    refine elim_unitElim hQ (motive_wn hwf H hρ) (wn_of_isNf rfl) ?_
    rcases hv ρ hρ with hn | hs
    · exact .inl hn
    · refine .inr ⟨hs, ?_⟩
      refine mem_sigma (A := .eqTy .unitTy .star (psubst ρ v)) (B := .unitTy) hQ ?_ (Conv.refl _)
        (fun P hP => mem_refl hP (wn_of_isNf rfl) (Conv.refl _) (parSteps_to_conv hs))
        (fun P hP => (kinterp_unit_inv hP _).mpr (.inr (.refl _)))
      exact (parSteps_to_conv (parSteps_map (f := fun x => .eqTy .unitTy .star x)
        (fun hp => ParRed.eqTy .unitTy .star hp) hs)).symm
  | constBox Q₀ =>
    intro S penv Pa env M f v hwf H Hr hv ρ hρ Q hQ
    have hvρ : SemBoxU Q₀ (psubst ρ v) := hv ρ hρ
    have wv := semBoxU_wn Q₀ hvρ
    obtain ⟨PA, FB, hA, hB, hiff⟩ := kinterp_isect_inv (A := .box Q₀ .unitTy)
      (B := psubst (liftSub ρ) (.sigma .zero (.eqTy (.box Q₀ .unitTy) (.var 0) (rename (· + 1) v))
        (.box Q₀ .unitTy))) hQ
    refine (hiff _).mpr ⟨?_, fun ξ => ?_⟩
    · show WN (.isectIntro (.box Q₀ .unitTy) (.sigma .zero (.eqTy (.box Q₀ .unitTy) (.var 0)
        (psubst (liftSub ρ) (rename (· + 1) v))) (.box Q₀ .unitTy)) (psubst ρ v)
        (.pair .zero (.eqTy (.box Q₀ .unitTy) (psubst ρ v) (psubst ρ v)) (.box Q₀ .unitTy) (.refl (psubst ρ v))
          (psubst ρ v)))
      rw [psubst_shift_lift]
      exact wn_isectIntro (wn_of_isNf rfl)
        (wn_sigma (wn_eqTy (wn_of_isNf rfl) (wn_of_isNf rfl) (wv.rename _)) (wn_of_isNf rfl)) wv
        (wn_pair (wn_eqTy (wn_of_isNf rfl) wv wv) (wn_of_isNf rfl) (wn_refl wv) wv)
    · have sb : ParSteps
          (.isectBase (rename ξ (psubst ρ (liftAllIPoly I D (.constBox Q₀) Pa env M f v))))
          (rename ξ (psubst ρ v)) := parSteps_single (ParRed.isectBaseBeta (.refl _))
      have sf : ParSteps
          (.isectFiber (rename ξ (psubst ρ (liftAllIPoly I D (.constBox Q₀) Pa env M f v))))
          (rename ξ (psubst ρ (.pair .zero (.eqTy (.box Q₀ .unitTy) v v) (.box Q₀ .unitTy) (.refl v) v))) :=
        parSteps_single (ParRed.isectFiberBeta (.refl _))
      have hsem := semBoxU_rename Q₀ ξ hvρ
      have hbase := kinterpLevel_back (hA ξ) sb ((kinterp_boxU_inv (hA ξ) _).mpr hsem)
      refine ⟨hbase, kinterpLevel_back (hB ξ _ hbase) sf ?_⟩
      have hK' : KInterpLevel l (.sigma .zero (.eqTy (.box Q₀ .unitTy)
          (.isectBase (rename ξ (psubst ρ (liftAllIPoly I D (.constBox Q₀) Pa env M f v))))
          (subst0 (.isectBase (rename ξ (psubst ρ (liftAllIPoly I D (.constBox Q₀) Pa env M f v))))
            (rename (liftRen ξ) (psubst (liftSub ρ) (rename (· + 1) v))))) (.box Q₀ .unitTy))
          (FB ξ (.isectBase (rename ξ (psubst ρ (liftAllIPoly I D (.constBox Q₀) Pa env M f v))))) :=
        hB ξ _ hbase
      rw [psubst_shift_lift, subst0_lift_shift] at hK'
      refine mem_sigma hK' ?_ (Conv.refl _)
        (fun P hP => mem_refl hP (wv.rename ξ) (parSteps_to_conv sb) (Conv.refl _))
        (fun P hP => (kinterp_boxU_inv hP _).mpr hsem)
      exact (parSteps_to_conv (parSteps_map
        (f := fun x => .eqTy (.box Q₀ .unitTy) x (rename ξ (psubst ρ v)))
        (fun hp => ParRed.eqTy (.refl _) hp (.refl _)) sb)).symm
  | param =>
    intro S penv Pa env M f v hwf H Hr hv ρ hρ Q hQ
    have hPa := H.par ρ hρ
    have hvC : Canon l (psubst ρ Pa) (psubst ρ v) := hv ρ hρ
    have wv := hvC.wn
    have wPa := ex_wn hPa
    have h1 : psubst (liftSub ρ) (rename (· + 1) Pa) = rename (· + 1) (psubst ρ Pa) :=
      DisplayedSelf.Core.psubst_lift1_shift ρ Pa
    have h1v : psubst (liftSub ρ) (rename (· + 1) v) = rename (· + 1) (psubst ρ v) :=
      DisplayedSelf.Core.psubst_lift1_shift ρ v
    have h2 : psubst (liftSub (liftSub ρ)) (rename (· + 2) Pa) = rename (· + 2) (psubst ρ Pa) :=
      DisplayedSelf.Core.psubst_lift2_shift ρ Pa
    obtain ⟨PA, FB, hA, hB, hiff⟩ := kinterp_isect_inv (A := psubst ρ Pa)
      (B := psubst (liftSub ρ) (.sigma .zero (.eqTy (rename (· + 1) Pa) (.var 0)
        (rename (· + 1) v)) (rename (· + 2) Pa))) hQ
    refine (hiff _).mpr ⟨?_, fun ξ => ?_⟩
    · show WN (.isectIntro (psubst ρ Pa)
        (.sigma .zero (.eqTy (psubst (liftSub ρ) (rename (· + 1) Pa)) (.var 0)
          (psubst (liftSub ρ) (rename (· + 1) v)))
          (psubst (liftSub (liftSub ρ)) (rename (· + 2) Pa))) (psubst ρ v)
        (.pair .zero (.eqTy (psubst ρ Pa) (psubst ρ v) (psubst ρ v))
          (psubst (liftSub ρ) (rename (· + 1) Pa)) (.refl (psubst ρ v)) (psubst ρ v)))
      rw [h1, h1v, h2]
      exact wn_isectIntro wPa
        (wn_sigma (wn_eqTy (wPa.rename _) (wn_of_isNf rfl) (wv.rename _)) (wPa.rename _)) wv
        (wn_pair (wn_eqTy wPa wv wv) (wPa.rename _) (wn_refl wv) wv)
    · have sb : ParSteps
          (.isectBase (rename ξ (psubst ρ (liftAllIPoly I D .param Pa env M f v))))
          (rename ξ (psubst ρ v)) := parSteps_single (ParRed.isectBaseBeta (.refl _))
      have sf : ParSteps
          (.isectFiber (rename ξ (psubst ρ (liftAllIPoly I D .param Pa env M f v))))
          (rename ξ (psubst ρ (.pair .zero (.eqTy Pa v v) (rename (· + 1) Pa) (.refl v) v))) :=
        parSteps_single (ParRed.isectFiberBeta (.refl _))
      have hsem := (canon_iff (hA ξ) _).mp (canon_rename ξ hvC)
      have hbase := kinterpLevel_back (hA ξ) sb hsem
      refine ⟨hbase, kinterpLevel_back (hB ξ _ hbase) sf ?_⟩
      have hK' := hB ξ _ hbase
      generalize hbs : Term.isectBase
        (rename ξ (psubst ρ (liftAllIPoly I D IPolyDesc.param Pa env M f v))) = base at hK' sb hbase ⊢
      have e1 := subst0_lift_shift ξ base (psubst ρ Pa)
      have e2 := subst0_lift_shift ξ base (psubst ρ v)
      simp only [subst0] at e1 e2
      have hC : psubst (liftSub (consSub base varSub))
          (rename (liftRen (liftRen ξ)) (rename (· + 2) (psubst ρ Pa))) =
          rename (· + 1) (rename ξ (psubst ρ Pa)) := by
        rw [DisplayedSelf.Core.rename_lift2_shift, psubst_rename, rename_eq_psubst (· + 1)]
        exact psubst_ext _ (fun j => rfl)
      simp only [subst0, psubst, rename, h1, h1v, h2, e1, e2, hC] at hK'
      show FB ξ base (Term.pair .zero
        (Term.eqTy (rename ξ (psubst ρ Pa)) (rename ξ (psubst ρ v)) (rename ξ (psubst ρ v)))
        (rename (liftRen ξ) (psubst (liftSub ρ) (rename (· + 1) Pa)))
        (Term.refl (rename ξ (psubst ρ v))) (rename ξ (psubst ρ v)))
      rw [h1, DisplayedSelf.Core.rename_lift1_shift]
      refine mem_sigma hK' ?_ (Conv.refl _)
        (fun P hP => mem_refl hP (wv.rename ξ) (parSteps_to_conv sb) (Conv.refl _))
        (fun P hP => by
          rw [subst0_rename_one] at hP
          exact (canon_iff hP _).mp (canon_rename ξ hvC))
      exact (parSteps_to_conv (parSteps_map
        (f := fun x => .eqTy (rename ξ (psubst ρ Pa)) x (rename ξ (psubst ρ v)))
        (fun hp => ParRed.eqTy (.refl _) hp (.refl _)) sb)).symm
  | recVar idx =>
    intro S penv Pa env M f v hwf H Hr hv ρ hρ Q hQ
    simp only [wfIPolyDesc] at hwf
    have hQ' : KInterpLevel l (psubst ρ (subst2 (evalPolyValExpr env I idx) v M)) Q := hQ
    rw [psubst_subst2_cons] at hQ'
    refine Hr ρ hρ _ _ ?_ ?_ Q hQ'
    · rw [psubst_evalPolyValExpr]; exact sem_evalBox (H.env ρ hρ) hwf
    · rw [psubst_evalPolyValExpr]; exact hv ρ hρ
  | existsIdx P_k D' ih =>
    intro S penv Pa env M f v hwf H Hr hv ρ hρ Q hQ
    have hwf' : wfIPolyDesc I (P_k :: penv) D' = true := by simpa only [wfIPolyDesc] using hwf
    have hB := exists_branch (v := v) hwf' H Hr (fun H' Hr' hv' => ih hwf' H' Hr' hv')
    have hS₁ := renS_extBy (PA := PBox P_k) H.ren (fun _ ξ _ _ hh => semBoxU_rename P_k ξ hh)
    have m2 : ExtBy (ExtBy S (PBox P_k))
        (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (.var 0 :: shiftEnv 1 env)) (liftSub (liftSub ρ)) :=
      lift_mem_extBy hS₁ (fun ρ' h' => pIn_ne_at (par_ext H.par ρ' h'))
        (lift_mem_extBy H.ren (fun _ _ => semBoxU_ne P_k (wne_var 0)) hρ)
    have wb : WN (psubst (liftSub (liftSub ρ))
        (letB (liftAllIPoly I D (.existsIdx P_k D') Pa env M f v))) := by
      obtain ⟨⟨Q', hQ'⟩, hm⟩ := hB _ m2; exact kinterpLevel_wn hQ' (hm Q' hQ')
    show Q (.letPair .zero .one (psubst (liftSub ρ) (allIPoly I D (.existsIdx P_k D')
      (rename (· + 1) Pa) (shiftEnv 1 env) (rename (liftRen (liftRen (· + 1))) M) (.var 0))) (psubst ρ v)
      (psubst (liftSub (liftSub ρ)) (letB (liftAllIPoly I D (.existsIdx P_k D') Pa env M f v))))
    refine elim_letPair hQ (motive_wn hwf H hρ) wb ?_
    rcases hv ρ hρ with hn | ⟨A₀, B₀, k, b, hs, wA, wB, cA, cB, hk, hb⟩
    · exact .inl hn
    · refine .inr ⟨A₀, B₀, k, b, hs, ?_⟩
      rw [← psubst_cons2_eq]
      have hb' : PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (.var 0 :: shiftEnv 1 env) (consSub k ρ) b := by
        show SIPoly I D l D' (psubst (consSub k ρ) (rename (· + 1) Pa)) ((Term.var 0 :: shiftEnv 1 env).map
          (psubst (consSub k ρ))) _ b
        simp only [List.map_cons]
        rw [map_psubst_shiftEnv 1 (ρ := ρ) (fun _ => rfl)]; (try rw [psubst_shift_n 1 (ρ := ρ) (fun _ => rfl) Pa]); exact hb
      refine (hB _ ⟨b, _, ⟨k, ρ, hρ, hk, rfl⟩, hb', rfl⟩).2 Q (hQ.conv (conv_branch 2
        (τ := consSub b (consSub k ρ)) (ρ := ρ) (fun _ => rfl) I D (.existsIdx P_k D') env M ?_))
      refine (Conv.pair_cong cA.symm ?_ (Conv.refl k) (Conv.refl b)).trans
        (parSteps_to_conv hs).symm
      rw [psubst_interpIPoly]
      have e := shiftEnv_map_psubst 1 (consSub b (consSub k ρ)) (shiftEnv 2 env)
      simp only [liftSubN] at e
      simp only [List.map_cons, e, map_psubst_shiftEnv 2 (τ := consSub b (consSub k ρ)) (ρ := ρ)
        (fun _ => rfl), psubst_shift_n 2 (τ := consSub b (consSub k ρ)) (ρ := ρ)
        (fun _ => rfl), DisplayedSelf.Core.psubst_lift1_shift (consSub b (consSub k ρ))]
      exact cB.symm
  | guardEq lhs rhs D' ih =>
    intro S penv Pa env M f v hwf H Hr hv ρ hρ Q hQ
    have hwf0 := hwf
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    have hB := guard_branch (v := v) hwf0 hwf.2 H Hr (fun H' Hr' hv' => ih hwf.2 H' Hr' hv')
    have hS₁ := renS_extBy (PA := PEqG I lhs rhs env) H.ren
      (fun ρ ξ e _ he => pEqG_ren ρ ξ e he)
    have m2 : ExtBy (ExtBy S (PEqG I lhs rhs env))
        (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (shiftEnv 1 env)) (liftSub (liftSub ρ)) :=
      lift_mem_extBy hS₁ (fun ρ' h' => pIn_ne_at (par_ext H.par ρ' h'))
        (lift_mem_extBy H.ren (fun _ _ => .inl (wne_var 0)) hρ)
    have wb : WN (psubst (liftSub (liftSub ρ))
        (letB (liftAllIPoly I D (.guardEq lhs rhs D') Pa env M f v))) := by
      obtain ⟨⟨Q', hQ'⟩, hm⟩ := hB _ m2; exact kinterpLevel_wn hQ' (hm Q' hQ')
    show Q (.letPair .zero .one (psubst (liftSub ρ) (allIPoly I D (.guardEq lhs rhs D')
      (rename (· + 1) Pa) (shiftEnv 1 env) (rename (liftRen (liftRen (· + 1))) M) (.var 0))) (psubst ρ v)
      (psubst (liftSub (liftSub ρ)) (letB (liftAllIPoly I D (.guardEq lhs rhs D') Pa env M f v))))
    refine elim_letPair hQ (motive_wn hwf0 H hρ) wb ?_
    rcases hv ρ hρ with hn | ⟨A₀, B₀, e, b, hs, wA, wB, cA, cB, he, hb⟩
    · exact .inl hn
    · refine .inr ⟨A₀, B₀, e, b, hs, ?_⟩
      rw [← psubst_cons2_eq]
      have he' : PEqG I lhs rhs env ρ e := by
        show SemEqOpen (psubst ρ _) (psubst ρ _) e
        rw [psubst_evalPolyValExpr, psubst_evalPolyValExpr]; exact he
      have hb' : PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D' (shiftEnv 1 env) (consSub e ρ) b := by
        show SIPoly I D l D' (psubst (consSub e ρ) (rename (· + 1) Pa)) ((shiftEnv 1 env).map (psubst (consSub e ρ))) _ b
        rw [map_psubst_shiftEnv 1 (ρ := ρ) (fun _ => rfl)]; (try rw [psubst_shift_n 1 (ρ := ρ) (fun _ => rfl) Pa]); exact hb
      refine (hB _ ⟨b, _, ⟨e, ρ, hρ, he', rfl⟩, hb', rfl⟩).2 Q (hQ.conv (conv_branch 2
        (τ := consSub b (consSub e ρ)) (ρ := ρ) (fun _ => rfl) I D (.guardEq lhs rhs D') env M
        ?_))
      refine (Conv.pair_cong ?_ ?_ (Conv.refl e) (Conv.refl b)).trans (parSteps_to_conv hs).symm
      · show Conv (Term.eqTy (.box I .unitTy) (psubst _ _) (psubst _ _)) A₀
        rw [psubst_evalPolyValExpr, psubst_evalPolyValExpr,
          map_psubst_shiftEnv 2 (ρ := ρ) (fun _ => rfl)]
        exact cA.symm
      · rw [psubst_interpIPoly]
        have e' := shiftEnv_map_psubst 1 (consSub b (consSub e ρ)) (shiftEnv 2 env)
        simp only [liftSubN] at e'
        rw [e', DisplayedSelf.Core.psubst_lift1_shift (consSub b (consSub e ρ)),
          map_psubst_shiftEnv 2 (ρ := ρ) (fun _ => rfl), psubst_shift_n 2 (ρ := ρ) (fun _ => rfl)]
        exact cB.symm
  | sum D₁ D₂ ih₁ ih₂ =>
    intro S penv Pa env M f v hwf H Hr hv ρ hρ Q hQ
    have hwf0 := hwf
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    have hL := sum_branch_inl (v := v) (D₂ := D₂) hwf.1 hwf.2 H Hr
      (fun H' Hr' hv' => ih₁ hwf.1 H' Hr' hv')
    have hR := sum_branch_inr (v := v) (D₁ := D₁) hwf.1 hwf.2 H Hr
      (fun H' Hr' hv' => ih₂ hwf.2 H' Hr' hv')
    have mL := lift_mem_extBy (PA := PIn I D l Pa (SIBAt I D l h) D₁ env) H.ren
      (fun ρ' h' => pIn_ne_at (H.par ρ' h')) hρ
    have mR := lift_mem_extBy (PA := PIn I D l Pa (SIBAt I D l h) D₂ env) H.ren
      (fun ρ' h' => pIn_ne_at (H.par ρ' h')) hρ
    have wl : WN (psubst (liftSub ρ) (caseL (liftAllIPoly I D (.sum D₁ D₂) Pa env M f v))) := by
      obtain ⟨⟨Q', hQ'⟩, hm⟩ := hL _ mL; exact kinterpLevel_wn hQ' (hm Q' hQ')
    have wr : WN (psubst (liftSub ρ) (caseR (liftAllIPoly I D (.sum D₁ D₂) Pa env M f v))) := by
      obtain ⟨⟨Q', hQ'⟩, hm⟩ := hR _ mR; exact kinterpLevel_wn hQ' (hm Q' hQ')
    show Q (.caseSum .one (psubst (liftSub ρ) (allIPoly I D (.sum D₁ D₂) (rename (· + 1) Pa) (shiftEnv 1 env)
      (rename (liftRen (liftRen (· + 1))) M) (.var 0))) (psubst ρ (interpIPoly I D D₁ Pa env))
      (psubst ρ (interpIPoly I D D₂ Pa env)) (psubst ρ v)
      (psubst (liftSub ρ) (caseL (liftAllIPoly I D (.sum D₁ D₂) Pa env M f v)))
      (psubst (liftSub ρ) (caseR (liftAllIPoly I D (.sum D₁ D₂) Pa env M f v))))
    refine elim_caseSum hQ (motive_wn hwf0 H hρ) (wn_psubst_interpIPoly I D hwf.1 (H.env ρ hρ) (H.par ρ hρ))
      (wn_psubst_interpIPoly I D hwf.2 (H.env ρ hρ) (H.par ρ hρ)) wl wr ?_
    rcases hv ρ hρ with hn | ⟨A₀, B₀, a, hs, wA, wB, cA, cB, ha⟩ | ⟨A₀, B₀, b, hs, wA, wB, cA, cB, hb⟩
    · exact .inl hn
    · refine .inr (.inl ⟨A₀, B₀, a, hs, ?_⟩)
      rw [← psubst_cons_eq]
      refine (hL _ ⟨a, ρ, hρ, ha, rfl⟩).2 Q (hQ.conv (conv_branch 1 (τ := consSub a ρ) (ρ := ρ)
        (fun _ => rfl) I D (.sum D₁ D₂) env M ?_))
      refine (Conv.inl_cong ?_ ?_ (Conv.refl a)).trans (parSteps_to_conv hs).symm
      · rw [psubst_interpIPoly, map_psubst_shiftEnv 1 (ρ := ρ) (fun _ => rfl), psubst_shift_n 1 (ρ := ρ) (fun _ => rfl)]; exact cA.symm
      · rw [psubst_interpIPoly, map_psubst_shiftEnv 1 (ρ := ρ) (fun _ => rfl), psubst_shift_n 1 (ρ := ρ) (fun _ => rfl)]; exact cB.symm
    · refine .inr (.inr ⟨A₀, B₀, b, hs, ?_⟩)
      rw [← psubst_cons_eq]
      refine (hR _ ⟨b, ρ, hρ, hb, rfl⟩).2 Q (hQ.conv (conv_branch 1 (τ := consSub b ρ) (ρ := ρ)
        (fun _ => rfl) I D (.sum D₁ D₂) env M ?_))
      refine (Conv.inr_cong ?_ ?_ (Conv.refl b)).trans (parSteps_to_conv hs).symm
      · rw [psubst_interpIPoly, map_psubst_shiftEnv 1 (ρ := ρ) (fun _ => rfl), psubst_shift_n 1 (ρ := ρ) (fun _ => rfl)]; exact cA.symm
      · rw [psubst_interpIPoly, map_psubst_shiftEnv 1 (ρ := ρ) (fun _ => rfl), psubst_shift_n 1 (ρ := ρ) (fun _ => rfl)]; exact cB.symm
  | prod D₁ D₂ ih₁ ih₂ =>
    intro S penv Pa env M f v hwf H Hr hv ρ hρ Q hQ
    have hwf0 := hwf
    simp only [wfIPolyDesc, Bool.and_eq_true] at hwf
    have hB := prod_branch (v := v) hwf.1 hwf.2 H Hr (fun H' Hr' hv' => ih₁ hwf.1 H' Hr' hv')
      (fun H' Hr' hv' => ih₂ hwf.2 H' Hr' hv')
    have hS₁ := renS_extBy (PA := PIn I D l Pa (SIBAt I D l h) D₁ env) H.ren
      (fun ρ ξ a _ hh => pIn_ren_at ρ ξ a hh)
    have m2 : ExtBy (ExtBy S (PIn I D l Pa (SIBAt I D l h) D₁ env))
        (PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D₂ (shiftEnv 1 env)) (liftSub (liftSub ρ)) :=
      lift_mem_extBy hS₁ (fun ρ' h' => pIn_ne_at (par_ext H.par ρ' h'))
        (lift_mem_extBy H.ren (fun ρ' h' => pIn_ne_at (H.par ρ' h')) hρ)
    have wb : WN (psubst (liftSub (liftSub ρ))
        (letB (liftAllIPoly I D (.prod D₁ D₂) Pa env M f v))) := by
      obtain ⟨⟨Q', hQ'⟩, hm⟩ := hB _ m2; exact kinterpLevel_wn hQ' (hm Q' hQ')
    show Q (.letPair .one .one (psubst (liftSub ρ) (allIPoly I D (.prod D₁ D₂) (rename (· + 1) Pa) (shiftEnv 1 env)
      (rename (liftRen (liftRen (· + 1))) M) (.var 0))) (psubst ρ v)
      (psubst (liftSub (liftSub ρ)) (letB (liftAllIPoly I D (.prod D₁ D₂) Pa env M f v))))
    refine elim_letPair hQ (motive_wn hwf0 H hρ) wb ?_
    rcases hv ρ hρ with hn | ⟨A₀, B₀, a, b, hs, wA, wB, cA, cB, ha, hb⟩
    · exact .inl hn
    · refine .inr ⟨A₀, B₀, a, b, hs, ?_⟩
      rw [← psubst_cons2_eq]
      have hb' : PIn I D l (rename (· + 1) Pa) (SIBAt I D l h) D₂ (shiftEnv 1 env) (consSub a ρ) b := by
        show SIPoly I D l D₂ (psubst (consSub a ρ) (rename (· + 1) Pa)) ((shiftEnv 1 env).map (psubst (consSub a ρ))) _ b
        rw [map_psubst_shiftEnv 1 (ρ := ρ) (fun _ => rfl)]; (try rw [psubst_shift_n 1 (ρ := ρ) (fun _ => rfl) Pa]); exact hb
      refine (hB _ ⟨b, _, ⟨a, ρ, hρ, ha, rfl⟩, hb', rfl⟩).2 Q (hQ.conv (conv_branch 2
        (τ := consSub b (consSub a ρ)) (ρ := ρ) (fun _ => rfl) I D (.prod D₁ D₂) env M ?_))
      refine (Conv.pair_cong ?_ ?_ (Conv.refl a) (Conv.refl b)).trans (parSteps_to_conv hs).symm
      · rw [psubst_interpIPoly, map_psubst_shiftEnv 2 (ρ := ρ) (fun _ => rfl), psubst_shift_n 2 (ρ := ρ) (fun _ => rfl)]; exact cA.symm
      · rw [psubst_shift_lift, psubst_interpIPoly, map_psubst_shiftEnv 2 (ρ := ρ) (fun _ => rfl), psubst_shift_n 2 (ρ := ρ) (fun _ => rfl)]
        exact cB.symm

end LiftSem

/-! ## The eliminator `indIBox` -/

/-- Worlds that are pure renamings. -/
def SRen (ρ : Nat → Term) : Prop := ∃ ζ : Nat → Nat, ρ = fun j => .var (ζ j)

theorem renS_sRen : RenS SRen := by
  rintro _ ξ ⟨ζ, rfl⟩; exact ⟨fun j => ξ (ζ j), rfl⟩

/-- The motive is interpretable at every semantic index/scrutinee pair in every renamed world. -/
def MotOK (I : PPolyDesc) (D : IPolyDesc) (l : Nat) (Pa M : Term) : Prop :=
  ∀ (ξ : Nat → Nat) (i t : Term), SemBoxU I i → SIB I D l (rename ξ Pa) i t →
    ∃ Q, KInterpLevel l (subst2 i t (rename (liftRen (liftRen ξ)) M)) Q

theorem MotOK.rename {I : PPolyDesc} {D : IPolyDesc} {l : Nat} {Pa M : Term}
    (H : MotOK I D l Pa M) (ζ : Nat → Nat) :
    MotOK I D l (Core.rename ζ Pa) (Core.rename (liftRen (liftRen ζ)) M) := by
  intro ξ i t hi ht
  have e : Core.rename (liftRen (liftRen ξ)) (Core.rename (liftRen (liftRen ζ)) M) =
      Core.rename (liftRen (liftRen (fun j => ξ (ζ j)))) M := by
    rw [rename_rename, liftRen_comp, liftRen_comp]
  rw [rename_rename] at ht
  rw [e]; exact H _ i t hi ht

theorem psubst_cons2_ren (ζ : Nat → Nat) (i t M : Term) :
    psubst (consSub t (consSub i (fun j => .var (ζ j)))) M =
      subst2 i t (rename (liftRen (liftRen ζ)) M) := by
  simp only [subst2]; rw [psubst_rename]
  exact psubst_ext M (fun j => match j with | 0 => rfl | 1 => rfl | _ + 2 => rfl)

theorem subst2_var_lift2 (M : Term) :
    subst2 (.var 1) (.var 0) (rename (liftRen (liftRen (· + 2))) M) = M := by
  simp only [subst2]; rw [psubst_rename]
  refine Eq.trans (psubst_ext (σ₂ := varSub) M ?_) (psubst_varSub M)
  intro j; match j with | 0 => rfl | 1 => rfl | _ + 2 => rfl

theorem tyHyp_sRen {I : PPolyDesc} {D : IPolyDesc} {l : Nat} {Pa M : Term}
    (H : MotOK I D l Pa M) (hPa : ∃ P, KInterpLevel l Pa P)
    {i' : Term} (hi' : SemBoxU I i') : TyHyp I D l Pa SRen [I] [i'] M where
  ren := renS_sRen
  par := by
    rintro _ ⟨ζ, rfl⟩
    rw [← rename_eq_psubst]; exact ex_rename hPa ζ
  env := by
    rintro _ ⟨ζ, rfl⟩
    show SemIdxEnv [I] [psubst _ i']
    rw [← rename_eq_psubst]
    exact semIdxEnv_cons (semBoxU_rename I ζ hi') semIdxEnv_nil
  mot := by
    rintro _ ⟨ζ, rfl⟩ i t hi ht
    rw [← rename_eq_psubst] at ht
    rw [psubst_cons2_ren]; exact H ζ i t hi ht

theorem pi_app' {l : Nat} {q : Grade} {A B : Term} {P : Term → Prop} {f a : Term}
    (h : KInterpLevel l (.pi q A B) P) (hf : P f) (ha : ∀ PA, KInterpLevel l A PA → PA a) :
    ∃ Q, KInterpLevel l (subst0 a B) Q ∧ Q (.app q f a) := by
  obtain ⟨PA, FB, hA, hB, hiff⟩ := kinterp_pi_inv h
  have hA0 : KInterpLevel l A (PA id) := by have := hA id; rwa [rename_id'] at this
  have ha' := ha _ hA0
  have hB0 : KInterpLevel l (subst0 a B) (FB id a) := by
    have := hB id a ha'; rwa [rename_liftRen_id] at this
  have := ((hiff f).mp hf).2 id a ha'
  rw [rename_id'] at this
  exact ⟨_, hB0, this⟩

theorem subst0_pi_interp (I : PPolyDesc) (D : IPolyDesc) (q : Grade) (Pa i' B : Term) :
    subst0 i' (.pi q (interpIPoly I D D (rename (· + 1) Pa) [.var 0]) B) =
      .pi q (interpIPoly I D D Pa [i']) (psubst (liftSub (consSub i' varSub)) B) := by
  show Term.pi q (psubst (consSub i' varSub) (interpIPoly I D D (rename (· + 1) Pa) [.var 0])) _ = _
  rw [psubst_interpIPoly, psubst_cons_rename_one]; rfl

theorem subst0_lift_pi_all (I : PPolyDesc) (D : IPolyDesc) (q : Grade) (Pa i' v M C : Term) :
    subst0 v (psubst (liftSub (consSub i' varSub))
      (.pi q (allIPoly I D D (rename (· + 2) Pa) [.var 1]
        (rename (liftRen (liftRen (· + 2))) M) (.var 0)) C)) =
    .pi q (allIPoly I D D Pa [i'] M v)
      (psubst (liftSub (consSub v varSub)) (psubst (liftSub (liftSub (consSub i' varSub))) C)) := by
  show Term.pi q (psubst (consSub v varSub) (psubst (liftSub (consSub i' varSub))
    (allIPoly I D D (rename (· + 2) Pa) [.var 1]
      (rename (liftRen (liftRen (· + 2))) M) (.var 0)))) _ = _
  have hl : List.map (psubst (fun i => psubst (consSub v varSub) (liftSub (consSub i' varSub) i)))
      [Term.var 1] = [i'] := by
    show [psubst (consSub v varSub) (rename (· + 1) i')] = [i']
    rw [psubst_cons_rename_one]
  have hM : psubst (liftSub (liftSub
      (fun i => psubst (consSub v varSub) (liftSub (consSub i' varSub) i))))
      (rename (liftRen (liftRen (· + 2))) M) = M := by
    rw [psubst_rename]
    refine Eq.trans (psubst_ext (σ₂ := varSub) M ?_) (psubst_varSub M)
    intro j; match j with | 0 => rfl | 1 => rfl | _ + 2 => rfl
  have hP : psubst (fun i => psubst (consSub v varSub) (liftSub (consSub i' varSub) i))
      (rename (· + 2) Pa) = Pa := by
    rw [psubst_rename]
    exact (psubst_ext Pa (fun _ => rfl)).trans (psubst_varSub Pa)
  rw [psubst_psubst, psubst_allIPoly, hl, hM, hP]; rfl

theorem kill2 (a v x : Term) :
    psubst (consSub a varSub) (psubst (liftSub (consSub v varSub))
      (rename (· + 1) (rename (· + 1) x))) = x := by
  rw [psubst_psubst, psubst_rename, psubst_rename]
  exact (psubst_ext x (fun _ => rfl)).trans (psubst_varSub x)

theorem kill3 (a v i' x : Term) :
    psubst (consSub a varSub) (psubst (liftSub (consSub v varSub))
      (psubst (liftSub (liftSub (consSub i' varSub))) (rename (· + 3) x))) = x := by
  rw [psubst_psubst, psubst_psubst, psubst_rename]
  exact (psubst_ext x (fun _ => rfl)).trans (psubst_varSub x)

theorem stepCod_eq (I : PPolyDesc) (D : IPolyDesc) (Pa a v i' M : Term) :
    subst0 a (psubst (liftSub (consSub v varSub)) (psubst (liftSub (liftSub (consSub i' varSub)))
      (subst2 (.var 2) (.iroll I D (rename (· + 3) Pa) (.var 2) (.var 1))
        (rename (liftRen (liftRen (· + 3))) M)))) = subst2 i' (.iroll I D Pa i' v) M := by
  simp only [subst0, subst2]
  rw [psubst_psubst, psubst_psubst, psubst_psubst, psubst_rename]
  apply psubst_ext; intro j
  match j with
  | 0 =>
    show psubst _ (Term.iroll I D (rename (· + 3) Pa) (.var 2) (.var 1)) = Term.iroll I D Pa i' v
    simp only [psubst]
    congr 1
    · rw [psubst_rename]
      exact (psubst_ext (σ₂ := varSub) Pa (fun _ => rfl)).trans (psubst_varSub Pa)
    · show psubst _ (rename (· + 1) (rename (· + 1) i')) = i'
      rw [psubst_rename, psubst_rename]
      exact (psubst_ext (σ₂ := varSub) i' (fun _ => rfl)).trans (psubst_varSub i')
    · show psubst (consSub a varSub) (rename (· + 1) v) = v
      exact psubst_cons_rename_one a v
  | 1 =>
    show psubst _ (rename (· + 1) (rename (· + 1) i')) = i'
    rw [psubst_rename, psubst_rename]
    exact (psubst_ext (σ₂ := varSub) i' (fun _ => rfl)).trans (psubst_varSub i')
  | _ + 2 => rfl

theorem recBody_eq (I : PPolyDesc) (D : IPolyDesc) (ζ : Nat → Nat) (Pa M step i₂ t₂ : Term) :
    subst0 t₂ (psubst (liftSub (consSub i₂ varSub))
      (psubst (liftSub (liftSub (fun j => .var (ζ j))))
        (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M)
          (rename (· + 2) step) (.var 1) (.var 0)))) =
      .indIBox I D (rename ζ Pa) (rename (liftRen (liftRen ζ)) M) (rename ζ step) i₂ t₂ := by
  show Term.indIBox I D _ _ _ _ _ = _
  congr 1
  · rw [psubst_psubst, psubst_psubst, psubst_rename, rename_eq_psubst]
    apply psubst_ext; intro j; rfl
  · rw [psubst_psubst, psubst_psubst, psubst_rename, rename_eq_psubst]
    apply psubst_ext; intro j
    match j with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  · rw [psubst_psubst, psubst_psubst, psubst_rename, rename_eq_psubst]
    apply psubst_ext; intro j; rfl
  · exact psubst_cons_rename_one t₂ i₂

/-- The eliminator on a scrutinee of height `h`, for every interpretable motive and semantic
step. -/
theorem indIBox_sem (I : PPolyDesc) (D : IPolyDesc) (hwf : wfIPolyDesc I [I] D = true) {l : Nat}
    (h : Nat) : ∀ {Pa M step : Term}, (∃ P, KInterpLevel l Pa P) → MotOK I D l Pa M →
    (∃ Ps, SemTy (indIBoxStepTy I D Pa M) Ps ∧ Ps step) →
    ∀ {i t : Term}, SemBoxU I i → SIBAt I D l h Pa i t →
    ∀ Q, KInterpLevel l (subst2 i t M) Q → Q (.indIBox I D Pa M step i t) := by
  induction h with
  | zero =>
    intro Pa M step hPa HM Hs i t hi ht Q hQ
    have wM : WN M := by
      obtain ⟨Q', hQ'⟩ := HM (· + 2) (.var 1) (.var 0) (semBoxU_ne I (wne_var 1))
        (semIBox_ne I D _ _ (wne_var 0))
      rw [subst2_var_lift2] at hQ'; exact kinterpLevel_wn_type hQ'
    obtain ⟨Ps, hTy, hs⟩ := Hs
    exact kinterpLevel_ne hQ (wne_indIBox (ex_wn hPa) wM (hTy.wn hs) (semBoxU_wn I hi) ht)
  | succ h ih =>
    intro Pa M step hPa HM Hs i t hi ht Q hQ
    have wM : WN M := by
      obtain ⟨Q', hQ'⟩ := HM (· + 2) (.var 1) (.var 0) (semBoxU_ne I (wne_var 1))
        (semIBox_ne I D _ _ (wne_var 0))
      rw [subst2_var_lift2] at hQ'; exact kinterpLevel_wn_type hQ'
    have Hs0 := Hs
    obtain ⟨Ps, ⟨l₀, hK⟩, hstep⟩ := Hs
    rcases ht with hn | ⟨Pb, i', v, hs, hwb, hcb, hci, hi', hv⟩
    · exact kinterpLevel_ne hQ (wne_indIBox (ex_wn hPa) wM (kinterpLevel_wn hK hstep)
        (semBoxU_wn I hi) hn)
    · have red : ParSteps (.indIBox I D Pa M step i t)
          (.app .one (.app .zero (.app .zero step i') v)
            (liftAllIPoly I D D Pa [i'] M
              (.lam .zero (.box I .unitTy) (.lam .one (.ibox I D (rename (· + 1) Pa) (.var 0))
                (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M)
                  (rename (· + 2) step) (.var 1) (.var 0)))) v)) :=
        (parSteps_map (f := fun x => .indIBox I D Pa M step i x)
          (fun hp => ParRed.indIBoxCong (.refl _) (.refl _) (.refl _) (.refl _) hp) hs).trans
          (parSteps_single (ParRed.indIBoxBeta (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)))
      have TH := tyHyp_sRen HM hPa hi'
      have RH : RecHyp I D l h Pa SRen M
          (.lam .zero (.box I .unitTy) (.lam .one (.ibox I D (rename (· + 1) Pa) (.var 0))
            (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M)
              (rename (· + 2) step) (.var 1) (.var 0)))) := by
        rintro _ ⟨ζ, rfl⟩ i₂ t₂ hi₂ ht₂ Q₂ hQ₂
        rw [← rename_eq_psubst] at ht₂
        rw [psubst_cons2_ren] at hQ₂
        have s1 : ParRed
            (.app .one (.app .zero (psubst (fun j => .var (ζ j))
              (.lam .zero (.box I .unitTy) (.lam .one (.ibox I D (rename (· + 1) Pa) (.var 0))
                (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M)
                  (rename (· + 2) step) (.var 1) (.var 0))))) i₂) t₂)
            (.app .one (subst0 i₂ (psubst (liftSub (fun j => .var (ζ j)))
              (.lam .one (.ibox I D (rename (· + 1) Pa) (.var 0))
                (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M)
                  (rename (· + 2) step) (.var 1) (.var 0))))) t₂) :=
          ParRed.appCong (ParRed.appBeta (.refl _) (.refl _)) (.refl _)
        have s2 : ParRed
            (.app .one (subst0 i₂ (psubst (liftSub (fun j => .var (ζ j)))
              (.lam .one (.ibox I D (rename (· + 1) Pa) (.var 0))
                (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M)
                  (rename (· + 2) step) (.var 1) (.var 0))))) t₂)
            (subst0 t₂ (psubst (liftSub (consSub i₂ varSub))
              (psubst (liftSub (liftSub (fun j => .var (ζ j))))
                (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M)
                  (rename (· + 2) step) (.var 1) (.var 0))))) :=
          ParRed.appBeta (.refl _) (.refl _)
        have red₂ := ParSteps.step s1 (parSteps_single s2)
        rw [recBody_eq] at red₂
        have Hs' : ∃ Ps, SemTy (indIBoxStepTy I D (rename ζ Pa) (rename (liftRen (liftRen ζ)) M)) Ps ∧
            Ps (rename ζ step) := by
          obtain ⟨Ps, hTy, hs⟩ := Hs0
          obtain ⟨P', hTy', himp⟩ := hTy.rename ζ
          rw [rename_indIBoxStepTy] at hTy'
          exact ⟨P', hTy', himp _ hs⟩
        exact kinterpLevel_back hQ₂ red₂
          (ih (ex_rename hPa ζ) (HM.rename ζ) Hs' hi₂ ht₂ Q₂ hQ₂)
      have hvS : ∀ ρ, SRen ρ → PIn I D l Pa (SIBAt I D l h) D [i'] ρ (psubst ρ v) := by
        rintro _ ⟨ζ, rfl⟩
        have := semIPoly_rename ζ (fun hh => semBoxU_rename _ ζ hh) D Pa [i']
          (PPa' := Canon l (rename ζ Pa)) (P₁ := SIBAt I D l h Pa)
          (P₂ := SIBAt I D l h (rename ζ Pa)) (fun _ hh => canon_rename ζ hh)
          (fun i t hh => sibAt_rename h ζ Pa i t hh) hv
        simp only [PIn, List.map_cons, List.map_nil, ← rename_eq_psubst] at this ⊢
        exact this
      have hvF : SemIPolyOpen I D SemBoxU D Pa [i'] (Canon l Pa) (SIB I D l Pa) v :=
        semIPoly_mono D Pa [i'] (fun _ x => x) (fun _ _ hh => ⟨h, hh⟩) hv
      obtain ⟨Qa, hQa⟩ := allIPoly_sty (I := I) (D := D) (l := l) D hwf TH (v := v)
        (fun ρ hρ => pIn_full (hvS ρ hρ)) varSub ⟨id, rfl⟩
      have hmemA := liftAllIPoly_sem (h := h) D hwf TH RH hvS varSub ⟨id, rfl⟩ Qa hQa
      rw [psubst_varSub] at hQa hmemA
      have hK' := kinterpLevel_mono (Nat.le_max_left l₀ l) hK
      obtain ⟨Q₁, hQ₁, h₁⟩ := pi_app' hK' hstep
        (fun PA hPA => (kinterp_boxU_inv hPA _).mpr hi')
      rw [subst0_pi_interp] at hQ₁
      obtain ⟨Q₂, hQ₂, h₂⟩ := pi_app' hQ₁ h₁ (fun PA hPA =>
        (kinterpLevel_det hPA (kinterp_interpIPoly_root I D hwf hPa hi') (Conv.refl _) v).mpr hvF)
      rw [subst0_lift_pi_all] at hQ₂
      obtain ⟨Q₃, hQ₃, h₃⟩ := pi_app' hQ₂ h₂ (fun PA hPA =>
        (kinterpLevel_det hPA hQa (Conv.refl _) _).mpr hmemA)
      rw [stepCod_eq] at hQ₃
      have hiroll : Conv (Term.iroll I D Pb i' v) (Term.iroll I D Pa i' v) :=
        Conv.map (f := fun x => Term.iroll I D x i' v) (fun hp => ParRed.iroll hp (.refl _) (.refl _)) hcb
      have hc : Conv (subst2 i t M) (subst2 i' (.iroll I D Pa i' v) M) :=
        Conv.subst2 hci.symm ((parSteps_to_conv hs).trans hiroll) (Conv.refl M)
      exact kinterpLevel_back hQ red ((kinterpLevel_det hQ hQ₃ hc _).mpr h₃)

theorem sem_indIBox (I : PPolyDesc) (D : IPolyDesc) (hwf : wfIPolyDesc I [I] D = true)
    {l : Nat} {Pa M step : Term} {PPa Ps : Term → Prop} (hPa : KInterpLevel l Pa PPa)
    (hM : MotOK I D l Pa M)
    (hstepTy : SemTy (indIBoxStepTy I D Pa M) Ps) (hstep : Ps step)
    {i t : Term} (hi : SemBoxU I i) (ht : SemIBoxOpen I D Pa PPa i t) :
    ∃ Q, KInterpLevel l (subst2 i t M) Q ∧ Q (.indIBox I D Pa M step i t) := by
  obtain ⟨h, ht'⟩ := ht
  have ht'' : SIBAt I D l h Pa i t :=
    semIBoxAt_convP I D (Conv.refl _) (fun t h => (canon_iff hPa t).mpr h) h ht'
  have hPa' : ∃ P, KInterpLevel l Pa P := ⟨_, hPa⟩
  obtain ⟨Q, hQ⟩ := hM id i t hi (by rw [rename_id']; exact ⟨h, ht''⟩)
  have e : rename (liftRen (liftRen id)) M = M :=
    (rename_ext (ξ₂ := fun i => i) M (fun j => match j with | 0 => rfl | 1 => rfl | _ + 2 => rfl)).trans (rename_id M)
  rw [e] at hQ
  exact ⟨Q, hQ, indIBox_sem I D hwf h hPa' hM ⟨Ps, hstepTy, hstep⟩ hi ht'' Q hQ⟩

#print axioms kinterp_interpIPoly_root
#print axioms semIBox_iroll
#print axioms sem_indIBox

end DisplayedSelf.Core.OpenNorm
