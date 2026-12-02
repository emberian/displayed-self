/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.EvalCheck

/-!
# Graded Dependent Object Telescopes & Incremental Mixin Framing (`DisplayedSelf.Mixin.Telescope`)

Mechanizes the dependent object telescope calculus (`λ_GMix`) over `DisplayedSelf.Core`:
1. Stratified acyclic graded prefix telescopes (`Tele`, `WfTele`, `NoDupLabels`).
2. Dependent object typing (`WellTypedObj`), transitive obligation cones (`computeObligationCones`,
   `fieldObligationCone`), and incremental mixin layers (`MixinLayer`, `applyMixin`).
3. Fine-grained dependent proof framing (`dependent_mixin_frame`, `dependent_mixin_frame_zero`,
   `IncrementalMixinObligations`, `mixin_composition_wellTyped`, `mixin_override_wellTyped`).
4. First-class unboxed `Σ`-elaboration & runtime erasure (`Tele.toSigma`, `ObjVal.toPair`,
   `wfTele_toSigma`, `wellTypedObj_reifies_to_sigma`, `erased_fields_absent_at_runtime`,
   `erase_toPair_unboxed`).
5. Associative composition with identity (`composeMixin_assoc`, `identityMixin`) and
   preservation of dependent fields and runtime lookups through arbitrary finite layers
   (`dependent_mixin_frame_layers`, `eraseObj_frame_layers`).
-/

namespace DisplayedSelf.Mixin.Telescope

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Functorial.Dilemma (PolyDesc)

/-! ## Parallel Prefix Environment Instantiation -/

def envSub : List Term → Nat → Term
  | [], i          => .var i
  | v :: _, 0      => v
  | _ :: vs, i + 1 => envSub vs i

def instEnv (env : List Term) (t : Term) : Term := psubst (envSub env) t

@[simp] theorem instEnv_nil (t : Term) : instEnv [] t = t :=
  (psubst_ext t (fun _ => rfl)).trans (psubst_varSub t)
@[simp] theorem instEnv_var_zero (v : Term) (vs : List Term) : instEnv (v :: vs) (.var 0) = v := rfl
@[simp] theorem instEnv_var_succ (v : Term) (vs : List Term) (i : Nat) :
    instEnv (v :: vs) (.var (i + 1)) = instEnv vs (.var i) := rfl
@[simp] theorem instEnv_app (env : List Term) (q : Grade) (f a : Term) :
    instEnv env (.app q f a) = .app q (instEnv env f) (instEnv env a) := rfl
@[simp] theorem instEnv_box (env : List Term) (P : PolyDesc) : instEnv env (.box P) = .box P := rfl
@[simp] theorem instEnv_natLit (env : List Term) (n : Nat) :
    instEnv env (natLit n) = natLit n := psubst_natLit (envSub env) n
@[simp] theorem instEnv_refl_trueB (env : List Term) : instEnv env (.refl trueB) = .refl trueB := rfl

theorem subst0_lift_envSub (v : Term) (env : List Term) (t : Term) :
    subst0 v (psubst (liftSub (envSub env)) t) = instEnv (v :: env) t := by
  simp only [subst0, instEnv]; rw [psubst_psubst]
  exact psubst_ext t fun | 0 => rfl | j + 1 => subst0_rename_one v (envSub env j)

theorem refl_typing_inv {σ : Mode} {Γ : Ctx} {γ : Usage} {x T : Term}
    (h : HasQTypeM σ Γ γ (.refl x) T) : ∃ A₀ : Term, Conv (.eqTy A₀ x x) T :=
  let ⟨A₀, _, _, _, _, hconv⟩ := refl_typing_invM h; ⟨A₀, hconv⟩

/-! ## Graded Dependent Telescopes (`Tele`) -/

inductive Tele where
  | nil
  | cons (label : String) (q : Grade) (ty : Term) (rest : Tele)
  deriving DecidableEq, Repr, Inhabited

def Tele.labels : Tele → List String
  | .nil => []
  | .cons lbl _ _ rest => lbl :: rest.labels

def Tele.length : Tele → Nat
  | .nil => 0
  | .cons _ _ _ rest => rest.length + 1

def Tele.append : Tele → Tele → Tele
  | .nil, T₂ => T₂
  | .cons lbl q ty rest, T₂ => .cons lbl q ty (Tele.append rest T₂)

def Tele.pushCtx (Γ : Ctx) : Tele → Ctx
  | .nil => Γ
  | .cons _ _ ty rest => Tele.pushCtx (ty :: Γ) rest

@[simp] theorem Tele.append_nil : (T : Tele) → Tele.append T .nil = T
  | .nil => rfl
  | .cons _ _ _ rest => congrArg _ (Tele.append_nil rest)

@[simp] theorem Tele.labels_append : (T₁ T₂ : Tele) → (Tele.append T₁ T₂).labels = T₁.labels ++ T₂.labels
  | .nil, _ => rfl
  | .cons _ _ _ rest, T₂ => congrArg _ (Tele.labels_append rest T₂)

def NoDupLabels : Tele → Prop
  | .nil => True
  | .cons lbl _ _ rest => lbl ∉ rest.labels ∧ NoDupLabels rest

/-- Decide label freshness by structural membership with decidable string equality. -/
instance instDecidableNotMemStr (s : String) : (xs : List String) → Decidable (s ∉ xs)
  | [] => isTrue fun h => nomatch h
  | x :: xs =>
    letI := instDecidableNotMemStr s xs
    decidable_of_iff (s ≠ x ∧ s ∉ xs)
      ⟨fun ⟨hx, ht⟩ h => (List.mem_cons.mp h).elim hx ht,
       fun h => ⟨fun e => h (List.mem_cons.mpr (.inl e)), fun ht => h (.tail _ ht)⟩⟩

instance instDecidableNoDupLabels : (T : Tele) → Decidable (NoDupLabels T)
  | .nil => isTrue trivial
  | .cons lbl _ _ rest =>
      letI := instDecidableNoDupLabels rest
      inferInstanceAs (Decidable (lbl ∉ rest.labels ∧ NoDupLabels rest))

def WfTele (Γ : Ctx) : Tele → Prop
  | .nil => True
  | .cons _ _ ty rest => ValidType Γ ty ∧ WfTele (ty :: Γ) rest

theorem wfTele_append {Γ : Ctx} {T₂ : Tele} :
    {T₁ : Tele} → WfTele Γ T₁ → WfTele (Tele.pushCtx Γ T₁) T₂ → WfTele Γ (Tele.append T₁ T₂)
  | .nil, _, h₂ => h₂
  | .cons _ _ _ _, ⟨h₁, hr⟩, h₂ => ⟨h₁, wfTele_append hr h₂⟩

theorem noDupLabels_append {T₂ : Tele} :
    {T₁ : Tele} → NoDupLabels T₁ → NoDupLabels T₂ →
    (∀ l ∈ T₁.labels, l ∉ T₂.labels) → NoDupLabels (Tele.append T₁ T₂)
  | .nil, _, h₂, _ => h₂
  | .cons lbl _ _ _, ⟨hnot1, hnd1⟩, h₂, hdisj =>
      ⟨fun hm => (List.mem_append.mp (Tele.labels_append _ T₂ ▸ hm)).elim hnot1 (hdisj lbl (.head _)),
       noDupLabels_append hnd1 h₂ (fun l hl => hdisj l (.tail _ hl))⟩

/-! ## Dependent Object Instances, Cones, & Mixin Layers -/

structure FieldEntry where
  label : String
  body  : Term
  deriving DecidableEq, Repr, Inhabited

abbrev mkField := FieldEntry.mk

abbrev ObjVal := List FieldEntry

def WellTypedField (q : Grade) (v A : Term) : Prop :=
  match q with
  | .zero  => HasZeroType [] v A
  | .one   => HasQType [] [] v A
  | .omega => HasQType [] [] v A

theorem wellTypedField_to_zero {q : Grade} {v A : Term} (h : WellTypedField q v A) :
    HasZeroType [] v A := by cases q with | zero => exact h | one | omega => exact demote_to_zero h

theorem wellTypedField_to_mode {q : Grade} {v A : Term} (h : WellTypedField q v A) :
    HasQTypeM (Mode.one.mul (Mode.ofGrade q)) [] [] v A := by cases q <;> exact h

def WellTypedObjAux (env : List Term) : Tele → ObjVal → Prop
  | .nil, [] => True
  | .cons lbl q ty rest, e :: es =>
      e.label = lbl ∧ scopedBelow env.length e.body = true ∧ scopedBelow env.length ty = true ∧
      WellTypedField q (instEnv env e.body) (instEnv env ty) ∧
      WellTypedObjAux (instEnv env e.body :: env) rest es
  | _, _ => False

def WellTypedObj (T : Tele) (obj : ObjVal) : Prop :=
  WfTele [] T ∧ NoDupLabels T ∧ WellTypedObjAux [] T obj

def evalFields (env : List Term) : Tele → ObjVal → List (String × Grade × Term × Term)
  | .cons lbl q ty rest, e :: es =>
      let v := instEnv env e.body
      (lbl, q, v, instEnv env ty) :: evalFields (v :: env) rest es
  | _, _ => []

def lookupEvalField : List (String × Grade × Term × Term) → String → Option (Grade × Term × Term)
  | [], _ => none
  | (lbl, q, v, A) :: rest, target => if lbl = target then some (q, v, A) else lookupEvalField rest target

def lookupInstField (T : Tele) (obj : ObjVal) (target : String) : Option (Grade × Term × Term) :=
  lookupEvalField (evalFields [] T obj) target

theorem wellTypedObjAux_lookup {env : List Term} {target : String} {q : Grade} {v A : Term} :
    {T : Tele} → {obj : ObjVal} → WellTypedObjAux env T obj →
    lookupEvalField (evalFields env T obj) target = some (q, v, A) → WellTypedField q v A
  | .nil, [], _, hlk => nomatch hlk
  | .cons _ _ _ _, _ :: _, ⟨_, _, _, hfield, htail⟩, hlk => by
      simp only [evalFields, lookupEvalField] at hlk
      split at hlk
      · cases hlk; exact hfield
      · exact wellTypedObjAux_lookup htail hlk

theorem wellTypedObj_lookup {T : Tele} {obj : ObjVal} {target : String} {q : Grade} {v A : Term}
    (hwt : WellTypedObj T obj) (hlk : lookupInstField T obj target = some (q, v, A)) :
    WellTypedField q v A := wellTypedObjAux_lookup hwt.2.2 hlk

theorem wellTypedObjAux_length {env : List Term} :
    {T : Tele} → {obj : ObjVal} → WellTypedObjAux env T obj → obj.length = T.length
  | .nil, [], _ => rfl
  | .cons _ _ _ _, _ :: _, h => congrArg (· + 1) (wellTypedObjAux_length h.2.2.2.2)

theorem evalFields_labels_eq {env : List Term} :
    {T : Tele} → {obj : ObjVal} → obj.length = T.length → (evalFields env T obj).map Prod.fst = T.labels
  | .nil, [], _ => rfl
  | .cons _ _ _ _, _ :: _, h => congrArg _ (evalFields_labels_eq (Nat.succ.inj h))

def coneOfTerm : List (List String) → Nat → Term → List String
  | [], _, _ => []
  | c :: cs, idx, t => if freeIn idx t then c ++ coneOfTerm cs (idx + 1) t else coneOfTerm cs (idx + 1) t

def computeObligationCones (cones : List (List String)) : Tele → ObjVal → List (String × List String)
  | .cons lbl _ ty rest, e :: es =>
      let obCone  := lbl :: (coneOfTerm cones 0 e.body ++ coneOfTerm cones 0 ty)
      let valCone := lbl :: coneOfTerm cones 0 e.body
      (lbl, obCone) :: computeObligationCones (valCone :: cones) rest es
  | _, _ => []

def lookupCone : List (String × List String) → String → Option (List String)
  | [], _ => none
  | (lbl, c) :: rest, target => if lbl = target then some c else lookupCone rest target

def fieldObligationCone (T : Tele) (obj : ObjVal) (target : String) : Option (List String) :=
  lookupCone (computeObligationCones [] T obj) target

structure MixinLayer where
  overrides       : List FieldEntry
  extensionTele   : Tele := .nil
  extensionValues : ObjVal := []
  deriving Repr, Inhabited

def findOverride : List FieldEntry → String → Option FieldEntry
  | [], _ => none
  | ov :: rest, target => if ov.label = target then some ov else findOverride rest target

def applyOverrideOne (ovs : List FieldEntry) (e : FieldEntry) : FieldEntry :=
  match findOverride ovs e.label with | some ov => { ov with label := e.label } | none => e

def applyOverrides (ovs : List FieldEntry) : ObjVal → ObjVal
  | [] => []
  | e :: es => applyOverrideOne ovs e :: applyOverrides ovs es

@[simp] theorem applyOverrides_length (ovs : List FieldEntry) :
    (obj : ObjVal) → (applyOverrides ovs obj).length = obj.length
  | [] => rfl
  | _ :: es => congrArg (· + 1) (applyOverrides_length ovs es)

def extendTele (T : Tele) (M : MixinLayer) : Tele := Tele.append T M.extensionTele
def applyMixin (obj : ObjVal) (M : MixinLayer) : ObjVal := applyOverrides M.overrides obj ++ M.extensionValues

@[simp] theorem Tele.append_assoc (T U V : Tele) : (T.append U).append V = T.append (U.append V) := by
  induction T with
  | nil => rfl
  | cons _ _ _ _ ih => exact congrArg _ ih

private theorem findOverride_append (a b : List FieldEntry) (l : String) :
    findOverride (a ++ b) l = (findOverride a l).orElse (fun _ => findOverride b l) := by
  induction a with
  | nil => rfl
  | cons e es ih => by_cases h : e.label = l <;> simp [findOverride, h, ih]

@[simp] theorem applyOverrideOne_label (ovs : List FieldEntry) (e : FieldEntry) :
    (applyOverrideOne ovs e).label = e.label := by
  unfold applyOverrideOne
  split <;> rfl

private theorem applyOverrideOne_comp (a b : List FieldEntry) (e : FieldEntry) :
    applyOverrideOne b (applyOverrideOne a e) = applyOverrideOne (b ++ a) e := by
  simp only [applyOverrideOne, findOverride_append]
  cases findOverride a e.label <;> cases findOverride b e.label <;> rfl

@[simp] theorem applyOverrides_append (ovs : List FieldEntry) (a b : ObjVal) :
    applyOverrides ovs (a ++ b) = applyOverrides ovs a ++ applyOverrides ovs b := by
  induction a with
  | nil => rfl
  | cons e es ih => exact congrArg (_ :: ·) ih

@[simp] theorem applyOverrides_comp (a b : List FieldEntry) (obj : ObjVal) :
    applyOverrides b (applyOverrides a obj) = applyOverrides (b ++ a) obj := by
  induction obj with
  | nil => rfl
  | cons e es ih => simp only [applyOverrides, applyOverrideOne_comp, ih]

@[simp] theorem applyOverrides_nil (obj : ObjVal) : applyOverrides [] obj = obj := by
  induction obj with
  | nil => rfl
  | cons e es ih => exact congrArg (e :: ·) ih

def identityMixin : MixinLayer := { overrides := [] }

/-- Apply the first layer, then the second. Later overrides also act on fields added by the first. -/
def composeMixin (first second : MixinLayer) : MixinLayer where
  overrides := second.overrides ++ first.overrides
  extensionTele := first.extensionTele.append second.extensionTele
  extensionValues := applyMixin first.extensionValues second

@[simp] theorem applyMixin_identity (obj : ObjVal) : applyMixin obj identityMixin = obj := by
  simp [applyMixin, identityMixin]

@[simp] theorem composeMixin_identity (M : MixinLayer) : composeMixin M identityMixin = M := by
  cases M
  simp [composeMixin, identityMixin, applyMixin]

@[simp] theorem identity_composeMixin (M : MixinLayer) : composeMixin identityMixin M = M := by
  cases M
  simp [composeMixin, identityMixin, applyMixin, Tele.append, applyOverrides]

theorem applyMixin_compose (obj : ObjVal) (M N : MixinLayer) :
    applyMixin obj (composeMixin M N) = applyMixin (applyMixin obj M) N := by
  simp [applyMixin, composeMixin, List.append_assoc]

theorem extendTele_compose (T : Tele) (M N : MixinLayer) :
    extendTele T (composeMixin M N) = extendTele (extendTele T M) N :=
  (Tele.append_assoc ..).symm

theorem composeMixin_assoc (M N L : MixinLayer) :
    composeMixin (composeMixin M N) L = composeMixin M (composeMixin N L) := by
  simp [composeMixin, applyMixin, List.append_assoc]

/-! ## Dependent Mixin Framing (`dependent_mixin_frame`) -/

inductive EnvAgreeOnCones (ovs : List FieldEntry) : List (List String) → List Term → List Term → Prop where
  | nil : EnvAgreeOnCones ovs [] [] []
  | cons {c : List String} {cs : List (List String)} {v₁ v₂ : Term} {vs₁ vs₂ : List Term} :
      ((∀ l ∈ c, findOverride ovs l = none) → v₁ = v₂) →
      EnvAgreeOnCones ovs cs vs₁ vs₂ → EnvAgreeOnCones ovs (c :: cs) (v₁ :: vs₁) (v₂ :: vs₂)

private theorem EnvAgreeOnCones.lengths {ovs cones xs ys} (h : EnvAgreeOnCones ovs cones xs ys) :
    xs.length = cones.length ∧ ys.length = cones.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

theorem envSub_eq_of_coneOfTerm {ovs : List FieldEntry} {cones : List (List String)} {env₁ env₂ : List Term}
    (hagree : EnvAgreeOnCones ovs cones env₁ env₂) :
    ∀ (start i : Nat) (t : Term), i < cones.length → freeIn (start + i) t = true →
      (∀ l ∈ coneOfTerm cones start t, findOverride ovs l = none) → envSub env₁ i = envSub env₂ i := by
  induction hagree with
  | nil => intro _ _ _ hi; simp at hi
  | @cons _ _ _ _ _ _ hhd _ ih =>
    intro start i t hi hfree hdisj
    cases i with
    | zero => exact hhd fun l hl => hdisj l (by simp [coneOfTerm, show freeIn start t = true by simpa using hfree, hl])
    | succ j =>
      refine ih (start + 1) j t (Nat.lt_of_succ_lt_succ hi)
        (by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hfree) fun l hl => hdisj l ?_
      simp only [coneOfTerm]; split
      · exact List.mem_append.mpr (.inr hl)
      · exact hl

theorem instEnv_eq_of_coneOfTerm_disjoint {ovs : List FieldEntry} {cones : List (List String)}
    {env₁ env₂ : List Term} {t : Term} (hagree : EnvAgreeOnCones ovs cones env₁ env₂)
    (hsc : scopedBelow cones.length t = true) (hdisj : ∀ l ∈ coneOfTerm cones 0 t, findOverride ovs l = none) :
    instEnv env₁ t = instEnv env₂ t :=
  psubst_agree_of_freeIn t fun i hfree =>
    envSub_eq_of_coneOfTerm hagree 0 i t (lt_of_freeIn_of_scopedBelow hsc hfree) (by simpa using hfree) hdisj

private theorem envAgreeOnCones_step {ovs : List FieldEntry} {cones : List (List String)}
    {env₁ env₂ : List Term} {lbl : String} {e : FieldEntry} (hagree : EnvAgreeOnCones ovs cones env₁ env₂)
    (hlbl : e.label = lbl) (hsc : scopedBelow cones.length e.body = true) :
    EnvAgreeOnCones ovs ((lbl :: coneOfTerm cones 0 e.body) :: cones)
      (instEnv env₁ e.body :: env₁) (instEnv env₂ (applyOverrideOne ovs e).body :: env₂) := by
  refine EnvAgreeOnCones.cons (fun hno => ?_) hagree
  have he : applyOverrideOne ovs e = e := by simp [applyOverrideOne, hlbl ▸ hno lbl (.head _)]
  exact he.symm ▸ instEnv_eq_of_coneOfTerm_disjoint hagree hsc (fun l hl => hno l (.tail _ hl))

private theorem frame_field_unchanged {ovs : List FieldEntry} {cones : List (List String)}
    {env₁ env₂ : List Term} {lbl : String} {ty : Term} {e : FieldEntry}
    (hagree : EnvAgreeOnCones ovs cones env₁ env₂) (hlbl : e.label = lbl)
    (hsc_b : scopedBelow cones.length e.body = true) (hsc_t : scopedBelow cones.length ty = true)
    (hdisj : ∀ l ∈ lbl :: (coneOfTerm cones 0 e.body ++ coneOfTerm cones 0 ty), findOverride ovs l = none) :
    applyOverrideOne ovs e = e ∧
    instEnv env₁ e.body = instEnv env₂ (applyOverrideOne ovs e).body ∧
    instEnv env₁ ty = instEnv env₂ ty := by
  have he : applyOverrideOne ovs e = e := by simp [applyOverrideOne, hlbl ▸ hdisj lbl (.head _)]
  exact ⟨he, he.symm ▸ instEnv_eq_of_coneOfTerm_disjoint hagree hsc_b
      (fun l hl => hdisj l (.tail _ (List.mem_append.mpr (.inl hl)))),
    instEnv_eq_of_coneOfTerm_disjoint hagree hsc_t
      (fun l hl => hdisj l (.tail _ (List.mem_append.mpr (.inr hl))))⟩

theorem evalFields_append_prefix {env : List Term} {T₂ : Tele} {obj₂ : ObjVal} :
    {T₁ : Tele} → {obj₁ : ObjVal} → obj₁.length = T₁.length →
    ∃ env', evalFields env (Tele.append T₁ T₂) (obj₁ ++ obj₂) = evalFields env T₁ obj₁ ++ evalFields env' T₂ obj₂
  | .nil, [], _ => ⟨env, rfl⟩
  | .cons lbl q ty _, e :: _, h =>
      let ⟨env', heq⟩ := evalFields_append_prefix (env := instEnv env e.body :: env) (Nat.succ.inj h)
      ⟨env', congrArg ((lbl, q, instEnv env e.body, instEnv env ty) :: ·) heq⟩

theorem lookupEvalField_append_left {ys : List (String × Grade × Term × Term)} {target : String} {res : Grade × Term × Term} :
    {xs : List (String × Grade × Term × Term)} →
    lookupEvalField xs target = some res → lookupEvalField (xs ++ ys) target = some res
  | [], hlk => nomatch hlk
  | (lbl, _, _, _) :: _, hlk => by
      simp only [lookupEvalField, List.cons_append] at hlk ⊢
      by_cases heq : lbl = target
      · simpa [heq] using hlk
      · simp only [heq, ↓reduceIte] at hlk ⊢; exact lookupEvalField_append_left hlk

theorem prefix_frame_aux {ovs : List FieldEntry} {cones : List (List String)}
    {env₁ env₂ : List Term} {T : Tele} {obj : ObjVal} {target : String} {cone : List String}
    (hagree : EnvAgreeOnCones ovs cones env₁ env₂)
    (hwt : WellTypedObjAux env₁ T obj)
    (hcone : lookupCone (computeObligationCones cones T obj) target = some cone)
    (hdisj : ∀ l ∈ cone, findOverride ovs l = none) :
    ∃ q v A, lookupEvalField (evalFields env₁ T obj) target = some (q, v, A) ∧
      lookupEvalField (evalFields env₂ T (applyOverrides ovs obj)) target = some (q, v, A) ∧
      WellTypedField q v A := by
  induction T generalizing cones env₁ env₂ obj with
  | nil => cases obj <;> simp [computeObligationCones, lookupCone] at hcone
  | cons lbl q₀ ty rest ih =>
    cases obj with
    | nil => exact False.elim hwt
    | cons e es =>
      rcases hwt with ⟨hlbl, hsc_b, hsc_t, hfield, htail⟩
      have hsc_b' : scopedBelow cones.length e.body = true := hagree.lengths.1 ▸ hsc_b
      have hsc_t' : scopedBelow cones.length ty = true := hagree.lengths.1 ▸ hsc_t
      simp only [computeObligationCones, lookupCone] at hcone
      by_cases h_eq : lbl = target
      · simp only [h_eq, ↓reduceIte, Option.some.injEq] at hcone; subst h_eq; subst hcone
        obtain ⟨_, hv_eq, hA_eq⟩ := frame_field_unchanged hagree hlbl hsc_b' hsc_t' hdisj
        refine ⟨q₀, instEnv env₁ e.body, instEnv env₁ ty, by simp [evalFields, lookupEvalField], ?_, hfield⟩
        simp only [applyOverrides, evalFields, lookupEvalField, ↓reduceIte]
        change some (q₀, instEnv env₂ (applyOverrideOne ovs e).body, instEnv env₂ ty) = _; rw [← hv_eq, ← hA_eq]
      · simp only [h_eq, ↓reduceIte] at hcone
        obtain ⟨q, v, A, h1, h2, hwf⟩ := ih (envAgreeOnCones_step hagree hlbl hsc_b') htail hcone
        exact ⟨q, v, A, by simpa [evalFields, lookupEvalField, h_eq] using h1,
          by simpa [applyOverrides, evalFields, lookupEvalField, h_eq] using h2, hwf⟩

/-- Overriding fields disjoint from the transitive obligation cone of `ok` (and appending
downstream extensions) preserves `ok`'s instantiated value, type, and typing derivation. -/
theorem dependent_mixin_frame {T : Tele} {obj : ObjVal} {M : MixinLayer} {ok : String} {cone : List String}
    (hwt : WellTypedObj T obj) (hcone : fieldObligationCone T obj ok = some cone)
    (hdisj : ∀ l ∈ cone, findOverride M.overrides l = none) :
    ∃ q v A, lookupInstField T obj ok = some (q, v, A) ∧
      lookupInstField (extendTele T M) (applyMixin obj M) ok = some (q, v, A) ∧ WellTypedField q v A := by
  obtain ⟨q, v, A, hlk₁, hlk₂, hwf⟩ := prefix_frame_aux EnvAgreeOnCones.nil hwt.2.2 hcone hdisj
  obtain ⟨_, happ⟩ := evalFields_append_prefix (env := []) (T₂ := M.extensionTele) (obj₂ := M.extensionValues)
    ((applyOverrides_length M.overrides obj).trans (wellTypedObjAux_length hwt.2.2))
  exact ⟨q, v, A, hlk₁, by simp only [lookupInstField, extendTele, applyMixin]; rw [happ]; exact lookupEvalField_append_left hlk₂, hwf⟩


/-- Sequential composition of a list in its application order. -/
def composeMixins (layers : List MixinLayer) : MixinLayer :=
  layers.foldr composeMixin identityMixin

theorem applyMixin_composeMixins (layers : List MixinLayer) (obj : ObjVal) :
    applyMixin obj (composeMixins layers) = layers.foldl applyMixin obj := by
  induction layers generalizing obj with
  | nil => exact applyMixin_identity obj
  | cons M ms ih => exact (applyMixin_compose obj M (composeMixins ms)).trans (ih _)

theorem extendTele_composeMixins (layers : List MixinLayer) (T : Tele) :
    extendTele T (composeMixins layers) = layers.foldl extendTele T := by
  induction layers generalizing T with
  | nil => exact T.append_nil
  | cons M ms ih => exact (extendTele_compose T M (composeMixins ms)).trans (ih _)

/-- A field and its instantiated type survive any sequence of layers whose overrides
miss the original transitive obligation cone, including layers that add new fields. -/
theorem dependent_mixin_frame_layers {T : Tele} {obj : ObjVal} {target : String} {cone : List String}
    (layers : List MixinLayer) (hwt : WellTypedObj T obj)
    (hc : fieldObligationCone T obj target = some cone)
    (hd : ∀ M ∈ layers, ∀ l ∈ cone, findOverride M.overrides l = none) :
    ∃ q v A, lookupInstField T obj target = some (q, v, A) ∧
      lookupInstField (layers.foldl extendTele T) (layers.foldl applyMixin obj) target = some (q, v, A) ∧
      WellTypedField q v A := by
  rw [← extendTele_composeMixins, ← applyMixin_composeMixins]
  apply dependent_mixin_frame hwt hc
  intro l hl
  induction layers with
  | nil => rfl
  | cons M ms ih =>
    change findOverride ((composeMixins ms).overrides ++ M.overrides) l = none
    rw [findOverride_append, ih (fun m hm => hd m (.tail _ hm)), hd M (.head _) l hl]
    rfl

/-- Specialization of `dependent_mixin_frame` to `0`-graded specification and proof slots. -/
theorem dependent_mixin_frame_zero {T : Tele} {obj : ObjVal} {M : MixinLayer} {ok : String} {cone : List String} {v A : Term}
    (hwt : WellTypedObj T obj) (hlk₀ : lookupInstField T obj ok = some (.zero, v, A))
    (hcone : fieldObligationCone T obj ok = some cone) (hdisj : ∀ l ∈ cone, findOverride M.overrides l = none) :
    lookupInstField (extendTele T M) (applyMixin obj M) ok = some (.zero, v, A) ∧ HasZeroType [] v A := by
  obtain ⟨_, _, _, hlk₁, hlk₂, hwf⟩ := dependent_mixin_frame hwt hcone hdisj
  rw [hlk₀] at hlk₁; cases hlk₁; exact ⟨hlk₂, hwf⟩

/-! ## Incremental Mixin Composition (`mixin_composition_wellTyped`) -/

def IncrementalMixinObligations (ovs : List FieldEntry)
    (cones : List (List String)) (env₂ : List Term) : Tele → ObjVal → Tele → ObjVal → Prop
  | .nil, [], T_ext, obj_ext => WellTypedObjAux env₂ T_ext obj_ext
  | .cons lbl q ty rest, e :: es, T_ext, obj_ext =>
      let obCone  := lbl :: (coneOfTerm cones 0 e.body ++ coneOfTerm cones 0 ty)
      let valCone := lbl :: coneOfTerm cones 0 e.body
      let e' := applyOverrideOne ovs e
      let v₂ := instEnv env₂ e'.body
      (if ∀ l ∈ obCone, (findOverride ovs l).isNone then True
       else scopedBelow env₂.length e'.body = true ∧
         WellTypedField q v₂ (instEnv env₂ ty)) ∧
      IncrementalMixinObligations ovs (valCone :: cones) (v₂ :: env₂) rest es T_ext obj_ext
  | _, _, _, _ => False

theorem wellTypedObjAux_of_incremental {ovs : List FieldEntry} {cones : List (List String)}
    {env₁ env₂ : List Term} {T T_ext : Tele} {obj obj_ext : ObjVal}
    (hagree : EnvAgreeOnCones ovs cones env₁ env₂)
    (hwt : WellTypedObjAux env₁ T obj)
    (hinc : IncrementalMixinObligations ovs cones env₂ T obj T_ext obj_ext) :
    WellTypedObjAux env₂ (Tele.append T T_ext) (applyOverrides ovs obj ++ obj_ext) := by
  induction T generalizing cones env₁ env₂ obj with
  | nil => cases obj with | nil => exact hinc | cons _ _ => exact False.elim hwt
  | cons lbl q ty rest ih =>
    cases obj with
    | nil => exact False.elim hwt
    | cons e es =>
      rcases hwt with ⟨hlbl, hsc_b, hsc_t, hfield, htail⟩
      have hsc_b' : scopedBelow cones.length e.body = true := hagree.lengths.1 ▸ hsc_b
      have hsc_t' : scopedBelow cones.length ty = true := hagree.lengths.1 ▸ hsc_t
      rcases hinc with ⟨hstep, hrest_inc⟩
      have he'_lbl : (applyOverrideOne ovs e).label = lbl := (applyOverrideOne_label ..).trans hlbl
      have hstep_ag := envAgreeOnCones_step hagree hlbl hsc_b'
      simp only [Tele.append, applyOverrides, List.cons_append, WellTypedObjAux]
      let obCone := lbl :: (coneOfTerm cones 0 e.body ++ coneOfTerm cones 0 ty)
      have hlen := hagree.lengths.1.trans hagree.lengths.2.symm
      rw [hlen] at hsc_b hsc_t
      by_cases hclean : ∀ l ∈ obCone, (findOverride ovs l).isNone = true
      · obtain ⟨he_eq, hv_eq, hA_eq⟩ := frame_field_unchanged hagree hlbl hsc_b' hsc_t'
          (fun l hl => Option.isNone_iff_eq_none.mp (hclean l hl))
        exact ⟨he'_lbl, he_eq.symm ▸ hsc_b, hsc_t,
          hv_eq ▸ hA_eq ▸ hfield, ih hstep_ag htail hrest_inc⟩
      · split at hstep
        · next hc => exact absurd hc hclean
        · rcases hstep with ⟨hsc_e', hfield_e'⟩
          exact ⟨he'_lbl, hsc_e', hsc_t, hfield_e', ih hstep_ag htail hrest_inc⟩

/-- Incremental typing of `applyMixin obj M`: only fields whose transitive obligation cone
intersects `M.overrides` (plus any downstream extension fields) require verification. -/
theorem mixin_composition_wellTyped {T : Tele} {obj : ObjVal} {M : MixinLayer}
    (hwt : WellTypedObj T obj) (hwf_ext : WfTele (Tele.pushCtx [] T) M.extensionTele)
    (hnd_ext : NoDupLabels M.extensionTele) (hdisj_ext : ∀ l ∈ T.labels, l ∉ M.extensionTele.labels)
    (hinc : IncrementalMixinObligations M.overrides [] [] T obj M.extensionTele M.extensionValues) :
    WellTypedObj (extendTele T M) (applyMixin obj M) :=
  ⟨wfTele_append hwt.1 hwf_ext, noDupLabels_append hwt.2.1 hnd_ext hdisj_ext,
   wellTypedObjAux_of_incremental EnvAgreeOnCones.nil hwt.2.2 hinc⟩

theorem mixin_override_wellTyped {T : Tele} {obj : ObjVal} (M : MixinLayer)
    (hextT : M.extensionTele = .nil) (hextV : M.extensionValues = []) (hwt : WellTypedObj T obj)
    (hinc : IncrementalMixinObligations M.overrides [] [] T obj .nil []) :
    WellTypedObj T (applyMixin obj M) := by
  have h := mixin_composition_wellTyped (M := M) hwt (by simp [hextT, WfTele])
    (by simp [hextT, NoDupLabels]) (by simp [hextT, Tele.labels]) (by simpa [hextT, hextV] using hinc)
  simpa [extendTele, hextT] using h

theorem all_none_of_isNone {ovs : List FieldEntry} {xs : List String}
    (h : ∀ l ∈ xs, (findOverride ovs l).isNone = true) :
    ∀ l ∈ xs, findOverride ovs l = none :=
  fun l hl => Option.isNone_iff_eq_none.mp (h l hl)

theorem ite_true_of_all_none {P : Prop} [Decidable P] {Q : Prop} (h : P) : (if P then True else Q) := by simp [h]
theorem ite_else_of_not {P : Prop} [Decidable P] {Q : Prop} (h : ¬ P) (hq : Q) : (if P then True else Q) := by simp [h, hq]

/-! ## Runtime Object Erasure (`erased_fields_absent_at_runtime`) -/

abbrev RObjVal := List (String × RTerm)

def eraseEvaluatedFields : List (String × Grade × Term × Term) → RObjVal
  | [] => []
  | (_, .zero, _, _) :: rest    => eraseEvaluatedFields rest
  | (lbl, .one, v, _) :: rest   => (lbl, erase v) :: eraseEvaluatedFields rest
  | (lbl, .omega, v, _) :: rest => (lbl, erase v) :: eraseEvaluatedFields rest

def eraseObj (T : Tele) (obj : ObjVal) : RObjVal := eraseEvaluatedFields (evalFields [] T obj)

def lookupRObj : RObjVal → String → Option RTerm
  | [], _ => none
  | (lbl, r) :: rest, target => if lbl = target then some r else lookupRObj rest target

theorem not_mem_eraseEvaluatedFields {target : String} :
    {entries : List (String × Grade × Term × Term)} → target ∉ entries.map Prod.fst →
    lookupRObj (eraseEvaluatedFields entries) target = none ∧ target ∉ (eraseEvaluatedFields entries).map Prod.fst
  | [], _ => ⟨rfl, fun h => nomatch h⟩
  | (_, q, _, _) :: _, hnot => by
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      obtain ⟨ih_lk, ih_mem⟩ := not_mem_eraseEvaluatedFields hnot.2
      cases q with
      | zero => exact ⟨ih_lk, ih_mem⟩
      | one | omega => exact ⟨by simp [eraseEvaluatedFields, lookupRObj, Ne.symm hnot.1, ih_lk],
          by simp [eraseEvaluatedFields, hnot.1, ih_mem]⟩

theorem eraseEvaluatedFields_correct {target : String} {q : Grade} {v A : Term} :
    {T : Tele} → {entries : List (String × Grade × Term × Term)} →
    entries.map Prod.fst = T.labels → NoDupLabels T → lookupEvalField entries target = some (q, v, A) →
    (q = .zero → lookupRObj (eraseEvaluatedFields entries) target = none ∧
      target ∉ (eraseEvaluatedFields entries).map Prod.fst) ∧
    (q ≠ .zero → lookupRObj (eraseEvaluatedFields entries) target = some (erase v))
  | .nil, [], _, _, hlk => nomatch hlk
  | .cons _ _ _ _, (lbl, q₀, _, _) :: _, hlabels, ⟨hnot_rest, hnd_rest⟩, hlk => by
      simp only [List.map_cons, Tele.labels, List.cons.injEq] at hlabels
      rcases hlabels with ⟨rfl, htl_labels⟩; simp only [lookupEvalField] at hlk
      by_cases heq : lbl = target
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hlk; subst heq; cases hlk
        obtain ⟨hlk_n, hmem_n⟩ := not_mem_eraseEvaluatedFields (htl_labels ▸ hnot_rest)
        exact ⟨fun hq0 => hq0 ▸ ⟨hlk_n, hmem_n⟩,
          fun hqnz => by cases q with | zero => exact absurd rfl hqnz | one | omega => simp [eraseEvaluatedFields, lookupRObj]⟩
      · simp only [heq, ↓reduceIte] at hlk
        obtain ⟨ih_z, ih_nz⟩ := eraseEvaluatedFields_correct htl_labels hnd_rest hlk
        cases q₀ with
        | zero => exact ⟨ih_z, ih_nz⟩
        | one | omega =>
          exact ⟨fun hq0 => let ⟨hlk_n, hmem_n⟩ := ih_z hq0
              ⟨by simp [eraseEvaluatedFields, lookupRObj, heq, hlk_n], by simp [eraseEvaluatedFields, Ne.symm heq, hmem_n]⟩,
            fun hqnz => by simp [eraseEvaluatedFields, lookupRObj, heq, ih_nz hqnz]⟩

/-- Zero-graded fields are completely absent from `eraseObj T obj`, whereas `1`/`ω`-graded fields
erase in place and simulate operational `Steps` via `RSteps`. -/
theorem erased_fields_absent_at_runtime {T : Tele} {obj : ObjVal} {lbl : String} {q : Grade} {v A : Term}
    (hwt : WellTypedObj T obj) (hlk : lookupInstField T obj lbl = some (q, v, A)) :
    (q = .zero → lookupRObj (eraseObj T obj) lbl = none ∧ lbl ∉ (eraseObj T obj).map Prod.fst) ∧
    (q ≠ .zero → lookupRObj (eraseObj T obj) lbl = some (erase v) ∧ ∀ v', Steps v v' → RSteps (erase v) (erase v')) := by
  obtain ⟨hz, hnz⟩ := eraseEvaluatedFields_correct
    (evalFields_labels_eq (env := []) (wellTypedObjAux_length hwt.2.2)) hwt.2.1 hlk
  refine ⟨hz, fun hqnz => ⟨hnz hqnz, fun _ hsteps => ?_⟩⟩
  have hfield := wellTypedObj_lookup hwt hlk
  cases q with | zero => exact absurd rfl hqnz | one | omega => exact erase_simulation hfield hsteps

/-! ## First-Class Unboxed `Σ`-Elaboration (`Tele.toSigma` & `ObjVal.toPair`) -/

def Tele.toSigma : Tele → Term
  | .nil => .unitTy
  | .cons _ q ty rest => .sigma q ty rest.toSigma

def ObjVal.toPairAux (env : List Term) : Tele → ObjVal → Term
  | .nil, _ => .star
  | .cons _ q ty rest, e :: es =>
      let v := instEnv env e.body
      .pair q (instEnv env ty) (psubst (liftSub (envSub env)) rest.toSigma) v (ObjVal.toPairAux (v :: env) rest es)
  | _, [] => .star

def ObjVal.toPair (T : Tele) (obj : ObjVal) : Term := ObjVal.toPairAux [] T obj

/-- Every well-formed telescope elaborates to a valid `Σ`-type in `DisplayedSelf.Core`. -/
theorem wfTele_toSigma {Γ : Ctx} : {T : Tele} → WfTele Γ T → ValidType Γ T.toSigma
  | .nil, _ => ⟨0, HasQTypeM.unitTy⟩
  | .cons _ _ _ _, ⟨⟨l₁, hty⟩, hrest⟩ => let ⟨l₂, hsig⟩ := wfTele_toSigma hrest; ⟨uMax l₁ l₂, HasQTypeM.sigma hty hsig⟩

theorem wellTypedObjAux_reifies_to_sigma {env : List Term} {l : Nat} :
    {T : Tele} → {obj : ObjVal} → HasZeroType [] (instEnv env T.toSigma) (.univ l) →
    WellTypedObjAux env T obj → HasQType [] [] (ObjVal.toPairAux env T obj) (instEnv env T.toSigma)
  | .nil, [], _, _ => HasQTypeM.star
  | .cons _ _ _ rest, e :: _, hsig, ⟨_, _, _, hfield, htail⟩ => by
      obtain ⟨_, l₂, hA, hB⟩ := sigma_type_inv hsig
      have hrest_sig : HasZeroType [] (instEnv (instEnv env e.body :: env) rest.toSigma) (.univ l₂) := by
        rw [← subst0_lift_envSub]; exact qtt_type_subst_zero hB (wellTypedField_to_zero hfield)
      have ih_res := wellTypedObjAux_reifies_to_sigma hrest_sig htail
      rw [← subst0_lift_envSub] at ih_res
      exact HasQTypeM.pair (σ := .one) hA hB (wellTypedField_to_mode hfield) ih_res

/-- Every well-typed object reifies directly to a closed graded `Σ`-tuple in `DisplayedSelf.Core`. -/
theorem wellTypedObj_reifies_to_sigma {T : Tele} {obj : ObjVal} (hwt : WellTypedObj T obj) :
    HasQType [] [] (ObjVal.toPair T obj) T.toSigma := by
  obtain ⟨_, hsig⟩ := wfTele_toSigma hwt.1
  rw [← instEnv_nil T.toSigma] at hsig ⊢; exact wellTypedObjAux_reifies_to_sigma hsig hwt.2.2

def runtimeFieldsToRPair : RObjVal → RTerm
  | [] => .rUnit
  | (_, r) :: rest => .rPair r (runtimeFieldsToRPair rest)

/-- Disjoint overrides preserve the erased lookup of any field of a well-typed final object. -/
theorem eraseObj_frame_layers {T : Tele} {obj : ObjVal} {target : String} {cone : List String}
    (layers : List MixinLayer) (hwt : WellTypedObj T obj)
    (hfinal : WellTypedObj (layers.foldl extendTele T) (layers.foldl applyMixin obj))
    (hc : fieldObligationCone T obj target = some cone)
    (hd : ∀ M ∈ layers, ∀ l ∈ cone, findOverride M.overrides l = none) :
    lookupRObj (eraseObj (layers.foldl extendTele T) (layers.foldl applyMixin obj)) target =
      lookupRObj (eraseObj T obj) target := by
  obtain ⟨q, _, _, h₀, h₁, _⟩ := dependent_mixin_frame_layers layers hwt hc hd
  have a := erased_fields_absent_at_runtime hwt h₀
  have b := erased_fields_absent_at_runtime hfinal h₁
  cases q with
  | zero => exact (b.1 rfl).1.trans (a.1 rfl).1.symm
  | one | omega => exact (b.2 (by decide)).1.trans (a.2 (by decide)).1.symm

theorem erase_toPairAux_unboxed (env : List Term) :
    (T : Tele) → (obj : ObjVal) →
    erase (ObjVal.toPairAux env T obj) = runtimeFieldsToRPair (eraseEvaluatedFields (evalFields env T obj))
  | .nil, _ | .cons .., [] => rfl
  | .cons _ q _ T, e :: es => by
      have ih := erase_toPairAux_unboxed (instEnv env e.body :: env) T es
      cases q <;> simp [ObjVal.toPairAux, evalFields, eraseEvaluatedFields, runtimeFieldsToRPair, erase, ih]

/-- Erasing the elaborated tuple computes exactly the unboxed runtime fields, for every input. -/
theorem erase_toPair_unboxed (T : Tele) (obj : ObjVal) :
    erase (ObjVal.toPair T obj) = runtimeFieldsToRPair (eraseObj T obj) :=
  erase_toPairAux_unboxed [] T obj

end DisplayedSelf.Mixin.Telescope
