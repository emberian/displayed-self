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
@[simp] theorem instEnv_box (env : List Term) (P : PPolyDesc) (Pa : Term) :
    instEnv env (.box P Pa) = .box P (instEnv env Pa) := rfl
@[simp] theorem instEnv_natLit (env : List Term) (n : Nat) :
    instEnv env (natLit n) = natLit n := psubst_natLit (envSub env) n
@[simp] theorem instEnv_refl_trueB (env : List Term) : instEnv env (.refl trueB) = .refl trueB := rfl

theorem subst0_lift_envSub (v : Term) (env : List Term) (t : Term) :
    subst0 v (psubst (liftSub (envSub env)) t) = instEnv (v :: env) t := by
  simp only [subst0, instEnv]; rw [psubst_psubst]
  exact psubst_ext t fun | 0 => rfl | j + 1 => subst0_rename_one v (envSub env j)

theorem refl_typing_inv {σ : Mode} {Γ : Ctx} {γ : Usage} {x T : Term}
    (h : HasQTypeM σ Γ γ (.refl x) T) : ∃ A₀ : Term, SubType (.eqTy A₀ x x) T :=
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
erase in place and simulate operational `Steps` up to `RFullConv`. -/
theorem erased_fields_absent_at_runtime {T : Tele} {obj : ObjVal} {lbl : String} {q : Grade} {v A : Term}
    (hwt : WellTypedObj T obj) (hlk : lookupInstField T obj lbl = some (q, v, A)) :
    (q = .zero → lookupRObj (eraseObj T obj) lbl = none ∧ lbl ∉ (eraseObj T obj).map Prod.fst) ∧
    (q ≠ .zero → lookupRObj (eraseObj T obj) lbl = some (erase v) ∧ ∀ v', Steps v v' → RFullConv (erase v) (erase v')) := by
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

/-! ## Open-Context Polymorphic Mixins (`WellTypedObjIn`, Framing, Reification, & Instantiation) -/

/-- Above the prefix environment length, `envSub env` shifts indices down to ambient `Γ`-variables. -/
theorem envSub_ge {env : List Term} {i : Nat} (hi : env.length ≤ i) :
    envSub env i = .var (i - env.length) := by
  induction env generalizing i with
  | nil => simp [envSub]
  | cons _ vs ih =>
    cases i with
    | zero => simp at hi
    | succ j => simpa [envSub, Nat.succ_sub_succ] using ih (Nat.le_of_succ_le_succ hi)

/-- Open-context ambient-invariant instantiation agreement: variables below `cones.length` agree
by `EnvAgreeOnCones`, while ambient `Γ`-variables `≥ cones.length` map identically to
`.var (i - cones.length)` on both sides. -/
theorem instEnv_eq_of_coneOfTerm_disjoint_open {ovs : List FieldEntry} {cones : List (List String)}
    {env₁ env₂ : List Term} {t : Term} (hagree : EnvAgreeOnCones ovs cones env₁ env₂)
    (hdisj : ∀ l ∈ coneOfTerm cones 0 t, findOverride ovs l = none) :
    instEnv env₁ t = instEnv env₂ t := by
  refine psubst_agree_of_freeIn t fun i hfree => ?_
  by_cases hi : i < cones.length
  · exact envSub_eq_of_coneOfTerm hagree 0 i t hi (by simpa using hfree) hdisj
  · have hge : cones.length ≤ i := Nat.le_of_not_lt hi
    rw [envSub_ge (hagree.lengths.1 ▸ hge), envSub_ge (hagree.lengths.2 ▸ hge),
      hagree.lengths.1, hagree.lengths.2]

private theorem envAgreeOnCones_step_open {ovs : List FieldEntry} {cones : List (List String)}
    {env₁ env₂ : List Term} {lbl : String} {e : FieldEntry} (hagree : EnvAgreeOnCones ovs cones env₁ env₂)
    (hlbl : e.label = lbl) :
    EnvAgreeOnCones ovs ((lbl :: coneOfTerm cones 0 e.body) :: cones)
      (instEnv env₁ e.body :: env₁) (instEnv env₂ (applyOverrideOne ovs e).body :: env₂) := by
  refine EnvAgreeOnCones.cons (fun hno => ?_) hagree
  have he : applyOverrideOne ovs e = e := by simp [applyOverrideOne, hlbl ▸ hno lbl (.head _)]
  exact he.symm ▸ instEnv_eq_of_coneOfTerm_disjoint_open hagree (fun l hl => hno l (.tail _ hl))

private theorem frame_field_unchanged_open {ovs : List FieldEntry} {cones : List (List String)}
    {env₁ env₂ : List Term} {lbl : String} {ty : Term} {e : FieldEntry}
    (hagree : EnvAgreeOnCones ovs cones env₁ env₂) (hlbl : e.label = lbl)
    (hdisj : ∀ l ∈ lbl :: (coneOfTerm cones 0 e.body ++ coneOfTerm cones 0 ty), findOverride ovs l = none) :
    applyOverrideOne ovs e = e ∧
    instEnv env₁ e.body = instEnv env₂ (applyOverrideOne ovs e).body ∧
    instEnv env₁ ty = instEnv env₂ ty := by
  have he : applyOverrideOne ovs e = e := by simp [applyOverrideOne, hlbl ▸ hdisj lbl (.head _)]
  exact ⟨he, he.symm ▸ instEnv_eq_of_coneOfTerm_disjoint_open hagree
      (fun l hl => hdisj l (.tail _ (List.mem_append.mpr (.inl hl)))),
    instEnv_eq_of_coneOfTerm_disjoint_open hagree
      (fun l hl => hdisj l (.tail _ (List.mem_append.mpr (.inr hl))))⟩

/-- Field typing in an open ambient context `(Γ, γ)`:
`0`-graded fields use `HasZeroType Γ`, while `1`/`ω` fields use `HasQType Γ γ`. -/
def WellTypedFieldIn (Γ : Ctx) (γ : Usage) (q : Grade) (v A : Term) : Prop :=
  HasQTypeM (Mode.one.mul (Mode.ofGrade q)) Γ (match q with | .zero => zeroVec Γ.length | _ => γ) v A

theorem wellTypedFieldIn_of_mode {Γ : Ctx} {γ : Usage} {q : Grade} {v A : Term}
    (h : HasQTypeM (Mode.one.mul (Mode.ofGrade q)) Γ γ v A) :
    WellTypedFieldIn Γ γ q v A := by
  cases q with
  | zero => dsimp only [WellTypedFieldIn]; rwa [zero_mode_usage h] at h
  | one | omega => exact h

theorem wellTypedFieldIn_to_mode {Γ : Ctx} {γ : Usage} {q : Grade} {v A : Term}
    (h : WellTypedFieldIn Γ γ q v A) :
    HasQTypeM (Mode.ofGrade q) Γ (match q with | .zero => zeroVec Γ.length | _ => γ) v A := by
  cases q <;> exact h

/-- Open-context dependent object typing with exact linear resource splitting across fields.
`env` holds the already-instantiated prefix fields (each open in `Γ`). -/
def WellTypedObjAuxIn (Γ : Ctx) (env : List Term) : Usage → Tele → ObjVal → Prop
  | γ, .nil, [] => SubUsage (zeroVec Γ.length) γ
  | γ, .cons lbl q ty rest, e :: es =>
      e.label = lbl ∧
      scopedBelow (env.length + Γ.length) e.body = true ∧
      scopedBelow (env.length + Γ.length) ty = true ∧
      ∃ γ_hd γ_tl,
        SubUsage (addVec (scaleVec q γ_hd) γ_tl) γ ∧
        HasQTypeM (Mode.one.mul (Mode.ofGrade q)) Γ γ_hd (instEnv env e.body) (instEnv env ty) ∧
        WellTypedObjAuxIn Γ (instEnv env e.body :: env) γ_tl rest es
  | _, _, _ => False

/-- Well-typed dependent object in an open ambient context `(Γ, γ)`. -/
def WellTypedObjIn (Γ : Ctx) (γ : Usage) (T : Tele) (obj : ObjVal) : Prop :=
  WfTele Γ T ∧ NoDupLabels T ∧ WellTypedObjAuxIn Γ [] γ T obj

theorem wellTypedObjAuxIn_length {Γ : Ctx} {env : List Term} {γ : Usage} :
    {T : Tele} → {obj : ObjVal} → WellTypedObjAuxIn Γ env γ T obj → obj.length = T.length
  | .nil, [], _ => rfl
  | .cons _ _ _ _, _ :: _, ⟨_, _, _, _, _, _, _, htail⟩ =>
      congrArg (· + 1) (wellTypedObjAuxIn_length htail)

theorem wellTypedObjAuxIn_usage_length {Γ : Ctx} {env : List Term} {γ : Usage} :
    {T : Tele} → {obj : ObjVal} → WellTypedObjAuxIn Γ env γ T obj → γ.length = Γ.length
  | .nil, [], hsub => (subUsage_length hsub).symm.trans (zeroVec_length _)
  | .cons _ q _ _, _ :: _, ⟨_, _, _, γ_hd, γ_tl, hsub, hfield, htail⟩ =>
      have hhd := hasQTypeM_length hfield
      have htl := wellTypedObjAuxIn_usage_length htail
      (subUsage_length hsub).symm.trans ((addVec_length (by simp [hhd, htl])).trans (by simp [hhd]))

theorem wellTypedObjAuxIn_subUsage {Γ : Ctx} {env : List Term} {γ₁ γ₂ : Usage} :
    {T : Tele} → {obj : ObjVal} →
    WellTypedObjAuxIn Γ env γ₁ T obj → SubUsage γ₁ γ₂ → WellTypedObjAuxIn Γ env γ₂ T obj
  | .nil, [], hsub₁, hsub => subUsage_trans hsub₁ hsub
  | .cons _ _ _ _, _ :: _, ⟨hlbl, hsc_b, hsc_t, γ_hd, γ_tl, hsub₁, hfield, htail⟩, hsub =>
      ⟨hlbl, hsc_b, hsc_t, γ_hd, γ_tl, subUsage_trans hsub₁ hsub, hfield, htail⟩

theorem wellTypedObjIn_subUsage {Γ : Ctx} {γ₁ γ₂ : Usage} {T : Tele} {obj : ObjVal}
    (hwt : WellTypedObjIn Γ γ₁ T obj) (hsub : SubUsage γ₁ γ₂) : WellTypedObjIn Γ γ₂ T obj :=
  ⟨hwt.1, hwt.2.1, wellTypedObjAuxIn_subUsage hwt.2.2 hsub⟩

private theorem wellTypedObjAux_iff_open_nil {env : List Term} :
    {T : Tele} → {obj : ObjVal} → WellTypedObjAux env T obj ↔ WellTypedObjAuxIn [] env [] T obj
  | .nil, [] => ⟨fun _ => SubUsage.nil, fun _ => trivial⟩
  | .cons _ q _ _, _ :: _ => by
      constructor
      · rintro ⟨hlbl, hsc_b, hsc_t, hfield, htail⟩
        exact ⟨hlbl, hsc_b, hsc_t, [], [], SubUsage.nil, wellTypedField_to_mode hfield,
          wellTypedObjAux_iff_open_nil.mp htail⟩
      · rintro ⟨hlbl, hsc_b, hsc_t, γ_hd, γ_tl, _, hfield, htail⟩
        have hhd_nil : γ_hd = [] := List.eq_nil_of_length_eq_zero (hasQTypeM_length hfield)
        have htl_nil : γ_tl = [] := List.eq_nil_of_length_eq_zero (wellTypedObjAuxIn_usage_length htail)
        subst hhd_nil; subst htl_nil
        refine ⟨hlbl, hsc_b, hsc_t, ?_, wellTypedObjAux_iff_open_nil.mpr htail⟩
        cases q <;> exact hfield
  | .nil, _ :: _ | .cons .., [] => Iff.rfl

/-- Exact equivalence between closed `WellTypedObj T obj` and open `WellTypedObjIn [] [] T obj`. -/
theorem wellTypedObj_iff_open_nil {T : Tele} {obj : ObjVal} :
    WellTypedObj T obj ↔ WellTypedObjIn [] [] T obj :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, wellTypedObjAux_iff_open_nil.mp h3⟩,
   fun ⟨h1, h2, h3⟩ => ⟨h1, h2, wellTypedObjAux_iff_open_nil.mpr h3⟩⟩

private theorem lookupGrade_split_zero {Γ : Ctx} {q : Grade} {γ_hd γ_tl γ : Usage}
    (hhd : γ_hd.length = Γ.length) (htl : γ_tl.length = Γ.length)
    (hsub : SubUsage (addVec (scaleVec q γ_hd) γ_tl) γ)
    {i : Nat} (hi : lookupGrade γ i = .zero) :
    (q ≠ .zero → lookupGrade γ_hd i = .zero) ∧ lookupGrade γ_tl i = .zero := by
  have hle := lookupGrade_subUsage hsub i
  rw [hi] at hle
  have hzero := Grade.subGrade_zero_inv hle
  rw [lookupGrade_addVec _ _ (by simp [hhd, htl]) i, lookupGrade_scaleVec] at hzero
  obtain ⟨h1, h2⟩ := Grade.add_eq_zero_iff.mp hzero
  exact ⟨fun hq => Grade.mul_eq_zero_of_ne_zero hq h1, h2⟩

theorem wellTypedObjAuxIn_lookup {Γ : Ctx} {env : List Term} {γ : Usage} {target : String}
    {q : Grade} {v A : Term} :
    {T : Tele} → {obj : ObjVal} → WellTypedObjAuxIn Γ env γ T obj →
    lookupEvalField (evalFields env T obj) target = some (q, v, A) →
    ∃ γ_f : Usage,
      HasQTypeM (Mode.ofGrade q) Γ γ_f v A ∧
      (∀ i : Nat, lookupGrade γ i = .zero → q ≠ .zero → lookupGrade γ_f i = .zero)
  | .nil, [], _, hlk => nomatch hlk
  | .cons _ q₀ _ _, _ :: _, ⟨_, _, _, γ_hd, γ_tl, hsub, hfield, htail⟩, hlk => by
      simp only [evalFields, lookupEvalField] at hlk
      have hhd := hasQTypeM_length hfield
      have htl := wellTypedObjAuxIn_usage_length htail
      split at hlk
      · cases hlk
        refine ⟨γ_hd, by simpa [Mode.mul_one_left] using hfield, fun i hi hq => ?_⟩
        exact (lookupGrade_split_zero hhd htl hsub hi).1 hq
      · obtain ⟨γ_f, hf, hz⟩ := wellTypedObjAuxIn_lookup htail hlk
        exact ⟨γ_f, hf, fun i hi hq => hz i (lookupGrade_split_zero hhd htl hsub hi).2 hq⟩

theorem wellTypedObjIn_lookup {Γ : Ctx} {γ : Usage} {T : Tele} {obj : ObjVal}
    {target : String} {q : Grade} {v A : Term}
    (hwt : WellTypedObjIn Γ γ T obj) (hlk : lookupInstField T obj target = some (q, v, A)) :
    ∃ γ_f : Usage,
      HasQTypeM (Mode.ofGrade q) Γ γ_f v A ∧
      (∀ i : Nat, lookupGrade γ i = .zero → q ≠ .zero → lookupGrade γ_f i = .zero) :=
  wellTypedObjAuxIn_lookup hwt.2.2 hlk

theorem prefix_frame_aux_open {Γ : Ctx} {ovs : List FieldEntry} {cones : List (List String)}
    {env₁ env₂ : List Term} {γ : Usage} {T : Tele} {obj : ObjVal} {target : String} {cone : List String}
    (hagree : EnvAgreeOnCones ovs cones env₁ env₂)
    (hwt : WellTypedObjAuxIn Γ env₁ γ T obj)
    (hcone : lookupCone (computeObligationCones cones T obj) target = some cone)
    (hdisj : ∀ l ∈ cone, findOverride ovs l = none) :
    ∃ q v A γ_f,
      lookupEvalField (evalFields env₁ T obj) target = some (q, v, A) ∧
      lookupEvalField (evalFields env₂ T (applyOverrides ovs obj)) target = some (q, v, A) ∧
      HasQTypeM (Mode.ofGrade q) Γ γ_f v A := by
  induction T generalizing cones env₁ env₂ γ obj with
  | nil => cases obj <;> simp [computeObligationCones, lookupCone] at hcone
  | cons lbl q₀ ty rest ih =>
    cases obj with
    | nil => exact False.elim hwt
    | cons e es =>
      rcases hwt with ⟨hlbl, _, _, γ_hd, γ_tl, _, hfield, htail⟩
      simp only [computeObligationCones, lookupCone] at hcone
      by_cases h_eq : lbl = target
      · simp only [h_eq, ↓reduceIte, Option.some.injEq] at hcone; subst h_eq; subst hcone
        obtain ⟨_, hv_eq, hA_eq⟩ := frame_field_unchanged_open hagree hlbl hdisj
        refine ⟨q₀, instEnv env₁ e.body, instEnv env₁ ty, γ_hd,
          by simp [evalFields, lookupEvalField], ?_, by simpa [Mode.mul_one_left] using hfield⟩
        simp only [applyOverrides, evalFields, lookupEvalField, ↓reduceIte]
        change some (q₀, instEnv env₂ (applyOverrideOne ovs e).body, instEnv env₂ ty) = _
        rw [← hv_eq, ← hA_eq]
      · simp only [h_eq, ↓reduceIte] at hcone
        obtain ⟨q, v, A, γ_f, h1, h2, hwf⟩ := ih (envAgreeOnCones_step_open hagree hlbl) htail hcone
        exact ⟨q, v, A, γ_f, by simpa [evalFields, lookupEvalField, h_eq] using h1,
          by simpa [applyOverrides, evalFields, lookupEvalField, h_eq] using h2, hwf⟩

/-- **Open-Context Dependent Mixin Framing (`dependent_mixin_frame_open`)**:
Overriding fields disjoint from the transitive obligation cone of `target` (and appending
downstream extensions) preserves `target`'s instantiated value, type, and open typing derivation
in an arbitrary ambient context `(Γ, γ)`. -/
theorem dependent_mixin_frame_open {Γ : Ctx} {γ : Usage} {T : Tele} {obj : ObjVal} {M : MixinLayer}
    {target : String} {cone : List String}
    (hwt : WellTypedObjIn Γ γ T obj) (hcone : fieldObligationCone T obj target = some cone)
    (hdisj : ∀ l ∈ cone, findOverride M.overrides l = none) :
    ∃ q v A γ_f,
      lookupInstField T obj target = some (q, v, A) ∧
      lookupInstField (extendTele T M) (applyMixin obj M) target = some (q, v, A) ∧
      HasQTypeM (Mode.ofGrade q) Γ γ_f v A := by
  obtain ⟨q, v, A, γ_f, hlk₁, hlk₂, hwf⟩ := prefix_frame_aux_open EnvAgreeOnCones.nil hwt.2.2 hcone hdisj
  obtain ⟨_, happ⟩ := evalFields_append_prefix (env := []) (T₂ := M.extensionTele) (obj₂ := M.extensionValues)
    ((applyOverrides_length M.overrides obj).trans (wellTypedObjAuxIn_length hwt.2.2))
  exact ⟨q, v, A, γ_f, hlk₁,
    by simp only [lookupInstField, extendTele, applyMixin]; rw [happ]; exact lookupEvalField_append_left hlk₂, hwf⟩

/-- **Multi-Layer Open-Context Framing (`dependent_mixin_frame_layers_open`)**:
A field and its open typing derivation survive any finite sequence of mixin layers whose overrides
miss the field's original transitive obligation cone. -/
theorem dependent_mixin_frame_layers_open {Γ : Ctx} {γ : Usage} {T : Tele} {obj : ObjVal}
    {target : String} {cone : List String}
    (layers : List MixinLayer) (hwt : WellTypedObjIn Γ γ T obj)
    (hc : fieldObligationCone T obj target = some cone)
    (hd : ∀ M ∈ layers, ∀ l ∈ cone, findOverride M.overrides l = none) :
    ∃ q v A γ_f,
      lookupInstField T obj target = some (q, v, A) ∧
      lookupInstField (layers.foldl extendTele T) (layers.foldl applyMixin obj) target = some (q, v, A) ∧
      HasQTypeM (Mode.ofGrade q) Γ γ_f v A := by
  rw [← extendTele_composeMixins, ← applyMixin_composeMixins]
  apply dependent_mixin_frame_open hwt hc
  intro l hl
  induction layers with
  | nil => rfl
  | cons M ms ih =>
    change findOverride ((composeMixins ms).overrides ++ M.overrides) l = none
    rw [findOverride_append, ih (fun m hm => hd m (.tail _ hm)), hd M (.head _) l hl]
    rfl

/-- Specialization of `dependent_mixin_frame_open` to `0`-graded specification and proof slots. -/
theorem dependent_mixin_frame_zero_open {Γ : Ctx} {γ : Usage} {T : Tele} {obj : ObjVal}
    {M : MixinLayer} {ok : String} {cone : List String} {v A : Term}
    (hwt : WellTypedObjIn Γ γ T obj) (hlk₀ : lookupInstField T obj ok = some (.zero, v, A))
    (hcone : fieldObligationCone T obj ok = some cone)
    (hdisj : ∀ l ∈ cone, findOverride M.overrides l = none) :
    lookupInstField (extendTele T M) (applyMixin obj M) ok = some (.zero, v, A) ∧ HasZeroType Γ v A := by
  obtain ⟨_, _, _, γ_f, hlk₁, hlk₂, hwf⟩ := dependent_mixin_frame_open hwt hcone hdisj
  rw [hlk₀] at hlk₁; cases hlk₁
  exact ⟨hlk₂, by rwa [zero_mode_usage hwf] at hwf⟩

/-! ### Open Incremental Mixin Composition (`mixin_composition_wellTyped_open`) -/

/-- Incremental open-context typing obligations for applying overrides `ovs` and appending
`(T_ext, obj_ext)`, threading original usage `γ₁` and target usage `γ₂`: clean fields reuse
their existing `(γ_hd, hfield)` derivation verbatim without re-verification. -/
def IncrementalMixinObligationsIn (Γ : Ctx) (ovs : List FieldEntry)
    (cones : List (List String)) (env₂ : List Term) :
    Usage → Usage → Tele → ObjVal → Tele → ObjVal → Prop
  | γ₁, γ₂, .nil, [], T_ext, obj_ext =>
      SubUsage (zeroVec Γ.length) γ₁ → WellTypedObjAuxIn Γ env₂ γ₂ T_ext obj_ext
  | γ₁, γ₂, .cons lbl q ty rest, e :: es, T_ext, obj_ext =>
      let obCone  := lbl :: (coneOfTerm cones 0 e.body ++ coneOfTerm cones 0 ty)
      let valCone := lbl :: coneOfTerm cones 0 e.body
      let e' := applyOverrideOne ovs e
      let v₂ := instEnv env₂ e'.body
      if ∀ l ∈ obCone, (findOverride ovs l).isNone then
        ∀ γ_hd γ_tl₁,
          γ_hd.length = Γ.length → γ_tl₁.length = Γ.length →
          SubUsage (addVec (scaleVec q γ_hd) γ_tl₁) γ₁ →
          ∃ γ_tl₂,
            SubUsage (addVec (scaleVec q γ_hd) γ_tl₂) γ₂ ∧
            IncrementalMixinObligationsIn Γ ovs (valCone :: cones) (v₂ :: env₂) γ_tl₁ γ_tl₂ rest es T_ext obj_ext
      else
        scopedBelow (env₂.length + Γ.length) e'.body = true ∧
        ∀ γ_hd₁ γ_tl₁,
          γ_hd₁.length = Γ.length → γ_tl₁.length = Γ.length →
          SubUsage (addVec (scaleVec q γ_hd₁) γ_tl₁) γ₁ →
          ∃ γ_hd₂ γ_tl₂,
            SubUsage (addVec (scaleVec q γ_hd₂) γ_tl₂) γ₂ ∧
            HasQTypeM (Mode.one.mul (Mode.ofGrade q)) Γ γ_hd₂ v₂ (instEnv env₂ ty) ∧
            IncrementalMixinObligationsIn Γ ovs (valCone :: cones) (v₂ :: env₂) γ_tl₁ γ_tl₂ rest es T_ext obj_ext
  | _, _, _, _, _, _ => False

theorem wellTypedObjAuxIn_of_incremental {Γ : Ctx} {ovs : List FieldEntry}
    {cones : List (List String)} {env₁ env₂ : List Term} {γ₁ γ₂ : Usage}
    {T T_ext : Tele} {obj obj_ext : ObjVal}
    (hagree : EnvAgreeOnCones ovs cones env₁ env₂)
    (hwt : WellTypedObjAuxIn Γ env₁ γ₁ T obj)
    (hinc : IncrementalMixinObligationsIn Γ ovs cones env₂ γ₁ γ₂ T obj T_ext obj_ext) :
    WellTypedObjAuxIn Γ env₂ γ₂ (Tele.append T T_ext) (applyOverrides ovs obj ++ obj_ext) := by
  induction T generalizing cones env₁ env₂ γ₁ γ₂ obj with
  | nil => cases obj with | nil => exact hinc hwt | cons _ _ => exact False.elim hwt
  | cons lbl q ty rest ih =>
    cases obj with
    | nil => exact False.elim hwt
    | cons e es =>
      rcases hwt with ⟨hlbl, hsc_b, hsc_t, γ_hd, γ_tl₁, hsub₁, hfield, htail⟩
      have he'_lbl : (applyOverrideOne ovs e).label = lbl := (applyOverrideOne_label ..).trans hlbl
      have hstep_ag := envAgreeOnCones_step_open hagree hlbl
      have hlen := hagree.lengths.1.trans hagree.lengths.2.symm
      rw [hlen] at hsc_b hsc_t
      simp only [Tele.append, applyOverrides, List.cons_append, WellTypedObjAuxIn]
      dsimp only [IncrementalMixinObligationsIn] at hinc
      split at hinc
      · rename_i hclean
        obtain ⟨he_eq, hv_eq, hA_eq⟩ := frame_field_unchanged_open hagree hlbl
          (fun l hl => Option.isNone_iff_eq_none.mp (hclean l hl))
        obtain ⟨γ_tl₂, hsub₂, hrest_inc⟩ := hinc γ_hd γ_tl₁ (hasQTypeM_length hfield)
          (wellTypedObjAuxIn_usage_length htail) hsub₁
        exact ⟨he'_lbl, he_eq.symm ▸ hsc_b, hsc_t, γ_hd, γ_tl₂, hsub₂,
          hv_eq ▸ hA_eq ▸ hfield, ih hstep_ag htail hrest_inc⟩
      · obtain ⟨hsc_e', hstep⟩ := hinc
        obtain ⟨γ_hd₂, γ_tl₂, hsub₂, hfield₂, hrest_inc⟩ := hstep γ_hd γ_tl₁ (hasQTypeM_length hfield)
          (wellTypedObjAuxIn_usage_length htail) hsub₁
        exact ⟨he'_lbl, hsc_e', hsc_t, γ_hd₂, γ_tl₂, hsub₂, hfield₂, ih hstep_ag htail hrest_inc⟩

/-- **Open-Context Incremental Mixin Composition (`mixin_composition_wellTyped_open`)**:
Clean fields reuse their existing open typing derivation and ambient usage slice verbatim;
only dirty fields and downstream extension fields are checked. -/
theorem mixin_composition_wellTyped_open {Γ : Ctx} {γ₁ γ₂ : Usage} {T : Tele} {obj : ObjVal} {M : MixinLayer}
    (hwt : WellTypedObjIn Γ γ₁ T obj) (hwf_ext : WfTele (Tele.pushCtx Γ T) M.extensionTele)
    (hnd_ext : NoDupLabels M.extensionTele) (hdisj_ext : ∀ l ∈ T.labels, l ∉ M.extensionTele.labels)
    (hinc : IncrementalMixinObligationsIn Γ M.overrides [] [] γ₁ γ₂ T obj M.extensionTele M.extensionValues) :
    WellTypedObjIn Γ γ₂ (extendTele T M) (applyMixin obj M) :=
  ⟨wfTele_append hwt.1 hwf_ext, noDupLabels_append hwt.2.1 hnd_ext hdisj_ext,
   wellTypedObjAuxIn_of_incremental EnvAgreeOnCones.nil hwt.2.2 hinc⟩

theorem mixin_override_wellTyped_open {Γ : Ctx} {γ₁ γ₂ : Usage} {T : Tele} {obj : ObjVal} (M : MixinLayer)
    (hextT : M.extensionTele = .nil) (hextV : M.extensionValues = [])
    (hwt : WellTypedObjIn Γ γ₁ T obj)
    (hinc : IncrementalMixinObligationsIn Γ M.overrides [] [] γ₁ γ₂ T obj .nil []) :
    WellTypedObjIn Γ γ₂ T (applyMixin obj M) := by
  have h := mixin_composition_wellTyped_open (M := M) hwt (by simp [hextT, WfTele])
    (by simp [hextT, NoDupLabels]) (fun _ _ h => by rw [hextT] at h; cases h) (by simpa [hextT, hextV] using hinc)
  simpa [extendTele, hextT] using h

/-! ### Open-Context Unboxed `Σ`-Reification & Runtime Erasure -/

theorem wellTypedObjAuxIn_reifies_to_sigma {Γ : Ctx} {env : List Term} {γ : Usage} {l : Nat} :
    {T : Tele} → {obj : ObjVal} →
    HasZeroType Γ (instEnv env T.toSigma) (.univ l) →
    WellTypedObjAuxIn Γ env γ T obj →
    HasQType Γ γ (ObjVal.toPairAux env T obj) (instEnv env T.toSigma)
  | .nil, [], _, hsub => HasQTypeM.subUsage HasQTypeM.star hsub
  | .cons _ q _ rest, e :: _, hsig, ⟨_, _, _, γ_hd, γ_tl, hsub, hfield, htail⟩ => by
      obtain ⟨_, l₂, hA, hB⟩ := sigma_type_inv hsig
      have hrest_sig : HasZeroType Γ (instEnv (instEnv env e.body :: env) rest.toSigma) (.univ l₂) := by
        rw [← subst0_lift_envSub]; exact qtt_type_subst_zero hB hfield
      have ih_res := wellTypedObjAuxIn_reifies_to_sigma hrest_sig htail
      rw [← subst0_lift_envSub] at ih_res
      have hpair := HasQTypeM.pair (σ := .one) hA hB hfield ih_res
      simp only [Mode.toGrade, Grade.one_mul] at hpair
      exact HasQTypeM.subUsage hpair hsub

/-- **Open-Context First-Class Graded `Σ`-Reification (`wellTypedObj_reifies_to_sigma_open`)**:
Every open well-typed object `WellTypedObjIn Γ γ T obj` reifies to a first-class graded `Σ`-tuple
`Γ ; γ ⊢^1 ObjVal.toPair T obj : T.toSigma` with exact ambient resource accounting. -/
theorem wellTypedObj_reifies_to_sigma_open {Γ : Ctx} {γ : Usage} {T : Tele} {obj : ObjVal}
    (hwt : WellTypedObjIn Γ γ T obj) :
    HasQType Γ γ (ObjVal.toPair T obj) T.toSigma := by
  obtain ⟨_, hsig⟩ := wfTele_toSigma hwt.1
  rw [← instEnv_nil T.toSigma] at hsig ⊢
  exact wellTypedObjAuxIn_reifies_to_sigma hsig hwt.2.2

/-- **Open-Context Runtime Erasure (`erased_fields_absent_at_runtime_open`)**:
`0`-graded fields are completely absent from `eraseObj T obj`; `1`/`ω`-graded runtime fields
erase in place, simulate operational `Steps` up to `RFullConv`, and never reference any `0`-graded
ambient variable of `γ` in their erased runtime code (`rFreeIn i (erase v) = false`). -/
theorem erased_fields_absent_at_runtime_open {Γ : Ctx} {γ : Usage} {T : Tele} {obj : ObjVal}
    {lbl : String} {q : Grade} {v A : Term}
    (hwt : WellTypedObjIn Γ γ T obj) (hlk : lookupInstField T obj lbl = some (q, v, A)) :
    (q = .zero → lookupRObj (eraseObj T obj) lbl = none ∧ lbl ∉ (eraseObj T obj).map Prod.fst) ∧
    (q ≠ .zero →
      lookupRObj (eraseObj T obj) lbl = some (erase v) ∧
      (∀ v', Steps v v' → RFullConv (erase v) (erase v')) ∧
      (∀ i : Nat, lookupGrade γ i = .zero → rFreeIn i (erase v) = false)) := by
  obtain ⟨hz, hnz⟩ := eraseEvaluatedFields_correct
    (evalFields_labels_eq (env := []) (wellTypedObjAuxIn_length hwt.2.2)) hwt.2.1 hlk
  refine ⟨hz, fun hqnz => ⟨hnz hqnz, ?_, ?_⟩⟩
  · intro _ hsteps
    obtain ⟨γ_f, hfield, _⟩ := wellTypedObjIn_lookup hwt hlk
    cases q with
    | zero => exact absurd rfl hqnz
    | one | omega => exact erase_simulation hfield hsteps
  · intro i hi
    obtain ⟨γ_f, hfield, hfz⟩ := wellTypedObjIn_lookup hwt hlk
    cases q with
    | zero => exact absurd rfl hqnz
    | one | omega => exact erase_unused_of_zero_grade hfield i (hfz i hi hqnz)

/-! ### Open Mixin Factory Instantiation (`wellTypedObjIn_subst`) & Closed-Telescope Weakening -/

/-- Substitutes `a` for ambient index `0` across telescope `T` starting at field depth `d`. -/
def substTeleAt (d : Nat) (a : Term) : Tele → Tele
  | .nil => .nil
  | .cons lbl q ty rest => .cons lbl q (substAt d a ty) (substTeleAt (d + 1) a rest)

/-- Substitutes `a` for ambient index `0` across telescope `T`. -/
def substTele (a : Term) (T : Tele) : Tele := substTeleAt 0 a T

/-- Substitutes `a` for ambient index `0` across object value `obj` starting at field depth `d`. -/
def substObjAt (d : Nat) (a : Term) : ObjVal → ObjVal
  | [] => []
  | e :: es => { e with body := substAt d a e.body } :: substObjAt (d + 1) a es

/-- Substitutes `a` for ambient index `0` across object value `obj`. -/
def substObj (a : Term) (obj : ObjVal) : ObjVal := substObjAt 0 a obj

@[simp] theorem substTeleAt_labels (d : Nat) (a : Term) :
    (T : Tele) → (substTeleAt d a T).labels = T.labels
  | .nil => rfl
  | .cons _ _ _ rest => congrArg (_ :: ·) (substTeleAt_labels (d + 1) a rest)

theorem noDupLabels_substTeleAt (d : Nat) (a : Term) :
    {T : Tele} → NoDupLabels T → NoDupLabels (substTeleAt d a T)
  | .nil, _ => trivial
  | .cons _ _ _ rest, ⟨hnot, hnd⟩ =>
      ⟨by simpa [substTeleAt_labels] using hnot, noDupLabels_substTeleAt (d + 1) a hnd⟩

private theorem envSub_map_lt (f : Term → Term) {env : List Term} {i : Nat} (hi : i < env.length) :
    envSub (env.map f) i = f (envSub env i) := by
  induction env generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ hi)

/-- Commutation between ambient `substAt k a` and telescope prefix instantiation `instEnv env`. -/
theorem substAt_instEnv_comm (k : Nat) (a : Term) (env : List Term) (t : Term) :
    substAt k a (instEnv env t) =
      instEnv (env.map (substAt k a)) (substAt (env.length + k) a t) := by
  simp only [instEnv, substAt]
  rw [psubst_psubst, psubst_psubst]
  refine psubst_ext t fun i => ?_
  dsimp only [substAtSub]
  by_cases hlt : i < env.length
  · have hlt' : i < env.length + k := by omega
    simp only [hlt', ↓reduceIte, psubst]
    exact (envSub_map_lt (substAt k a) hlt).symm
  · have hge : env.length ≤ i := Nat.le_of_not_lt hlt
    by_cases hlt' : i < env.length + k
    · have hsub_lt : i - env.length < k := by omega
      simp only [hlt', ↓reduceIte, envSub_ge hge, psubst, substAtSub, hsub_lt]
      rw [envSub_ge (by simp; omega)]; simp
    · simp only [hlt', ↓reduceIte]
      by_cases heq : i = env.length + k
      · subst heq
        have hsub_eq : env.length + k - env.length = k := by omega
        simp only [↓reduceIte, envSub_ge hge, psubst, substAtSub, hsub_eq, Nat.lt_irrefl]
        rw [psubst_rename]
        have h1 : psubst (fun x => envSub (List.map (substAt k a) env) (x + (env.length + k))) a =
            psubst (fun x => varSub (x + k)) a :=
          psubst_ext a fun j => by
            rw [envSub_ge (by simp; omega)]
            exact congrArg Term.var (by simp; omega)
        rw [h1, ← psubst_rename, psubst_varSub]
      · have hgt : env.length + k < i := by omega
        have hsub_gt : k < i - env.length := by omega
        have hsub_nlt : ¬ i - env.length < k := by omega
        have hsub_neq : i - env.length ≠ k := by omega
        simp only [heq, ↓reduceIte, envSub_ge hge, psubst, substAtSub, hsub_nlt, hsub_neq]
        rw [envSub_ge (by simp; omega)]
        exact congrArg Term.var (by simp; omega)

/-- Commutation between ambient `subst0 a` and telescope prefix instantiation `instEnv env`. -/
theorem subst0_instEnv_comm (a : Term) (env : List Term) (t : Term) :
    subst0 a (instEnv env t) = instEnv (env.map (subst0 a)) (substAt env.length a t) := by
  have h := substAt_instEnv_comm 0 a env t
  have hfun : substAt 0 a = subst0 a := funext (substAt_zero a)
  simpa [hfun] using h

private theorem hasQTypeM_scopedBelow {σ : Mode} {Γ : Ctx} {γ : Usage} {t A : Term}
    (ht : HasQTypeM σ Γ γ t A) : scopedBelow Γ.length t = true := by
  induction ht with
  | var hlk _ => exact decide_eq_true (lookupCtx_some_lt hlk)
  | _ => simp_all only [scopedBelow, List.length_cons, Bool.and_eq_true, and_self]

private theorem scopedBelow_rename {n m : Nat} {ξ : Nat → Nat} {t : Term}
    (hξ : ∀ i, i < n → ξ i < m) (hsc : scopedBelow n t = true) :
    scopedBelow m (rename ξ t) = true := by
  induction t generalizing n m ξ with
  | var i => exact decide_eq_true (hξ i (of_decide_eq_true hsc))
  | _ =>
    have hlift : ∀ {k l : Nat} {ρ : Nat → Nat}, (∀ i, i < k → ρ i < l) →
        ∀ i, i < k + 1 → liftRen ρ i < l + 1 := by
      intro k l ρ hρ i hi
      cases i with
      | zero => exact Nat.zero_lt_succ l
      | succ j => exact Nat.succ_lt_succ (hρ j (Nat.lt_of_succ_lt_succ hi))
    simp only [rename, scopedBelow, Bool.and_eq_true] at hsc ⊢
    repeat (cases ‹_ ∧ _›)
    repeat' constructor
    all_goals first | rfl | solve_by_elim [hlift]

private theorem scopedBelow_psubst {n m : Nat} {θ : Nat → Term} {t : Term}
    (hθ : ∀ i, i < n → scopedBelow m (θ i) = true) (hsc : scopedBelow n t = true) :
    scopedBelow m (psubst θ t) = true := by
  induction t generalizing n m θ with
  | var i => exact hθ i (of_decide_eq_true hsc)
  | _ =>
    have hlift : ∀ {k l : Nat} {ρ : Nat → Term},
        (∀ i, i < k → scopedBelow l (ρ i) = true) →
        ∀ i, i < k + 1 → scopedBelow (l + 1) (liftSub ρ i) = true := by
      intro k l ρ hρ i hi
      cases i with
      | zero => exact decide_eq_true (Nat.zero_lt_succ l)
      | succ j =>
          exact scopedBelow_rename (fun x hx => Nat.succ_lt_succ hx) (hρ j (Nat.lt_of_succ_lt_succ hi))
    simp only [psubst, scopedBelow, Bool.and_eq_true] at hsc ⊢
    repeat (cases ‹_ ∧ _›)
    repeat' constructor
    all_goals first | rfl | solve_by_elim [hlift]

private theorem scopedBelow_substAt_mid {d k g : Nat} {a t : Term}
    (ha : scopedBelow g a = true) (ht : scopedBelow (d + (k + (g + 1))) t = true) :
    scopedBelow (d + (k + g)) (substAt (d + k) a t) = true := by
  refine scopedBelow_psubst (fun i hi => ?_) ht
  dsimp only [substAtSub]
  split
  · exact decide_eq_true (by omega)
  · split
    · exact scopedBelow_rename (fun x hx => by omega) ha
    · exact decide_eq_true (by omega)

theorem wfTele_substAux {Γ₁ Γ₂ : Ctx} {A a : Term} (ha : HasZeroType Γ₂ a A) :
    {T : Tele} → WfTele (Γ₁ ++ A :: Γ₂) T →
    WfTele (substCtx a Γ₁ ++ Γ₂) (substTeleAt Γ₁.length a T)
  | .nil, _ => trivial
  | .cons _ _ ty rest, ⟨⟨l, hty⟩, hrest⟩ => by
      have hty' : HasZeroType (substCtx a Γ₁ ++ Γ₂) (substAt Γ₁.length a ty) (.univ l) := by
        have h := hasQTypeM_subst_aux hty Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length)
          (zeroVec Γ₂.length) .zero A a rfl (by simp [zeroVec_append, zeroVec])
          (zeroVec_length _) (zeroVec_length _) ha (fun h => absurd rfl h)
        have htail : addVec (zeroVec Γ₂.length) (scaleVec .zero (zeroVec Γ₂.length)) = zeroVec Γ₂.length := by
          simp [addVec_zeroVec]
        rw [htail] at h
        simpa [HasZeroType, zeroVec_append, substAt, psubst] using h
      exact ⟨⟨l, hty'⟩, wfTele_substAux (Γ₁ := ty :: Γ₁) ha hrest⟩

theorem wfTele_subst {Γ : Ctx} {A a : Term} {T : Tele}
    (ha : HasZeroType Γ a A) (hT : WfTele (A :: Γ) T) :
    WfTele Γ (substTele a T) :=
  wfTele_substAux (Γ₁ := []) ha hT

private theorem subst_usage_rearrange (q q_hd q_tl : Grade) {γ_hd' γ_tl' γ_a : Usage}
    (h1 : γ_hd'.length = γ_a.length) (h2 : γ_tl'.length = γ_a.length) :
    addVec (scaleVec q (addVec γ_hd' (scaleVec q_hd γ_a))) (addVec γ_tl' (scaleVec q_tl γ_a)) =
      addVec (addVec (scaleVec q γ_hd') γ_tl') (scaleVec (Grade.add (Grade.mul q q_hd) q_tl) γ_a) := by
  induction γ_hd' generalizing γ_tl' γ_a with
  | nil =>
    cases γ_a with
    | nil => cases γ_tl' with | nil => rfl | cons _ _ => cases h2
    | cons _ _ => cases h1
  | cons a as ih =>
    cases γ_a with
    | nil => cases h1
    | cons c cs =>
      cases γ_tl' with
      | nil => cases h2
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at h1 h2
        simp only [scaleVec, addVec, ih h1 h2]
        congr 1
        cases q <;> cases q_hd <;> cases q_tl <;> cases a <;> cases b <;> cases c <;> rfl

theorem wellTypedObjAuxIn_substAt {Γ₁ Γ₂ : Ctx} {env : List Term} {γ₁ γ₂ γ_a : Usage} {q_x : Grade}
    {A a : Term}
    (hlen₁ : γ₁.length = Γ₁.length) (hlen_a : γ_a.length = Γ₂.length)
    (ha₀ : HasZeroType Γ₂ a A)
    (ha₁ : q_x ≠ .zero → HasQType Γ₂ γ_a a A) :
    {T : Tele} → {obj : ObjVal} →
    WellTypedObjAuxIn (Γ₁ ++ A :: Γ₂) env (γ₁ ++ q_x :: γ₂) T obj →
    WellTypedObjAuxIn (substCtx a Γ₁ ++ Γ₂) (env.map (substAt Γ₁.length a))
      (γ₁ ++ addVec γ₂ (scaleVec q_x γ_a))
      (substTeleAt (env.length + Γ₁.length) a T) (substObjAt (env.length + Γ₁.length) a obj)
  | .nil, [], hsub => by
      dsimp only [substTeleAt, substObjAt, WellTypedObjAuxIn] at hsub ⊢
      rw [List.length_append, List.length_cons, zeroVec_append] at hsub
      obtain ⟨β₁, β₂, hβ_eq, hsub₁, hsub₂⟩ := subUsage_split hsub
      have hβ₁_len := (subUsage_length hsub₁).trans hlen₁
      obtain ⟨rfl, rfl⟩ := append_inj_exact ((zeroVec_length _).trans hβ₁_len.symm) hβ_eq
      cases hsub₂ with
      | cons hq_sub hγ₂_sub =>
        have hz : zeroVec Γ₂.length = addVec (zeroVec Γ₂.length) (scaleVec .zero γ_a) := by
          rw [scaleVec_zero, hlen_a, addVec_zeroVec]
        rw [List.length_append, substCtx_length, zeroVec_append, hz]
        exact subUsage_append hsub₁ (addVec_mono hγ₂_sub (scaleVec_mono hq_sub (subUsage_refl γ_a)))
  | .cons lbl q ty rest, e :: es, ⟨hlbl, hsc_b, hsc_t, γ_hd, γ_tl, hsub, hfield, htail⟩ => by
      have hhd_len : γ_hd.length = Γ₁.length + (Γ₂.length + 1) := by
        simpa [List.length_append, List.length_cons] using hasQTypeM_length hfield
      have htl_len : γ_tl.length = Γ₁.length + (Γ₂.length + 1) := by
        simpa [List.length_append, List.length_cons] using wellTypedObjAuxIn_usage_length htail
      obtain ⟨hd₁, hd_rest, rfl, hhd₁_len, hhd_r_len⟩ := splitUsageAt hhd_len
      obtain ⟨tl₁, tl_rest, rfl, htl₁_len, htl_r_len⟩ := splitUsageAt htl_len
      cases hd_rest with
      | nil => cases hhd_r_len
      | cons q_hd hd₂ =>
        cases tl_rest with
        | nil => cases htl_r_len
        | cons q_tl tl₂ =>
          simp only [List.length_cons, Nat.succ.injEq] at hhd_r_len htl_r_len
          rw [scaleVec_append, addVec_append (by simp [hhd₁_len, htl₁_len])] at hsub
          obtain ⟨β₁, β₂, hβ_eq, hsub₁, hsub₂⟩ := subUsage_split hsub
          have hβ₁_len := (subUsage_length hsub₁).trans hlen₁
          have hpre_len : (addVec (scaleVec q hd₁) tl₁).length = Γ₁.length := by
            rw [addVec_length (by simp [hhd₁_len, htl₁_len]), scaleVec_length, hhd₁_len]
          obtain ⟨rfl, rfl⟩ := append_inj_exact (hpre_len.trans hβ₁_len.symm) hβ_eq
          simp only [scaleVec, addVec] at hsub₂
          cases hsub₂ with
          | cons hq_sub hγ₂_sub =>
            have ha_sc : scopedBelow Γ₂.length a = true := hasQTypeM_scopedBelow ha₀
            have ha_tl : q_tl ≠ .zero → HasQType Γ₂ γ_a a A := fun hqtl =>
              ha₁ fun hqx => by
                rw [hqx] at hq_sub
                exact hqtl (Grade.add_eq_zero_iff.mp (Grade.subGrade_zero_inv hq_sub)).2
            have ih := wellTypedObjAuxIn_substAt htl₁_len hlen_a ha₀ ha_tl htail
            simp only [substTeleAt, substObjAt, WellTypedObjAuxIn, List.length_map,
              List.length_append, substCtx_length]
            have hsc_b' : scopedBelow (env.length + (Γ₁.length + (Γ₂.length + 1))) e.body = true := by
              simpa [List.length_append, List.length_cons] using hsc_b
            have hsc_t' : scopedBelow (env.length + (Γ₁.length + (Γ₂.length + 1))) ty = true := by
              simpa [List.length_append, List.length_cons] using hsc_t
            refine ⟨hlbl, scopedBelow_substAt_mid ha_sc hsc_b', scopedBelow_substAt_mid ha_sc hsc_t', ?_⟩
            rw [← substAt_instEnv_comm, ← substAt_instEnv_comm]
            have hfield_sub : HasQTypeM (Mode.one.mul (Mode.ofGrade q)) (substCtx a Γ₁ ++ Γ₂)
                (hd₁ ++ addVec hd₂ (scaleVec q_hd γ_a))
                (substAt Γ₁.length a (instEnv env e.body)) (substAt Γ₁.length a (instEnv env ty)) := by
              cases q with
              | zero =>
                have hzf := zero_mode_usage hfield
                rw [List.length_append, List.length_cons, zeroVec_append] at hzf
                obtain ⟨rfl, hzf2⟩ := append_inj_exact (hhd₁_len.trans (zeroVec_length _).symm) hzf
                simp only [zeroVec, List.cons.injEq] at hzf2
                rcases hzf2 with ⟨rfl, rfl⟩
                have h := hasQTypeM_subst_aux hfield Γ₁ Γ₂ (zeroVec Γ₁.length) (zeroVec Γ₂.length)
                  γ_a .zero A a rfl rfl (zeroVec_length _) hlen_a
                  ha₀ (fun h => absurd rfl h)
                exact h
              | one | omega =>
                have ha_hd : q_hd ≠ .zero → HasQType Γ₂ γ_a a A := fun hqhd =>
                  ha₁ fun hqx => by
                    rw [hqx] at hq_sub
                    have hmul := (Grade.add_eq_zero_iff.mp (Grade.subGrade_zero_inv hq_sub)).1
                    exact hqhd (Grade.mul_eq_zero_of_ne_zero (by decide) hmul)
                exact hasQTypeM_subst_aux hfield Γ₁ Γ₂ hd₁ hd₂ γ_a q_hd A a rfl rfl
                  hhd₁_len hlen_a ha₀ ha_hd
            have hnext : env.length + Γ₁.length + 1 = (env.length + 1) + Γ₁.length := by omega
            refine ⟨hd₁ ++ addVec hd₂ (scaleVec q_hd γ_a), tl₁ ++ addVec tl₂ (scaleVec q_tl γ_a),
              ?_, hfield_sub, by simpa [List.map_cons, List.length_cons, hnext] using ih⟩
            rw [scaleVec_append, addVec_append (by simp [hhd₁_len, htl₁_len]),
              subst_usage_rearrange q q_hd q_tl (hhd_r_len.trans hlen_a.symm) (htl_r_len.trans hlen_a.symm)]
            exact subUsage_append hsub₁ (addVec_mono hγ₂_sub (scaleVec_mono hq_sub (subUsage_refl γ_a)))

/-- General open mixin factory instantiation at arbitrary ambient depth `Γ₁.length` inside
`Γ₁ ++ A :: Γ₂`, enabling sequential instantiation of dependent ambient parameter telescopes. -/
theorem wellTypedObjIn_substAt {Γ₁ Γ₂ : Ctx} {γ₁ γ₂ γ_a : Usage} {q : Grade} {A a : Term}
    {T : Tele} {obj : ObjVal}
    (hlen₁ : γ₁.length = Γ₁.length)
    (hwt : WellTypedObjIn (Γ₁ ++ A :: Γ₂) (γ₁ ++ q :: γ₂) T obj)
    (ha : HasQTypeM (Mode.ofGrade q) Γ₂ γ_a a A) :
    WellTypedObjIn (substCtx a Γ₁ ++ Γ₂) (γ₁ ++ addVec γ₂ (scaleVec q γ_a))
      (substTeleAt Γ₁.length a T) (substObjAt Γ₁.length a obj) := by
  have ha₀ : HasZeroType Γ₂ a A := demote_to_zero ha
  have ha₁ : q ≠ .zero → HasQType Γ₂ γ_a a A := fun hq => by
    have hm : Mode.ofGrade q = .one := by cases q <;> first | exact absurd rfl hq | rfl
    simpa [hm] using ha
  have haux := wellTypedObjAuxIn_substAt hlen₁ (hasQTypeM_length ha) ha₀ ha₁ hwt.2.2
  simp only [List.length_nil, Nat.zero_add, List.map_nil] at haux
  exact ⟨wfTele_substAux ha₀ hwt.1, noDupLabels_substTeleAt Γ₁.length a hwt.2.1, haux⟩

/-- **Open Mixin Factory Instantiation (`wellTypedObjIn_subst`)**:
Substituting an argument `Γ ; γ_a ⊢^(ofGrade q) a : A` into an open-context object
`WellTypedObjIn (A :: Γ) (q :: γ) T obj` yields a well-typed object
`WellTypedObjIn Γ (addVec γ (scaleVec q γ_a)) (substTele a T) (substObj a obj)`. -/
theorem wellTypedObjIn_subst {Γ : Ctx} {γ γ_a : Usage} {q : Grade} {A a : Term} {T : Tele} {obj : ObjVal}
    (hwt : WellTypedObjIn (A :: Γ) (q :: γ) T obj)
    (ha : HasQTypeM (Mode.ofGrade q) Γ γ_a a A) :
    WellTypedObjIn Γ (addVec γ (scaleVec q γ_a)) (substTele a T) (substObj a obj) :=
  wellTypedObjIn_substAt (Γ₁ := []) (γ₁ := []) rfl hwt ha

private theorem rename_id_of_scopedBelow {k : Nat} {ξ : Nat → Nat} {t : Term}
    (hξ : ∀ i, i < k → ξ i = i) (hsc : scopedBelow k t = true) :
    rename ξ t = t := by
  induction t generalizing k ξ with
  | var i => exact congrArg Term.var (hξ i (of_decide_eq_true hsc))
  | _ =>
    have hlift : ∀ {m : Nat} {ρ : Nat → Nat}, (∀ i, i < m → ρ i = i) →
        ∀ i, i < m + 1 → liftRen ρ i = i := by
      intro m ρ hρ i hi
      cases i with
      | zero => rfl
      | succ j => exact congrArg Nat.succ (hρ j (Nat.lt_of_succ_lt_succ hi))
    simp only [rename, scopedBelow, Bool.and_eq_true] at hsc ⊢
    try (repeat (cases ‹_ ∧ _›))
    try (congr 1 <;> solve_by_elim [hlift])

private theorem shiftAt_eq_of_scopedBelow {k : Nat} {t : Term} (hsc : scopedBelow k t = true) :
    shiftAt k t = t :=
  rename_id_of_scopedBelow (fun i hi => by simp [shiftRen, hi]) hsc

private theorem wfTele_weaken_closed_aux (Γ : Ctx) {Δ : Ctx}
    (hΔ_sc : ∀ {i : Nat} {B : Term}, lookupCtx Δ i = some B → scopedBelow (Δ.length - 1 - i) B = true) :
    {T : Tele} → WfTele Δ T → WfTele (Δ ++ Γ) T
  | .nil, _ => trivial
  | .cons _ _ ty rest, ⟨⟨l, hty⟩, hrest⟩ => by
      have hsc_ty : scopedBelow Δ.length ty = true := hasQTypeM_scopedBelow hty
      have hsh_ctx : shiftCtx Δ = Δ := by
        clear hty hrest hsc_ty
        induction Δ with
        | nil => rfl
        | cons X Δ' ihΔ =>
          have hX : scopedBelow Δ'.length X = true := by
            simpa using hΔ_sc (i := 0) (B := X) rfl
          have hΔ' : ∀ {i : Nat} {B : Term}, lookupCtx Δ' i = some B →
              scopedBelow (Δ'.length - 1 - i) B = true := fun {i B} hlk => by
            have h := hΔ_sc (i := i + 1) (B := B) hlk
            simpa [List.length_cons, Nat.sub_sub, Nat.add_comm] using h
          simp [shiftCtx, shiftAt_eq_of_scopedBelow hX, ihΔ hΔ']
      have hty' : HasZeroType (Δ ++ Γ) ty (.univ l) := by
        induction Γ with
        | nil => simpa using hty
        | cons W Γ' ih =>
          have hwk := hasQTypeM_weaken_aux ih Δ Γ' (zeroVec Δ.length) (zeroVec Γ'.length) W rfl
            (by simp [zeroVec_append]) (zeroVec_length _)
          rw [hsh_ctx, shiftAt_eq_of_scopedBelow hsc_ty] at hwk
          simpa [HasZeroType, zeroVec_append, zeroVec, shiftAt, rename] using hwk
      have hΔ_cons : ∀ {i : Nat} {B : Term}, lookupCtx (ty :: Δ) i = some B →
          scopedBelow ((ty :: Δ).length - 1 - i) B = true := by
        intro i B hlk
        cases i with
        | zero => cases hlk; simpa using hsc_ty
        | succ j =>
          have h := hΔ_sc hlk
          simpa [List.length_cons, Nat.sub_sub, Nat.add_comm] using h
      exact ⟨⟨l, hty'⟩, wfTele_weaken_closed_aux Γ hΔ_cons hrest⟩

/-- Any closed well-formed telescope `WfTele [] T` weakens cleanly to any ambient context `Γ`. -/
theorem wfTele_weaken_closed (Γ : Ctx) {T : Tele} (hT : WfTele [] T) : WfTele Γ T :=
  wfTele_weaken_closed_aux Γ (fun {i} {B} h => by cases i <;> cases h) hT

private theorem psubst_id_of_scopedBelow {k : Nat} {σ : Nat → Term} {t : Term}
    (hσ : ∀ i, i < k → σ i = .var i) (hsc : scopedBelow k t = true) :
    psubst σ t = t := by
  induction t generalizing k σ with
  | var i => exact hσ i (of_decide_eq_true hsc)
  | _ =>
    have hlift : ∀ {m : Nat} {τ : Nat → Term}, (∀ i, i < m → τ i = .var i) →
        ∀ i, i < m + 1 → liftSub τ i = .var i := by
      intro m τ hτ i hi
      cases i with
      | zero => rfl
      | succ j => simp [liftSub, hτ j (Nat.lt_of_succ_lt_succ hi), rename]
    simp only [psubst, scopedBelow, Bool.and_eq_true] at hsc ⊢
    try (repeat (cases ‹_ ∧ _›))
    try (congr 1 <;> solve_by_elim [hlift])

private theorem substAt_eq_of_scopedBelow {k d : Nat} {a t : Term}
    (hkd : k ≤ d) (hsc : scopedBelow k t = true) :
    substAt d a t = t :=
  psubst_id_of_scopedBelow (fun i hi => by
    have hlt : i < d := Nat.lt_of_lt_of_le hi hkd
    simp [substAtSub, hlt]) hsc

private theorem substTeleAt_of_wfTele {Δ : Ctx} {d : Nat} {a : Term}
    (hd : Δ.length ≤ d) :
    {T : Tele} → WfTele Δ T → substTeleAt d a T = T
  | .nil, _ => rfl
  | .cons lbl q ty rest, ⟨⟨_, hty⟩, hrest⟩ => by
      simp only [substTeleAt,
        substAt_eq_of_scopedBelow hd (hasQTypeM_scopedBelow hty),
        substTeleAt_of_wfTele (Δ := ty :: Δ) (Nat.succ_le_succ hd) hrest]

/-- Substituting any ambient term at any depth `d` leaves a closed well-formed telescope unchanged. -/
theorem substTeleAt_closed {T : Tele} (d : Nat) (a : Term) (hT : WfTele [] T) :
    substTeleAt d a T = T :=
  substTeleAt_of_wfTele (Nat.zero_le d) hT

end DisplayedSelf.Mixin.Telescope
