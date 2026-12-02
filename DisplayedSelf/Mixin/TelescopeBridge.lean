/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Mixin.Telescope
import DisplayedSelf.Mixin.OpenSuite
import DisplayedSelf.Core.Checker

/-!
# Meta-to-Object Commuting Square Bridge (`DisplayedSelf.Mixin.TelescopeBridge`)

Unifies the meta-level dependent telescope calculus (`DisplayedSelf.Mixin.Telescope`:
`Tele`, `ObjVal`, `MixinLayer`, `applyMixin`, `ObjVal.toPair`, `EnvAgreeOnCones`) with
first-class object-level mixin functions inside `DisplayedSelf.Core.Term` (`T.toSigma ⊸ T.toSigma`):

1. **`compileMixinTerm (T : Tele) (M : MixinLayer) : Term`**:
   Compiles any pure-override `MixinLayer` into an explicit first-class `Core.Term` function
   `T.toSigma ⊸ T.toSigma` by unpacking the graded `Σ`-tuple via nested `letPair`s + `unitElim`,
   forwarding untouched fields (including `1`-graded linear state and `0`-graded proof fields)
   directly as variables, and recomputing overridden fields against the rebuilt prefix environment.
2. **General Commuting Square Theorem (`reify_applyMixin_commutes_steps`)**:
   Whenever every untouched field's transitive value cone is disjoint from `M.overrides`
   (the exact condition for a syntactic `MixinLayer` to factor through a first-class value-level
   function, discharged via `Telescope.EnvAgreeOnCones` & `instEnv_eq_of_coneOfTerm_disjoint`),
   applying `compileMixinTerm T M` to `ObjVal.toPair T obj` β-reduces directly to
   `ObjVal.toPair T (applyMixin obj M)`:
   ```
     obj ─────────── applyMixin (-, M) ───────────► applyMixin obj M
      │                                                    │
    toPair                                               toPair
      │                                                    │
      ▼                                                    ▼
     toPair obj ── app (compileMixinTerm T M) ──►* toPair (applyMixin obj M)
   ```
3. **Certified Concrete Instance on `ledgerTele` (`ledger_commuting_square`)**:
   Compiles the hook+methods override layer `overrideGenAndMethodsMixin` on the 7-field
   `ledgerTele`, certifies `HasQType [] [] (compileMixinTerm ledgerTele overrideGenAndMethodsMixin)
   (.pi .one ledgerTele.toSigma ledgerTele.toSigma)` (passing `State`, `init`, `flag`, `inv`,
   and `init_ok` straight through untouched without re-proving `init_ok`!), and instantiates
   the commuting square on `baseLedger`, recovering `ObjVal.toPair ledgerTele (applyMixin baseLedger overrideGenHookMixin)`.
-/

namespace DisplayedSelf.Mixin.TelescopeBridge

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.Checker
open DisplayedSelf.Mixin.Telescope
open DisplayedSelf.Mixin.OpenSuite

/-! ## 1. Compiling Pure-Override `MixinLayer`s into First-Class `Core.Term` Functions -/

/-- Rebuilds a graded `Σ`-tuple matching `T` from unpacked original field variables `oldVars`
(ordered matching `T`, head-first) and already-rebuilt prefix environment `newEnv` (newest-first).
Untouched fields forward `oldVar` directly; overridden fields evaluate `instEnv newEnv ov.body`. -/
def compileRebuild (ovs : List FieldEntry) (newEnv : List Term) : Tele → List Term → Term
  | .nil, _ => .star
  | .cons lbl q ty rest, oldVar :: restVars =>
      let v' := match findOverride ovs lbl with
        | some ov => instEnv newEnv ov.body
        | none    => oldVar
      .pair q (instEnv newEnv ty) (psubst (liftSub (envSub newEnv)) rest.toSigma)
        v' (compileRebuild ovs (v' :: newEnv) rest restVars)
  | .cons _ _ _ _, [] => .star

/-- Unpacks the input `T.toSigma` (currently at `.var 0`) via `T.length` nested `letPair`s +
`unitElim`, collecting unpacked field variable indices (newest-first in `accOld`), then
emits `compileRebuild ovs [] Torig accOld.reverse`. -/
def compileUnpack (Torig : Tele) (ovs : List FieldEntry) (depth : Nat)
    (accOld : List Term) : Tele → Term
  | .nil =>
      .unitElim (rename (· + (depth + 1)) Torig.toSigma) (.var 0)
        (compileRebuild ovs [] Torig accOld.reverse)
  | .cons _ q _ rest =>
      let shiftedOld := accOld.map (rename (· + 2))
      .letPair q .one (rename (· + (depth + 1)) Torig.toSigma) (.var 0)
        (compileUnpack Torig ovs (depth + 2) (.var 1 :: shiftedOld) rest)

/-- Compiles a pure-override `MixinLayer` `M` on telescope `T` into a first-class
`Core.Term` function `T.toSigma ⊸ T.toSigma`. -/
def compileMixinTerm (T : Tele) (M : MixinLayer) : Term :=
  .lam .one T.toSigma (compileUnpack T M.overrides 1 [] T)

/-! ## 2. Scoping & Substitution Invariants for `compileRebuild` and `compileUnpack` -/

/-- Scoping invariant on a telescope and override table: at depth `k`, each field type `ty` and
any override body for that field are scoped strictly below `k`. -/
def TeleOvsScoped (ovs : List FieldEntry) (k : Nat) : Tele → Prop
  | .nil => True
  | .cons lbl _ ty rest =>
      scopedBelow k ty = true ∧
      (∀ ov, findOverride ovs lbl = some ov → scopedBelow k ov.body = true) ∧
      TeleOvsScoped ovs (k + 1) rest

/-- Cone-closedness predicate: every field of `T` NOT explicitly overridden by `ovs` has its
transitive value cone disjoint from `ovs` (so its original evaluated value equals its
re-instantiated value in the overridden environment). -/
def ConeClosedOverrides (ovs : List FieldEntry) (cones : List (List String)) : Tele → ObjVal → Prop
  | .nil, [] => True
  | .cons lbl _ _ rest, e :: es =>
      let valCone := lbl :: coneOfTerm cones 0 e.body
      (findOverride ovs lbl = none → ∀ l ∈ coneOfTerm cones 0 e.body, findOverride ovs l = none) ∧
      ConeClosedOverrides ovs (valCone :: cones) rest es
  | _, _ => False

private theorem tele_toSigma_scopedBelow {ovs : List FieldEntry} {k : Nat} :
    {T : Tele} → TeleOvsScoped ovs k T → scopedBelow k T.toSigma = true
  | .nil, _ => rfl
  | .cons _ _ _ _, ⟨hty, _, hrest⟩ => by
      simp [Tele.toSigma, scopedBelow, hty, tele_toSigma_scopedBelow hrest]

private theorem envSub_map (f : Term → Term) :
    (env : List Term) → (i : Nat) → i < env.length →
    envSub (env.map f) i = f (envSub env i)
  | [], _, hi => nomatch hi
  | _ :: _, 0, _ => rfl
  | _ :: vs, i + 1, hi => envSub_map f vs i (Nat.lt_of_succ_lt_succ hi)

private theorem psubst_instEnv_scoped {θ : Nat → Term} {env : List Term} {t : Term}
    (hsc : scopedBelow env.length t = true) :
    psubst θ (instEnv env t) = instEnv (env.map (psubst θ)) t := by
  simp only [instEnv, psubst_psubst]
  refine psubst_agree_of_freeIn t fun i hfree => ?_
  exact (envSub_map (psubst θ) env i (lt_of_freeIn_of_scopedBelow hsc hfree)).symm

private theorem psubst_lift_instEnv_scoped {θ : Nat → Term} {env : List Term} {t : Term}
    (hsc : scopedBelow (env.length + 1) t = true) :
    psubst (liftSub θ) (psubst (liftSub (envSub env)) t) =
      psubst (liftSub (envSub (env.map (psubst θ)))) t := by
  rw [psubst_psubst]
  refine psubst_agree_of_freeIn t fun i hfree => ?_
  have hi : i < env.length + 1 := lt_of_freeIn_of_scopedBelow hsc hfree
  cases i with
  | zero => rfl
  | succ j =>
      have hj : j < env.length := Nat.lt_of_succ_lt_succ hi
      simp only [liftSub]
      rw [psubst_rename, envSub_map (psubst θ) env j hj]
      have hcomp : (fun k => liftSub θ (k + 1)) = fun k => rename (· + 1) (θ k) := rfl
      rw [hcomp, ← rename_psubst]

private theorem psubst_compileRebuild (θ : Nat → Term) (ovs : List FieldEntry) :
    (T : Tele) → (newEnv oldVars : List Term) →
    TeleOvsScoped ovs newEnv.length T →
    psubst θ (compileRebuild ovs newEnv T oldVars) =
      compileRebuild ovs (newEnv.map (psubst θ)) T (oldVars.map (psubst θ))
  | .nil, _, _, _ => by simp [compileRebuild, psubst]
  | .cons _ _ _ _, _, [], _ => by simp [compileRebuild, psubst]
  | .cons lbl q ty rest, newEnv, oldVar :: restVars, ⟨hty, hov, hrest⟩ => by
      simp only [compileRebuild, List.map_cons, psubst]
      have hty_eq : psubst θ (instEnv newEnv ty) = instEnv (newEnv.map (psubst θ)) ty :=
        psubst_instEnv_scoped hty
      have hsig_sc : scopedBelow (newEnv.length + 1) rest.toSigma = true :=
        tele_toSigma_scopedBelow hrest
      have hsig_eq : psubst (liftSub θ) (psubst (liftSub (envSub newEnv)) rest.toSigma) =
          psubst (liftSub (envSub (newEnv.map (psubst θ)))) rest.toSigma :=
        psubst_lift_instEnv_scoped hsig_sc
      cases hfind : findOverride ovs lbl with
      | none =>
          simp only [hty_eq, hsig_eq]
          congr 1
          exact psubst_compileRebuild θ ovs rest (oldVar :: newEnv) restVars hrest
      | some ov =>
          have hv_eq : psubst θ (instEnv newEnv ov.body) = instEnv (newEnv.map (psubst θ)) ov.body :=
            psubst_instEnv_scoped (hov ov hfind)
          simp only [hty_eq, hsig_eq, hv_eq]
          congr 1
          have ih := psubst_compileRebuild θ ovs rest (instEnv newEnv ov.body :: newEnv) restVars hrest
          simpa [List.map_cons, hv_eq] using ih

private theorem subst2_psubst_lift2 (v₁ v₂ : Term) (θ : Nat → Term) (t : Term) :
    subst2 v₁ v₂ (psubst (liftSub (liftSub θ)) t) =
      psubst (consSub v₂ (consSub v₁ θ)) t := by
  simp only [subst2, psubst_psubst]
  refine psubst_ext t fun i => ?_
  cases i with
  | zero => rfl
  | succ j =>
      cases j with
      | zero => rfl
      | succ k =>
          simp only [liftSub, rename_rename, psubst_rename]
          have hcomp : (fun m => consSub v₂ (consSub v₁ varSub) (m + 1 + 1)) = varSub := by
            funext m; rfl
          rw [hcomp, psubst_varSub]
          rfl

private theorem psubst_cons2_rename2 (v₁ v₂ : Term) (θ : Nat → Term) (u : Term) :
    psubst (consSub v₂ (consSub v₁ θ)) (rename (· + 2) u) = psubst θ u := by
  rw [psubst_rename]
  exact psubst_ext u (fun _ => rfl)

/-- List of evaluated field values `[v_0, v_1, ..., v_{n-1}]` for `obj` under `env`. -/
private def evalFieldVals (env : List Term) : Tele → ObjVal → List Term
  | .cons _ _ _ rest, e :: es =>
      let v := instEnv env e.body
      v :: evalFieldVals (v :: env) rest es
  | _, _ => []

private theorem unpack_steps_to_rebuild (Torig : Tele) (ovs : List FieldEntry)
    (hTorig : TeleOvsScoped ovs 0 Torig) :
    (Trest : Tele) → (objRest : ObjVal) → (env₁ accVals accOld : List Term) →
    (depth : Nat) → (θ : Nat → Term) →
    objRest.length = Trest.length →
    θ 0 = ObjVal.toPairAux env₁ Trest objRest →
    accOld.map (psubst θ) = accVals →
    Steps (psubst θ (compileUnpack Torig ovs depth accOld Trest))
      (compileRebuild ovs [] Torig (accVals.reverse ++ evalFieldVals env₁ Trest objRest)) ∧
    Conv (psubst θ (compileUnpack Torig ovs depth accOld Trest))
      (compileRebuild ovs [] Torig (accVals.reverse ++ evalFieldVals env₁ Trest objRest))
  | .nil, [], env₁, accVals, accOld, depth, θ, _, h0, hacc => by
      simp only [compileUnpack, psubst, evalFieldVals, List.append_nil, h0, ObjVal.toPairAux]
      have hreb : psubst θ (compileRebuild ovs [] Torig accOld.reverse) =
          compileRebuild ovs [] Torig accVals.reverse := by
        rw [psubst_compileRebuild θ ovs Torig [] accOld.reverse hTorig,
          List.map_nil, List.map_reverse, hacc]
      have hstep : Step (.unitElim (psubst (liftSub θ) (rename (· + (depth + 1)) Torig.toSigma))
            .star (psubst θ (compileRebuild ovs [] Torig accOld.reverse)))
          (compileRebuild ovs [] Torig accVals.reverse) := by
        rw [← hreb]
        exact Step.unitElimBeta
      have hpar : ParRed (.unitElim (psubst (liftSub θ) (rename (· + (depth + 1)) Torig.toSigma))
            .star (psubst θ (compileRebuild ovs [] Torig accOld.reverse)))
          (compileRebuild ovs [] Torig accVals.reverse) := by
        rw [← hreb]
        exact ParRed.unitElimBeta (.refl _)
      exact ⟨Steps.step hstep (.refl _), Conv.par hpar⟩
  | .nil, _ :: _, _, _, _, _, _, hlen, _, _ => nomatch hlen
  | .cons _ _ _ _, [], _, _, _, _, _, hlen, _, _ => nomatch hlen
  | .cons lbl q ty rest, e :: es, env₁, accVals, accOld, depth, θ, hlen, h0, hacc => by
      simp only [compileUnpack, psubst, h0, ObjVal.toPairAux, evalFieldVals]
      let v := instEnv env₁ e.body
      let tailPair := ObjVal.toPairAux (v :: env₁) rest es
      let θ' := consSub tailPair (consSub v θ)
      have hstep : Step
          (.letPair q .one (psubst (liftSub θ) (rename (· + (depth + 1)) Torig.toSigma))
            (.pair q (instEnv env₁ ty) (psubst (liftSub (envSub env₁)) rest.toSigma) v tailPair)
            (psubst (liftSub (liftSub θ))
              (compileUnpack Torig ovs (depth + 2) (.var 1 :: accOld.map (rename (· + 2))) rest)))
          (psubst θ' (compileUnpack Torig ovs (depth + 2) (.var 1 :: accOld.map (rename (· + 2))) rest)) := by
        have hb := Step.letPairBeta (q := q) (r := .one)
          (C := psubst (liftSub θ) (rename (· + (depth + 1)) Torig.toSigma))
          (A := instEnv env₁ ty) (B := psubst (liftSub (envSub env₁)) rest.toSigma)
          (a := v) (b := tailPair)
          (body := psubst (liftSub (liftSub θ))
            (compileUnpack Torig ovs (depth + 2) (.var 1 :: accOld.map (rename (· + 2))) rest))
        rwa [subst2_psubst_lift2] at hb
      have hpar : ParRed
          (.letPair q .one (psubst (liftSub θ) (rename (· + (depth + 1)) Torig.toSigma))
            (.pair q (instEnv env₁ ty) (psubst (liftSub (envSub env₁)) rest.toSigma) v tailPair)
            (psubst (liftSub (liftSub θ))
              (compileUnpack Torig ovs (depth + 2) (.var 1 :: accOld.map (rename (· + 2))) rest)))
          (psubst θ' (compileUnpack Torig ovs (depth + 2) (.var 1 :: accOld.map (rename (· + 2))) rest)) := by
        have hb := ParRed.letPairBeta (q := q) (r := .one)
          (C := psubst (liftSub θ) (rename (· + (depth + 1)) Torig.toSigma))
          (A := instEnv env₁ ty) (B := psubst (liftSub (envSub env₁)) rest.toSigma)
          (.refl v) (.refl tailPair)
          (.refl (psubst (liftSub (liftSub θ))
            (compileUnpack Torig ovs (depth + 2) (.var 1 :: accOld.map (rename (· + 2))) rest)))
        rwa [subst2_psubst_lift2] at hb
      have hacc' : (.var 1 :: accOld.map (rename (· + 2))).map (psubst θ') = v :: accVals := by
        simp only [List.map_cons, List.map_map]
        have hhd : psubst θ' (.var 1) = v := rfl
        have htl : List.map (psubst θ' ∘ rename (· + 2)) accOld = accVals := by
          rw [← hacc]
          refine List.map_congr_left fun u _ => ?_
          exact psubst_cons2_rename2 v tailPair θ u
        rw [hhd, htl]
      have hrest := unpack_steps_to_rebuild Torig ovs hTorig rest es (v :: env₁) (v :: accVals)
        (.var 1 :: accOld.map (rename (· + 2))) (depth + 2) θ' (Nat.succ.inj hlen) rfl hacc'
      have happ : (v :: accVals).reverse ++ evalFieldVals (v :: env₁) rest es =
          accVals.reverse ++ v :: evalFieldVals (v :: env₁) rest es := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ] at hrest
      exact ⟨Steps.step hstep hrest.1, (Conv.par hpar).trans hrest.2⟩

private theorem envAgree_len1 {ovs : List FieldEntry} {cones : List (List String)}
    {env₁ env₂ : List Term} (h : EnvAgreeOnCones ovs cones env₁ env₂) :
    env₁.length = cones.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem compileRebuild_eq_toPairAux {ovs : List FieldEntry} {cones : List (List String)}
    {env₁ env₂ : List Term} :
    {T : Tele} → {obj : ObjVal} →
    EnvAgreeOnCones ovs cones env₁ env₂ →
    WellTypedObjAux env₁ T obj →
    ConeClosedOverrides ovs cones T obj →
    compileRebuild ovs env₂ T (evalFieldVals env₁ T obj) =
      ObjVal.toPairAux env₂ T (applyOverrides ovs obj)
  | .nil, [], _, _, _ => rfl
  | .nil, _ :: _, _, hwt, _ => False.elim hwt
  | .cons _ _ _ _, [], _, hwt, _ => False.elim hwt
  | .cons lbl q ty rest, e :: es, hagree, ⟨hlbl, hsc_b, _, _, htail⟩, ⟨hclosed, hclosed_rest⟩ => by
      simp only [evalFieldVals, compileRebuild, applyOverrides, ObjVal.toPairAux, applyOverrideOne]
      have hsc_b' : scopedBelow cones.length e.body = true := envAgree_len1 hagree ▸ hsc_b
      have hstep_ag : EnvAgreeOnCones ovs ((lbl :: coneOfTerm cones 0 e.body) :: cones)
          (instEnv env₁ e.body :: env₁) (instEnv env₂ (applyOverrideOne ovs e).body :: env₂) := by
        refine EnvAgreeOnCones.cons (fun hno => ?_) hagree
        have he : applyOverrideOne ovs e = e := by
          simp [applyOverrideOne, hlbl ▸ hno lbl (.head _)]
        exact he.symm ▸ instEnv_eq_of_coneOfTerm_disjoint hagree hsc_b'
          (fun l hl => hno l (.tail _ hl))
      cases hfind : findOverride ovs lbl with
      | none =>
          have hveq : instEnv env₁ e.body = instEnv env₂ e.body :=
            instEnv_eq_of_coneOfTerm_disjoint hagree hsc_b' (hclosed hfind)
          have hfind_e : findOverride ovs e.label = none := hlbl ▸ hfind
          simp only [hfind_e]
          have ih := compileRebuild_eq_toPairAux hstep_ag htail hclosed_rest
          simp only [applyOverrideOne, hfind_e] at ih
          have htail_eq : compileRebuild ovs (instEnv env₁ e.body :: env₂) rest
              (evalFieldVals (instEnv env₁ e.body :: env₁) rest es) =
              ObjVal.toPairAux (instEnv env₂ e.body :: env₂) rest (applyOverrides ovs es) := by
            have h1 : compileRebuild ovs (instEnv env₁ e.body :: env₂) rest
                (evalFieldVals (instEnv env₁ e.body :: env₁) rest es) =
                compileRebuild ovs (instEnv env₂ e.body :: env₂) rest
                  (evalFieldVals (instEnv env₁ e.body :: env₁) rest es) := by
              rw [hveq]
            exact h1.trans ih
          exact congr (congrArg (Term.pair q (instEnv env₂ ty) (psubst (liftSub (envSub env₂)) rest.toSigma)) hveq) htail_eq
      | some ov =>
          have hfind_e : findOverride ovs e.label = some ov := hlbl ▸ hfind
          simp only [hfind_e]
          have ih := compileRebuild_eq_toPairAux hstep_ag htail hclosed_rest
          simp only [applyOverrideOne, hfind_e] at ih
          exact congrArg (Term.pair q (instEnv env₂ ty) (psubst (liftSub (envSub env₂)) rest.toSigma)
            (instEnv env₂ ov.body)) ih

/-- **General Meta-to-Object Commuting Square Theorem (`reify_applyMixin_commutes_steps`)**:
For ANY telescope `T`, ANY well-typed object `obj : WellTypedObj T obj`, and ANY pure-override
`MixinLayer` `M` whose overrides are scoped and cone-closed on `T`/`obj`, applying the compiled
first-class function `compileMixinTerm T M : T.toSigma ⊸ T.toSigma` to `ObjVal.toPair T obj`
β-reduces in `T.length + 2` steps directly to `ObjVal.toPair T (applyMixin obj M)`! -/
theorem reify_applyMixin_commutes_steps {T : Tele} {obj : ObjVal} {M : MixinLayer}
    (hextV : M.extensionValues = [])
    (hwt : WellTypedObj T obj)
    (hscoped : TeleOvsScoped M.overrides 0 T)
    (hclosed : ConeClosedOverrides M.overrides [] T obj) :
    Steps (.app .one (compileMixinTerm T M) (ObjVal.toPair T obj))
      (ObjVal.toPair T (applyMixin obj M)) ∧
    Conv (.app .one (compileMixinTerm T M) (ObjVal.toPair T obj))
      (ObjVal.toPair T (applyMixin obj M)) := by
  have hbeta : Step (.app .one (compileMixinTerm T M) (ObjVal.toPair T obj))
      (subst0 (ObjVal.toPair T obj) (compileUnpack T M.overrides 1 [] T)) := Step.appBeta
  have hpar : ParRed (.app .one (compileMixinTerm T M) (ObjVal.toPair T obj))
      (subst0 (ObjVal.toPair T obj) (compileUnpack T M.overrides 1 [] T)) :=
    ParRed.appBeta (.refl _) (.refl _)
  have hunpack := unpack_steps_to_rebuild T M.overrides hscoped T obj [] [] [] 1
    (consSub (ObjVal.toPair T obj) varSub) (wellTypedObjAux_length hwt.2.2) rfl rfl
  have hreb : compileRebuild M.overrides [] T (evalFieldVals [] T obj) =
      ObjVal.toPair T (applyMixin obj M) := by
    simp only [applyMixin, hextV, List.append_nil, ObjVal.toPair]
    exact compileRebuild_eq_toPairAux EnvAgreeOnCones.nil hwt.2.2 hclosed
  simp only [List.reverse_nil, List.nil_append] at hunpack
  rw [hreb] at hunpack
  exact ⟨Steps.step hbeta hunpack.1, (Conv.par hpar).trans hunpack.2⟩

/-- `Conv` corollary of the General Commuting Square Theorem. -/
theorem reify_applyMixin_commutes_conv {T : Tele} {obj : ObjVal} {M : MixinLayer}
    (hextV : M.extensionValues = [])
    (hwt : WellTypedObj T obj)
    (hscoped : TeleOvsScoped M.overrides 0 T)
    (hclosed : ConeClosedOverrides M.overrides [] T obj) :
    Conv (.app .one (compileMixinTerm T M) (ObjVal.toPair T obj))
      (ObjVal.toPair T (applyMixin obj M)) :=
  (reify_applyMixin_commutes_steps hextV hwt hscoped hclosed).2

/-! ## 3. Certified Concrete Instance on the 7-Field `ledgerTele` (`ledger_commuting_square`) -/

/-- Polymorphic open-recursive method-suite generator over an arbitrary abstract state type `st`:
`entry(s)` dispatches `s` linearly to late-bound `self.hook(s)`; `hook(s)` returns `ret s`. -/
def polyHookSuiteGen (st : Term) : Term :=
  let st1 := rename (· + 1) st; let st2 := rename (· + 2) st; let st4 := rename (· + 4) st
  .lam .omega (.comp (methodSuiteTy st))
    (.ret (.pair .omega (stateMethodTy st1) (stateMethodTy st2)
      (.lam .one st1
        (.bindComp .omega (.var 1)
          (.letPair .omega .omega (.comp st4) (.var 0) (.app .one (.var 0) (.var 3)))))
      (.lam .one st1 (.ret (.var 0)))))

/-- Cone-closed polymorphic override layer for the full 7-field `ledgerTele` overriding `"gen"`
with `polyHookSuiteGen (.var 4)` and updating `"methods"` to `closeSuite (methodSuiteTy (.var 5)) (.var 0)`.
Because it is parametric in the abstract `"State" :^0 U₀` field, it compiles into a first-class
function `ledgerTele.toSigma ⊸ ledgerTele.toSigma` that forwards `State`, `init :^1 State`,
`flag :^1 SelfTrueBool`, `inv`, AND the erased proof `init_ok :^0 inv init flag` untouched! -/
def overridePolyGenAndMethodsMixin : MixinLayer :=
  { overrides :=
      [ mkField "gen" (polyHookSuiteGen (.var 4))
      , mkField "methods" (closeSuite (methodSuiteTy (.var 5)) (.var 0))
      ] }

/-- The compiled first-class 7-field `ledgerTele` mixin function `ledgerTele.toSigma ⊸ ledgerTele.toSigma`. -/
def compiledLedgerPolyMixin : Term :=
  compileMixinTerm ledgerTele overridePolyGenAndMethodsMixin

/-- Typechecks `compiledLedgerPolyMixin : ledgerTele.toSigma ⊸ ledgerTele.toSigma` directly via
the verified QTT checker (`checkQType_sound`) — passing `State`, `init`, `flag`, `inv`, and
`init_ok` straight through untouched without ever re-proving `init_ok`! -/
theorem compiledLedgerPolyMixin_typed :
    HasQType [] [] compiledLedgerPolyMixin
      (.pi .one ledgerTele.toSigma (rename (· + 1) ledgerTele.toSigma)) :=
  checkQType_sound (fuel := 200) (convFuel := 20) rfl

private def coneClosedCheck (ovs : List FieldEntry) (cones : List (List String)) : Tele → ObjVal → Bool
  | .nil, [] => true
  | .cons lbl _ _ rest, e :: es =>
      let valCone := lbl :: coneOfTerm cones 0 e.body
      let okHere :=
        if (findOverride ovs lbl).isNone then
          (coneOfTerm cones 0 e.body).all (fun l => (findOverride ovs l).isNone)
        else true
      okHere && coneClosedCheck ovs (valCone :: cones) rest es
  | _, _ => false

private theorem all_eq_true_mem {α : Type} {p : α → Bool} :
    {xs : List α} → xs.all p = true → ∀ x ∈ xs, p x = true
  | [], _, _, hx => nomatch hx
  | a :: as, h, x, hx => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      cases hx with
      | head _ => exact h.1
      | tail _ hmem => exact all_eq_true_mem h.2 x hmem

private theorem eq_none_of_isNone {α : Type} : {o : Option α} → o.isNone = true → o = none
  | none, _ => rfl
  | some _, h => nomatch h

private theorem coneClosedCheck_sound {ovs : List FieldEntry} {cones : List (List String)} :
    {T : Tele} → {obj : ObjVal} → coneClosedCheck ovs cones T obj = true →
    ConeClosedOverrides ovs cones T obj
  | .nil, [], _ => trivial
  | .nil, _ :: _, h => nomatch h
  | .cons _ _ _ _, [], h => nomatch h
  | .cons lbl _ _ rest, e :: es, h => by
      simp only [coneClosedCheck, Bool.and_eq_true] at h
      refine ⟨fun hfind l hl => ?_, coneClosedCheck_sound h.2⟩
      have hall := h.1
      rw [hfind] at hall
      exact eq_none_of_isNone (all_eq_true_mem hall l hl)

/-- **Certified Commuting Square on the 7-Field `ledgerTele` / `baseLedger` (`ledger_commuting_square`)**:
1. `compiledLedgerPolyMixin` is a well-typed first-class `Core.Term` function
   `ledgerTele.toSigma ⊸ ledgerTele.toSigma`.
2. Applying `compiledLedgerPolyMixin` to `ObjVal.toPair ledgerTele baseLedger` β-reduces
   directly (`Steps` + `Conv`) to `ObjVal.toPair ledgerTele (applyMixin baseLedger overridePolyGenAndMethodsMixin)`! -/
theorem ledger_commuting_square :
    HasQType [] [] compiledLedgerPolyMixin
      (.pi .one ledgerTele.toSigma (rename (· + 1) ledgerTele.toSigma)) ∧
    Steps (.app .one compiledLedgerPolyMixin (ObjVal.toPair ledgerTele baseLedger))
      (ObjVal.toPair ledgerTele (applyMixin baseLedger overridePolyGenAndMethodsMixin)) ∧
    Conv (.app .one compiledLedgerPolyMixin (ObjVal.toPair ledgerTele baseLedger))
      (ObjVal.toPair ledgerTele (applyMixin baseLedger overridePolyGenAndMethodsMixin)) := by
  have hscoped : TeleOvsScoped overridePolyGenAndMethodsMixin.overrides 0 ledgerTele := by
    refine ⟨rfl, (fun _ h => nomatch h),
            rfl, (fun _ h => nomatch h),
            rfl, (fun _ h => nomatch h),
            rfl, (fun _ h => nomatch h),
            rfl, (fun _ h => nomatch h),
            rfl, (fun _ h => by cases h; rfl),
            rfl, (fun _ h => by cases h; rfl),
            trivial⟩
  have hclosed : ConeClosedOverrides overridePolyGenAndMethodsMixin.overrides [] ledgerTele baseLedger :=
    coneClosedCheck_sound rfl
  have hcomm := reify_applyMixin_commutes_steps (M := overridePolyGenAndMethodsMixin) rfl
    baseLedger_wellTyped hscoped hclosed
  exact ⟨compiledLedgerPolyMixin_typed, hcomm.1, hcomm.2⟩

end DisplayedSelf.Mixin.TelescopeBridge
