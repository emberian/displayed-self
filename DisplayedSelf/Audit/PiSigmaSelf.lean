/-
Copyright (c) 2026. All rights reserved.
-/

/-!
# `pi_sigma_self` Prototype & Specification Audit (`DisplayedSelf.Audit.PiSigmaSelf`)

Mechanized audit of Eduardo Rafael's `pi_sigma_self.ml` prototype
(gist `22b1082094e7bfcd09c605db41c79f34`; note `repros/pi_sigma_self.ml` prepends a 3-line
provenance header comment, shifting local line numbers by `+3` relative to the raw gist line
numbers cited below), `pi-sigma-self.md` specification (gist `1fc25bd5a03eb51d72ac8eb23e535c42`),
and the October 12, 2025 displayed pair rule note.

Key findings mechanized in this module:
1. `bootstrap_deadlock_checkNone_unconditional` (and corollary `bootstrap_deadlock_checkNone`):
   With `check` passing `self = None` (`pi_sigma_self.ml`, lines 343–345;
   `repros/repro_deadlock.ml`), checking `@(x) -> B` against `V_univ` fails with
   `missingSelf`, and *no* surface term—even using `T_with_self` (`term @ self`)—can
   ever elaborate a `CoreTerm.self` or synthesize/evaluate to a `V_self` value in
   `C_hole` or `ctx0` (or any `CtxNoSelf` context).
2. `false_inhabited_skolem`: Enabling the `check-with-any-self` skolem rule
   (`pi-sigma-self.md`, lines 60–62; `pi_sigma_self.ml` line 344 comment;
   `repros/repro_inconsistency.ml`) accepts
   `let loop : (@(_) -> False) = (@(x) => x.@) in loop.@`, inhabiting
   `False := ∀ (C : Type), C`.
3. `curry_paradox_lambda_guarded`: Even if every fixpoint `@(x) => body` is
   syntactically restricted to have a `λ`-abstraction (`SynTerm.lambda`) at its head
   (ruling out `@(x) => x.@`), the absence of strict positivity still permits inhabiting
   `False` via a closed `λ`-guarded Curry/Lawvere retraction package (`curryParadoxTerm`,
   `repros/repro_inconsistency.ml`), accepted by `inferSkolem` in finite fuel.
4. `displayed_unit_nbe_diverges_for_all_fuel`: The displayed-category `Unit` package
   `PkgTy = @(P) -> [Unit : Type, unit : Unit]`,
   `P : PkgTy = @(P) => [ @(u) -> (K : P.@.0 -> Type) -> K(P.@.1) -> K(u), @(_) => λK r => r ]`
   (`repros/repro_divergence.ml`) is accepted by `inferSkolem` at finite fuel
   (`displayed_unit_pkg_checks`), yet `Unit := P.@.0` evaluates to `.ok vUnit` for which NbE
   conversion `equal k id vUnit vUnit = .error .outOfFuel` for *every* fuel `k : Nat` and fresh
   counter `id : Nat` (`displayed_unit_equal_diverges`, with `.outOfFuel` strictly disjoint from
   `.unboundCoreVar`), causing typechecking of `(x : Unit) => x : (x : Unit) -> Unit` to return
   `.error .outOfFuel` for *every* `k : Nat` (`displayed_unit_id_never_checks`).
5. `oct12_pair_rule_breaks_self_invariant`, `oct12_pair_rule_accepts_illTyped_subSelf`, and
   `oct12_closed_surface_accepted`:
   Under the October 12 displayed pair rule (`pi_sigma_self.ml`, lines 370–382;
   `repros/repro_oct12_pair.ml`), checking `[true, N]` against `[b : Bool, Fiber b]` with
   neutral pair self `p : [b : Bool, Fiber b]` passes sub-self `p.1` (of actual type
   `Fiber(p.0)`) against expected type `Fiber(true)`, accepting `[true, @(u) -> Type]` even
   from closed surface syntax in `ctx0` although `Fiber(p.0)` clashes (`.ok false`) with
   `Fiber(true) = Type`.
-/

namespace DisplayedSelf.Audit.PiSigmaSelf

/-! ### Surface Syntax (`Syntax.term`, `pi_sigma_self.ml` lines 1–22) -/

/-- Surface syntax of `pi_sigma_self.ml` (lines 4–21). -/
inductive SynTerm where
  | var (name : String)
  | let_ (name : String) (arg body : SynTerm)
  | annot (term annot : SynTerm)
  | withSelf (term self : SynTerm)
  | forall_ (name : String) (param body : SynTerm)
  | apply (funct arg : SynTerm)
  | lambda (name : String) (body : SynTerm)
  | exists_ (name : String) (fst snd : SynTerm)
  | fst (pair : SynTerm)
  | snd (pair : SynTerm)
  | pair (fst snd : SynTerm)
  | self (name : String) (body : SynTerm)
  | unfold (fix : SynTerm)
  | fix (name : String) (body : SynTerm)
  deriving Repr, DecidableEq

/-! ### Core Syntax, Semantic Domain, Evaluator, and NbE Conversion (`Core`, lines 24–223) -/

/-- Unique core variable (`Core.Var.t`, lines 25–49). -/
structure CoreVar where
  id : Nat
  name : Option String
  deriving Repr, DecidableEq

def CoreVar.equal (a b : CoreVar) : Bool :=
  a.id == b.id

def CoreVar.isName (v : CoreVar) (target : String) : Bool :=
  match v.name with
  | some vn => decide (vn = target)
  | none => false

/-- Elaborated core syntax (`Core.term`, lines 51–65). -/
inductive CoreTerm where
  | univ
  | var (v : CoreVar)
  | let_ (v : CoreVar) (arg body : CoreTerm)
  | forall_ (v : CoreVar) (param body : CoreTerm)
  | apply (funct arg : CoreTerm)
  | lambda (v : CoreVar) (body : CoreTerm)
  | exists_ (v : CoreVar) (fst snd : CoreTerm)
  | fst (pair : CoreTerm)
  | snd (pair : CoreTerm)
  | pair (fst snd : CoreTerm)
  | self (v : CoreVar) (body : CoreTerm)
  | unfold (fix : CoreTerm)
  | fix (v : CoreVar) (body : CoreTerm)
  deriving Repr, DecidableEq

mutual
  /-- NbE semantic values (`Core.value`, lines 66–79). -/
  inductive Value where
    | univ
    | var (v : CoreVar)
    | forall_ (param : Value) (body : Closure)
    | apply (funct arg : Value)
    | lambda (body : Closure)
    | exists_ (fst : Value) (snd : Closure)
    | fst (pair : Value)
    | snd (pair : Value)
    | pair (fst snd : Value)
    | self (body : Closure)
    | unfold (fix : Value)
    | fix (body : Closure)
    deriving Repr

  /-- Evaluation environment (`Core.env`, lines 80–85). -/
  inductive Env where
    | hole
    | let_ (v : CoreVar) (arg : Value) (rest : Env)
    deriving Repr

  /-- Semantic closure (`Core.closure`, lines 86–89). -/
  inductive Closure where
    | mk (env : Env) (v : CoreVar) (term : CoreTerm)
    deriving Repr
end

/-- Environment lookup (`Core.lookup`, lines 90–95). -/
def lookupEnv : Env → CoreVar → Option Value
  | .hole, _ => none
  | .let_ ev arg rest, v =>
      if CoreVar.equal ev v then some arg else lookupEnv rest v

/-- Errors raised by `Core.lookup`, `Core.split_*`, `Core.equal`, `Typer`, or fuel exhaustion.
`unboundCoreVar` (`Core.lookup`, line 95) is distinct from `outOfFuel`, so fuel-exhaustion
results rule out unbound core variables in their type signatures. -/
inductive TyError where
  | outOfFuel
  | unboundCoreVar (v : CoreVar)
  | missingSelf
  | lookupUnknown (name : String)
  | cannotInfer
  | expectedUniv
  | expectedForall
  | expectedExists
  | expectedSelf
  | equalClash
  deriving Repr, DecidableEq

/-- Semantic first projection (`Core.eval_fst`, lines 144–145). -/
def evalFst : Value → Value
  | .pair fst _ => fst
  | pair => .fst pair

/-- Semantic second projection (`Core.eval_snd`, lines 147–148). -/
def evalSnd : Value → Value
  | .pair _ snd => snd
  | pair => .snd pair

/-- Fuel-indexed evaluator (`Core.eval`, lines 96–157), structurally recursive
on `fuel` and distinguishing `outOfFuel` (`fuel = 0`) from `unboundCoreVar`. -/
def eval : Nat → Env → CoreTerm → Except TyError Value
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, env, term =>
      match term with
      | .univ => .ok .univ
      | .var v =>
          match lookupEnv env v with
          | some val => .ok val
          | none => .error (.unboundCoreVar v)
      | .let_ v arg body => do
          let vArg ← eval fuel env arg
          eval fuel (.let_ v vArg env) body
      | .forall_ v param body => do
          let vParam ← eval fuel env param
          pure (.forall_ vParam (.mk env v body))
      | .apply funct arg => do
          let vFunct ← eval fuel env funct
          let vArg ← eval fuel env arg
          match vFunct with
          | .lambda (.mk cenv cv cterm) => eval fuel (.let_ cv vArg cenv) cterm
          | other => pure (.apply other vArg)
      | .lambda v body =>
          .ok (.lambda (.mk env v body))
      | .exists_ v fst snd => do
          let vFst ← eval fuel env fst
          pure (.exists_ vFst (.mk env v snd))
      | .fst pair => do
          let vPair ← eval fuel env pair
          pure (evalFst vPair)
      | .snd pair => do
          let vPair ← eval fuel env pair
          pure (evalSnd vPair)
      | .pair fst snd => do
          let vFst ← eval fuel env fst
          let vSnd ← eval fuel env snd
          pure (.pair vFst vSnd)
      | .self v body =>
          .ok (.self (.mk env v body))
      | .unfold fix => do
          let vFix ← eval fuel env fix
          match vFix with
          | .fix (.mk cenv cv cterm) => eval fuel (.let_ cv vFix cenv) cterm
          | other => pure (.unfold other)
      | .fix v body =>
          .ok (.fix (.mk env v body))

/-- Evaluate a closure at a semantic argument (`Core.eval_with_arg`, lines 153–156). -/
def evalWithArg (fuel : Nat) : Closure → Value → Except TyError Value
  | .mk env v term, arg => eval fuel (.let_ v arg env) term

/-- Semantic application (`Core.eval_apply`, lines 139–142). -/
def evalApply (fuel : Nat) (funct arg : Value) : Except TyError Value :=
  match funct with
  | .lambda clos => evalWithArg fuel clos arg
  | other => .ok (.apply other arg)

/-- Semantic fixpoint unfolding (`Core.eval_unfold`, lines 150–151). -/
def evalUnfold (fuel : Nat) (fix : Value) : Except TyError Value :=
  match fix with
  | .fix clos => evalWithArg fuel clos fix
  | other => .ok (.unfold other)

/-- State-threading NbE conversion checker (`Core.equal` and `Core.equal_closure`,
lines 158–203), threading the fresh variable counter `nextId` and propagating `TyError`. -/
def equalState : Nat → Nat → Value → Value → Except TyError (Bool × Nat)
  | 0, _, _, _ => .error .outOfFuel
  | fuel + 1, nextId, received, expected =>
      let checkClos (rClos eClos : Closure) (id0 : Nat) : Except TyError (Bool × Nat) := do
        let arg := Value.var { id := id0, name := none }
        let vr ← evalWithArg fuel rClos arg
        let ve ← evalWithArg fuel eClos arg
        equalState fuel (id0 + 1) vr ve
      match received, expected with
      | .univ, .univ => .ok (true, nextId)
      | .var rv, .var ev => .ok (CoreVar.equal rv ev, nextId)
      | .forall_ rp rb, .forall_ ep eb => do
          let (eqP, id1) ← equalState fuel nextId rp ep
          if eqP then checkClos rb eb id1 else pure (false, id1)
      | .apply rf ra, .apply ef ea => do
          let (eqF, id1) ← equalState fuel nextId rf ef
          if eqF then equalState fuel id1 ra ea else pure (false, id1)
      | .lambda rb, .lambda eb =>
          checkClos rb eb nextId
      | .exists_ rf rs, .exists_ ef es => do
          let (eqF, id1) ← equalState fuel nextId rf ef
          if eqF then checkClos rs es id1 else pure (false, id1)
      | .fst rp, .fst ep =>
          equalState fuel nextId rp ep
      | .snd rp, .snd ep =>
          equalState fuel nextId rp ep
      | .pair rf rs, .pair ef es => do
          let (eqF, id1) ← equalState fuel nextId rf ef
          if eqF then equalState fuel id1 rs es else pure (false, id1)
      | .self rb, .self eb =>
          checkClos rb eb nextId
      | .unfold rf, .unfold ef =>
          equalState fuel nextId rf ef
      | .fix rb, .fix eb =>
          checkClos rb eb nextId
      | _, _ =>
          .ok (false, nextId)

/-- Fuel-indexed NbE conversion checker (`Core.equal`, lines 158–203):
`.ok true` = equal, `.ok false` = clash, `.error .outOfFuel` = out of fuel,
`.error (.unboundCoreVar v)` = unbound variable during closure evaluation. -/
def equal (fuel nextId : Nat) (received expected : Value) : Except TyError Bool :=
  (equalState fuel nextId received expected).map Prod.fst

/-! ### Bidirectional Typechecker (`Typer`, `pi_sigma_self.ml` lines 225–420) -/

/-- Typing context (`Typer.context`, lines 228–235). -/
inductive Context where
  | hole
  | def_ (ctx : Context) (v : CoreVar) (ty : Value)
  | let_ (ctx : Context) (v : CoreVar) (arg ty : Value)
  deriving Repr

/-- Erase types from a `Context` to obtain an evaluation `Env`
(`Typer.untype_context`, lines 236–245). -/
def untypeContext : Context → Env
  | .hole => .hole
  | .def_ ctx v _ => .let_ v (.var v) (untypeContext ctx)
  | .let_ ctx v arg _ => .let_ v arg (untypeContext ctx)

/-- Surface name lookup (`Typer.lookup`, lines 246–257). -/
def lookupCtx : Context → String → Option (CoreVar × Value)
  | .hole, _ => none
  | .def_ ctx v ty, name =>
      if v.isName name then some (v, ty) else lookupCtx ctx name
  | .let_ ctx v _ ty, name =>
      if v.isName name then some (v, ty) else lookupCtx ctx name

def splitUniv : Value → Except TyError Unit
  | .univ => .ok ()
  | _ => .error .expectedUniv

def splitForall : Value → Except TyError (Value × Closure)
  | .forall_ param body => .ok (param, body)
  | _ => .error .expectedForall

def splitExists : Value → Except TyError (Value × Closure)
  | .exists_ fst snd => .ok (fst, snd)
  | _ => .error .expectedExists

def splitSelf : Value → Except TyError Closure
  | .self body => .ok body
  | _ => .error .expectedSelf

def evalCtx (fuel : Nat) (ctx : Context) (term : CoreTerm) : Except TyError Value :=
  eval fuel (untypeContext ctx) term

def equalToExcept : Except TyError (Bool × Nat) → Except TyError Nat
  | .error e => .error e
  | .ok (false, _) => .error .equalClash
  | .ok (true, id') => .ok id'

/-- Bundle of mutually recursive `infer` and `check_with_self` operations at a
given fuel bound. -/
structure TyperOps where
  infer : Nat → Context → SynTerm → Except TyError (CoreTerm × Value × Nat)
  checkWithSelf : Nat → Context → SynTerm → Value → Option Value → Except TyError (CoreTerm × Nat)

/-- Exact fuel-indexed translation of `Typer` (`pi_sigma_self.ml`, lines 263–420),
parameterized by `useSkolem`:
- `useSkolem = false`: `check` passes `None` (`pi_sigma_self.ml`, line 345);
- `useSkolem = true`: `check` introduces a fresh skolem `sk : expected` and passes
  `Some (V_var sk)` (`pi-sigma-self.md`, lines 60–62; `pi_sigma_self.ml` line 344). -/
def typerAt (useSkolem : Bool) : Nat → TyperOps
  | 0 =>
      { infer := fun _ _ _ => .error .outOfFuel
        checkWithSelf := fun _ _ _ _ _ => .error .outOfFuel }
  | fuel + 1 =>
      let prev := typerAt useSkolem fuel
      let checkAux (id0 : Nat) (ctx : Context) (term : SynTerm) (expected : Value) :
          Except TyError (CoreTerm × Nat) :=
        if useSkolem then
          let sk : CoreVar := { id := id0, name := none }
          prev.checkWithSelf (id0 + 1) (.def_ ctx sk expected) term expected (some (.var sk))
        else
          prev.checkWithSelf id0 ctx term expected none
      { infer := fun id0 ctx term =>
          match term with
          | .var name =>
              match lookupCtx ctx name with
              | some (v, ty) => .ok (.var v, ty, id0)
              | none => .error (.lookupUnknown name)
          | .let_ name arg body => do
              let v : CoreVar := { id := id0, name := some name }
              let (cArg, argTy, id1) ← prev.infer (id0 + 1) ctx arg
              let vArg ← evalCtx fuel ctx cArg
              let (cBody, ty, id2) ← prev.infer id1 (.let_ ctx v vArg argTy) body
              pure (.let_ v cArg cBody, ty, id2)
          | .annot term annot => do
              let (cAnnot, id1) ← checkAux id0 ctx annot .univ
              let vAnnot ← evalCtx fuel ctx cAnnot
              let (cTerm, id2) ← checkAux id1 ctx term vAnnot
              pure (cTerm, vAnnot, id2)
          | .withSelf term selfSyn => do
              let (cSelf, ty, id1) ← prev.infer id0 ctx selfSyn
              let vSelf ← evalCtx fuel ctx cSelf
              let (cTerm, id2) ← prev.checkWithSelf id1 ctx term ty (some vSelf)
              let vTerm ← evalCtx fuel ctx cTerm
              let id3 ← equalToExcept (equalState fuel id2 vTerm vSelf)
              pure (cTerm, ty, id3)
          | .forall_ name param body => do
              let v : CoreVar := { id := id0, name := some name }
              let (cParam, id1) ← checkAux (id0 + 1) ctx param .univ
              let vParam ← evalCtx fuel ctx cParam
              let (cBody, id2) ← checkAux id1 (.def_ ctx v vParam) body .univ
              pure (.forall_ v cParam cBody, .univ, id2)
          | .apply funct arg => do
              let (cFunct, vForall, id1) ← prev.infer id0 ctx funct
              let (paramTy, bodyClos) ← splitForall vForall
              let (cArg, id2) ← checkAux id1 ctx arg paramTy
              let vArg ← evalCtx fuel ctx cArg
              let vRes ← evalWithArg fuel bodyClos vArg
              pure (.apply cFunct cArg, vRes, id2)
          | .exists_ name fst snd => do
              let v : CoreVar := { id := id0, name := some name }
              let (cFst, id1) ← checkAux (id0 + 1) ctx fst .univ
              let vFst ← evalCtx fuel ctx cFst
              let (cSnd, id2) ← checkAux id1 (.def_ ctx v vFst) snd .univ
              pure (.exists_ v cFst cSnd, .univ, id2)
          | .fst pair => do
              let (cPair, vExists, id1) ← prev.infer id0 ctx pair
              let (fstTy, _) ← splitExists vExists
              pure (.fst cPair, fstTy, id1)
          | .snd pair => do
              let (cPair, vExists, id1) ← prev.infer id0 ctx pair
              let (_, sndClos) ← splitExists vExists
              let vPair ← evalCtx fuel ctx cPair
              let vRes ← evalWithArg fuel sndClos (evalFst vPair)
              pure (.snd cPair, vRes, id1)
          | .unfold fix => do
              let (cFix, vSelf, id1) ← prev.infer id0 ctx fix
              let bodyClos ← splitSelf vSelf
              let vFix ← evalCtx fuel ctx cFix
              let vRes ← evalWithArg fuel bodyClos vFix
              pure (.unfold cFix, vRes, id1)
          | .lambda _ _ | .pair _ _ | .self _ _ | .fix _ _ =>
              .error .cannotInfer
        checkWithSelf := fun id0 ctx term expected self =>
          match term with
          | .let_ name arg body => do
              let v : CoreVar := { id := id0, name := some name }
              let (cArg, argTy, id1) ← prev.infer (id0 + 1) ctx arg
              let vArg ← evalCtx fuel ctx cArg
              let (cBody, id2) ← prev.checkWithSelf id1 (.let_ ctx v vArg argTy) body expected self
              pure (.let_ v cArg cBody, id2)
          | .lambda name body => do
              let (paramTy, bodyClos) ← splitForall expected
              let v : CoreVar := { id := id0, name := some name }
              let arg := Value.var v
              let expBody ← evalWithArg fuel bodyClos arg
              let self' ←
                match self with
                | none => .ok none
                | some s => do
                    let sa ← evalApply fuel s arg
                    pure (some sa)
              let (cBody, id1) ← prev.checkWithSelf (id0 + 1) (.def_ ctx v paramTy) body expBody self'
              pure (.lambda v cBody, id1)
          | .pair fst snd => do
              let (fstTy, sndClos) ← splitExists expected
              let (cFst, id1) ← prev.checkWithSelf id0 ctx fst fstTy (self.map evalFst)
              let vFst ← evalCtx fuel ctx cFst
              let sndTy ← evalWithArg fuel sndClos vFst
              let (cSnd, id2) ← prev.checkWithSelf id1 ctx snd sndTy (self.map evalSnd)
              pure (.pair cFst cSnd, id2)
          | .self name body => do
              let () ← splitUniv expected
              let s ←
                match self with
                | some s => .ok s
                | none => .error .missingSelf
              let v : CoreVar := { id := id0, name := some name }
              let (cBody, id1) ← checkAux (id0 + 1) (.def_ ctx v s) body .univ
              pure (.self v cBody, id1)
          | .fix name body => do
              let bodyClos ← splitSelf expected
              let v : CoreVar := { id := id0, name := some name }
              let (ctx', selfVal) :=
                match self with
                | some s => (Context.let_ ctx v s expected, s)
                | none => (Context.def_ ctx v expected, Value.var v)
              let expBody ← evalWithArg fuel bodyClos selfVal
              let selfUnf ← evalUnfold fuel selfVal
              let (cBody, id1) ← prev.checkWithSelf (id0 + 1) ctx' body expBody (some selfUnf)
              pure (.fix v cBody, id1)
          | .var _ | .annot _ _ | .withSelf _ _ | .forall_ _ _ _ | .apply _ _
          | .exists_ _ _ _ | .fst _ | .snd _ | .unfold _ => do
              let (cTerm, received, id1) ← prev.infer id0 ctx term
              let id2 ← equalToExcept (equalState fuel id1 received expected)
              pure (cTerm, id2) }

/-- `Typer` instantiation with `self = None` (`pi_sigma_self.ml`, line 345). -/
def inferNone (fuel id0 : Nat) (ctx : Context) (term : SynTerm) :
    Except TyError (CoreTerm × Value × Nat) :=
  (typerAt false fuel).infer id0 ctx term

def checkWithSelfNone (fuel id0 : Nat) (ctx : Context) (term : SynTerm)
    (expected : Value) (self : Option Value) : Except TyError (CoreTerm × Nat) :=
  (typerAt false fuel).checkWithSelf id0 ctx term expected self

def checkNone (fuel id0 : Nat) (ctx : Context) (term : SynTerm)
    (expected : Value) : Except TyError (CoreTerm × Nat) :=
  checkWithSelfNone fuel id0 ctx term expected none

/-- `Typer` instantiation with the skolem rule (`pi-sigma-self.md`, lines 60–62). -/
def inferSkolem (fuel id0 : Nat) (ctx : Context) (term : SynTerm) :
    Except TyError (CoreTerm × Value × Nat) :=
  (typerAt true fuel).infer id0 ctx term

def checkWithSelfSkolem (fuel id0 : Nat) (ctx : Context) (term : SynTerm)
    (expected : Value) (self : Option Value) : Except TyError (CoreTerm × Nat) :=
  (typerAt true fuel).checkWithSelf id0 ctx term expected self

def checkSkolem (fuel id0 : Nat) (ctx : Context) (term : SynTerm)
    (expected : Value) : Except TyError (CoreTerm × Nat) :=
  let sk : CoreVar := { id := id0, name := none }
  checkWithSelfSkolem fuel (id0 + 1) (.def_ ctx sk expected) term expected (some (.var sk))

/-- Standard initial context `ctx0` binding `"Type" = V_univ : V_univ`. -/
def typeVar0 : CoreVar :=
  { id := 0, name := some "Type" }

def ctx0 : Context :=
  .let_ .hole typeVar0 .univ .univ

/-! ### Theorem 1: Bootstrap Deadlock When `check` Passes `self = None` -/

/-- Decidable check that a surface term contains no `T_with_self` annotations. -/
def noWithSelf : SynTerm → Bool
  | .var _ => true
  | .let_ _ a b | .annot a b | .forall_ _ a b | .apply a b | .exists_ _ a b | .pair a b =>
      noWithSelf a && noWithSelf b
  | .withSelf _ _ => false
  | .lambda _ b | .fst b | .snd b | .self _ b | .unfold b | .fix _ b =>
      noWithSelf b

/-- Decidable check that a core term contains no `CoreTerm.self` former. -/
def coreNoSelf : CoreTerm → Bool
  | .univ | .var _ => true
  | .let_ _ a b | .forall_ _ a b | .apply a b | .exists_ _ a b | .pair a b =>
      coreNoSelf a && coreNoSelf b
  | .lambda _ b | .fst b | .snd b | .unfold b | .fix _ b =>
      coreNoSelf b
  | .self _ _ => false

mutual
  /-- Inductive predicate witnessing that a semantic `Value` contains no
      `Value.self` closure anywhere in its structure. -/
  inductive ValNoSelf : Value → Prop where
    | univ : ValNoSelf .univ
    | var (v : CoreVar) : ValNoSelf (.var v)
    | forall_ {p : Value} {b : Closure} : ValNoSelf p → ClosNoSelf b → ValNoSelf (.forall_ p b)
    | apply {f a : Value} : ValNoSelf f → ValNoSelf a → ValNoSelf (.apply f a)
    | lambda {b : Closure} : ClosNoSelf b → ValNoSelf (.lambda b)
    | exists_ {p : Value} {b : Closure} : ValNoSelf p → ClosNoSelf b → ValNoSelf (.exists_ p b)
    | fst {p : Value} : ValNoSelf p → ValNoSelf (.fst p)
    | snd {p : Value} : ValNoSelf p → ValNoSelf (.snd p)
    | pair {f a : Value} : ValNoSelf f → ValNoSelf a → ValNoSelf (.pair f a)
    | unfold {p : Value} : ValNoSelf p → ValNoSelf (.unfold p)
    | fix {b : Closure} : ClosNoSelf b → ValNoSelf (.fix b)

  inductive EnvNoSelf : Env → Prop where
    | hole : EnvNoSelf .hole
    | let_ {cv : CoreVar} {v : Value} {rest : Env} :
        ValNoSelf v → EnvNoSelf rest → EnvNoSelf (.let_ cv v rest)

  inductive ClosNoSelf : Closure → Prop where
    | mk {env : Env} {cv : CoreVar} {term : CoreTerm} :
        EnvNoSelf env → coreNoSelf term = true → ClosNoSelf (.mk env cv term)
end

inductive CtxNoSelf : Context → Prop where
  | hole : CtxNoSelf .hole
  | def_ {ctx : Context} {v : CoreVar} {ty : Value} :
      CtxNoSelf ctx → ValNoSelf ty → CtxNoSelf (.def_ ctx v ty)
  | let_ {ctx : Context} {v : CoreVar} {arg ty : Value} :
      CtxNoSelf ctx → ValNoSelf arg → ValNoSelf ty → CtxNoSelf (.let_ ctx v arg ty)

private theorem lookupEnv_noSelf {env : Env} {v : CoreVar} {val : Value} :
    EnvNoSelf env → lookupEnv env v = some val → ValNoSelf val
  | .hole, h => nomatch h
  | .let_ hArg hRest, h => by
      simp only [lookupEnv] at h
      split at h
      · cases h; exact hArg
      · exact lookupEnv_noSelf hRest h

private theorem evalFst_noSelf {v : Value} (hv : ValNoSelf v) : ValNoSelf (evalFst v) := by
  cases v with
  | pair => cases hv with | pair hf _ => exact hf
  | _ => exact .fst hv

private theorem evalSnd_noSelf {v : Value} (hv : ValNoSelf v) : ValNoSelf (evalSnd v) := by
  cases v with
  | pair => cases hv with | pair _ hs => exact hs
  | _ => exact .snd hv

/-- Postcondition combinator on `Except TyError α` so monadic invariants compose cleanly. -/
private def HoldsOnOk {α : Type} (P : α → Prop) : Except TyError α → Prop
  | .error _ => True
  | .ok a => P a

private theorem HoldsOnOk.bind {α β : Type} {x : Except TyError α} {g : α → Except TyError β}
    {P : α → Prop} {Q : β → Prop}
    (hx : HoldsOnOk P x) (hg : ∀ a, P a → HoldsOnOk Q (g a)) :
    HoldsOnOk Q (x >>= g) := by
  cases x with
  | error _ => trivial
  | ok a => exact hg a hx

private theorem except_bind_eq_ok {α β : Type} {x : Except TyError α} {f : α → Except TyError β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem eval_holdsNoSelf {fuel : Nat} {env : Env} {term : CoreTerm}
    (henv : EnvNoSelf env) (hterm : coreNoSelf term = true) :
    HoldsOnOk ValNoSelf (eval fuel env term) := by
  induction fuel generalizing env term with
  | zero => trivial
  | succ k ih =>
      cases term with
      | univ => exact .univ
      | var v =>
          dsimp only [eval]
          cases hl : lookupEnv env v with
          | none => trivial
          | some val => exact lookupEnv_noSelf henv hl
      | lambda _ _ => exact .lambda (.mk henv hterm)
      | fix _ _ => exact .fix (.mk henv hterm)
      | self _ _ => cases hterm
      | let_ _ arg body =>
          simp only [coreNoSelf, Bool.and_eq_true] at hterm
          exact HoldsOnOk.bind (ih henv hterm.1) fun _ hvArg =>
            ih (.let_ hvArg henv) hterm.2
      | forall_ _ param _ =>
          simp only [coreNoSelf, Bool.and_eq_true] at hterm
          exact HoldsOnOk.bind (ih henv hterm.1) fun _ hvP =>
            .forall_ hvP (.mk henv hterm.2)
      | exists_ _ fst _ =>
          simp only [coreNoSelf, Bool.and_eq_true] at hterm
          exact HoldsOnOk.bind (ih henv hterm.1) fun _ hvF =>
            .exists_ hvF (.mk henv hterm.2)
      | fst pair =>
          simp only [coreNoSelf] at hterm
          exact HoldsOnOk.bind (ih henv hterm) fun _ hvP => evalFst_noSelf hvP
      | snd pair =>
          simp only [coreNoSelf] at hterm
          exact HoldsOnOk.bind (ih henv hterm) fun _ hvP => evalSnd_noSelf hvP
      | pair fst snd =>
          simp only [coreNoSelf, Bool.and_eq_true] at hterm
          exact HoldsOnOk.bind (ih henv hterm.1) fun _ hvF =>
            HoldsOnOk.bind (ih henv hterm.2) fun _ hvS => .pair hvF hvS
      | apply funct arg =>
          simp only [coreNoSelf, Bool.and_eq_true] at hterm
          refine HoldsOnOk.bind (ih henv hterm.1) fun vFunct hvF =>
            HoldsOnOk.bind (ih henv hterm.2) fun _ hvA => ?_
          cases vFunct with
          | lambda _ =>
              cases hvF with
              | lambda hclos =>
                  cases hclos with
                  | mk hcenv hcterm => exact ih (.let_ hvA hcenv) hcterm
          | _ => exact .apply hvF hvA
      | unfold fix =>
          simp only [coreNoSelf] at hterm
          refine HoldsOnOk.bind (ih henv hterm) fun vFix hvF => ?_
          cases vFix with
          | fix _ =>
              cases hvF with
              | fix hclos =>
                  cases hclos with
                  | mk hcenv hcterm => exact ih (.let_ (.fix (.mk hcenv hcterm)) hcenv) hcterm
          | _ => exact .unfold hvF

theorem eval_preserves_noSelf {fuel : Nat} {env : Env} {term : CoreTerm} {val : Value}
    (henv : EnvNoSelf env) (hterm : coreNoSelf term = true) (heval : eval fuel env term = .ok val) :
    ValNoSelf val := by
  have h := eval_holdsNoSelf (fuel := fuel) henv hterm
  rw [heval] at h
  exact h

private theorem untypeContext_noSelf {ctx : Context} :
    CtxNoSelf ctx → EnvNoSelf (untypeContext ctx)
  | .hole => .hole
  | .def_ hc _ => .let_ (.var _) (untypeContext_noSelf hc)
  | .let_ hc harg _ => .let_ harg (untypeContext_noSelf hc)

private theorem lookupCtx_noSelf {ctx : Context} {name : String} {v : CoreVar} {ty : Value}
    (hctx : CtxNoSelf ctx) (hl : lookupCtx ctx name = some (v, ty)) : ValNoSelf ty := by
  induction hctx with
  | hole => cases hl
  | def_ _ hty ih | let_ _ _ hty ih =>
      simp only [lookupCtx] at hl
      split at hl
      · cases hl; exact hty
      · exact ih hl

private theorem evalCtx_holdsNoSelf {fuel : Nat} {ctx : Context} {ct : CoreTerm}
    (hctx : CtxNoSelf ctx) (hct : coreNoSelf ct = true) :
    HoldsOnOk ValNoSelf (evalCtx fuel ctx ct) :=
  eval_holdsNoSelf (untypeContext_noSelf hctx) hct

private theorem evalWithArg_holdsNoSelf {fuel : Nat} {clos : Closure} {arg : Value}
    (hclos : ClosNoSelf clos) (harg : ValNoSelf arg) :
    HoldsOnOk ValNoSelf (evalWithArg fuel clos arg) := by
  cases hclos with
  | @mk env cv term henv hterm =>
      exact eval_holdsNoSelf (.let_ harg henv) hterm

/-- Postcondition linking `eval` and `equalState` against a `ValNoSelf` reference value. -/
private def EqRefNoSelf (ct : CoreTerm) : Prop :=
  ∀ (k₁ k₂ id₂ id₃ : Nat) (env : Env) (vTerm vRef : Value),
    EnvNoSelf env →
    eval k₁ env ct = .ok vTerm →
    ValNoSelf vRef →
    equalState k₂ id₂ vTerm vRef = .ok (true, id₃) →
    coreNoSelf ct = true

/-- Comparing two lambdas tests their bodies at the same fresh neutral. -/
private theorem EqRefNoSelf.lambda {v : CoreVar} {body : CoreTerm} (hb : EqRefNoSelf body) :
    EqRefNoSelf (.lambda v body) := by
  intro k₁ k₂ id₂ id₃ env val ref henv ev href eq
  cases k₁ <;> cases ev
  cases k₂ with
  | zero => cases eq
  | succ k =>
    cases href with
    | lambda hc =>
      obtain ⟨he, ht⟩ := hc
      dsimp only [equalState, evalWithArg] at eq
      obtain ⟨vr, hr, eq'⟩ := except_bind_eq_ok eq
      obtain ⟨ve, heval, eq''⟩ := except_bind_eq_ok eq'
      exact hb k k (id₂ + 1) id₃ _ vr ve (.let_ (.var _) henv) hr
        (eval_preserves_noSelf (.let_ (.var _) he) ht heval) eq''
    | _ => cases eq

/-- A successful pair comparison checks the first component before the second.
The second postcondition may depend on the first elaborated term being self-free. -/
private theorem EqRefNoSelf.pair {a b : CoreTerm}
    (ha : EqRefNoSelf a) (hb : coreNoSelf a = true → EqRefNoSelf b) : EqRefNoSelf (.pair a b) := by
  intro k₁ k₂ id₂ id₃ env val ref henv ev href eq
  cases k₁ with
  | zero => cases ev
  | succ n =>
    dsimp only [eval] at ev
    obtain ⟨va, ea, ev'⟩ := except_bind_eq_ok ev
    obtain ⟨vb, eb, ev''⟩ := except_bind_eq_ok ev'
    cases ev''
    cases k₂ with
    | zero => cases eq
    | succ m =>
      cases href with
      | pair hra hrb =>
        dsimp only [equalState] at eq
        obtain ⟨⟨b1, mid⟩, cmp, eq'⟩ := except_bind_eq_ok eq
        cases b1 with
        | false => cases eq'
        | true =>
          have hca := ha n m id₂ mid env va _ henv ea hra cmp
          have hcb := hb hca n m mid id₃ env vb _ henv eb hrb eq'
          simp [coreNoSelf, hca, hcb]
      | _ => cases eq

/-- Unconditional preservation of `V_self`-freedom under `useSkolem = false` (`inferNone`),
even when arbitrary `T_with_self` (`term @ self`) annotations are permitted in surface syntax. -/
theorem typerNone_preserves_noSelf_unconditional (fuel : Nat) :
    (∀ (id0 : Nat) (ctx : Context) (term : SynTerm),
      CtxNoSelf ctx →
      HoldsOnOk (fun r => coreNoSelf r.1 = true ∧ ValNoSelf r.2.1)
        ((typerAt false fuel).infer id0 ctx term)) ∧
    (∀ (id0 : Nat) (ctx : Context) (term : SynTerm) (expected : Value),
      CtxNoSelf ctx → ValNoSelf expected →
      HoldsOnOk (fun r => coreNoSelf r.1 = true)
        ((typerAt false fuel).checkWithSelf id0 ctx term expected none)) ∧
    (∀ (id0 : Nat) (ctx : Context) (term : SynTerm) (expected : Value) (self : Option Value),
      CtxNoSelf ctx → ValNoSelf expected →
      HoldsOnOk (fun r => EqRefNoSelf r.1)
        ((typerAt false fuel).checkWithSelf id0 ctx term expected self)) := by
  induction fuel with
  | zero =>
      exact ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩
  | succ k ih =>
      obtain ⟨ihInf, ihChkNone, ihChkEq⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · intro id0 ctx term hctx
        cases term with
        | var name =>
            simp only [typerAt]
            cases hl : lookupCtx ctx name with
            | none => trivial
            | some _ => exact ⟨rfl, lookupCtx_noSelf hctx hl⟩
        | let_ _ _ _ =>
            dsimp only [typerAt]
            refine HoldsOnOk.bind (ihInf _ _ _ hctx) fun r1 hr1 =>
              HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hr1.1) fun vArg hvArg =>
                HoldsOnOk.bind (ihInf _ _ _ (.let_ hctx hvArg hr1.2)) fun r2 hr2 =>
                  ⟨by simp [coreNoSelf, hr1.1, hr2.1], hr2.2⟩
        | annot _ _ =>
            dsimp only [typerAt, ite_false]
            refine HoldsOnOk.bind (ihChkNone _ _ _ .univ hctx .univ) fun r1 hr1 =>
              HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hr1) fun vAnn hvAnn =>
                HoldsOnOk.bind (ihChkNone _ _ _ vAnn hctx hvAnn) fun r2 hr2 => ⟨hr2, hvAnn⟩
        | withSelf _ _ =>
            dsimp only [typerAt]
            refine HoldsOnOk.bind (ihInf _ _ _ hctx) fun r1 hr1 =>
              HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hr1.1) fun vSelf hvSelf =>
                HoldsOnOk.bind (ihChkEq _ _ _ _ _ hctx hr1.2) fun r2 hr2 => ?_
            dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, evalCtx]
            cases hEv : eval k (untypeContext ctx) r2.1 with
            | error _ => trivial
            | ok vTerm =>
                dsimp only [equalToExcept]
                cases hEq : equalState k r2.2 vTerm vSelf with
                | error _ => trivial
                | ok p =>
                    rcases p with ⟨b, id3⟩
                    cases b with
                    | false => trivial
                    | true =>
                        exact ⟨hr2 k k r2.2 id3 (untypeContext ctx) vTerm vSelf
                          (untypeContext_noSelf hctx) hEv hvSelf hEq, hr1.2⟩
        | forall_ _ _ _ | exists_ _ _ _ =>
            dsimp only [typerAt, ite_false]
            refine HoldsOnOk.bind (ihChkNone _ _ _ .univ hctx .univ) fun r1 hr1 =>
              HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hr1) fun vP hvP =>
                HoldsOnOk.bind (ihChkNone _ _ _ .univ (.def_ hctx hvP) .univ) fun r2 hr2 =>
                  ⟨by simp [coreNoSelf, hr1, hr2], .univ⟩
        | apply _ _ =>
            dsimp only [typerAt, ite_false]
            refine HoldsOnOk.bind (ihInf _ _ _ hctx) fun ⟨c1, v1, id1⟩ ⟨hc1, hv1⟩ => ?_
            cases v1 with
            | forall_ pTy bClos =>
                cases hv1 with
                | forall_ hpTy hbClos =>
                    dsimp only [splitForall, Bind.bind, Except.bind]
                    refine HoldsOnOk.bind (ihChkNone _ _ _ pTy hctx hpTy) fun r2 hr2 =>
                      HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hr2) fun vArg hvArg =>
                        HoldsOnOk.bind (evalWithArg_holdsNoSelf hbClos hvArg) fun vRes hvRes =>
                          ⟨by simp [coreNoSelf, hc1, hr2], hvRes⟩
            | _ => trivial
        | fst _ =>
            dsimp only [typerAt]
            refine HoldsOnOk.bind (ihInf _ _ _ hctx) fun ⟨c1, v1, _⟩ ⟨hc1, hv1⟩ => ?_
            cases v1 with
            | exists_ _ _ => cases hv1 with | exists_ hfTy _ => exact ⟨hc1, hfTy⟩
            | _ => trivial
        | snd _ =>
            dsimp only [typerAt]
            refine HoldsOnOk.bind (ihInf _ _ _ hctx) fun ⟨c1, v1, _⟩ ⟨hc1, hv1⟩ => ?_
            cases v1 with
            | exists_ _ sClos =>
                cases hv1 with
                | exists_ _ hsClos =>
                    dsimp only [splitExists, Bind.bind, Except.bind]
                    refine HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hc1) fun vPair hvPair =>
                      HoldsOnOk.bind (evalWithArg_holdsNoSelf hsClos (evalFst_noSelf hvPair)) fun _ hvRes =>
                        ⟨hc1, hvRes⟩
            | _ => trivial
        | unfold _ =>
            dsimp only [typerAt]
            refine HoldsOnOk.bind (ihInf _ _ _ hctx) fun ⟨_, v1, _⟩ ⟨_, hv1⟩ => ?_
            cases v1 with
            | self _ => cases hv1
            | _ => trivial
        | lambda _ _ | pair _ _ | self _ _ | fix _ _ => trivial
      · intro id0 ctx term expected hctx hexp
        cases term with
        | let_ _ _ _ =>
            dsimp only [typerAt]
            refine HoldsOnOk.bind (ihInf _ _ _ hctx) fun r1 hr1 =>
              HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hr1.1) fun vArg hvArg =>
                HoldsOnOk.bind (ihChkNone _ _ _ expected (.let_ hctx hvArg hr1.2) hexp) fun r2 hr2 => ?_
            show (coreNoSelf r1.1 && coreNoSelf r2.1) = true
            rw [hr1.1, hr2]; rfl
        | lambda _ _ =>
            dsimp only [typerAt]
            cases expected with
            | forall_ pTy bClos =>
                cases hexp with
                | forall_ hpTy hbClos =>
                    dsimp only [splitForall, Bind.bind, Except.bind, Pure.pure, Except.pure]
                    refine HoldsOnOk.bind (evalWithArg_holdsNoSelf hbClos (.var _)) fun expB hexpB =>
                      HoldsOnOk.bind (ihChkNone _ _ _ expB (.def_ hctx hpTy) hexpB) fun _ hr2 => hr2
            | _ => trivial
        | pair _ _ =>
            dsimp only [typerAt, Option.map]
            cases expected with
            | exists_ fTy sClos =>
                cases hexp with
                | exists_ hfTy hsClos =>
                    dsimp only [splitExists, Bind.bind, Except.bind]
                    refine HoldsOnOk.bind (ihChkNone _ _ _ fTy hctx hfTy) fun r1 hr1 =>
                      HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hr1) fun vFst hvFst =>
                        HoldsOnOk.bind (evalWithArg_holdsNoSelf hsClos hvFst) fun sndTy hsndTy =>
                          HoldsOnOk.bind (ihChkNone _ _ _ sndTy hctx hsndTy) fun r2 hr2 => ?_
                    show (coreNoSelf r1.1 && coreNoSelf r2.1) = true
                    rw [hr1, hr2]; rfl
            | _ => trivial
        | self _ _ => dsimp only [typerAt]; cases expected <;> trivial
        | fix _ _ =>
            dsimp only [typerAt]
            cases expected with
            | self _ => cases hexp
            | _ => trivial
        | var _ | annot _ _ | withSelf _ _ | forall_ _ _ _ | apply _ _
        | exists_ _ _ _ | fst _ | snd _ | unfold _ =>
            dsimp only [typerAt]
            refine HoldsOnOk.bind (ihInf _ _ _ hctx) fun ⟨c1, v1, id1⟩ hr1 => ?_
            dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
            cases equalToExcept (equalState k id1 v1 expected) with
            | error _ => trivial
            | ok _ => exact hr1.1
      · intro id0 ctx term expected self hctx hexp
        cases term with
        | let_ _ _ _ =>
            dsimp only [typerAt]
            refine HoldsOnOk.bind (ihInf _ _ _ hctx) fun r1 hr1 =>
              HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hr1.1) fun vArg hvArg =>
                HoldsOnOk.bind (ihChkEq _ _ _ expected self (.let_ hctx hvArg hr1.2) hexp) fun r2 hr2 => ?_
            intro k₁ k₂ id₂ id₃ env vTerm vRef henv hEv hvRef hEq
            cases k₁ with
            | zero => cases hEv
            | succ k₁' =>
                dsimp only [eval] at hEv
                obtain ⟨vArg', hEvA, hEvBody⟩ := except_bind_eq_ok hEv
                have hcBody := hr2 k₁' k₂ id₂ id₃ (.let_ _ vArg' env) vTerm vRef
                  (.let_ (eval_preserves_noSelf henv hr1.1 hEvA) henv) hEvBody hvRef hEq
                simp [coreNoSelf, hr1.1, hcBody]
        | lambda name body =>
            dsimp only [typerAt]
            cases expected with
            | forall_ pTy bClos =>
                cases hexp with
                | forall_ hpTy hbClos =>
                    dsimp only [splitForall, Bind.bind, Except.bind]
                    refine HoldsOnOk.bind (evalWithArg_holdsNoSelf hbClos (.var _)) fun expB hexpB => ?_
                    have hBody : ∀ (self' : Option Value),
                        HoldsOnOk (fun r => EqRefNoSelf r.1)
                          (do let (cBody, id1) ← (typerAt false k).checkWithSelf (id0 + 1)
                                (.def_ ctx { id := id0, name := some name } pTy) body expB self'
                              pure (.lambda { id := id0, name := some name } cBody, id1)) := by
                      intro self'
                      refine HoldsOnOk.bind (ihChkEq _ _ _ expB self' (.def_ hctx hpTy) hexpB) fun r2 hr2 => ?_
                      exact EqRefNoSelf.lambda hr2
                    cases self with
                    | none => exact hBody none
                    | some s =>
                        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
                        cases evalApply k s (.var { id := id0, name := some name }) with
                        | error _ => trivial
                        | ok sa => exact hBody (some sa)
            | _ => trivial
        | pair fst snd =>
            dsimp only [typerAt]
            cases expected with
            | exists_ fTy sClos =>
                cases hexp with
                | exists_ hfTy hsClos =>
                    dsimp only [splitExists, Bind.bind, Except.bind]
                    refine HoldsOnOk.bind (ihChkEq _ _ _ fTy (self.map evalFst) hctx hfTy) fun r1 hr1 => ?_
                    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
                    cases hvF : evalCtx k ctx r1.1 with
                    | error _ => trivial
                    | ok vFst =>
                        dsimp only
                        cases hsTy : evalWithArg k sClos vFst with
                        | error _ => trivial
                        | ok sndTy =>
                            dsimp only
                            cases hr2 : (typerAt false k).checkWithSelf r1.2 ctx snd sndTy (self.map evalSnd) with
                            | error _ => trivial
                            | ok r2 =>
                                apply EqRefNoSelf.pair hr1
                                intro hcFst
                                have hvFst := evalCtx_holdsNoSelf (fuel := k) hctx hcFst
                                rw [hvF] at hvFst
                                have hsnd := evalWithArg_holdsNoSelf (fuel := k) hsClos hvFst
                                rw [hsTy] at hsnd
                                have hok := ihChkEq r1.2 ctx snd sndTy (self.map evalSnd) hctx hsnd
                                rw [hr2] at hok
                                exact hok
            | _ => trivial
        | self name body =>
            dsimp only [typerAt, Bind.bind, Except.bind, Pure.pure, Except.pure]
            cases expected with
            | univ =>
                dsimp only [splitUniv]
                cases self with
                | none => trivial
                | some s =>
                    dsimp only [ite_false]
                    cases (typerAt false k).checkWithSelf (id0 + 1) (.def_ ctx { id := id0, name := some name } s) body .univ none with
                    | error _ => trivial
                    | ok _ =>
                        intro k₁ k₂ _ _ _ _ _ _ hEv hvRef hEq
                        cases k₁ with
                        | zero => cases hEv
                        | succ _ =>
                            cases hEv
                            cases k₂ with
                            | zero => cases hEq
                            | succ _ => cases hvRef <;> cases hEq
            | _ => trivial
        | fix _ _ =>
            dsimp only [typerAt]
            cases expected with
            | self _ => cases hexp
            | _ => trivial
        | var _ | annot _ _ | withSelf _ _ | forall_ _ _ _ | apply _ _
        | exists_ _ _ _ | fst _ | snd _ | unfold _ =>
            dsimp only [typerAt]
            refine HoldsOnOk.bind (ihInf _ _ _ hctx) fun ⟨c1, v1, id1⟩ hr1 => ?_
            dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
            cases equalToExcept (equalState k id1 v1 expected) with
            | error _ => trivial
            | ok _ => exact fun _ _ _ _ _ _ _ _ _ _ _ => hr1.1

/-- Non-self surface terms typecheck normally in `ctx0` under `inferNone`. -/
theorem inferNone_nonSelf_inhabited :
    ∃ ct ty id1,
      inferNone 20 1 ctx0
        (.annot (.lambda "x" (.var "x")) (.forall_ "x" (.var "Type") (.var "Type"))) =
        .ok (ct, ty, id1) :=
  ⟨_, _, _, rfl⟩

/-- Inference in any self-free context preserves self-freedom in the elaborated
term, its inferred type, and every successful evaluation of that term. -/
theorem inferNone_noSelf {ctx : Context} (hctx : CtxNoSelf ctx)
    {fuel id₀ id₁ : Nat} {t : SynTerm} {ct : CoreTerm} {ty : Value}
    (ok : inferNone fuel id₀ ctx t = .ok (ct, ty, id₁)) :
    coreNoSelf ct = true ∧ ValNoSelf ty ∧
    ∀ {n v}, eval n (untypeContext ctx) ct = .ok v → ValNoSelf v := by
  have h := (typerNone_preserves_noSelf_unconditional fuel).1 id₀ ctx t hctx
  change (typerAt false fuel).infer id₀ ctx t = _ at ok
  rw [ok] at h
  exact ⟨h.1, h.2, eval_preserves_noSelf (untypeContext_noSelf hctx) h.1⟩

/-- **Unconditional Bootstrap Deadlock (`bootstrap_deadlock_checkNone_unconditional`)**:
Even when arbitrary `T_with_self` (`term @ self`) annotations are allowed in surface syntax,
`checkNone` (`self = None`) suffers a complete bootstrap deadlock:
1. Checking any `@(x) -> B` against `V_univ` under `checkNone` immediately fails with `.missingSelf`.
2. In `Context.hole` and in `ctx0` (and in any `CtxNoSelf` context), no surface term whatsoever
   (with or without `T_with_self`) can ever elaborate a `CoreTerm.self`, synthesize a `Value.self`
   type, or evaluate to a `Value.self` value under `inferNone`. -/
theorem bootstrap_deadlock_checkNone_unconditional :
    (∀ (fuel id0 : Nat) (ctx : Context) (x : String) (B : SynTerm),
      checkNone (fuel + 1) id0 ctx (.self x B) .univ = .error .missingSelf) ∧
    (∀ {fuel evalFuel id0 id1 : Nat} {term : SynTerm} {ct : CoreTerm} {ty val : Value},
      inferNone fuel id0 .hole term = .ok (ct, ty, id1) →
      coreNoSelf ct = true ∧ ValNoSelf ty ∧
        (eval evalFuel .hole ct = .ok val → ValNoSelf val)) ∧
    (∀ {fuel evalFuel id0 id1 : Nat} {term : SynTerm} {ct : CoreTerm} {ty val : Value},
      inferNone fuel id0 ctx0 term = .ok (ct, ty, id1) →
      coreNoSelf ct = true ∧ ValNoSelf ty ∧
        (eval evalFuel (untypeContext ctx0) ct = .ok val → ValNoSelf val)) :=
  ⟨fun _ _ _ _ _ => rfl,
   fun ok => let h := inferNone_noSelf .hole ok; ⟨h.1, h.2.1, h.2.2⟩,
   fun ok => let h := inferNone_noSelf (.let_ .hole .univ .univ) ok; ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **Corollary (`bootstrap_deadlock_checkNone`)**:
Specialization of `bootstrap_deadlock_checkNone_unconditional` to `noWithSelf` surface terms. -/
theorem bootstrap_deadlock_checkNone :
    (∀ (fuel id0 : Nat) (ctx : Context) (x : String) (B : SynTerm),
      checkNone (fuel + 1) id0 ctx (.self x B) .univ = .error .missingSelf) ∧
    (∀ {fuel evalFuel id0 id1 : Nat} {term : SynTerm} {ct : CoreTerm} {ty val : Value},
      noWithSelf term = true →
      inferNone fuel id0 .hole term = .ok (ct, ty, id1) →
      coreNoSelf ct = true ∧ ValNoSelf ty ∧
        (eval evalFuel .hole ct = .ok val → ValNoSelf val)) ∧
    (∀ {fuel evalFuel id0 id1 : Nat} {term : SynTerm} {ct : CoreTerm} {ty val : Value},
      noWithSelf term = true →
      inferNone fuel id0 ctx0 term = .ok (ct, ty, id1) →
      coreNoSelf ct = true ∧ ValNoSelf ty ∧
        (eval evalFuel (untypeContext ctx0) ct = .ok val → ValNoSelf val)) :=
  ⟨bootstrap_deadlock_checkNone_unconditional.1,
   fun _ hinf => bootstrap_deadlock_checkNone_unconditional.2.1 hinf,
   fun _ hinf => bootstrap_deadlock_checkNone_unconditional.2.2 hinf⟩

/-! ### Theorem 2: Logical Inconsistency Under `checkSkolem` (`False` Inhabited) -/

/-- `False := ∀ (C : Type), C`. -/
def falseSurfaceTy : SynTerm :=
  .forall_ "C" (.var "Type") (.var "C")

/-- `let loop : (@(_) -> False) = (@(x) => x.@) in (loop.@ : False)`
(`repros/repro_inconsistency.ml`). -/
def skolemFalseTerm : SynTerm :=
  .let_ "loop"
    (.annot (.fix "x" (.unfold (.var "x"))) (.self "_" falseSurfaceTy))
    (.annot (.unfold (.var "loop")) falseSurfaceTy)

/-- Predicate recognizing the semantic value of `∀ (C : Type), C`. -/
def IsSemanticFalse : Value → Bool
  | .forall_ .univ (.mk _ cv (.var cv')) => CoreVar.equal cv cv'
  | _ => false

/-- **Theorem 2 (`false_inhabited_skolem`)**:
Under `inferSkolem`, the closed term `skolemFalseTerm` typechecks in `ctx0` and
synthesizes `False := ∀ (C : Type), C`. -/
theorem false_inhabited_skolem :
    ∃ (ct : CoreTerm) (ty : Value) (id1 : Nat),
      inferSkolem 25 1 ctx0 skolemFalseTerm = .ok (ct, ty, id1) ∧
      IsSemanticFalse ty = true :=
  ⟨_, _, _, rfl, rfl⟩

/-! ### Theorem 3: Lambda-Guarded Curry's Paradox Without Strict Positivity -/

/-- Syntactic `λ`-guardedness on surface terms: every fixpoint `@(x) => body`
must have `SynTerm.lambda` immediately at its head, ruling out `@(x) => x.@`. -/
def IsLambdaGuarded : SynTerm → Bool
  | .var _ => true
  | .let_ _ a b | .annot a b | .withSelf a b | .forall_ _ a b
  | .apply a b | .exists_ _ a b | .pair a b =>
      IsLambdaGuarded a && IsLambdaGuarded b
  | .lambda _ b | .fst b | .snd b | .self _ b | .unfold b =>
      IsLambdaGuarded b
  | .fix _ (.lambda _ b) =>
      IsLambdaGuarded b
  | .fix _ _ =>
      false

theorem skolemFalseTerm_not_lambdaGuarded :
    IsLambdaGuarded skolemFalseTerm = false :=
  rfl

def synArr (a b : SynTerm) : SynTerm :=
  .forall_ "_" a b

/-- Closed `λ`-guarded Curry/Lawvere retraction paradox (`curryParadoxTerm`,
`repros/repro_inconsistency.ml`). -/
def curryParadoxTerm : SynTerm :=
  let u := SynTerm.var "Type"
  let sigmaTy :=
    SynTerm.exists_ "Curry" u
      (.exists_ "_" (synArr (.var "Curry") (synArr (.var "Curry") falseSurfaceTy))
        (synArr (synArr (.var "Curry") falseSurfaceTy) (.var "Curry")))
  let packTy := SynTerm.self "p" (.forall_ "u" u sigmaTy)
  let pu := SynTerm.apply (.unfold (.var "p")) (.var "u")
  let cRef := SynTerm.fst pu
  let pTo := SynTerm.fst (.snd pu)
  let pFrom := SynTerm.snd (.snd pu)
  let mCurry := SynTerm.self "_" (synArr u (synArr cRef falseSurfaceTy))
  let mTo :=
    SynTerm.lambda "a" (.lambda "b"
      (.apply
        (.apply (.unfold (.var "a")) (.var "u"))
        (.apply pFrom (.apply (.unfold (.var "b")) (.var "u")))))
  let mFrom :=
    SynTerm.lambda "g"
      (.fix "_" (.lambda "_" (.lambda "x"
        (.apply (.var "g")
          (.fix "_" (.lambda "_" (.apply pTo (.var "x"))))))))
  let packTerm :=
    SynTerm.fix "p" (.lambda "u" (.pair mCurry (.pair mTo mFrom)))
  let lawvereFn :=
    SynTerm.annot
      (.lambda "q"
        (.let_ "delta"
          (.apply (.snd (.snd (.var "q")))
            (.lambda "x"
              (.apply (.apply (.fst (.snd (.var "q"))) (.var "x")) (.var "x"))))
          (.apply (.apply (.fst (.snd (.var "q"))) (.var "delta")) (.var "delta"))))
      (.forall_ "q" sigmaTy falseSurfaceTy)
  .let_ "PackTy" (.annot packTy u)
    (.let_ "pack" (.annot packTerm (.var "PackTy"))
      (.annot (.apply lawvereFn (.apply (.unfold (.var "pack")) u)) falseSurfaceTy))

/-- **Theorem 3 (`curry_paradox_lambda_guarded`)**:
`curryParadoxTerm` satisfies `IsLambdaGuarded = true`, contains no `T_with_self`,
and is accepted by `inferSkolem` in `ctx0` with synthesized type `False := ∀ (C : Type), C`. -/
theorem curry_paradox_lambda_guarded :
    IsLambdaGuarded curryParadoxTerm = true ∧
    noWithSelf curryParadoxTerm = true ∧
    ∃ (ct : CoreTerm) (ty : Value) (id1 : Nat),
      inferSkolem 45 1 ctx0 curryParadoxTerm = .ok (ct, ty, id1) ∧
      IsSemanticFalse ty = true :=
  ⟨rfl, rfl, _, _, _, rfl, rfl⟩

/-! ### Monotonicity of Fueled Evaluation, Conversion, and Typing -/

/-- Pointwise non-`outOfFuel` persistence from `x₁` to `x₂` (persisting both `.ok` values
and non-fuel errors such as `.unboundCoreVar`). -/
def StepMono {α : Type} (x₁ x₂ : Except TyError α) : Prop :=
  ∀ (r : Except TyError α), x₁ = r → r ≠ .error .outOfFuel → x₂ = r

private theorem StepMono.rfl {α : Type} (x : Except TyError α) : StepMono x x :=
  fun _ h _ => h

private theorem StepMono.bind {α β : Type} {x₁ x₂ : Except TyError α}
    {g₁ g₂ : α → Except TyError β}
    (hx : StepMono x₁ x₂) (hg : ∀ a, StepMono (g₁ a) (g₂ a)) :
    StepMono (x₁ >>= g₁) (x₂ >>= g₂) := by
  intro r h1 hne
  simp only [Bind.bind, Except.bind] at h1 ⊢
  cases hx1 : x₁ with
  | error e =>
      rw [hx1] at h1; subst h1
      rw [hx _ hx1 (fun heq => hne (by cases heq; rfl))]
  | ok a =>
      rw [hx1] at h1
      rw [hx _ hx1 (fun h => by cases h)]
      exact hg a r h1 hne

theorem eval_stepMono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (env : Env) (t : CoreTerm) :
    StepMono (eval k₁ env t) (eval k₂ env t) := by
  induction k₁ generalizing k₂ env t with
  | zero => exact fun _ h hne => absurd h.symm hne
  | succ n ih =>
      cases k₂ with
      | zero => cases hle
      | succ m =>
          have hnm : n ≤ m := Nat.le_of_succ_le_succ hle
          cases t with
          | univ | var _ | lambda _ _ | self _ _ | fix _ _ => exact StepMono.rfl _
          | let_ _ _ _ =>
              dsimp only [eval]
              exact StepMono.bind (ih hnm _ _) fun _ => ih hnm _ _
          | forall_ _ _ _ | exists_ _ _ _ | fst _ | snd _ =>
              dsimp only [eval]
              exact StepMono.bind (ih hnm _ _) fun _ => StepMono.rfl _
          | pair _ _ =>
              dsimp only [eval]
              exact StepMono.bind (ih hnm _ _) fun _ =>
                StepMono.bind (ih hnm _ _) fun _ => StepMono.rfl _
          | apply _ _ =>
              dsimp only [eval]
              refine StepMono.bind (ih hnm _ _) fun vF =>
                StepMono.bind (ih hnm _ _) fun _ => ?_
              cases vF with
              | lambda clos => cases clos; exact ih hnm _ _
              | _ => exact StepMono.rfl _
          | unfold _ =>
              dsimp only [eval]
              refine StepMono.bind (ih hnm _ _) fun vF => ?_
              cases vF with
              | fix clos => cases clos; exact ih hnm _ _
              | _ => exact StepMono.rfl _

theorem eval_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {env : Env} {t : CoreTerm} {v : Value}
    (h : eval k₁ env t = .ok v) : eval k₂ env t = .ok v :=
  eval_stepMono hle env t (.ok v) h (fun e => by cases e)

private theorem evalCtx_stepMono {n m : Nat} (hnm : n ≤ m) (ctx : Context) (ct : CoreTerm) :
    StepMono (evalCtx n ctx ct) (evalCtx m ctx ct) :=
  eval_stepMono hnm (untypeContext ctx) ct

private theorem evalWithArg_stepMono {n m : Nat} (hnm : n ≤ m) :
    (clos : Closure) → (arg : Value) →
    StepMono (evalWithArg n clos arg) (evalWithArg m clos arg)
  | .mk env v term, arg => eval_stepMono hnm (.let_ v arg env) term

private theorem evalApply_stepMono {n m : Nat} (hnm : n ≤ m) (s arg : Value) :
    StepMono (evalApply n s arg) (evalApply m s arg) := by
  cases s with
  | lambda clos => exact evalWithArg_stepMono hnm clos arg
  | _ => exact StepMono.rfl _

private theorem evalUnfold_stepMono {n m : Nat} (hnm : n ≤ m) (s : Value) :
    StepMono (evalUnfold n s) (evalUnfold m s) := by
  cases s with
  | fix clos => exact evalWithArg_stepMono hnm clos (.fix clos)
  | _ => exact StepMono.rfl _

theorem equalState_stepMono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (id0 : Nat) (v₁ v₂ : Value) :
    StepMono (equalState k₁ id0 v₁ v₂) (equalState k₂ id0 v₁ v₂) := by
  induction k₁ generalizing k₂ id0 v₁ v₂ with
  | zero => exact fun _ h hne => absurd h.symm hne
  | succ n ih =>
      cases k₂ with
      | zero => cases hle
      | succ m =>
          have hnm : n ≤ m := Nat.le_of_succ_le_succ hle
          have closStep : ∀ (rc ec : Closure) (idC : Nat),
              StepMono
                (do let arg := Value.var { id := idC, name := none }
                    let vr ← evalWithArg n rc arg
                    let ve ← evalWithArg n ec arg
                    equalState n (idC + 1) vr ve)
                (do let arg := Value.var { id := idC, name := none }
                    let vr ← evalWithArg m rc arg
                    let ve ← evalWithArg m ec arg
                    equalState m (idC + 1) vr ve) := fun rc ec idC =>
            StepMono.bind (evalWithArg_stepMono hnm rc _) fun vr =>
              StepMono.bind (evalWithArg_stepMono hnm ec _) fun ve =>
                ih hnm (idC + 1) vr ve
          cases v₁ <;> cases v₂ <;> dsimp only [equalState] <;> try exact StepMono.rfl _
          case forall_.forall_ rp rb ep eb | exists_.exists_ rp rb ep eb =>
            refine StepMono.bind (ih hnm id0 rp ep) fun ⟨eqP, id1⟩ => ?_
            cases eqP with
            | false => exact StepMono.rfl _
            | true => exact closStep rb eb id1
          case apply.apply rf ra ef ea | pair.pair rf ra ef ea =>
            refine StepMono.bind (ih hnm id0 rf ef) fun ⟨eqF, id1⟩ => ?_
            cases eqF with
            | false => exact StepMono.rfl _
            | true => exact ih hnm id1 ra ea
          case lambda.lambda rb eb | self.self rb eb | fix.fix rb eb =>
            exact closStep rb eb id0
          case fst.fst rp ep | snd.snd rp ep | unfold.unfold rp ep =>
            exact ih hnm id0 rp ep

theorem equalState_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {id0 : Nat} {v₁ v₂ : Value}
    {res : Bool × Nat} (h : equalState k₁ id0 v₁ v₂ = .ok res) :
    equalState k₂ id0 v₁ v₂ = .ok res :=
  equalState_stepMono hle id0 v₁ v₂ (.ok res) h (fun e => by cases e)

private theorem equal_stepMono {n m : Nat} (hnm : n ≤ m) (id0 : Nat) (v₁ v₂ : Value) :
    StepMono (equalToExcept (equalState n id0 v₁ v₂)) (equalToExcept (equalState m id0 v₁ v₂)) := by
  intro r h1 hne
  have hs := equalState_stepMono hnm id0 v₁ v₂
  cases heq : equalState n id0 v₁ v₂ with
  | error e =>
      rw [heq] at h1; subst h1
      dsimp only [equalToExcept] at hne ⊢
      rw [hs (.error e) heq (fun h => hne (congrArg Except.error (Except.error.inj h)))]
  | ok p =>
      rw [heq] at h1; subst h1
      rw [hs (.ok p) heq (fun h => by cases h)]

/-- A fuel-indexed `Except TyError α` computation is deterministic across fuels. -/
def FuelMono {α : Type} (f : Nat → Except TyError α) : Prop :=
  ∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ → StepMono (f k₁) (f k₂)

theorem typerAt_fuelMono (useSkolem : Bool) :
    ∀ (k₁ k₂ : Nat), k₁ ≤ k₂ →
      (∀ (id0 : Nat) (ctx : Context) (term : SynTerm),
        StepMono ((typerAt useSkolem k₁).infer id0 ctx term)
                 ((typerAt useSkolem k₂).infer id0 ctx term)) ∧
      (∀ (id0 : Nat) (ctx : Context) (term : SynTerm) (expected : Value) (self : Option Value),
        StepMono ((typerAt useSkolem k₁).checkWithSelf id0 ctx term expected self)
                 ((typerAt useSkolem k₂).checkWithSelf id0 ctx term expected self)) := by
  intro k₁
  induction k₁ with
  | zero =>
      intro _ _
      exact ⟨fun _ _ _ _ h hne => absurd h.symm hne,
             fun _ _ _ _ _ _ h hne => absurd h.symm hne⟩
  | succ n ih =>
      intro k₂ hle
      cases k₂ with
      | zero => cases hle
      | succ m =>
          have hnm : n ≤ m := Nat.le_of_succ_le_succ hle
          obtain ⟨ihInf, ihChk⟩ := ih m hnm
          have ihChkAux : ∀ (id0 : Nat) (ctx : Context) (tm : SynTerm) (exp : Value),
              StepMono
                (if useSkolem then
                  let sk : CoreVar := { id := id0, name := none }
                  (typerAt useSkolem n).checkWithSelf (id0 + 1) (.def_ ctx sk exp) tm exp (some (.var sk))
                else
                  (typerAt useSkolem n).checkWithSelf id0 ctx tm exp none)
                (if useSkolem then
                  let sk : CoreVar := { id := id0, name := none }
                  (typerAt useSkolem m).checkWithSelf (id0 + 1) (.def_ ctx sk exp) tm exp (some (.var sk))
                else
                  (typerAt useSkolem m).checkWithSelf id0 ctx tm exp none) := by
            intro id0 ctx tm exp; cases useSkolem <;> exact ihChk _ _ _ _ _
          refine ⟨?_, ?_⟩
          · intro id0 ctx term
            cases term with
            | var _ | lambda _ _ | pair _ _ | self _ _ | fix _ _ => exact StepMono.rfl _
            | let_ _ _ _ =>
                dsimp only [typerAt]
                exact StepMono.bind (ihInf _ _ _) fun r1 =>
                  StepMono.bind (evalCtx_stepMono hnm ctx r1.1) fun _ =>
                    StepMono.bind (ihInf _ _ _) fun _ => StepMono.rfl _
            | annot _ _ | forall_ _ _ _ | exists_ _ _ _ =>
                dsimp only [typerAt]
                exact StepMono.bind (ihChkAux _ _ _ _) fun r1 =>
                  StepMono.bind (evalCtx_stepMono hnm ctx r1.1) fun _ =>
                    StepMono.bind (ihChkAux _ _ _ _) fun _ => StepMono.rfl _
            | withSelf _ _ =>
                dsimp only [typerAt]
                exact StepMono.bind (ihInf _ _ _) fun r1 =>
                  StepMono.bind (evalCtx_stepMono hnm ctx r1.1) fun _ =>
                    StepMono.bind (ihChk _ _ _ _ _) fun r2 =>
                      StepMono.bind (evalCtx_stepMono hnm ctx r2.1) fun vTerm =>
                        StepMono.bind (equal_stepMono hnm r2.2 vTerm _) fun _ => StepMono.rfl _
            | apply _ _ =>
                dsimp only [typerAt]
                exact StepMono.bind (ihInf _ _ _) fun r1 =>
                  StepMono.bind (StepMono.rfl (splitForall r1.2.1)) fun p =>
                    StepMono.bind (ihChkAux _ _ _ _) fun r2 =>
                      StepMono.bind (evalCtx_stepMono hnm ctx r2.1) fun vArg =>
                        StepMono.bind (evalWithArg_stepMono hnm p.2 vArg) fun _ => StepMono.rfl _
            | fst _ =>
                dsimp only [typerAt]
                exact StepMono.bind (ihInf _ _ _) fun r1 =>
                  StepMono.bind (StepMono.rfl (splitExists r1.2.1)) fun _ => StepMono.rfl _
            | snd _ =>
                dsimp only [typerAt]
                exact StepMono.bind (ihInf _ _ _) fun r1 =>
                  StepMono.bind (StepMono.rfl (splitExists r1.2.1)) fun p =>
                    StepMono.bind (evalCtx_stepMono hnm ctx r1.1) fun vPair =>
                      StepMono.bind (evalWithArg_stepMono hnm p.2 (evalFst vPair)) fun _ => StepMono.rfl _
            | unfold _ =>
                dsimp only [typerAt]
                exact StepMono.bind (ihInf _ _ _) fun r1 =>
                  StepMono.bind (StepMono.rfl (splitSelf r1.2.1)) fun bClos =>
                    StepMono.bind (evalCtx_stepMono hnm ctx r1.1) fun vFix =>
                      StepMono.bind (evalWithArg_stepMono hnm bClos vFix) fun _ => StepMono.rfl _
          · intro id0 ctx term expected self
            cases term with
            | let_ _ _ _ =>
                dsimp only [typerAt]
                exact StepMono.bind (ihInf _ _ _) fun r1 =>
                  StepMono.bind (evalCtx_stepMono hnm ctx r1.1) fun _ =>
                    StepMono.bind (ihChk _ _ _ _ _) fun _ => StepMono.rfl _
            | lambda _ _ =>
                dsimp only [typerAt]
                refine StepMono.bind (StepMono.rfl (splitForall expected)) fun p =>
                  StepMono.bind (evalWithArg_stepMono hnm p.2 _) fun _ => ?_
                cases self with
                | none =>
                    exact StepMono.bind (StepMono.rfl _) fun _ =>
                      StepMono.bind (ihChk _ _ _ _ _) fun _ => StepMono.rfl _
                | some s =>
                    exact StepMono.bind (evalApply_stepMono hnm s _) fun _ =>
                      StepMono.bind (StepMono.rfl _) fun _ =>
                        StepMono.bind (ihChk _ _ _ _ _) fun _ => StepMono.rfl _
            | pair _ _ =>
                dsimp only [typerAt]
                exact StepMono.bind (StepMono.rfl (splitExists expected)) fun p =>
                  StepMono.bind (ihChk _ _ _ _ _) fun r1 =>
                    StepMono.bind (evalCtx_stepMono hnm ctx r1.1) fun vFst =>
                      StepMono.bind (evalWithArg_stepMono hnm p.2 vFst) fun _ =>
                        StepMono.bind (ihChk _ _ _ _ _) fun _ => StepMono.rfl _
            | self _ _ =>
                dsimp only [typerAt]
                refine StepMono.bind (StepMono.rfl (splitUniv expected)) fun _ => ?_
                cases self <;>
                  exact StepMono.bind (StepMono.rfl _) fun _ =>
                    StepMono.bind (ihChkAux _ _ _ _) fun _ => StepMono.rfl _
            | fix _ _ =>
                dsimp only [typerAt]
                exact StepMono.bind (StepMono.rfl (splitSelf expected)) fun bClos =>
                  StepMono.bind (evalWithArg_stepMono hnm bClos _) fun _ =>
                    StepMono.bind (evalUnfold_stepMono hnm _) fun _ =>
                      StepMono.bind (ihChk _ _ _ _ _) fun _ => StepMono.rfl _
            | var _ | annot _ _ | withSelf _ _ | forall_ _ _ _ | apply _ _
            | exists_ _ _ _ | fst _ | snd _ | unfold _ =>
                dsimp only [typerAt]
                exact StepMono.bind (ihInf _ _ _) fun r1 =>
                  StepMono.bind (equal_stepMono hnm r1.2.2 r1.2.1 expected) fun _ => StepMono.rfl _

/-- A guarded witness accepted at fuel 45 has the same elaboration, classifier,
and final counter at every larger fuel. -/
theorem curry_paradox_lambda_guarded_stable :
    ∃ ct ty id₁, IsSemanticFalse ty = true ∧ ∀ fuel ≥ 45,
      inferSkolem fuel 1 ctx0 curryParadoxTerm = .ok (ct, ty, id₁) := by
  obtain ⟨ct, ty, id₁, ok, hty⟩ := curry_paradox_lambda_guarded.2.2
  exact ⟨ct, ty, id₁, hty, fun _ h =>
    (typerAt_fuelMono true _ _ h).1 _ _ _ _ ok (fun e => by cases e)⟩

/-- Dichotomy for any `FuelMono` computation that succeeds at some fuel `k₀`:
at every fuel `k`, it either runs out of fuel or returns the exact same `.ok` value. -/
private theorem FuelMono.dichotomy_of_ok {α : Type} {f : Nat → Except TyError α}
    {k₀ : Nat} {val : α} (hf : FuelMono f) (hok : f k₀ = .ok val) (k : Nat) :
    f k = .error .outOfFuel ∨ f k = .ok val := by
  have agree (ne : f k ≠ .error .outOfFuel) : f k = .ok val :=
    (hf (Nat.le_max_left k k₀) _ rfl ne).symm.trans
      (hf (Nat.le_max_right k k₀) _ hok (fun h => by cases h))
  cases hk : f k with
  | ok _ => exact .inr (hk ▸ agree (by rw [hk]; intro h; cases h))
  | error e =>
    by_cases he : e = .outOfFuel
    · exact .inl (congrArg Except.error he)
    · exact .inr (hk ▸ agree (by rw [hk]; exact fun h => he (Except.error.inj h)))

/-- Generic fuel-persistence combinator for two-step monadic prefixes (`T_let` and `T_annot`)
whose first two steps succeed at some fuel `k₀` and whose continuation diverges at all fuels. -/
private theorem bind2_outOfFuel_of_ok {α β γ : Type}
    (f : Nat → Except TyError α) (g : Nat → α → Except TyError β)
    (h : Nat → α → β → Except TyError γ)
    {k₀ : Nat} {a : α} {b : β}
    (hf : FuelMono f) (hg : ∀ x, FuelMono (fun n => g n x))
    (hok : (f k₀ >>= fun x => g k₀ x >>= fun y => pure (x, y)) = .ok (a, b))
    (hh : ∀ n, h n a b = .error .outOfFuel) (n : Nat) :
    (f n >>= fun x => g n x >>= fun y => h n x y) = .error .outOfFuel := by
  have hfg : FuelMono (fun m => f m >>= fun x => g m x >>= fun y => pure (x, y)) :=
    fun hab => StepMono.bind (hf hab) fun x => StepMono.bind (hg x hab) fun _ => StepMono.rfl _
  let inputs := f n >>= fun x => g n x >>= fun y => pure (x, y)
  have regroup : (f n >>= fun x => g n x >>= fun y => h n x y) =
      (inputs >>= fun p => h n p.1 p.2) := by simp [inputs, bind_assoc]
  rw [regroup]
  rcases hfg.dichotomy_of_ok hok n with fail | ok
  · change inputs = _ at fail
    rw [fail]; rfl
  · change inputs = _ at ok
    rw [ok]; exact hh n

/-! ### Theorem 4: Displayed `Unit` NbE Divergence for ALL Fuel `k : Nat` -/

/-- Displayed-category `PkgTy := @(P) -> [Unit : Type, unit : Unit]` surface term
(September 25, 2025 displayed-category `Unit` note; `repros/repro_divergence.ml`). -/
def displayedPkgTySyn : SynTerm :=
  .annot (.self "P" (.exists_ "Unit" (.var "Type") (.var "Unit"))) (.var "Type")

/-- Displayed-category `P : PkgTy` surface term (`repros/repro_divergence.ml`). -/
def displayedPkgTermSyn : SynTerm :=
  let u := SynTerm.var "Type"
  let p0 := SynTerm.fst (.unfold (.var "P"))
  let p1 := SynTerm.snd (.unfold (.var "P"))
  .annot
    (.fix "P"
      (.pair
        (.self "u"
          (.forall_ "K" (.forall_ "_" p0 u)
            (.forall_ "r" (.apply (.var "K") p1)
              (.apply (.var "K") (.var "u")))))
        (.fix "_" (.lambda "K" (.lambda "r" (.var "r"))))))
    (.var "PkgTy")

/-- Full displayed-category `Unit` program parameterized by a `tail` expression
in scope of `PkgTy`, `P`, and `Unit := P.@.0` (`repros/repro_divergence.ml`). -/
def displayedUnitProgWithTail (tail : SynTerm) : SynTerm :=
  .let_ "PkgTy" displayedPkgTySyn
    (.let_ "P" displayedPkgTermSyn
      (.let_ "Unit" (.fst (.unfold (.var "P"))) tail))

/-- Program checking `PkgTy`, `P`, and `Unit := P.@.0` (with tail `Unit : Type`). -/
def displayedUnitPkgOnly : SynTerm :=
  displayedUnitProgWithTail (.var "Unit")

/-- Full program checking `(x : Unit) => x : (x : Unit) -> Unit` on displayed `Unit`. -/
def displayedUnitIdProg : SynTerm :=
  displayedUnitProgWithTail
    (.annot (.lambda "x" (.var "x")) (.forall_ "x" (.var "Unit") (.var "Unit")))

/-- **Theorem 4a (`displayed_unit_pkg_checks`)**:
The displayed-category `Unit` package (`PkgTy`, `P : PkgTy`, and `Unit := P.@.0`)
is accepted by `inferSkolem` at finite fuel (`fuel = 30`). -/
theorem displayed_unit_pkg_checks :
    ∃ (ct : CoreTerm) (id1 : Nat),
      inferSkolem 30 1 ctx0 displayedUnitPkgOnly = .ok (ct, .univ, id1) :=
  ⟨_, _, rfl⟩

/-- Semantic value of `PkgTy` elaborated in `ctx0` starting at `id0 = 1`. -/
def displayedVPkgTy : Value :=
  .self (.mk (untypeContext ctx0) { id := 4, name := some "P" }
    (.exists_ { id := 6, name := some "Unit" } (.var typeVar0) (.var { id := 6, name := some "Unit" })))

/-- Evaluation environment after binding `PkgTy = displayedVPkgTy`. -/
def displayedEnvAfterPkgTy : Env :=
  .let_ { id := 1, name := some "PkgTy" } displayedVPkgTy (untypeContext ctx0)

def displayedVarPFix : CoreVar := { id := 12, name := some "P" }
def displayedVarU : CoreVar := { id := 13, name := some "u" }
def displayedVarK : CoreVar := { id := 15, name := some "K" }
def displayedVarWild : CoreVar := { id := 17, name := some "_" }
def displayedVarR : CoreVar := { id := 21, name := some "r" }

def displayedBodyU : CoreTerm :=
  .forall_ displayedVarK
    (.forall_ displayedVarWild (.fst (.unfold (.var displayedVarPFix))) (.var typeVar0))
    (.forall_ displayedVarR
      (.apply (.var displayedVarK) (.snd (.unfold (.var displayedVarPFix))))
      (.apply (.var displayedVarK) (.var displayedVarU)))

/-- Core fixpoint encoding the `unit` component of the displayed-category `Unit` package. -/
def displayedUnitFixCore : CoreTerm :=
  .fix { id := 26, name := some "_" }
    (.lambda { id := 27, name := some "K" }
      (.lambda { id := 28, name := some "r" } (.var { id := 28, name := some "r" })))

def displayedVP : Value :=
  .fix (.mk displayedEnvAfterPkgTy displayedVarPFix
    (.pair (.self displayedVarU displayedBodyU) displayedUnitFixCore))

def displayedEnvP : Env :=
  .let_ displayedVarPFix displayedVP displayedEnvAfterPkgTy

/-- Exact semantic value `vUnit` of `Unit := P.@.0`. -/
def vUnit : Value :=
  .self (.mk displayedEnvP displayedVarU displayedBodyU)

def displayedEnvAfterLetP : Env :=
  .let_ { id := 9, name := some "P" } displayedVP displayedEnvAfterPkgTy

private theorem equalState_forall_fst (k id0 : Nat) (rp ep : Value) (rb eb : Closure)
    (h : equalState k id0 rp ep = .error .outOfFuel) :
    equalState (k + 1) id0 (.forall_ rp rb) (.forall_ ep eb) = .error .outOfFuel := by
  dsimp only [equalState, Bind.bind, Except.bind]; rw [h]

private theorem forall_domains_diverge (v : Value) (id : Nat) (cods : List Closure)
    (k : Nat) (loop : ∀ m ≤ k, equalState m id v v = .error .outOfFuel) :
    let ty := cods.foldr (fun cod dom => Value.forall_ dom cod) v
    equalState k id ty ty = .error .outOfFuel := by
  induction cods generalizing k with
  | nil => exact loop k (Nat.le_refl _)
  | cons cod rest ih =>
    cases k with
    | zero => rfl
    | succ k => exact equalState_forall_fst _ _ _ _ _ _ (ih k (fun m hm => loop m (by omega)))

/-- Reflexive conversion diverges with `.error .outOfFuel` (never `.unboundCoreVar`) when opening
a self closure at each fresh neutral exposes that same self type along a finite chain of function
domains. Both the evaluation budget and the chain may depend on the fresh variable. -/
theorem equalState_self_diverges_of_domain_cycle (body : Closure)
    (cycle : ∀ id : Nat, ∃ (n : Nat) (cods : List Closure),
      evalWithArg n body (.var ⟨id, none⟩) =
        .ok (cods.foldr (fun cod dom => Value.forall_ dom cod) (.self body))) (k id : Nat) :
    equalState k id (.self body) (.self body) = .error .outOfFuel := by
  induction k using Nat.strongRecOn generalizing id with
  | ind k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      obtain ⟨n, cods, exposes⟩ := cycle id
      have hfm : FuelMono (fun j => evalWithArg j body (.var ⟨id, none⟩)) :=
        fun hle => evalWithArg_stepMono hle body (.var ⟨id, none⟩)
      dsimp only [equalState, Bind.bind, Except.bind]
      rcases hfm.dichotomy_of_ok exposes m with hfail | hok
      · rw [hfail]
      · rw [hok]
        exact forall_domains_diverge _ _ cods m (fun j hj => ih j (by omega) (id + 1))

/-- The displayed Unit body reaches this cycle in six evaluator levels. -/
theorem vUnit_equalState_diverges (k id0 : Nat) :
    equalState k id0 vUnit vUnit = .error .outOfFuel :=
  equalState_self_diverges_of_domain_cycle _ (fun _ => ⟨6, [_, _], rfl⟩) k id0

/-- **Theorem 4b (`displayed_unit_equal_diverges`)**:
`eval` evaluates `P.@.0` to `.ok vUnit`, and **for every fuel `k : Nat` and
every fresh counter `id0 : Nat`, `equal k id0 vUnit vUnit = .error .outOfFuel`**. -/
theorem displayed_unit_equal_diverges :
    eval 10 displayedEnvAfterLetP (.fst (.unfold (.var { id := 9, name := some "P" }))) = .ok vUnit ∧
    ∀ (k id0 : Nat), equal k id0 vUnit vUnit = .error .outOfFuel :=
  ⟨rfl, fun k id0 => by dsimp only [equal]; rw [vUnit_equalState_diverges]; rfl⟩

/-- Compositional lemma propagating universal `outOfFuel` across `T_let` bindings
whose definition succeeds at some finite fuel. -/
private theorem infer_let_outOfFuel
    {k₀ id0 : Nat} {ctx : Context} {name : String} {arg body : SynTerm}
    (cA : CoreTerm) (vA tyA : Value) (idA : Nat)
    (hStep : (do let r ← (typerAt true k₀).infer (id0 + 1) ctx arg
                 let vArg ← evalCtx k₀ ctx r.1
                 pure (r, vArg)) = .ok ((cA, tyA, idA), vA))
    (hBody : ∀ k' : Nat,
      (typerAt true k').infer idA
        (.let_ ctx { id := id0, name := some name } vA tyA) body = .error .outOfFuel) :
    ∀ k : Nat, (typerAt true k).infer id0 ctx (.let_ name arg body) = .error .outOfFuel
  | 0 => rfl
  | k₁ + 1 => by
      dsimp only [typerAt]
      exact bind2_outOfFuel_of_ok
        (fun n => (typerAt true n).infer (id0 + 1) ctx arg)
        (fun n r => evalCtx n ctx r.1)
        (fun n r vArg => do
          let r2 ← (typerAt true n).infer r.2.2 (.let_ ctx { id := id0, name := some name } vArg r.2.1) body
          pure (CoreTerm.let_ { id := id0, name := some name } r.1 r2.1, r2.2.1, r2.2.2))
        (fun hab => (typerAt_fuelMono true _ _ hab).1 _ _ _)
        (fun r _ _ hab => evalCtx_stepMono hab ctx r.1)
        hStep
        (fun n => by dsimp only [Bind.bind, Except.bind]; rw [hBody n])
        k₁

/-- Conversion of a variable already carrying its expected type is exactly the
reflexivity test on that type. An identity function triggers this test when
its codomain evaluates to its domain at the fresh argument. -/
theorem checkSkolem_id_of_diverging_conversion (A : Value) (cod : Closure) (name : String)
    (returns : ∀ n id, evalWithArg (n + 1) cod (.var ⟨id, some name⟩) = .ok A)
    (loop : ∀ n id, equalState n id A A = .error .outOfFuel) (ctx : Context) (id : Nat) :
    ∀ k, checkSkolem k id ctx (.lambda name (.var name)) (.forall_ A cod) = .error .outOfFuel
  | 0 => rfl
  | 1 => by cases cod; rfl
  | n + 2 => by
    dsimp only [checkSkolem, checkWithSelfSkolem, typerAt, splitForall, evalApply,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [returns n (id + 1)]
    cases n with
    | zero => rfl
    | succ m =>
      simp only [typerAt, lookupCtx, CoreVar.isName, decide_true, ite_true, loop, equalToExcept]

private theorem infer_annot_outOfFuel {k₀ id idA : Nat} {ctx : Context} {tm ann : SynTerm}
    (cA : CoreTerm) (vA : Value)
    (ok : (do let r ← checkSkolem k₀ id ctx ann .univ
              let v ← evalCtx k₀ ctx r.1
              pure (r, v)) = .ok ((cA, idA), vA))
    (diverges : ∀ n, checkSkolem n idA ctx tm vA = .error .outOfFuel) :
    ∀ k, inferSkolem k id ctx (.annot tm ann) = .error .outOfFuel
  | 0 => rfl
  | n + 1 =>
    bind2_outOfFuel_of_ok
      (fun k => checkSkolem k id ctx ann .univ) (fun k r => evalCtx k ctx r.1)
      (fun k r v => do let (ct, last) ← checkSkolem k r.2 ctx tm v; pure (ct, v, last))
      (fun le => (typerAt_fuelMono true _ _ le).2 _ _ _ _ _)
      (fun _ _ _ le => evalCtx_stepMono le _ _) ok
      (fun k => by rw [diverges k]; rfl) n

/-- **Theorem 4c (`displayed_unit_id_never_checks`)**:
Typechecking the identity function `(x : Unit) => x : (x : Unit) -> Unit` on
displayed `Unit` (`displayedUnitIdProg`) runs out of fuel for **every** `k : Nat`. -/
theorem displayed_unit_id_never_checks (k : Nat) :
    inferSkolem k 1 ctx0 displayedUnitIdProg = .error .outOfFuel := by
  simp only [inferSkolem, displayedUnitIdProg, displayedUnitProgWithTail]
  revert k
  refine infer_let_outOfFuel (k₀ := 30) _ displayedVPkgTy .univ 9 rfl ?_
  refine infer_let_outOfFuel (k₀ := 30) _ displayedVP displayedVPkgTy 29 rfl ?_
  refine infer_let_outOfFuel (k₀ := 30) _ vUnit .univ 30 rfl ?_
  let ctxU := Context.let_
    (.let_ (.let_ ctx0 ⟨1, "PkgTy"⟩ displayedVPkgTy .univ) ⟨9, "P"⟩ displayedVP displayedVPkgTy)
    ⟨29, "Unit"⟩ vUnit .univ
  let cod := Closure.mk (untypeContext ctxU) ⟨31, "x"⟩ (.var ⟨29, "Unit"⟩)
  apply infer_annot_outOfFuel (k₀ := 30) (idA := 34) _ (.forall_ vUnit cod) rfl
  exact checkSkolem_id_of_diverging_conversion vUnit cod "x" (fun _ _ => rfl)
    vUnit_equalState_diverges ctxU 34

/-- Combined master statement of Theorem 4 (`displayed_unit_nbe_diverges_for_all_fuel`). -/
theorem displayed_unit_nbe_diverges_for_all_fuel :
    (∃ (ct : CoreTerm) (id1 : Nat),
      inferSkolem 30 1 ctx0 displayedUnitPkgOnly = .ok (ct, .univ, id1)) ∧
    eval 10 displayedEnvAfterLetP (.fst (.unfold (.var { id := 9, name := some "P" }))) = .ok vUnit ∧
    (∀ (k id0 : Nat), equal k id0 vUnit vUnit = .error .outOfFuel) ∧
    (∀ (k : Nat), inferSkolem k 1 ctx0 displayedUnitIdProg = .error .outOfFuel) :=
  ⟨displayed_unit_pkg_checks,
   displayed_unit_equal_diverges.1,
   displayed_unit_equal_diverges.2,
   displayed_unit_id_never_checks⟩

/-! ### Theorem 5: October 12 Displayed Pair Rule Breaks the Self-Typing Invariant -/

def oct12VarBool : CoreVar := { id := 1, name := some "Bool" }
def oct12VarTrue : CoreVar := { id := 2, name := some "true" }
def oct12VarFiber : CoreVar := { id := 3, name := some "Fiber" }
def oct12VarB : CoreVar := { id := 4, name := some "b" }
def oct12VarP : CoreVar := { id := 5, name := some "p" }

/-- Base context `[Type, Bool : Type, true : Bool, Fiber : (_ : Bool) -> Type]`. -/
def oct12BaseCtx : Context :=
  let c1 := Context.def_ ctx0 oct12VarBool .univ
  let c2 := Context.def_ c1 oct12VarTrue (.var oct12VarBool)
  let fiberTy := Value.forall_ (.var oct12VarBool) (.mk (untypeContext c2) oct12VarB .univ)
  Context.def_ c2 oct12VarFiber fiberTy

/-- Dependent pair type `[b : Bool, Fiber b]`. -/
def oct12SigmaTy : Value :=
  .exists_ (.var oct12VarBool)
    (.mk (untypeContext oct12BaseCtx) oct12VarB (.apply (.var oct12VarFiber) (.var oct12VarB)))

/-- Context extending `oct12BaseCtx` with neutral pair `p : [b : Bool, Fiber b]`. -/
def oct12Ctx : Context :=
  .def_ oct12BaseCtx oct12VarP oct12SigmaTy

/-- Actual synthesized type of `S.1 = p.1`: `Fiber(p.0)`. -/
def oct12ActualSndTy : Value :=
  .apply (.var oct12VarFiber) (.fst (.var oct12VarP))

/-- Expected type assigned to `N` in `[true, N] ⇐ [b : Bool, Fiber b]`: `Fiber(true)`. -/
def oct12ExpectedSndTy : Value :=
  .apply (.var oct12VarFiber) (.var oct12VarTrue)

/-- The neutral family applications clash as soon as both heads can be inspected.
The comparison allocates no fresh variables. -/
theorem oct12_equalState_exact (fuel id : Nat) :
    equalState fuel id oct12ActualSndTy oct12ExpectedSndTy =
      (if fuel < 2 then .error .outOfFuel else .ok (false, id)) := by
  match fuel with
  | 0 | 1 => rfl
  | n + 2 => simp only [show ¬ (n + 2 < 2) by omega, ite_false]; rfl

/-- **Theorem 5 (`oct12_pair_rule_breaks_self_invariant`)**:
In `oct12Ctx` (`p : [b : Bool, Fiber b]`):
1. The neutral self `p` synthesizes `[b : Bool, Fiber b]`, and `p.0` synthesizes `Bool`.
2. When checking `[true, N]` against `[b : Bool, Fiber b]` with self `S = p` under
   the October 12 pair rule (`pi_sigma_self.ml`, lines 370–382), `N` is checked with
   sub-self `S.1 = p.1` (whose actual type in `oct12Ctx` is `Fiber(p.0)`) against
   expected type `B(true) = Fiber(true)`.
3. For all `fuel ≥ 2` and `id0 : Nat`, `equal fuel id0 (Fiber(p.0)) (Fiber(true)) = .ok false`
   (definite conversion clash), and for *every* `fuel, id0 : Nat`,
   `equal fuel id0 (Fiber(p.0)) (Fiber(true)) ≠ .ok true`, refuting the invariant
   that `S_sub` has type `T_sub` in `Γ | S_sub ⊢ term ⇐ T_sub`. -/
theorem oct12_pair_rule_breaks_self_invariant :
    -- 1. Root self `p` and first projection `p.0` satisfy the self-typing invariant:
    inferSkolem 10 10 oct12Ctx (.var "p") = .ok (.var oct12VarP, oct12SigmaTy, 10) ∧
    inferSkolem 10 10 oct12Ctx (.fst (.var "p")) = .ok (.fst (.var oct12VarP), .var oct12VarBool, 10) ∧
    -- 2. Sub-self `p.1` synthesizes `Fiber(p.0)` while `B(true)` evaluates to `Fiber(true)`:
    evalSnd (.var oct12VarP) = .snd (.var oct12VarP) ∧
    inferSkolem 10 10 oct12Ctx (.snd (.var "p")) = .ok (.snd (.var oct12VarP), oct12ActualSndTy, 10) ∧
    evalWithArg 10 (.mk (untypeContext oct12BaseCtx) oct12VarB (.apply (.var oct12VarFiber) (.var oct12VarB)))
      (.var oct12VarTrue) = .ok oct12ExpectedSndTy ∧
    -- 3. `Fiber(p.0)` and `Fiber(true)` clash (`.ok false`) at every fuel ≥ 2, and never convert:
    (∀ (k id0 : Nat), equal (k + 2) id0 oct12ActualSndTy oct12ExpectedSndTy = .ok false) ∧
    (∀ (fuel id0 : Nat), equal fuel id0 oct12ActualSndTy oct12ExpectedSndTy ≠ .ok true) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun k id => ?_, fun fuel id => ?_⟩
  · dsimp only [equal]; rw [oct12_equalState_exact]; simp only [show ¬ (k + 2 < 2) by omega, ↓reduceIte]; rfl
  · dsimp only [equal]; rw [oct12_equalState_exact]; split <;> intro h <;> cases h

/-- Concrete Church-boolean instantiation exercising `checkWithSelfSkolem` directly on the
October 12 `.pair` rule: `Bool := (C : Type) -> C -> C -> C`, `true := λ C t f => t`,
`Fiber := λ b => b Type Type False`, so `Fiber true = Type` while `Fiber(p.0)` is a stuck
neutral application that clashes with `Type`. -/
def oct12ExecVarC : CoreVar := { id := 101, name := some "C" }
def oct12ExecVarT : CoreVar := { id := 102, name := some "t" }
def oct12ExecVarF : CoreVar := { id := 103, name := some "f" }
def oct12ExecVarB : CoreVar := { id := 104, name := some "b" }
def oct12ExecVarBool : CoreVar := { id := 105, name := some "Bool" }
def oct12ExecVarTrue : CoreVar := { id := 106, name := some "true" }
def oct12ExecVarFiber : CoreVar := { id := 107, name := some "Fiber" }
def oct12ExecVarP : CoreVar := { id := 108, name := some "p" }

def oct12ChurchBoolVal : Value :=
  .forall_ .univ (.mk (untypeContext ctx0) oct12ExecVarC
    (.forall_ oct12ExecVarT (.var oct12ExecVarC)
      (.forall_ oct12ExecVarF (.var oct12ExecVarC) (.var oct12ExecVarC))))

def oct12ChurchTrueVal : Value :=
  .lambda (.mk (untypeContext ctx0) oct12ExecVarC
    (.lambda oct12ExecVarT (.lambda oct12ExecVarF (.var oct12ExecVarT))))

def oct12ExecVarFalse : CoreVar := { id := 109, name := some "False" }

def oct12FalseVal : Value :=
  .forall_ .univ (.mk (untypeContext ctx0) oct12ExecVarC (.var oct12ExecVarC))

def oct12FiberEnv : Env :=
  .let_ oct12ExecVarFalse oct12FalseVal (untypeContext ctx0)

def oct12FiberClos : Closure :=
  .mk oct12FiberEnv oct12ExecVarB
    (.apply (.apply (.apply (.var oct12ExecVarB) .univ) .univ) (.var oct12ExecVarFalse))

def oct12ExecSigmaTy : Value :=
  .exists_ oct12ChurchBoolVal oct12FiberClos

def oct12ExecCtx : Context :=
  let c0 := Context.let_ ctx0 oct12ExecVarFalse oct12FalseVal .univ
  let c1 := Context.let_ c0 oct12ExecVarBool oct12ChurchBoolVal .univ
  let c2 := Context.let_ c1 oct12ExecVarTrue oct12ChurchTrueVal oct12ChurchBoolVal
  let c3 := Context.let_ c2 oct12ExecVarFiber (.lambda oct12FiberClos)
    (.forall_ oct12ChurchBoolVal (.mk (untypeContext c2) oct12ExecVarB .univ))
  Context.def_ c3 oct12ExecVarP oct12ExecSigmaTy

/-- Actual synthesized type of `p.1` in `oct12ExecCtx`: the stuck neutral `p.0 Type Type False`. -/
def oct12ExecActualSndTy : Value :=
  .apply (.apply (.apply (.fst (.var oct12ExecVarP)) .univ) .univ) oct12FalseVal

/-- **End-to-End Execution of Theorem 5 (`oct12_pair_rule_accepts_illTyped_subSelf`)**:
Directly executing `checkWithSelfSkolem` on `[true, @(u) -> Type]` against `[b : Bool, Fiber b]`
with neutral self `p : [b : Bool, Fiber b]` **succeeds (`.ok`)**, elaborating a self-type whose
binder `u` receives sub-self `p.1` against expected type `Fiber(true) = Type`, even though
`p.1` synthesizes `Fiber(p.0) = p.0 Type Type False` which clashes with `Type` at every fuel `≥ 1`. -/
theorem oct12_pair_rule_accepts_illTyped_subSelf :
    checkWithSelfSkolem 20 200 oct12ExecCtx
      (.pair (.var "true") (.self "u" (.var "Type"))) oct12ExecSigmaTy (some (.var oct12ExecVarP)) =
      .ok (.pair (.var oct12ExecVarTrue)
            (.self { id := 203, name := some "u" } (.var typeVar0)), 205) ∧
    inferSkolem 20 200 oct12ExecCtx (.snd (.var "p")) =
      .ok (.snd (.var oct12ExecVarP), oct12ExecActualSndTy, 200) ∧
    evalWithArg 20 oct12FiberClos oct12ChurchTrueVal = .ok .univ ∧
    (∀ (k id0 : Nat), equal (k + 1) id0 oct12ExecActualSndTy .univ = .ok false) ∧
    (∀ (fuel id0 : Nat), equal fuel id0 oct12ExecActualSndTy .univ ≠ .ok true) := by
  refine ⟨rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
  intro fuel _
  cases fuel <;> (intro h; cases h)

/-- Closed surface `SynTerm` elaborating the October 12 displayed pair witness directly in `ctx0`
(`repros/repro_oct12_pair.ml`): top-level `checkSkolem` on `([true, @(u) -> Type] : [b : Bool, Fiber b])`
introduces a fresh skolem `sk : [b : Bool, Fiber b]` and passes `sk.1 : Fiber(sk.0)` as self to
`@(u) -> Type` against expected type `Fiber(true) = Type`. -/
def oct12ClosedSurfaceTerm : SynTerm :=
  let u := SynTerm.var "Type"
  let churchBoolTy := SynTerm.forall_ "C" u (synArr (.var "C") (synArr (.var "C") (.var "C")))
  let churchTrue := SynTerm.annot (.lambda "C" (.lambda "t" (.lambda "f" (.var "t")))) (.var "Bool")
  let fiberFn := SynTerm.annot
    (.lambda "b" (.apply (.apply (.apply (.var "b") u) u) (.var "False")))
    (synArr (.var "Bool") u)
  .let_ "False" (.annot falseSurfaceTy u)
    (.let_ "Bool" (.annot churchBoolTy u)
      (.let_ "true" churchTrue
        (.let_ "Fiber" fiberFn
          (.annot
            (.pair (.var "true") (.self "u" u))
            (.exists_ "b" (.var "Bool") (.apply (.var "Fiber") (.var "b")))))))

/-- Pure surface elaboration of `oct12ClosedSurfaceTerm` succeeds in `ctx0` under `inferSkolem`. -/
theorem oct12_closed_surface_accepted :
    ∃ (ct : CoreTerm) (ty : Value) (id1 : Nat),
      inferSkolem 35 1 ctx0 oct12ClosedSurfaceTerm = .ok (ct, ty, id1) :=
  ⟨_, _, _, rfl⟩

end DisplayedSelf.Audit.PiSigmaSelf
