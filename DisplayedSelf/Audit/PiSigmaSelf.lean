/-
  DisplayedSelf.Audit.PiSigmaSelf

  Mechanized audit of Eduardo Rafael's `pi_sigma_self.ml` prototype
  (gist `22b1082094e7bfcd09c605db41c79f34`), `pi-sigma-self.md` specification
  (gist `1fc25bd5a03eb51d72ac8eb23e535c42`), and October 12 displayed pair rule
  (`eduardo_oct12_displayed.jpg`).

  Key findings mechanized in this module:
  1. `bootstrap_deadlock_checkNone`: With `check` passing `self = None`
     (`pi_sigma_self.ml`, lines 343–345), checking `@(x) -> B` against `V_univ`
     always fails with `missingSelf`, and no `with_self`-free surface term can
     ever elaborate a `CoreTerm.self` or synthesize/evaluate to a `V_self`
     type in `C_hole` (or in any `V_self`-free context such as `ctx0`).
  2. `false_inhabited_skolem`: Enabling the `check-with-any-self` skolem rule
     (`pi-sigma-self.md`, lines 60–62; `pi_sigma_self.ml` line 344 comment)
     accepts `let loop : (@(_) -> False) = (@(x) => x.@) in loop.@`, inhabiting
     `False := ∀ (C : Type), C`.
  3. `curry_paradox_lambda_guarded`: Even if every fixpoint `@(x) => body` is
     syntactically restricted to have a `λ`-abstraction (`SynTerm.lambda`) at
     its head (ruling out `@(x) => x.@`), the absence of strict positivity still
     permits inhabiting `False` via a closed `λ`-guarded Curry/Lawvere retraction
     package (`curryParadoxTerm`), accepted by `inferSkolem` in finite fuel.
  4. `displayed_unit_nbe_diverges_for_all_fuel`: The displayed-category `Unit`
     package `PkgTy = @(P) -> [Unit : Type, unit : Unit]`,
     `P : PkgTy = @(P) => [ @(u) -> (K : P.@.0 -> Type) -> K(P.@.1) -> K(u), @(_) => λK r => r ]`
     is accepted by `inferSkolem` at finite fuel (`displayed_unit_pkg_checks`),
     yet `Unit := P.@.0` evaluates to a `V_self` closure `vUnit` for which NbE
     conversion `equal k id vUnit vUnit = none` for *every* fuel `k : Nat` and
     fresh counter `id : Nat` (`displayed_unit_equal_diverges`), causing
     typechecking of `(x : Unit) => x : (x : Unit) -> Unit` to run out of fuel
     for *every* `k : Nat` (`displayed_unit_id_never_checks`).
  5. `oct12_pair_rule_breaks_self_invariant`: Under the October 12 displayed
     pair rule (`eduardo_oct12_displayed.jpg`; `pi_sigma_self.ml`, lines 370–382),
     checking `[true, N]` against `[b : Bool, Fiber b]` with neutral pair self
     `p : [b : Bool, Fiber b]` passes sub-self `p.1` (of actual type `Fiber(p.0)`)
     against expected type `Fiber(true)`, and `equal` refutes convertibility of
     `Fiber(p.0)` and `Fiber(true)` (`some false`), breaking the typing invariant
     that `S_sub` has type `T_sub` in `Γ | S_sub ⊢ term ⇐ T_sub`.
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
  | some vn => vn == target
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

/-- Semantic first projection (`Core.eval_fst`, lines 144–145). -/
def evalFst : Value → Value
  | .pair fst _ => fst
  | pair => .fst pair

/-- Semantic second projection (`Core.eval_snd`, lines 147–148). -/
def evalSnd : Value → Value
  | .pair _ snd => snd
  | pair => .snd pair

/-- Fuel-indexed evaluator (`Core.eval`, lines 96–157), structurally recursive
on `fuel` so that concrete evaluations reduce directly in the Lean kernel. -/
def eval : Nat → Env → CoreTerm → Option Value
  | 0, _, _ => none
  | fuel + 1, env, term =>
      match term with
      | .univ => some .univ
      | .var v => lookupEnv env v
      | .let_ v arg body =>
          match eval fuel env arg with
          | none => none
          | some vArg => eval fuel (.let_ v vArg env) body
      | .forall_ v param body =>
          match eval fuel env param with
          | none => none
          | some vParam => some (.forall_ vParam (.mk env v body))
      | .apply funct arg =>
          match eval fuel env funct, eval fuel env arg with
          | some vFunct, some vArg =>
              match vFunct with
              | .lambda (.mk cenv cv cterm) => eval fuel (.let_ cv vArg cenv) cterm
              | other => some (.apply other vArg)
          | _, _ => none
      | .lambda v body =>
          some (.lambda (.mk env v body))
      | .exists_ v fst snd =>
          match eval fuel env fst with
          | none => none
          | some vFst => some (.exists_ vFst (.mk env v snd))
      | .fst pair =>
          match eval fuel env pair with
          | none => none
          | some vPair => some (evalFst vPair)
      | .snd pair =>
          match eval fuel env pair with
          | none => none
          | some vPair => some (evalSnd vPair)
      | .pair fst snd =>
          match eval fuel env fst, eval fuel env snd with
          | some vFst, some vSnd => some (.pair vFst vSnd)
          | _, _ => none
      | .self v body =>
          some (.self (.mk env v body))
      | .unfold fix =>
          match eval fuel env fix with
          | none => none
          | some vFix =>
              match vFix with
              | .fix (.mk cenv cv cterm) => eval fuel (.let_ cv vFix cenv) cterm
              | other => some (.unfold other)
      | .fix v body =>
          some (.fix (.mk env v body))

/-- Evaluate a closure at a semantic argument (`Core.eval_with_arg`, lines 153–156). -/
def evalWithArg (fuel : Nat) : Closure → Value → Option Value
  | .mk env v term, arg => eval fuel (.let_ v arg env) term

/-- Semantic application (`Core.eval_apply`, lines 139–142). -/
def evalApply (fuel : Nat) (funct arg : Value) : Option Value :=
  match funct with
  | .lambda clos => evalWithArg fuel clos arg
  | other => some (.apply other arg)

/-- Semantic fixpoint unfolding (`Core.eval_unfold`, lines 150–151). -/
def evalUnfold (fuel : Nat) (fix : Value) : Option Value :=
  match fix with
  | .fix clos => evalWithArg fuel clos fix
  | other => some (.unfold other)

/-- State-threading NbE conversion checker (`Core.equal` and `Core.equal_closure`,
lines 158–203), threading the fresh variable counter `nextId`. -/
def equalState : Nat → Nat → Value → Value → Option (Bool × Nat)
  | 0, _, _, _ => none
  | fuel + 1, nextId, received, expected =>
      let checkClos (rClos eClos : Closure) (id0 : Nat) : Option (Bool × Nat) :=
        let arg := Value.var { id := id0, name := none }
        match evalWithArg fuel rClos arg, evalWithArg fuel eClos arg with
        | some vr, some ve => equalState fuel (id0 + 1) vr ve
        | _, _ => none
      match received, expected with
      | .univ, .univ => some (true, nextId)
      | .var rv, .var ev => some (CoreVar.equal rv ev, nextId)
      | .forall_ rp rb, .forall_ ep eb =>
          match equalState fuel nextId rp ep with
          | none => none
          | some (false, id1) => some (false, id1)
          | some (true, id1) => checkClos rb eb id1
      | .apply rf ra, .apply ef ea =>
          match equalState fuel nextId rf ef with
          | none => none
          | some (false, id1) => some (false, id1)
          | some (true, id1) => equalState fuel id1 ra ea
      | .lambda rb, .lambda eb =>
          checkClos rb eb nextId
      | .exists_ rf rs, .exists_ ef es =>
          match equalState fuel nextId rf ef with
          | none => none
          | some (false, id1) => some (false, id1)
          | some (true, id1) => checkClos rs es id1
      | .fst rp, .fst ep =>
          equalState fuel nextId rp ep
      | .snd rp, .snd ep =>
          equalState fuel nextId rp ep
      | .pair rf rs, .pair ef es =>
          match equalState fuel nextId rf ef with
          | none => none
          | some (false, id1) => some (false, id1)
          | some (true, id1) => equalState fuel id1 rs es
      | .self rb, .self eb =>
          checkClos rb eb nextId
      | .unfold rf, .unfold ef =>
          equalState fuel nextId rf ef
      | .fix rb, .fix eb =>
          checkClos rb eb nextId
      | _, _ =>
          some (false, nextId)

/-- Fuel-indexed NbE conversion checker (`Core.equal`, lines 158–203):
`some true` = equal, `some false` = clash, `none` = out of fuel. -/
def equal (fuel nextId : Nat) (received expected : Value) : Option Bool :=
  (equalState fuel nextId received expected).map Prod.fst

/-! ### Bidirectional Typechecker (`Typer`, `pi_sigma_self.ml` lines 225–421) -/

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

/-- Errors raised by `Core.split_*`, `Core.equal`, `Typer`, or fuel exhaustion. -/
inductive TyError where
  | outOfFuel
  | missingSelf
  | lookupUnknown (name : String)
  | cannotInfer
  | expectedUniv
  | expectedForall
  | expectedExists
  | expectedSelf
  | equalClash
  deriving Repr, DecidableEq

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

def evalToExcept : Option Value → Except TyError Value
  | some v => .ok v
  | none => .error .outOfFuel

def evalCtx (fuel : Nat) (ctx : Context) (term : CoreTerm) : Except TyError Value :=
  evalToExcept (eval fuel (untypeContext ctx) term)

def equalToExcept : Option (Bool × Nat) → Except TyError Nat
  | none => .error .outOfFuel
  | some (false, _) => .error .equalClash
  | some (true, id') => .ok id'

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
              let vRes ← evalToExcept (evalWithArg fuel bodyClos vArg)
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
              let vRes ← evalToExcept (evalWithArg fuel sndClos (evalFst vPair))
              pure (.snd cPair, vRes, id1)
          | .unfold fix => do
              let (cFix, vSelf, id1) ← prev.infer id0 ctx fix
              let bodyClos ← splitSelf vSelf
              let vFix ← evalCtx fuel ctx cFix
              let vRes ← evalToExcept (evalWithArg fuel bodyClos vFix)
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
              let expBody ← evalToExcept (evalWithArg fuel bodyClos arg)
              let self' ←
                match self with
                | none => .ok none
                | some s => do
                    let sa ← evalToExcept (evalApply fuel s arg)
                    pure (some sa)
              let (cBody, id1) ← prev.checkWithSelf (id0 + 1) (.def_ ctx v paramTy) body expBody self'
              pure (.lambda v cBody, id1)
          | .pair fst snd => do
              let (fstTy, sndClos) ← splitExists expected
              let (cFst, id1) ← prev.checkWithSelf id0 ctx fst fstTy (self.map evalFst)
              let vFst ← evalCtx fuel ctx cFst
              let sndTy ← evalToExcept (evalWithArg fuel sndClos vFst)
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
              let expBody ← evalToExcept (evalWithArg fuel bodyClos selfVal)
              let selfUnf ← evalToExcept (evalUnfold fuel selfVal)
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
  | .hole, h => by cases h
  | .let_ hArg hRest, h => by
      simp only [lookupEnv] at h
      split at h
      · cases h; exact hArg
      · exact lookupEnv_noSelf hRest h

private theorem evalFst_noSelf {v : Value} (hv : ValNoSelf v) : ValNoSelf (evalFst v) := by
  cases v with
  | pair _ _ =>
      cases hv with
      | pair hFst _ => exact hFst
  | _ => exact .fst hv

private theorem evalSnd_noSelf {v : Value} (hv : ValNoSelf v) : ValNoSelf (evalSnd v) := by
  cases v with
  | pair _ _ =>
      cases hv with
      | pair _ hSnd => exact hSnd
  | _ => exact .snd hv

theorem eval_preserves_noSelf {fuel : Nat} {env : Env} {term : CoreTerm} {val : Value}
    (henv : EnvNoSelf env) (hterm : coreNoSelf term = true) (heval : eval fuel env term = some val) :
    ValNoSelf val := by
  induction fuel generalizing env term val with
  | zero => cases heval
  | succ k ih =>
      cases term with
      | univ =>
          cases heval
          exact .univ
      | var v =>
          exact lookupEnv_noSelf henv heval
      | let_ v arg body =>
          simp only [coreNoSelf, Bool.and_eq_true] at hterm
          simp only [eval] at heval
          cases hArg : eval k env arg with
          | none => rw [hArg] at heval; cases heval
          | some vArg =>
              rw [hArg] at heval
              exact ih (.let_ (ih henv hterm.1 hArg) henv) hterm.2 heval
      | forall_ v param body =>
          simp only [coreNoSelf, Bool.and_eq_true] at hterm
          simp only [eval] at heval
          cases hParam : eval k env param with
          | none => rw [hParam] at heval; cases heval
          | some vParam =>
              rw [hParam] at heval
              cases heval
              exact .forall_ (ih henv hterm.1 hParam) (.mk henv hterm.2)
      | apply funct arg =>
          simp only [coreNoSelf, Bool.and_eq_true] at hterm
          simp only [eval] at heval
          cases hF : eval k env funct with
          | none => rw [hF] at heval; cases heval
          | some vFunct =>
              cases hA : eval k env arg with
              | none => rw [hF, hA] at heval; cases heval
              | some vArg =>
                  rw [hF, hA] at heval
                  have hvF := ih henv hterm.1 hF
                  have hvA := ih henv hterm.2 hA
                  cases vFunct with
                  | lambda clos =>
                      cases clos with
                      | mk cenv cv cterm =>
                          cases hvF with
                          | lambda hclos =>
                              cases hclos with
                              | mk hcenv hcterm =>
                                  exact ih (.let_ hvA hcenv) hcterm heval
                  | _ =>
                      cases heval
                      exact .apply hvF hvA
      | lambda v body =>
          cases heval
          exact .lambda (.mk henv hterm)
      | exists_ v fst snd =>
          simp only [coreNoSelf, Bool.and_eq_true] at hterm
          simp only [eval] at heval
          cases hFst : eval k env fst with
          | none => rw [hFst] at heval; cases heval
          | some vFst =>
              rw [hFst] at heval
              cases heval
              exact .exists_ (ih henv hterm.1 hFst) (.mk henv hterm.2)
      | fst pair =>
          simp only [coreNoSelf] at hterm
          simp only [eval] at heval
          cases hP : eval k env pair with
          | none => rw [hP] at heval; cases heval
          | some vPair =>
              rw [hP] at heval
              cases heval
              exact evalFst_noSelf (ih henv hterm hP)
      | snd pair =>
          simp only [coreNoSelf] at hterm
          simp only [eval] at heval
          cases hP : eval k env pair with
          | none => rw [hP] at heval; cases heval
          | some vPair =>
              rw [hP] at heval
              cases heval
              exact evalSnd_noSelf (ih henv hterm hP)
      | pair fst snd =>
          simp only [coreNoSelf, Bool.and_eq_true] at hterm
          simp only [eval] at heval
          cases hF : eval k env fst with
          | none => rw [hF] at heval; cases heval
          | some vFst =>
              cases hS : eval k env snd with
              | none => rw [hF, hS] at heval; cases heval
              | some vSnd =>
                  rw [hF, hS] at heval
                  cases heval
                  exact .pair (ih henv hterm.1 hF) (ih henv hterm.2 hS)
      | self _ _ =>
          cases hterm
      | unfold fix =>
          simp only [coreNoSelf] at hterm
          simp only [eval] at heval
          cases hF : eval k env fix with
          | none => rw [hF] at heval; cases heval
          | some vFix =>
              rw [hF] at heval
              have hvF := ih henv hterm hF
              cases vFix with
              | fix clos =>
                  cases clos with
                  | mk cenv cv cterm =>
                      cases hvF with
                      | fix hclos =>
                          cases hclos with
                          | mk hcenv hcterm =>
                              exact ih (.let_ (.fix (.mk hcenv hcterm)) hcenv) hcterm heval
              | _ =>
                  cases heval
                  exact .unfold hvF
      | fix v body =>
          cases heval
          exact .fix (.mk henv hterm)

private theorem untypeContext_noSelf {ctx : Context} (h : CtxNoSelf ctx) :
    EnvNoSelf (untypeContext ctx) := by
  induction h with
  | hole => exact .hole
  | def_ _ _ ih => exact .let_ (.var _) ih
  | let_ _ harg _ ih => exact .let_ harg ih

private theorem lookupCtx_noSelf {ctx : Context} {name : String} {v : CoreVar} {ty : Value}
    (hctx : CtxNoSelf ctx) (hl : lookupCtx ctx name = some (v, ty)) : ValNoSelf ty := by
  induction hctx with
  | hole => cases hl
  | def_ _ hty ih =>
      simp only [lookupCtx] at hl
      split at hl
      · cases hl; exact hty
      · exact ih hl
  | let_ _ _ hty ih =>
      simp only [lookupCtx] at hl
      split at hl
      · cases hl; exact hty
      · exact ih hl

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

private theorem evalCtx_holdsNoSelf {fuel : Nat} {ctx : Context} {ct : CoreTerm}
    (hctx : CtxNoSelf ctx) (hct : coreNoSelf ct = true) :
    HoldsOnOk ValNoSelf (evalCtx fuel ctx ct) := by
  simp only [evalCtx, evalToExcept]
  cases hv : eval fuel (untypeContext ctx) ct with
  | none => trivial
  | some v => exact eval_preserves_noSelf (untypeContext_noSelf hctx) hct hv

private theorem evalWithArg_holdsNoSelf {fuel : Nat} {clos : Closure} {arg : Value}
    (hclos : ClosNoSelf clos) (harg : ValNoSelf arg) :
    HoldsOnOk ValNoSelf (evalToExcept (evalWithArg fuel clos arg)) := by
  cases clos with
  | mk env cv term =>
      cases hclos with
      | mk henv hterm =>
          simp only [evalWithArg, evalToExcept]
          cases hv : eval fuel (.let_ cv arg env) term with
          | none => trivial
          | some v => exact eval_preserves_noSelf (.let_ harg henv) hterm hv

/-- Under `useSkolem = false` (`checkNone`), no `with_self`-free surface term can
ever elaborate a `CoreTerm.self` or infer a `Value.self` type from a `V_self`-free
context. -/
theorem typerNone_preserves_noSelf (fuel : Nat) :
    (∀ (id0 : Nat) (ctx : Context) (term : SynTerm),
      CtxNoSelf ctx → noWithSelf term = true →
      HoldsOnOk (fun r => coreNoSelf r.1 = true ∧ ValNoSelf r.2.1)
        ((typerAt false fuel).infer id0 ctx term)) ∧
    (∀ (id0 : Nat) (ctx : Context) (term : SynTerm) (expected : Value),
      CtxNoSelf ctx → noWithSelf term = true → ValNoSelf expected →
      HoldsOnOk (fun r => coreNoSelf r.1 = true)
        ((typerAt false fuel).checkWithSelf id0 ctx term expected none)) := by
  induction fuel with
  | zero =>
      exact ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩
  | succ k ih =>
      obtain ⟨ihInf, ihChk⟩ := ih
      refine ⟨?_, ?_⟩
      · intro id0 ctx term hctx hnw
        cases term with
        | var name =>
            simp only [typerAt]
            cases hl : lookupCtx ctx name with
            | none => trivial
            | some p => exact ⟨rfl, lookupCtx_noSelf hctx hl⟩
        | let_ name arg body =>
            simp only [noWithSelf, Bool.and_eq_true] at hnw
            dsimp only [typerAt]
            refine HoldsOnOk.bind (ihInf _ _ _ hctx hnw.1) fun r1 hr1 => ?_
            refine HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hr1.1) fun vArg hvArg => ?_
            refine HoldsOnOk.bind (ihInf _ _ _ (.let_ hctx hvArg hr1.2) hnw.2) fun r2 hr2 => ?_
            exact ⟨by simp [coreNoSelf, hr1.1, hr2.1], hr2.2⟩
        | annot tm ann =>
            simp only [noWithSelf, Bool.and_eq_true] at hnw
            dsimp only [typerAt, ite_false]
            refine HoldsOnOk.bind (ihChk _ _ _ .univ hctx hnw.2 .univ) fun r1 hr1 => ?_
            refine HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hr1) fun vAnn hvAnn => ?_
            refine HoldsOnOk.bind (ihChk _ _ _ vAnn hctx hnw.1 hvAnn) fun r2 hr2 => ?_
            exact ⟨hr2, hvAnn⟩
        | withSelf _ _ =>
            cases hnw
        | forall_ name param body =>
            simp only [noWithSelf, Bool.and_eq_true] at hnw
            dsimp only [typerAt, ite_false]
            refine HoldsOnOk.bind (ihChk _ _ _ .univ hctx hnw.1 .univ) fun r1 hr1 => ?_
            refine HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hr1) fun vP hvP => ?_
            refine HoldsOnOk.bind (ihChk _ _ _ .univ (.def_ hctx hvP) hnw.2 .univ) fun r2 hr2 => ?_
            exact ⟨by simp [coreNoSelf, hr1, hr2], .univ⟩
        | apply fn arg =>
            simp only [noWithSelf, Bool.and_eq_true] at hnw
            dsimp only [typerAt, ite_false]
            refine HoldsOnOk.bind (ihInf _ _ _ hctx hnw.1) fun r1 hr1 => ?_
            rcases r1 with ⟨c1, v1, id1⟩
            rcases hr1 with ⟨hc1, hv1⟩
            cases v1 with
            | forall_ pTy bClos =>
                cases hv1 with
                | forall_ hpTy hbClos =>
                    dsimp only [splitForall]
                    refine HoldsOnOk.bind (P := fun p => ValNoSelf p.1 ∧ ClosNoSelf p.2) ⟨hpTy, hbClos⟩ fun p hp => ?_
                    refine HoldsOnOk.bind (ihChk _ _ _ p.1 hctx hnw.2 hp.1) fun r2 hr2 => ?_
                    refine HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hr2) fun vArg hvArg => ?_
                    refine HoldsOnOk.bind (evalWithArg_holdsNoSelf hp.2 hvArg) fun vRes hvRes => ?_
                    exact ⟨by simp [coreNoSelf, hc1, hr2], hvRes⟩
            | _ => trivial
        | exists_ name fst snd =>
            simp only [noWithSelf, Bool.and_eq_true] at hnw
            dsimp only [typerAt, ite_false]
            refine HoldsOnOk.bind (ihChk _ _ _ .univ hctx hnw.1 .univ) fun r1 hr1 => ?_
            refine HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hr1) fun vF hvF => ?_
            refine HoldsOnOk.bind (ihChk _ _ _ .univ (.def_ hctx hvF) hnw.2 .univ) fun r2 hr2 => ?_
            exact ⟨by simp [coreNoSelf, hr1, hr2], .univ⟩
        | fst pair =>
            simp only [noWithSelf] at hnw
            dsimp only [typerAt]
            refine HoldsOnOk.bind (ihInf _ _ _ hctx hnw) fun r1 hr1 => ?_
            rcases r1 with ⟨c1, v1, id1⟩
            rcases hr1 with ⟨hc1, hv1⟩
            cases v1 with
            | exists_ _ _ =>
                cases hv1 with
                | exists_ hfTy _ => exact ⟨hc1, hfTy⟩
            | _ => trivial
        | snd pair =>
            simp only [noWithSelf] at hnw
            dsimp only [typerAt]
            refine HoldsOnOk.bind (ihInf _ _ _ hctx hnw) fun r1 hr1 => ?_
            rcases r1 with ⟨c1, v1, id1⟩
            rcases hr1 with ⟨hc1, hv1⟩
            cases v1 with
            | exists_ _ _ =>
                cases hv1 with
                | exists_ _ hsClos =>
                    dsimp only [splitExists]
                    refine HoldsOnOk.bind (P := fun p : Value × Closure => ClosNoSelf p.2) hsClos fun p hp => ?_
                    refine HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hc1) fun vPair hvPair => ?_
                    refine HoldsOnOk.bind (evalWithArg_holdsNoSelf hp (evalFst_noSelf hvPair)) fun vRes hvRes => ?_
                    exact ⟨hc1, hvRes⟩
            | _ => trivial
        | unfold fix =>
            simp only [noWithSelf] at hnw
            dsimp only [typerAt]
            refine HoldsOnOk.bind (ihInf _ _ _ hctx hnw) fun r1 hr1 => ?_
            rcases r1 with ⟨c1, v1, id1⟩
            rcases hr1 with ⟨_, hv1⟩
            cases v1 with
            | self _ => cases hv1
            | _ => trivial
        | lambda _ _ | pair _ _ | self _ _ | fix _ _ =>
            trivial
      · intro id0 ctx term expected hctx hnw hexp
        have fallback :
            HoldsOnOk (fun r : CoreTerm × Nat => coreNoSelf r.1 = true)
              (do let (cTerm, received, id1) ← (typerAt false k).infer id0 ctx term
                  let id2 ← equalToExcept (equalState k id1 received expected)
                  pure (cTerm, id2)) := by
          refine HoldsOnOk.bind (ihInf _ _ _ hctx hnw) fun r1 hr1 => ?_
          rcases r1 with ⟨c1, v1, id1⟩
          dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          cases equalToExcept (equalState k id1 v1 expected) with
          | error _ => trivial
          | ok _ => exact hr1.1
        cases term with
        | let_ name arg body =>
            simp only [noWithSelf, Bool.and_eq_true] at hnw
            dsimp only [typerAt]
            refine HoldsOnOk.bind (ihInf _ _ _ hctx hnw.1) fun r1 hr1 => ?_
            refine HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hr1.1) fun vArg hvArg => ?_
            refine HoldsOnOk.bind (ihChk _ _ _ expected (.let_ hctx hvArg hr1.2) hnw.2 hexp) fun r2 hr2 => ?_
            show (coreNoSelf r1.1 && coreNoSelf r2.1) = true
            rw [hr1.1, hr2]
            rfl
        | lambda name body =>
            simp only [noWithSelf] at hnw
            dsimp only [typerAt]
            cases expected with
            | forall_ pTy bClos =>
                cases hexp with
                | forall_ hpTy hbClos =>
                    dsimp only [splitForall]
                    refine HoldsOnOk.bind (P := fun p => ValNoSelf p.1 ∧ ClosNoSelf p.2) ⟨hpTy, hbClos⟩ fun p hp => ?_
                    refine HoldsOnOk.bind (evalWithArg_holdsNoSelf hp.2 (.var _)) fun expB hexpB => ?_
                    refine HoldsOnOk.bind (P := fun o => o = none) rfl fun self' hself' => ?_
                    subst hself'
                    refine HoldsOnOk.bind (ihChk _ _ _ expB (.def_ hctx hp.1) hnw hexpB) fun r2 hr2 => ?_
                    exact hr2
            | _ => trivial
        | pair fst snd =>
            simp only [noWithSelf, Bool.and_eq_true] at hnw
            dsimp only [typerAt, Option.map]
            cases expected with
            | exists_ fTy sClos =>
                cases hexp with
                | exists_ hfTy hsClos =>
                    dsimp only [splitExists]
                    refine HoldsOnOk.bind (P := fun p => ValNoSelf p.1 ∧ ClosNoSelf p.2) ⟨hfTy, hsClos⟩ fun p hp => ?_
                    refine HoldsOnOk.bind (ihChk _ _ _ p.1 hctx hnw.1 hp.1) fun r1 hr1 => ?_
                    refine HoldsOnOk.bind (evalCtx_holdsNoSelf hctx hr1) fun vFst hvFst => ?_
                    refine HoldsOnOk.bind (evalWithArg_holdsNoSelf hp.2 hvFst) fun sndTy hsndTy => ?_
                    refine HoldsOnOk.bind (ihChk _ _ _ sndTy hctx hnw.2 hsndTy) fun r2 hr2 => ?_
                    show (coreNoSelf r1.1 && coreNoSelf r2.1) = true
                    rw [hr1, hr2]
                    rfl
            | _ => trivial
        | self _ _ =>
            dsimp only [typerAt]
            cases expected <;> trivial
        | fix _ _ =>
            dsimp only [typerAt]
            cases expected with
            | self _ => cases hexp
            | _ => trivial
        | var _ | annot _ _ | withSelf _ _ | forall_ _ _ _ | apply _ _
        | exists_ _ _ _ | fst _ | snd _ | unfold _ =>
            dsimp only [typerAt]
            exact fallback

/-- Non-self surface terms typecheck normally in `ctx0` under `inferNone`. -/
theorem inferNone_nonSelf_inhabited :
    ∃ ct ty id1,
      inferNone 20 1 ctx0
        (.annot (.lambda "x" (.var "x")) (.forall_ "x" (.var "Type") (.var "Type"))) =
        .ok (ct, ty, id1) :=
  ⟨_, _, _, rfl⟩

/-- **Theorem 1 (`bootstrap_deadlock_checkNone`)**:
1. Checking any `@(x) -> B` against `V_univ` under `checkNone` (`self = None`)
   immediately fails with `.missingSelf`.
2. In `Context.hole` (and in `ctx0`, or any `CtxNoSelf` context), no `with_self`-free
   surface term can ever elaborate a core term containing `CoreTerm.self`,
   synthesize a `Value.self` type, or evaluate to a `Value.self` value. -/
theorem bootstrap_deadlock_checkNone :
    (∀ (fuel id0 : Nat) (ctx : Context) (x : String) (B : SynTerm),
      checkNone (fuel + 1) id0 ctx (.self x B) .univ = .error .missingSelf) ∧
    (∀ {fuel evalFuel id0 id1 : Nat} {term : SynTerm} {ct : CoreTerm} {ty val : Value},
      noWithSelf term = true →
      inferNone fuel id0 .hole term = .ok (ct, ty, id1) →
      coreNoSelf ct = true ∧ ValNoSelf ty ∧
        (eval evalFuel .hole ct = some val → ValNoSelf val)) ∧
    (∀ {fuel evalFuel id0 id1 : Nat} {term : SynTerm} {ct : CoreTerm} {ty val : Value},
      noWithSelf term = true →
      inferNone fuel id0 ctx0 term = .ok (ct, ty, id1) →
      coreNoSelf ct = true ∧ ValNoSelf ty ∧
        (eval evalFuel (untypeContext ctx0) ct = some val → ValNoSelf val)) := by
  refine ⟨fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro fuel evalFuel id0 id1 term ct ty val hnw hinf
    have hok := (typerNone_preserves_noSelf fuel).1 id0 .hole term .hole hnw
    simp only [inferNone] at hinf
    rw [hinf] at hok
    exact ⟨hok.1, hok.2, fun hev => eval_preserves_noSelf .hole hok.1 hev⟩
  · intro fuel evalFuel id0 id1 term ct ty val hnw hinf
    have hctx0 : CtxNoSelf ctx0 := .let_ .hole .univ .univ
    have hok := (typerNone_preserves_noSelf fuel).1 id0 ctx0 term hctx0 hnw
    simp only [inferNone] at hinf
    rw [hinf] at hok
    exact ⟨hok.1, hok.2, fun hev => eval_preserves_noSelf (untypeContext_noSelf hctx0) hok.1 hev⟩

/-! ### Theorem 2: Logical Inconsistency Under `checkSkolem` (`False` Inhabited) -/

/-- `False := ∀ (C : Type), C`. -/
def falseSurfaceTy : SynTerm :=
  .forall_ "C" (.var "Type") (.var "C")

/-- `let loop : (@(_) -> False) = (@(x) => x.@) in (loop.@ : False)`
(`run_pss_skolem.ml`, lines 434–437). -/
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

/-- Closed `λ`-guarded Curry/Lawvere retraction paradox (`curryParadoxTerm`). -/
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

theorem eval_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {env : Env} {t : CoreTerm} {v : Value}
    (h : eval k₁ env t = some v) : eval k₂ env t = some v := by
  induction k₁ generalizing k₂ env t v with
  | zero => cases h
  | succ n ih =>
      cases k₂ with
      | zero => omega
      | succ m =>
          have hnm : n ≤ m := by omega
          cases t with
          | univ | var _ | lambda _ _ | self _ _ | fix _ _ => exact h
          | let_ cv arg body =>
              simp only [eval] at h ⊢
              cases hA : eval n env arg with
              | none => rw [hA] at h; cases h
              | some vA =>
                  rw [hA] at h
                  rw [ih hnm hA]
                  exact ih hnm h
          | forall_ cv param body =>
              simp only [eval] at h ⊢
              cases hP : eval n env param with
              | none => rw [hP] at h; cases h
              | some vP =>
                  rw [hP] at h
                  rw [ih hnm hP]
                  exact h
          | apply fn arg =>
              simp only [eval] at h ⊢
              cases hF : eval n env fn with
              | none => rw [hF] at h; cases h
              | some vF =>
                  cases hA : eval n env arg with
                  | none => rw [hF, hA] at h; cases h
                  | some vA =>
                      rw [hF, hA] at h
                      rw [ih hnm hF, ih hnm hA]
                      cases vF with
                      | lambda clos =>
                          cases clos with
                          | mk cenv cv cterm => exact ih hnm h
                      | _ => exact h
          | exists_ cv fst snd =>
              simp only [eval] at h ⊢
              cases hF : eval n env fst with
              | none => rw [hF] at h; cases h
              | some vF =>
                  rw [hF] at h
                  rw [ih hnm hF]
                  exact h
          | fst pair =>
              simp only [eval] at h ⊢
              cases hP : eval n env pair with
              | none => rw [hP] at h; cases h
              | some vP =>
                  rw [hP] at h
                  rw [ih hnm hP]
                  exact h
          | snd pair =>
              simp only [eval] at h ⊢
              cases hP : eval n env pair with
              | none => rw [hP] at h; cases h
              | some vP =>
                  rw [hP] at h
                  rw [ih hnm hP]
                  exact h
          | pair fst snd =>
              simp only [eval] at h ⊢
              cases hF : eval n env fst with
              | none => rw [hF] at h; cases h
              | some vF =>
                  cases hS : eval n env snd with
                  | none => rw [hF, hS] at h; cases h
                  | some vS =>
                      rw [hF, hS] at h
                      rw [ih hnm hF, ih hnm hS]
                      exact h
          | unfold fix =>
              simp only [eval] at h ⊢
              cases hF : eval n env fix with
              | none => rw [hF] at h; cases h
              | some vF =>
                  rw [hF] at h
                  rw [ih hnm hF]
                  cases vF with
                  | fix clos =>
                      cases clos with
                      | mk cenv cv cterm => exact ih hnm h
                  | _ => exact h

theorem equalState_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {id0 : Nat} {v₁ v₂ : Value}
    {res : Bool × Nat} (h : equalState k₁ id0 v₁ v₂ = some res) :
    equalState k₂ id0 v₁ v₂ = some res := by
  induction k₁ generalizing k₂ id0 v₁ v₂ res with
  | zero => cases h
  | succ n ih =>
      cases k₂ with
      | zero => omega
      | succ m =>
          have hnm : n ≤ m := by omega
          have closMono :
              ∀ (rc ec : Closure) (idC : Nat),
                (let arg := Value.var { id := idC, name := none }
                 match evalWithArg n rc arg, evalWithArg n ec arg with
                 | some vr, some ve => equalState n (idC + 1) vr ve
                 | _, _ => none) = some res →
                (let arg := Value.var { id := idC, name := none }
                 match evalWithArg m rc arg, evalWithArg m ec arg with
                 | some vr, some ve => equalState m (idC + 1) vr ve
                 | _, _ => none) = some res := by
            intro rc ec idC hc
            cases rc with
            | mk renv rv rterm =>
                cases ec with
                | mk eenv ev eterm =>
                    dsimp only [evalWithArg] at hc ⊢
                    cases hr : eval n (.let_ rv (.var { id := idC, name := none }) renv) rterm with
                    | none => rw [hr] at hc; cases hc
                    | some vr =>
                        cases he : eval n (.let_ ev (.var { id := idC, name := none }) eenv) eterm with
                        | none => rw [hr, he] at hc; cases hc
                        | some ve =>
                            rw [hr, he] at hc
                            rw [eval_mono hnm hr, eval_mono hnm he]
                            exact ih hnm hc
          cases v₁ <;> cases v₂ <;> dsimp only [equalState] at h ⊢ <;> try exact h
          case forall_.forall_ rp rb ep eb =>
            cases h1 : equalState n id0 rp ep with
            | none => rw [h1] at h; cases h
            | some p1 =>
                rcases p1 with ⟨b1, id1⟩
                rw [h1] at h
                rw [ih hnm h1]
                cases b1
                · exact h
                · exact closMono rb eb id1 h
          case apply.apply rf ra ef ea =>
            cases h1 : equalState n id0 rf ef with
            | none => rw [h1] at h; cases h
            | some p1 =>
                rcases p1 with ⟨b1, id1⟩
                rw [h1] at h
                rw [ih hnm h1]
                cases b1
                · exact h
                · exact ih hnm h
          case lambda.lambda rb eb => exact closMono rb eb id0 h
          case exists_.exists_ rf rs ef es =>
            cases h1 : equalState n id0 rf ef with
            | none => rw [h1] at h; cases h
            | some p1 =>
                rcases p1 with ⟨b1, id1⟩
                rw [h1] at h
                rw [ih hnm h1]
                cases b1
                · exact h
                · exact closMono rs es id1 h
          case fst.fst rp ep => exact ih hnm h
          case snd.snd rp ep => exact ih hnm h
          case pair.pair rf rs ef es =>
            cases h1 : equalState n id0 rf ef with
            | none => rw [h1] at h; cases h
            | some p1 =>
                rcases p1 with ⟨b1, id1⟩
                rw [h1] at h
                rw [ih hnm h1]
                cases b1
                · exact h
                · exact ih hnm h
          case self.self rb eb => exact closMono rb eb id0 h
          case unfold.unfold rf ef => exact ih hnm h
          case fix.fix rb eb => exact closMono rb eb id0 h

/-- Pointwise non-`outOfFuel` persistence from `x₁` to `x₂`. -/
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
      rw [hx1] at h1
      subst h1
      have hne' : (Except.error e : Except TyError α) ≠ .error .outOfFuel := by
        intro heq
        apply hne
        cases heq
        rfl
      rw [hx _ hx1 hne']
  | ok a =>
      rw [hx1] at h1
      have hx2 : x₂ = .ok a := hx _ hx1 (fun h => by cases h)
      rw [hx2]
      exact hg a r h1 hne

private theorem evalOpt_stepMono {o₁ o₂ : Option Value}
    (ho : ∀ {v : Value}, o₁ = some v → o₂ = some v) :
    StepMono (evalToExcept o₁) (evalToExcept o₂) := by
  intro r h1 hne
  cases h : o₁ with
  | none => rw [h] at h1; exact absurd h1.symm hne
  | some v => rw [h] at h1; subst h1; rw [ho h]

private theorem evalCtx_stepMono {n m : Nat} (hnm : n ≤ m) (ctx : Context) (ct : CoreTerm) :
    StepMono (evalCtx n ctx ct) (evalCtx m ctx ct) :=
  evalOpt_stepMono (fun hv => eval_mono hnm hv)

private theorem evalWithArg_stepMono {n m : Nat} (hnm : n ≤ m) (clos : Closure) (arg : Value) :
    StepMono (evalToExcept (evalWithArg n clos arg)) (evalToExcept (evalWithArg m clos arg)) := by
  cases clos with
  | mk env v term => exact evalOpt_stepMono (fun hv => eval_mono hnm hv)

private theorem evalApply_stepMono {n m : Nat} (hnm : n ≤ m) (s arg : Value) :
    StepMono (evalToExcept (evalApply n s arg)) (evalToExcept (evalApply m s arg)) := by
  cases s with
  | lambda clos => exact evalWithArg_stepMono hnm clos arg
  | _ => exact StepMono.rfl _

private theorem evalUnfold_stepMono {n m : Nat} (hnm : n ≤ m) (s : Value) :
    StepMono (evalToExcept (evalUnfold n s)) (evalToExcept (evalUnfold m s)) := by
  cases s with
  | fix clos => exact evalWithArg_stepMono hnm clos (.fix clos)
  | _ => exact StepMono.rfl _

private theorem equal_stepMono {n m : Nat} (hnm : n ≤ m) (id0 : Nat) (v₁ v₂ : Value) :
    StepMono (equalToExcept (equalState n id0 v₁ v₂)) (equalToExcept (equalState m id0 v₁ v₂)) := by
  intro r h1 hne
  cases heq : equalState n id0 v₁ v₂ with
  | none => rw [heq] at h1; exact absurd h1.symm hne
  | some p => rw [heq] at h1; subst h1; rw [equalState_mono hnm heq]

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
      intro k₂ _
      refine ⟨fun _ _ _ _ h hne => absurd h.symm hne,
              fun _ _ _ _ _ _ h hne => absurd h.symm hne⟩
  | succ n ih =>
      intro k₂ hle
      cases k₂ with
      | zero => omega
      | succ m =>
          have hnm : n ≤ m := by omega
          obtain ⟨ihInf, ihChk⟩ := ih m hnm
          have ihChkAux :
              ∀ (id0 : Nat) (ctx : Context) (tm : SynTerm) (exp : Value),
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
            intro id0 ctx tm exp
            cases useSkolem <;> exact ihChk _ _ _ _ _
          refine ⟨?_, ?_⟩
          · intro id0 ctx term
            cases term with
            | var _ | lambda _ _ | pair _ _ | self _ _ | fix _ _ =>
                exact StepMono.rfl _
            | let_ name arg body =>
                dsimp only [typerAt]
                exact StepMono.bind (ihInf _ _ _) fun r1 =>
                  StepMono.bind (evalCtx_stepMono hnm ctx r1.1) fun vArg =>
                    StepMono.bind (ihInf _ _ _) fun _ => StepMono.rfl _
            | annot tm ann =>
                dsimp only [typerAt]
                exact StepMono.bind (ihChkAux _ _ _ _) fun r1 =>
                  StepMono.bind (evalCtx_stepMono hnm ctx r1.1) fun vAnn =>
                    StepMono.bind (ihChkAux _ _ _ _) fun _ => StepMono.rfl _
            | withSelf tm selfSyn =>
                dsimp only [typerAt]
                exact StepMono.bind (ihInf _ _ _) fun r1 =>
                  StepMono.bind (evalCtx_stepMono hnm ctx r1.1) fun vSelf =>
                    StepMono.bind (ihChk _ _ _ _ _) fun r2 =>
                      StepMono.bind (evalCtx_stepMono hnm ctx r2.1) fun vTerm =>
                        StepMono.bind (equal_stepMono hnm r2.2 vTerm vSelf) fun _ => StepMono.rfl _
            | forall_ name param body =>
                dsimp only [typerAt]
                exact StepMono.bind (ihChkAux _ _ _ _) fun r1 =>
                  StepMono.bind (evalCtx_stepMono hnm ctx r1.1) fun vParam =>
                    StepMono.bind (ihChkAux _ _ _ _) fun _ => StepMono.rfl _
            | apply fn arg =>
                dsimp only [typerAt]
                exact StepMono.bind (ihInf _ _ _) fun r1 =>
                  StepMono.bind (StepMono.rfl (splitForall r1.2.1)) fun p =>
                    StepMono.bind (ihChkAux _ _ _ _) fun r2 =>
                      StepMono.bind (evalCtx_stepMono hnm ctx r2.1) fun vArg =>
                        StepMono.bind (evalWithArg_stepMono hnm p.2 vArg) fun _ => StepMono.rfl _
            | exists_ name fst snd =>
                dsimp only [typerAt]
                exact StepMono.bind (ihChkAux _ _ _ _) fun r1 =>
                  StepMono.bind (evalCtx_stepMono hnm ctx r1.1) fun vFst =>
                    StepMono.bind (ihChkAux _ _ _ _) fun _ => StepMono.rfl _
            | fst pair =>
                dsimp only [typerAt]
                exact StepMono.bind (ihInf _ _ _) fun r1 =>
                  StepMono.bind (StepMono.rfl (splitExists r1.2.1)) fun _ => StepMono.rfl _
            | snd pair =>
                dsimp only [typerAt]
                exact StepMono.bind (ihInf _ _ _) fun r1 =>
                  StepMono.bind (StepMono.rfl (splitExists r1.2.1)) fun p =>
                    StepMono.bind (evalCtx_stepMono hnm ctx r1.1) fun vPair =>
                      StepMono.bind (evalWithArg_stepMono hnm p.2 (evalFst vPair)) fun _ => StepMono.rfl _
            | unfold fix =>
                dsimp only [typerAt]
                exact StepMono.bind (ihInf _ _ _) fun r1 =>
                  StepMono.bind (StepMono.rfl (splitSelf r1.2.1)) fun bClos =>
                    StepMono.bind (evalCtx_stepMono hnm ctx r1.1) fun vFix =>
                      StepMono.bind (evalWithArg_stepMono hnm bClos vFix) fun _ => StepMono.rfl _
          · intro id0 ctx term expected self
            have fallback :
                ∀ (tm : SynTerm),
                  StepMono
                    (do let (cTerm, received, id1) ← (typerAt useSkolem n).infer id0 ctx tm
                        let id2 ← equalToExcept (equalState n id1 received expected)
                        pure (cTerm, id2))
                    (do let (cTerm, received, id1) ← (typerAt useSkolem m).infer id0 ctx tm
                        let id2 ← equalToExcept (equalState m id1 received expected)
                        pure (cTerm, id2)) := fun tm =>
              StepMono.bind (ihInf _ _ tm) fun r1 =>
                StepMono.bind (equal_stepMono hnm r1.2.2 r1.2.1 expected) fun _ => StepMono.rfl _
            cases term with
            | let_ name arg body =>
                dsimp only [typerAt]
                exact StepMono.bind (ihInf _ _ _) fun r1 =>
                  StepMono.bind (evalCtx_stepMono hnm ctx r1.1) fun vArg =>
                    StepMono.bind (ihChk _ _ _ _ _) fun _ => StepMono.rfl _
            | lambda name body =>
                dsimp only [typerAt]
                refine StepMono.bind (StepMono.rfl (splitForall expected)) fun p =>
                  StepMono.bind (evalWithArg_stepMono hnm p.2 _) fun expB => ?_
                cases self with
                | none =>
                    exact StepMono.bind (StepMono.rfl _) fun _ =>
                      StepMono.bind (ihChk _ _ _ _ _) fun _ => StepMono.rfl _
                | some s =>
                    exact StepMono.bind (evalApply_stepMono hnm s _) fun sa =>
                      StepMono.bind (StepMono.rfl _) fun _ =>
                        StepMono.bind (ihChk _ _ _ _ _) fun _ => StepMono.rfl _
            | pair fst snd =>
                dsimp only [typerAt]
                exact StepMono.bind (StepMono.rfl (splitExists expected)) fun p =>
                  StepMono.bind (ihChk _ _ _ _ _) fun r1 =>
                    StepMono.bind (evalCtx_stepMono hnm ctx r1.1) fun vFst =>
                      StepMono.bind (evalWithArg_stepMono hnm p.2 vFst) fun sndTy =>
                        StepMono.bind (ihChk _ _ _ _ _) fun _ => StepMono.rfl _
            | self name body =>
                dsimp only [typerAt]
                refine StepMono.bind (StepMono.rfl (splitUniv expected)) fun _ => ?_
                cases self with
                | none =>
                    exact StepMono.bind (StepMono.rfl _) fun _ =>
                      StepMono.bind (ihChkAux _ _ _ _) fun _ => StepMono.rfl _
                | some s =>
                    exact StepMono.bind (StepMono.rfl _) fun _ =>
                      StepMono.bind (ihChkAux _ _ _ _) fun _ => StepMono.rfl _
            | fix name body =>
                dsimp only [typerAt]
                exact StepMono.bind (StepMono.rfl (splitSelf expected)) fun bClos =>
                  StepMono.bind (evalWithArg_stepMono hnm bClos _) fun expB =>
                    StepMono.bind (evalUnfold_stepMono hnm _) fun selfU =>
                      StepMono.bind (ihChk _ _ _ _ _) fun _ => StepMono.rfl _
            | var _ | annot _ _ | withSelf _ _ | forall_ _ _ _ | apply _ _
            | exists_ _ _ _ | fst _ | snd _ | unfold _ =>
                dsimp only [typerAt]
                exact fallback _

/-- Dichotomy for any `FuelMono` computation that succeeds at some fuel `k₀`:
at every fuel `k`, it either runs out of fuel or returns the exact same `.ok` value. -/
private theorem FuelMono.dichotomy_of_ok {α : Type} {f : Nat → Except TyError α}
    {k₀ : Nat} {val : α} (hf : FuelMono f) (hok : f k₀ = .ok val) (k : Nat) :
    f k = .error .outOfFuel ∨ f k = .ok val := by
  cases hk : f k with
  | error e =>
      by_cases he : e = .outOfFuel
      · exact .inl (congrArg Except.error he)
      · have hne : (Except.error e : Except TyError α) ≠ Except.error TyError.outOfFuel :=
          fun h => he (Except.error.inj h)
        have h1 : f (Nat.max k k₀) = .error e := hf (Nat.le_max_left k k₀) _ hk hne
        have h2 : f (Nat.max k k₀) = .ok val :=
          hf (Nat.le_max_right k k₀) _ hok (fun h => by cases h)
        rw [h1] at h2
        cases h2
  | ok v =>
      have h1 : f (Nat.max k k₀) = .ok v :=
        hf (Nat.le_max_left k k₀) _ hk (fun h => by cases h)
      have h2 : f (Nat.max k k₀) = .ok val :=
        hf (Nat.le_max_right k k₀) _ hok (fun h => by cases h)
      rw [h1] at h2
      exact .inr (congrArg Except.ok (Except.ok.inj h2))

/-! ### Theorem 4: Displayed `Unit` NbE Divergence for ALL Fuel `k : Nat` -/

/-- Displayed-category `PkgTy := @(P) -> [Unit : Type, unit : Unit]` surface term
(`run_pss_skolem.ml`, line 451; `eduardo_sep25_displayed.jpg`). -/
def displayedPkgTySyn : SynTerm :=
  .annot (.self "P" (.exists_ "Unit" (.var "Type") (.var "Unit"))) (.var "Type")

/-- Displayed-category `P : PkgTy` surface term (`run_pss_skolem.ml`, lines 453–462). -/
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
in scope of `PkgTy`, `P`, and `Unit := P.@.0` (`run_pss_skolem.ml`, lines 449–467). -/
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

/-- Exact core variables and closures produced when `inferSkolem` elaborates
`displayedPkgTySyn` and `displayedPkgTermSyn` in `ctx0` starting at `id0 = 1`. -/
def displayedEnvAfterPkgTy : Env :=
  let vPkgTy := Value.self (.mk (untypeContext ctx0) { id := 4, name := some "P" }
    (.exists_ { id := 6, name := some "Unit" } (.var typeVar0) (.var { id := 6, name := some "Unit" })))
  .let_ { id := 1, name := some "PkgTy" } vPkgTy (untypeContext ctx0)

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

-- Note: in `ctx0`, `T_var "Type"` elaborates to `.var typeVar0` (`Type_0`), which
-- evaluates to `.univ` in `displayedEnvAfterPkgTy`! Let's generalize `self_unit_closure_diverges`
-- to any `univTerm : CoreTerm` evaluating to `.univ`, or note `.var typeVar0` evaluates to `.univ`!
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
    (h : equalState k id0 rp ep = none) :
    equalState (k + 1) id0 (.forall_ rp rb) (.forall_ ep eb) = none := by
  dsimp only [equalState]
  rw [h]

/-- Divergence of `equalState` on the exact `vUnit` elaborated from `displayedUnitProgWithTail`. -/
theorem vUnit_equalState_diverges (k id0 : Nat) :
    equalState k id0 vUnit vUnit = none := by
  induction k using Nat.strongRecOn generalizing id0 with
  | ind k ih =>
      cases k with
      | zero => rfl
      | succ k' =>
          dsimp only [vUnit, equalState, evalWithArg]
          cases hEv : eval k' (.let_ displayedVarU (.var { id := id0, name := none }) displayedEnvP) displayedBodyU with
          | none => rfl
          | some vr =>
              let envU := Env.let_ displayedVarU (.var { id := id0, name := none }) displayedEnvP
              change eval k' envU displayedBodyU = some vr at hEv
              cases k' with
              | zero => cases hEv
              | succ k₁ =>
                  simp only [eval, displayedBodyU] at hEv
                  cases hK : eval k₁ envU (.forall_ displayedVarWild (.fst (.unfold (.var displayedVarPFix))) (.var typeVar0)) with
                  | none => rw [hK] at hEv; cases hEv
                  | some vParamK =>
                      rw [hK] at hEv
                      cases hEv
                      cases k₁ with
                      | zero => cases hK
                      | succ k₂ =>
                          simp only [eval] at hK
                          cases hDom : eval k₂ envU (.fst (.unfold (.var displayedVarPFix))) with
                          | none => rw [hDom] at hK; cases hK
                          | some vDom =>
                              rw [hDom] at hK
                              cases hK
                              cases k₂ with
                              | zero => cases hDom
                              | succ k₃ =>
                                  simp only [eval] at hDom
                                  cases hUnf : eval k₃ envU (.unfold (.var displayedVarPFix)) with
                                  | none => rw [hUnf] at hDom; cases hDom
                                  | some vPair =>
                                      rw [hUnf] at hDom
                                      cases hDom
                                      cases k₃ with
                                      | zero => cases hUnf
                                      | succ k₄ =>
                                          simp only [eval] at hUnf
                                          cases hVarP : eval k₄ envU (.var displayedVarPFix) with
                                          | none => rw [hVarP] at hUnf; cases hUnf
                                          | some vPFound =>
                                              rw [hVarP] at hUnf
                                              cases k₄ with
                                              | zero => cases hVarP
                                              | succ k₅ =>
                                                  have hLookup : lookupEnv envU displayedVarPFix = some displayedVP := rfl
                                                  simp only [eval, hLookup] at hVarP
                                                  cases hVarP
                                                  change eval (k₅ + 1) displayedEnvP (.pair (.self displayedVarU displayedBodyU) displayedUnitFixCore) = some vPair at hUnf
                                                  simp only [eval] at hUnf
                                                  cases hFst : eval k₅ displayedEnvP (.self displayedVarU displayedBodyU) with
                                                  | none => rw [hFst] at hUnf; cases hUnf
                                                  | some vFst =>
                                                      cases hSnd : eval k₅ displayedEnvP displayedUnitFixCore with
                                                      | none => rw [hFst, hSnd] at hUnf; cases hUnf
                                                      | some vSnd =>
                                                          rw [hFst, hSnd] at hUnf
                                                          cases hUnf
                                                          cases k₅ with
                                                          | zero => cases hFst
                                                          | succ k₆ =>
                                                              simp only [eval] at hFst
                                                              cases hFst
                                                              dsimp only [evalFst]
                                                              apply equalState_forall_fst
                                                              apply equalState_forall_fst
                                                              exact ih (k₆ + 4) (by omega) (id0 + 1)

/-- **Theorem 4b (`displayed_unit_equal_diverges`)**:
`eval` evaluates `P.@.0` to `some vUnit`, and **for every fuel `k : Nat` and
every fresh counter `id0 : Nat`, `equal k id0 vUnit vUnit = none`**. -/
theorem displayed_unit_equal_diverges :
    eval 10 displayedEnvAfterLetP (.fst (.unfold (.var { id := 9, name := some "P" }))) = some vUnit ∧
    ∀ (k id0 : Nat), equal k id0 vUnit vUnit = none := by
  refine ⟨rfl, fun k id0 => ?_⟩
  simp [equal, vUnit_equalState_diverges]

/-- Compositional lemma propagating universal `outOfFuel` across `T_let` bindings
whose definition succeeds at finite fuel `30`. -/
private theorem infer_let_outOfFuel
    {id0 : Nat} {ctx : Context} {name : String} {arg body : SynTerm}
    (vA tyA : Value) (idA : Nat)
    (hStep : (do let (cArg, argTy, id1) ← (typerAt true 30).infer (id0 + 1) ctx arg
                 let vArg ← evalCtx 30 ctx cArg
                 pure (vArg, argTy, id1)) = .ok (vA, tyA, idA))
    (hBody : ∀ k' : Nat,
      (typerAt true k').infer idA
        (.let_ ctx { id := id0, name := some name } vA tyA) body = .error .outOfFuel) :
    ∀ k : Nat, (typerAt true k).infer id0 ctx (.let_ name arg body) = .error .outOfFuel := by
  intro k
  cases k with
  | zero => rfl
  | succ k₁ =>
      let stepFn := fun n => do
        let (cArg, argTy, id1) ← (typerAt true n).infer (id0 + 1) ctx arg
        let vArg ← evalCtx n ctx cArg
        pure (vArg, argTy, id1)
      have hMono : FuelMono stepFn := by
        intro a b hab
        exact StepMono.bind ((typerAt_fuelMono true a b hab).1 _ _ _) fun r =>
          StepMono.bind (evalCtx_stepMono hab ctx r.1) fun _ => StepMono.rfl _
      have hDich := FuelMono.dichotomy_of_ok hMono hStep k₁
      dsimp only [typerAt]
      cases hInf : (typerAt true k₁).infer (id0 + 1) ctx arg with
      | error e =>
          simp only [stepFn, hInf, Bind.bind, Except.bind] at hDich ⊢
          rcases hDich with hErr | hOk
          · cases Except.error.inj hErr; rfl
          · cases hOk
      | ok r1 =>
          rcases r1 with ⟨c1, t1, i1⟩
          cases hEv : evalCtx k₁ ctx c1 with
          | error e =>
              simp only [stepFn, hInf, hEv, Bind.bind, Except.bind] at hDich ⊢
              rcases hDich with hErr | hOk
              · cases Except.error.inj hErr; rfl
              · cases hOk
          | ok v1 =>
              simp only [stepFn, hInf, hEv, Bind.bind, Except.bind, Pure.pure, Except.pure] at hDich ⊢
              rcases hDich with hErr | hOk
              · cases hErr
              · rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨rfl, hRest⟩
                rcases Prod.mk.inj hRest with ⟨rfl, rfl⟩
                rw [hBody k₁]

def displayedVPkgTy : Value :=
  .self (.mk (untypeContext ctx0) { id := 4, name := some "P" }
    (.exists_ { id := 6, name := some "Unit" } (.var typeVar0) (.var { id := 6, name := some "Unit" })))

/-- **Theorem 4c (`displayed_unit_id_never_checks`)**:
Typechecking the identity function `(x : Unit) => x : (x : Unit) -> Unit` on
displayed `Unit` (`displayedUnitIdProg`) runs out of fuel for **every** `k : Nat`. -/
theorem displayed_unit_id_never_checks (k : Nat) :
    inferSkolem k 1 ctx0 displayedUnitIdProg = .error .outOfFuel := by
  simp only [inferSkolem, displayedUnitIdProg, displayedUnitProgWithTail]
  revert k
  -- Peel `let PkgTy`:
  refine infer_let_outOfFuel displayedVPkgTy .univ 9 rfl ?_
  -- Peel `let P`:
  refine infer_let_outOfFuel displayedVP displayedVPkgTy 29 rfl ?_
  -- Peel `let Unit = P.@.0`:
  refine infer_let_outOfFuel vUnit .univ 30 rfl ?_
  -- Now at `.annot (.lambda "x" (.var "x")) (.forall_ "x" (.var "Unit") (.var "Unit"))`!
  intro k₃
  cases k₃ with
  | zero => rfl
  | succ k₄ =>
      let ctxU := Context.let_
        (.let_ (.let_ ctx0 { id := 1, name := some "PkgTy" } displayedVPkgTy .univ)
          { id := 9, name := some "P" } displayedVP displayedVPkgTy)
        { id := 29, name := some "Unit" } vUnit .univ
      let annSyn := SynTerm.forall_ "x" (.var "Unit") (.var "Unit")
      let stepAnn := fun n => do
        let sk : CoreVar := { id := 30, name := none }
        let (cAnn, id1) ← (typerAt true n).checkWithSelf 31 (.def_ ctxU sk .univ) annSyn .univ (some (.var sk))
        let vAnn ← evalCtx n ctxU cAnn
        pure (vAnn, id1)
      have hAnnMono : FuelMono stepAnn := by
        intro a b hab
        exact StepMono.bind ((typerAt_fuelMono true a b hab).2 _ _ _ _ _) fun r =>
          StepMono.bind (evalCtx_stepMono hab ctxU r.1) fun _ => StepMono.rfl _
      have hAnnOk : stepAnn 30 = .ok (.forall_ vUnit (.mk (untypeContext ctxU) { id := 31, name := some "x" } (.var { id := 29, name := some "Unit" })), 34) :=
        rfl
      have hDich := FuelMono.dichotomy_of_ok hAnnMono hAnnOk k₄
      change (do
        let (cAnn, id1) ←
          if true = true then
            (typerAt true k₄).checkWithSelf 31 (.def_ ctxU { id := 30, name := none } .univ) annSyn .univ (some (.var { id := 30, name := none }))
          else
            (typerAt true k₄).checkWithSelf 30 ctxU annSyn .univ none
        let vAnn ← evalCtx k₄ ctxU cAnn
        let (cTerm, id2) ←
          if true = true then
            (typerAt true k₄).checkWithSelf (id1 + 1) (.def_ ctxU { id := id1, name := none } vAnn) (.lambda "x" (.var "x")) vAnn (some (.var { id := id1, name := none }))
          else
            (typerAt true k₄).checkWithSelf id1 ctxU (.lambda "x" (.var "x")) vAnn none
        pure (cTerm, vAnn, id2)) = .error .outOfFuel
      simp only [ite_true]
      cases hChkAnn : (typerAt true k₄).checkWithSelf 31 (.def_ ctxU { id := 30, name := none } .univ) annSyn .univ (some (.var { id := 30, name := none })) with
      | error e =>
          simp only [stepAnn, hChkAnn, Bind.bind, Except.bind] at hDich ⊢
          rcases hDich with hErr | hOk
          · cases Except.error.inj hErr; rfl
          · cases hOk
      | ok rAnn =>
          rcases rAnn with ⟨cAnn, iAnn⟩
          cases hEvAnn : evalCtx k₄ ctxU cAnn with
          | error e =>
              simp only [stepAnn, hChkAnn, hEvAnn, Bind.bind, Except.bind] at hDich ⊢
              rcases hDich with hErr | hOk
              · cases Except.error.inj hErr; rfl
              · cases hOk
          | ok vAnn =>
              simp only [stepAnn, hChkAnn, hEvAnn, Bind.bind, Except.bind, Pure.pure, Except.pure] at hDich ⊢
              rcases hDich with hErr | hOk
              · cases hErr
              · rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨rfl, rfl⟩
                cases k₄ with
                | zero => rfl
                | succ k₅ =>
                    dsimp only [typerAt, splitForall, evalWithArg, evalApply, evalToExcept, Bind.bind, Except.bind, Pure.pure, Except.pure]
                    cases k₅ with
                    | zero => rfl
                    | succ k₆ =>
                        have hLookupU : lookupEnv (.let_ { id := 31, name := some "x" } (.var { id := 34 + 1, name := some "x" }) (untypeContext ctxU)) { id := 29, name := some "Unit" } = some vUnit := rfl
                        dsimp only [eval]
                        rw [hLookupU]
                        dsimp only
                        cases k₆ with
                        | zero => rfl
                        | succ k₇ =>
                            dsimp only [typerAt, Bind.bind, Except.bind, Pure.pure, Except.pure]
                            cases k₇ with
                            | zero => rfl
                            | succ k₈ =>
                                have hLookupX : lookupCtx
                                  (.def_ (.def_ ctxU { id := 34, name := none } (.forall_ vUnit (.mk (untypeContext ctxU) { id := 31, name := some "x" } (.var { id := 29, name := some "Unit" }))))
                                    { id := 34 + 1, name := some "x" } vUnit) "x" =
                                  some ({ id := 34 + 1, name := some "x" }, vUnit) := rfl
                                simp only [hLookupX, vUnit_equalState_diverges, equalToExcept]

/-- Combined master statement of Theorem 4 (`displayed_unit_nbe_diverges_for_all_fuel`). -/
theorem displayed_unit_nbe_diverges_for_all_fuel :
    (∃ (ct : CoreTerm) (id1 : Nat),
      inferSkolem 30 1 ctx0 displayedUnitPkgOnly = .ok (ct, .univ, id1)) ∧
    eval 10 displayedEnvAfterLetP (.fst (.unfold (.var { id := 9, name := some "P" }))) = some vUnit ∧
    (∀ (k id0 : Nat), equal k id0 vUnit vUnit = none) ∧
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

/-- **Theorem 5 (`oct12_pair_rule_breaks_self_invariant`)**:
In `oct12Ctx` (`p : [b : Bool, Fiber b]`):
1. The neutral self `p` synthesizes `[b : Bool, Fiber b]`, and `p.0` synthesizes `Bool`.
2. When checking `[true, N]` against `[b : Bool, Fiber b]` with self `S = p` under
   the October 12 pair rule (`eduardo_oct12_displayed.jpg`; `pi_sigma_self.ml`, lines 370–382),
   `N` is checked with sub-self `S.1 = p.1` (whose actual type in `oct12Ctx` is
   `Fiber(p.0)`) against expected type `B(true) = Fiber(true)`.
3. For all `fuel ≥ 3` and `id0 : Nat`, `equal fuel id0 (Fiber(p.0)) (Fiber(true)) = some false`
   (definite conversion clash), and for *every* `fuel, id0 : Nat`,
   `equal fuel id0 (Fiber(p.0)) (Fiber(true)) ≠ some true`, refuting the invariant
   that `S_sub` has type `T_sub` in `Γ | S_sub ⊢ term ⇐ T_sub`. -/
theorem oct12_pair_rule_breaks_self_invariant :
    -- 1. Root self `p` and first projection `p.0` satisfy the self-typing invariant:
    inferSkolem 10 10 oct12Ctx (.var "p") = .ok (.var oct12VarP, oct12SigmaTy, 10) ∧
    inferSkolem 10 10 oct12Ctx (.fst (.var "p")) = .ok (.fst (.var oct12VarP), .var oct12VarBool, 10) ∧
    -- 2. Sub-self `p.1` synthesizes `Fiber(p.0)` while `B(true)` evaluates to `Fiber(true)`:
    evalSnd (.var oct12VarP) = .snd (.var oct12VarP) ∧
    inferSkolem 10 10 oct12Ctx (.snd (.var "p")) = .ok (.snd (.var oct12VarP), oct12ActualSndTy, 10) ∧
    evalWithArg 10 (.mk (untypeContext oct12BaseCtx) oct12VarB (.apply (.var oct12VarFiber) (.var oct12VarB)))
      (.var oct12VarTrue) = some oct12ExpectedSndTy ∧
    -- 3. `Fiber(p.0)` and `Fiber(true)` clash (`some false`) at every fuel ≥ 3, and never convert:
    (∀ (k id0 : Nat), equal (k + 3) id0 oct12ActualSndTy oct12ExpectedSndTy = some false) ∧
    (∀ (fuel id0 : Nat), equal fuel id0 oct12ActualSndTy oct12ExpectedSndTy ≠ some true) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro k id0
    -- Unfold 2 steps of `equalState`: `.apply (.var Fiber) (.fst (.var p))` vs `.apply (.var Fiber) (.var true)`
    -- 1st step compares `.var Fiber == .var Fiber` -> `(true, id0)`;
    -- 2nd step compares `.fst (.var p)` vs `.var true` -> constructor clash `(false, id0)`!
    cases k <;> rfl
  · intro fuel id0
    cases fuel with
    | zero => intro h; cases h
    | succ f₁ =>
        cases f₁ with
        | zero => intro h; cases h
        | succ f₂ =>
            cases f₂ with
            | zero => intro h; cases h
            | succ k =>
                have hf : equal (k + 3) id0 oct12ActualSndTy oct12ExpectedSndTy = some false := by
                  cases k <;> rfl
                rw [hf]
                intro h
                cases h

end DisplayedSelf.Audit.PiSigmaSelf
