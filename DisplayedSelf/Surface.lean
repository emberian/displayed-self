/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Surface.Syntax
import DisplayedSelf.Surface.Parser
import DisplayedSelf.Surface.Elaborate
import DisplayedSelf.Surface.Pretty
import DisplayedSelf.Core.Checker
import DisplayedSelf.Core.EvalCheck
import DisplayedSelf.Core.HeapSemantics

/-!
# Surface Language & Verified Tooling Umbrella (`DisplayedSelf.Surface`)

Connects the human-readable `.gds` parser, bidirectional & contextual $O(n)$ elaborator, and
pretty-printer directly to the kernel-verified `Core.Checker`, `Core.EvalCheck.runSteps`,
`Core.Syntax.erase`, and `Core.HeapSemantics.heapStepOptAt` / `runHeapTrace`.
-/

namespace DisplayedSelf.Surface

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.Checker
open DisplayedSelf.Core.HeapSemantics

/-- Default structural recursion fuel for the verified QTT checker in CLI mode. -/
def cliCheckFuel : Nat := 256

/-- Default complete-development conversion fuel for the verified QTT checker in CLI mode. -/
def cliConvFuel : Nat := 48

/-- Default operational step budget for `eval` and `heap` subcommands. -/
def cliEvalFuel : Nat := 1000

/-- A checked top-level declaration with its verified closed $O(n)$ `Core.Term`, type, and usage. -/
structure CheckedDecl where
  label  : String
  term   : Term
  ty     : Term
  usage  : Usage
  isEval : Bool := false
  deriving Repr

/-- Returns `true` when `ty` reduces under `whnfCheck` to a universe `U_l` (possibly under `Π` binders),
meaning a closed definition of type `ty` is a type alias or type family (e.g. `def N : U0 := Nat`,
`def PosP : Nat -0> U0 := ...`, `def Obj3 : U0 -> U0 := ...`) and should be stored transparently in
`typeAliasDefs` rather than as an opaque contextual variable. -/
private def isTypeLevelType (convFuel : Nat) : Nat → Term → Bool
  | 0, _ => false
  | k + 1, ty =>
      match whnfCheck convFuel ty with
      | .univ _    => true
      | .pi _ _ B  => isTypeLevelType convFuel k B
      | _          => false

/-- Lazily materializes transparent inline `def` bindings ONLY when a declaration needs
definitional unfolding of an earlier runtime `def` (e.g. `Eq` over a concrete runtime `def`). -/
private def materializeInlineDefs (checkFuel convFuel : Nat) :
    List (String × Option STerm × STerm) → Except String (List (String × Term))
  | [] => .ok []
  | (name, ty?, body) :: rest => do
      let prev ← materializeInlineDefs checkFuel convFuel rest
      let ty' ← match ty? with
        | none    => pure none
        | some ty => some <$> elabTermBi prev [] [] none checkFuel convFuel ty
      let body' ← elabTermBi prev [] [] ty' checkFuel convFuel body
      pure ((name, body') :: prev)

/-- Substitutes `telVals` into a contextual type `ty_ctx` to produce a closed display type
when `ty_ctx` references earlier top-level definitions. -/
private def closeTypeWithTel : List (Term × Term) → Term → Term
  | [], ty => ty
  | (_, val) :: rest, ty => closeTypeWithTel rest (subst0 val ty)

/-! ## Actionable QTT Error Diagnostics (Post-Rejection Only — Never Weakens `Core.Checker`) -/

private def prettyGradeShort : Grade → String
  | .zero  => "0"
  | .one   => "1"
  | .omega => "ω"

private def formatBinderUsageMismatch (kind name : String) (expected actual : Grade) : Option String :=
  if actual == expected then none
  else match expected, actual with
  | .one, .zero => some s!"unused linear {kind} binder '{name}' (usage 0, expected 1)"
  | .one, .omega => some s!"linear {kind} binder '{name}' used more than once (usage ω, expected 1)"
  | .zero, _ => some s!"erased (0-grade) {kind} binder '{name}' used at runtime (usage {prettyGradeShort actual}, expected 0)"
  | _, _ => some s!"{kind} binder '{name}' has usage {prettyGradeShort actual}, expected {prettyGradeShort expected}"

private def inferDiag (checkFuel convFuel : Nat) (σ : Mode) (Γ : Ctx) (t : Term) : Option (Usage × Term) :=
  inferTypeM checkFuel convFuel σ Γ t

/-- Walks a rejected surface `STerm` alongside surface binder names to pinpoint the first
concrete QTT linearity, grade, or type/conversion mismatch. Purely diagnostic: only called
after `Core.Checker` has already rejected the declaration. -/
private def diagnoseSurface (defs : List (String × Term)) (env : List String) (Γ : Ctx)
    (expected? : Option Term) (checkFuel convFuel : Nat) :
    STerm → Option String
  | .lam x q A body =>
      match elabTermBi defs env Γ none checkFuel convFuel A with
      | .error e => some e
      | .ok a' =>
          let bodyExp? := match expected? with
            | some E => match whnfCheck convFuel E with | .pi _ _ B => some B | _ => none
            | none   => none
          match elabTermBi defs (x :: env) (a' :: Γ) bodyExp? checkFuel convFuel body with
          | .error e => some e
          | .ok b' =>
              match inferDiag checkFuel convFuel .one (a' :: Γ) b' with
              | some (g :: _, infB) =>
                  match formatBinderUsageMismatch "lambda" x q g with
                  | some msg => some msg
                  | none =>
                      match bodyExp? with
                      | some expB =>
                          if !convCheck convFuel infB expB then
                            some s!"type mismatch in body of 'fun {x}': expected {prettyTerm expB}, got {prettyTerm infB} (conversion fuel = {convFuel})"
                          else none
                      | none => none
              | _ => diagnoseSurface defs (x :: env) (a' :: Γ) bodyExp? checkFuel convFuel body
  | .lamInferred x q? body =>
      match expected? with
      | some E =>
          match whnfCheck convFuel E with
          | .pi qPi A B =>
              let q := q?.getD qPi
              match elabTermBi defs (x :: env) (A :: Γ) (some B) checkFuel convFuel body with
              | .error e => some e
              | .ok b' =>
                  match inferDiag checkFuel convFuel .one (A :: Γ) b' with
                  | some (g :: _, infB) =>
                      match formatBinderUsageMismatch "lambda" x q g with
                      | some msg => some msg
                      | none =>
                          if !convCheck convFuel infB B then
                            some s!"type mismatch in body of 'fun {x}': expected {prettyTerm B}, got {prettyTerm infB} (conversion fuel = {convFuel})"
                          else none
                  | _ => diagnoseSurface defs (x :: env) (A :: Γ) (some B) checkFuel convFuel body
          | _ => some s!"cannot check 'fun {x} => ...' against non-Pi type {prettyTerm E}"
      | none => some s!"unannotated 'fun {x} => ...' needs an expected Pi type"
  | .letVal x q? val body =>
      match elabTermBi defs env Γ none checkFuel convFuel (.letVal x q? val body) with
      | .error e => some e
      | .ok (.app q (.lam _ valTy body') _) =>
          match inferDiag checkFuel convFuel .one (valTy :: Γ) body' with
          | some (g :: _, _) =>
              formatBinderUsageMismatch "let" x q g
          | _ =>
              diagnoseSurface defs (x :: env) (valTy :: Γ) (expected?.map (rename (· + 1)))
                checkFuel convFuel body
      | _ => none
  | .letValTyped x q ty val body =>
      match elabTermBi defs env Γ none checkFuel convFuel (.letValTyped x q ty val body) with
      | .error e => some e
      | .ok (.app _ (.lam _ valTy body') _) =>
          match inferDiag checkFuel convFuel .one (valTy :: Γ) body' with
          | some (g :: _, _) =>
              formatBinderUsageMismatch "let" x q g
          | _ =>
              diagnoseSurface defs (x :: env) (valTy :: Γ) (expected?.map (rename (· + 1)))
                checkFuel convFuel body
      | _ => none
  | .letPairInferred q r x y scrut body =>
      match elabTermBi defs env Γ none checkFuel convFuel scrut with
      | .error e => some e
      | .ok s' =>
          match inferDiag checkFuel convFuel .one Γ s' with
          | some (_, sTy) =>
              match whnfCheck convFuel sTy with
              | .sigma qSig aTy bTy =>
                  if qSig != q then
                    some s!"pair destructuring grade mismatch on '{x}': pattern has :^{prettyGradeShort q}, scrutinee Sigma has :^{prettyGradeShort qSig}"
                  else
                    let bExp? := expected?.map (rename (· + 2))
                    match elabTermBi defs (y :: x :: env) (bTy :: aTy :: Γ) bExp? checkFuel convFuel body with
                    | .error e => some e
                    | .ok b' =>
                        match inferDiag checkFuel convFuel .one (bTy :: aTy :: Γ) b' with
                        | some (gy :: gx :: _, _) =>
                            let expX := Grade.mul r q
                            match formatBinderUsageMismatch "pair" x expX gx with
                            | some msg => some msg
                            | none => formatBinderUsageMismatch "pair" y r gy
                        | _ => diagnoseSurface defs (y :: x :: env) (bTy :: aTy :: Γ) bExp? checkFuel convFuel body
              | _ => some s!"'let ({x}, {y}) = ...' scrutinee has non-Sigma type {prettyTerm sTy}"
          | none => diagnoseSurface defs env Γ none checkFuel convFuel scrut
  | .caseSumInferred r scrut xl l xr b =>
      match elabTermBi defs env Γ none checkFuel convFuel scrut with
      | .error e => some e
      | .ok s' =>
          match inferDiag checkFuel convFuel .one Γ s' with
          | some (_, sTy) =>
              match whnfCheck convFuel sTy with
              | .sumTy aTy bTy =>
                  let brExp? := expected?.map (rename (· + 1))
                  let leftRes : Option String :=
                    match elabTermBi defs (xl :: env) (aTy :: Γ) brExp? checkFuel convFuel l with
                    | .error e => some e
                    | .ok br' =>
                        match inferDiag checkFuel convFuel .one (aTy :: Γ) br' with
                        | some (g :: _, _) => formatBinderUsageMismatch "case inl" xl r g
                        | _ => diagnoseSurface defs (xl :: env) (aTy :: Γ) brExp? checkFuel convFuel l
                  match leftRes with
                  | some msg => some msg
                  | none =>
                      match elabTermBi defs (xr :: env) (bTy :: Γ) brExp? checkFuel convFuel b with
                      | .error e => some e
                      | .ok br' =>
                          match inferDiag checkFuel convFuel .one (bTy :: Γ) br' with
                          | some (g :: _, _) => formatBinderUsageMismatch "case inr" xr r g
                          | _ => diagnoseSurface defs (xr :: env) (bTy :: Γ) brExp? checkFuel convFuel b
              | _ => some s!"'case' scrutinee has non-sum type {prettyTerm sTy}"
          | none => diagnoseSurface defs env Γ none checkFuel convFuel scrut
  | .bindComp q x m k =>
      match elabTermBi defs env Γ none checkFuel convFuel m with
      | .error e => some e
      | .ok m' =>
          match inferDiag checkFuel convFuel .one Γ m' with
          | some (_, mTy) =>
              match whnfCheck convFuel mTy with
              | .comp aTy =>
                  let kExp? := expected?.map (rename (· + 1))
                  match elabTermBi defs (x :: env) (aTy :: Γ) kExp? checkFuel convFuel k with
                  | .error e => some e
                  | .ok k' =>
                      match inferDiag checkFuel convFuel .one (aTy :: Γ) k' with
                      | some (g :: _, _) =>
                          formatBinderUsageMismatch "bind" x q g
                      | _ => diagnoseSurface defs (x :: env) (aTy :: Γ) kExp? checkFuel convFuel k
              | _ => some s!"'bind' scrutinee has non-Comp type {prettyTerm mTy}"
          | none => diagnoseSurface defs env Γ none checkFuel convFuel m
  | .app q f a =>
      match elabTermBi defs env Γ none checkFuel convFuel f with
      | .error e => some e
      | .ok f' =>
          match inferDiag checkFuel convFuel .one Γ f' with
          | some (_, fTy) =>
              match whnfCheck convFuel fTy with
              | .pi qPi A _ =>
                  if q != qPi then
                    some s!"application grade mismatch: applied with @{prettyGradeShort q}, but function expects @{prettyGradeShort qPi}"
                  else
                    match elabTermBi defs env Γ (some A) checkFuel convFuel a with
                    | .error e => some e
                    | .ok a' =>
                        let argMode := if q == .zero then Mode.zero else Mode.one
                        match inferDiag checkFuel convFuel argMode Γ a' with
                        | some (_, aTy) =>
                            if !convCheck convFuel aTy A then
                              some s!"argument type mismatch: expected {prettyTerm A}, got {prettyTerm aTy} (conversion fuel = {convFuel})"
                            else none
                        | none => diagnoseSurface defs env Γ (some A) checkFuel convFuel a
              | _ => some s!"cannot apply non-function of type {prettyTerm fTy}"
          | none => diagnoseSurface defs env Γ none checkFuel convFuel f
  | .appInferred f a =>
      match elabTermBi defs env Γ none checkFuel convFuel f with
      | .error e => some e
      | .ok f' =>
          match inferDiag checkFuel convFuel .one Γ f' with
          | some (_, fTy) =>
              match whnfCheck convFuel fTy with
              | .pi qPi A _ =>
                  match elabTermBi defs env Γ (some A) checkFuel convFuel a with
                  | .error e => some e
                  | .ok a' =>
                      let argMode := if qPi == .zero then Mode.zero else Mode.one
                      match inferDiag checkFuel convFuel argMode Γ a' with
                      | some (_, aTy) =>
                          if !convCheck convFuel aTy A then
                            some s!"argument type mismatch: expected {prettyTerm A}, got {prettyTerm aTy} (conversion fuel = {convFuel})"
                          else none
                      | none => diagnoseSurface defs env Γ (some A) checkFuel convFuel a
              | _ => some s!"cannot apply non-function of type {prettyTerm fTy}"
          | none => diagnoseSurface defs env Γ none checkFuel convFuel f
  | .fixComp self A body =>
      match elabTermBi defs env Γ none checkFuel convFuel A with
      | .error e => some e
      | .ok a' =>
          match elabTermBi defs (self :: env) (.comp a' :: Γ) (some (.comp (rename (· + 1) a'))) checkFuel convFuel body with
          | .error e => some e
          | .ok b' =>
              match inferDiag checkFuel convFuel .one (.comp a' :: Γ) b' with
              | some (_ :: γRest, _) =>
                  let linCap := (env.zip γRest).find? (fun (_, g) => g == .one)
                  match linCap with
                  | some (nm, _) => some s!"linear variable '{nm}' cannot be captured inside 'fix' (fix requires ω-unrestricted free variables)"
                  | none => none
              | _ => diagnoseSurface defs (self :: env) (.comp a' :: Γ) (some (.comp (rename (· + 1) a'))) checkFuel convFuel body
  | _ => none

/-- Formats a concise, actionable type/linearity error message after `Core.Checker` rejects `sTerm`. -/
private def formatTypeError (label : String) (defs : List (String × Term)) (env : List String)
    (Γ : Ctx) (sTerm : STerm) (tClosed : Term) (tyExpected? : Option Term)
    (checkFuel convFuel : Nat) : String :=
  let diag? := diagnoseSurface defs env Γ tyExpected? checkFuel convFuel sTerm
  match tyExpected? with
  | some tyExp =>
      match diag? with
      | some msg => s!"type error in '{label}': {msg}"
      | none =>
          let hint :=
            match inferTypeM checkFuel convFuel .one [] tClosed with
            | some (_, infTy) => s!" (inferred: {prettyTerm infTy}; conversion fuel = {convFuel})"
            | none            => " (failed QTT resource/type synthesis)"
          s!"type error in '{label}': expected {prettyTerm tyExp}{hint}"
  | none =>
      match diag? with
      | some msg => s!"type error in '{label}': {msg}"
      | none     => s!"type error in '{label}': failed QTT type/resource synthesis"

/-- Elaborates and certifies every declaration in an `SProgram` using the verified `Core.Checker`
(`checkQType` / `inferTypeM`).

- **Type-level `def`s** (`U_l` or `Π ... → U_l` closed w.r.t. runtime defs, e.g. `def N : U0 := Nat`,
  `def PosP : Nat -0> U0 := ...`, `def Obj3 : U0 -> U0 := ...`) are stored transparently in
  `typeAliasDefs` so referencing a type alias NEVER triggers exponential fallback on runtime `def`s!
- **Runtime `def` chains** are checked **contextually in $O(n)$ time** against a growing typing
  context `Γ_defs` (each runtime `def` checked once; closed terms assembled via linear-size
  `wrapLetTelescope`), falling back to transparent definitional unfolding ONLY if an opaque
  contextual check fails (e.g. `Eq` over a concrete runtime `def`). -/
def checkProgram (prog : SProgram) (checkFuel : Nat := cliCheckFuel) (convFuel : Nat := cliConvFuel) :
    Except String (List CheckedDecl) := do
  let mut typeAliasDefs : List (String × Term) := []
  let mut names : List String := []
  let mut ctx : Ctx := []
  let mut telVals : List (Term × Term) := []
  let mut defHistory : List (String × Option STerm × STerm) := []
  let mut checked : List CheckedDecl := []
  let mut idx : Nat := 0
  for d in prog do
    idx := idx + 1
    let ctxUsage : Usage := List.replicate ctx.length .omega
    match d with
    | .importDecl path =>
        throw s!"unresolved 'import \"{path}\"' (use the CLI or resolve imports before calling checkProgram)"
    | .defDecl name (some sTy) sBody =>
        -- 1. Fast O(n) contextual path (with transparent `typeAliasDefs` already in scope!):
        let fastOk : Except String (Term × Term × Bool) := do
          let tyCtx ← elabTermBi typeAliasDefs names ctx none checkFuel convFuel sTy
          let bodyCtx ← elabTermBi typeAliasDefs names ctx (some tyCtx) checkFuel convFuel sBody
          if checkQType checkFuel convFuel ctx ctxUsage bodyCtx tyCtx then
            let isAlias := isTypeLevelType convFuel 8 tyCtx && scopedBelow 0 bodyCtx && scopedBelow 0 tyCtx
            pure (tyCtx, bodyCtx, isAlias)
          else
            throw "contextual check failed"
        match fastOk with
        | .ok (tyCtx, bodyCtx, true) =>
            -- Closed type alias / type family: store transparently in `typeAliasDefs` (zero ctx opacity!)
            typeAliasDefs := (name, bodyCtx) :: typeAliasDefs
            defHistory := (name, some sTy, sBody) :: defHistory
            checked := { label := s!"def {name}", term := bodyCtx, ty := tyCtx, usage := [] } :: checked
        | .ok (tyCtx, bodyCtx, false) =>
            let closedTerm := wrapLetTelescope telVals bodyCtx
            let closedTy := closeTypeWithTel telVals tyCtx
            names := name :: names
            ctx := tyCtx :: ctx
            telVals := (tyCtx, bodyCtx) :: telVals
            defHistory := (name, some sTy, sBody) :: defHistory
            checked := { label := s!"def {name}", term := closedTerm, ty := closedTy, usage := [] } :: checked
        | .error _ =>
            -- 2. Transparent unfolding fallback (only for definitional Eq over concrete runtime defs):
            let inlineDefs ← materializeInlineDefs checkFuel convFuel defHistory
            let tyClosed ← elabTermBi inlineDefs [] [] none checkFuel convFuel sTy
            let bodyClosed ← elabTermBi inlineDefs [] [] (some tyClosed) checkFuel convFuel sBody
            if checkQType checkFuel convFuel [] [] bodyClosed tyClosed then
              if isTypeLevelType convFuel 8 tyClosed then
                typeAliasDefs := (name, bodyClosed) :: typeAliasDefs
              else
                let shift := ctx.length
                let tyShifted := if shift == 0 then tyClosed else rename (· + shift) tyClosed
                let bodyShifted := if shift == 0 then bodyClosed else rename (· + shift) bodyClosed
                names := name :: names
                ctx := tyShifted :: ctx
                telVals := (tyShifted, bodyShifted) :: telVals
              defHistory := (name, some sTy, sBody) :: defHistory
              checked := { label := s!"def {name}", term := bodyClosed, ty := tyClosed, usage := [] } :: checked
            else
              throw (formatTypeError s!"def {name}" inlineDefs [] [] sBody bodyClosed (some tyClosed) checkFuel convFuel)
    | .defDecl name none sBody =>
        let fastOk : Except String (Term × Term × Bool) := do
          let bodyCtx ← elabTermBi typeAliasDefs names ctx none checkFuel convFuel sBody
          match inferTypeM checkFuel convFuel .one ctx bodyCtx with
          | some (γ, infTy) =>
              if γ.length == ctxUsage.length then
                let isAlias := isTypeLevelType convFuel 8 infTy && scopedBelow 0 bodyCtx && scopedBelow 0 infTy
                pure (infTy, bodyCtx, isAlias)
              else
                throw "usage check failed"
          | none => throw "contextual synthesis failed"
        match fastOk with
        | .ok (tyCtx, bodyCtx, true) =>
            typeAliasDefs := (name, bodyCtx) :: typeAliasDefs
            defHistory := (name, none, sBody) :: defHistory
            checked := { label := s!"def {name}", term := bodyCtx, ty := tyCtx, usage := [] } :: checked
        | .ok (tyCtx, bodyCtx, false) =>
            let closedTerm := wrapLetTelescope telVals bodyCtx
            let closedTy := closeTypeWithTel telVals tyCtx
            names := name :: names
            ctx := tyCtx :: ctx
            telVals := (tyCtx, bodyCtx) :: telVals
            defHistory := (name, none, sBody) :: defHistory
            checked := { label := s!"def {name}", term := closedTerm, ty := closedTy, usage := [] } :: checked
        | .error _ =>
            let inlineDefs ← materializeInlineDefs checkFuel convFuel defHistory
            let bodyClosed ← elabTermBi inlineDefs [] [] none checkFuel convFuel sBody
            match inferTypeM checkFuel convFuel .one [] bodyClosed with
            | some (γ, infTy) =>
                if isTypeLevelType convFuel 8 infTy then
                  typeAliasDefs := (name, bodyClosed) :: typeAliasDefs
                else
                  let shift := ctx.length
                  let tyShifted := if shift == 0 then infTy else rename (· + shift) infTy
                  let bodyShifted := if shift == 0 then bodyClosed else rename (· + shift) bodyClosed
                  names := name :: names
                  ctx := tyShifted :: ctx
                  telVals := (tyShifted, bodyShifted) :: telVals
                defHistory := (name, none, sBody) :: defHistory
                checked := { label := s!"def {name}", term := bodyClosed, ty := infTy, usage := γ } :: checked
            | none =>
                throw (formatTypeError s!"def {name}" inlineDefs [] [] sBody bodyClosed none checkFuel convFuel)
    | .checkDecl sTerm sTy =>
        let fastOk : Except String (Term × Term) := do
          let tyCtx ← elabTermBi typeAliasDefs names ctx none checkFuel convFuel sTy
          let tCtx ← elabTermBi typeAliasDefs names ctx (some tyCtx) checkFuel convFuel sTerm
          if checkQType checkFuel convFuel ctx ctxUsage tCtx tyCtx then
            pure (wrapLetTelescope telVals tCtx, closeTypeWithTel telVals tyCtx)
          else
            throw "contextual check failed"
        match fastOk with
        | .ok (closedTerm, closedTy) =>
            checked := { label := s!"check #{idx}", term := closedTerm, ty := closedTy, usage := [] } :: checked
        | .error _ =>
            let inlineDefs ← materializeInlineDefs checkFuel convFuel defHistory
            let tyClosed ← elabTermBi inlineDefs [] [] none checkFuel convFuel sTy
            let tClosed ← elabTermBi inlineDefs [] [] (some tyClosed) checkFuel convFuel sTerm
            if checkQType checkFuel convFuel [] [] tClosed tyClosed then
              checked := { label := s!"check #{idx}", term := tClosed, ty := tyClosed, usage := [] } :: checked
            else
              throw (formatTypeError s!"check #{idx}" inlineDefs [] [] sTerm tClosed (some tyClosed) checkFuel convFuel)
    | .evalDecl sTerm =>
        let fastOk : Except String (Term × Term) := do
          let tCtx ← elabTermBi typeAliasDefs names ctx none checkFuel convFuel sTerm
          match inferTypeM checkFuel convFuel .one ctx tCtx with
          | some (γ, infTy) =>
              if γ.length == ctxUsage.length then
                pure (wrapLetTelescope telVals tCtx, closeTypeWithTel telVals infTy)
              else
                throw "usage check failed"
          | none => throw "contextual synthesis failed"
        match fastOk with
        | .ok (closedTerm, closedTy) =>
            checked := { label := s!"eval #{idx}", term := closedTerm, ty := closedTy, usage := [], isEval := true } :: checked
        | .error _ =>
            let inlineDefs ← materializeInlineDefs checkFuel convFuel defHistory
            let tClosed ← elabTermBi inlineDefs [] [] none checkFuel convFuel sTerm
            match inferTypeM checkFuel convFuel .one [] tClosed with
            | some (γ, infTy) =>
                checked := { label := s!"eval #{idx}", term := tClosed, ty := infTy, usage := γ, isEval := true } :: checked
            | none =>
                throw (formatTypeError s!"eval #{idx}" inlineDefs [] [] sTerm tClosed none checkFuel convFuel)
  pure checked.reverse

/-- Parses, elaborates, and certifies every declaration in a `.gds` source string using the
verified `Core.Checker` (`checkQType` / `inferTypeM`). -/
def checkSource (src : String) (checkFuel : Nat := cliCheckFuel) (convFuel : Nat := cliConvFuel) :
    Except String (List CheckedDecl) := do
  let prog ← parseProgram src
  checkProgram prog checkFuel convFuel

/-- Step-by-step trace collector for the verified graded heap machine (`heapStepOptAt .one`),
matching `runHeapTrace` at every transition. -/
def collectHeapSteps (fuel : Nat) (cfg : HeapConfig) :
    List (Nat × HeapEvent × HeapConfig) × HeapConfig :=
  go 1 fuel cfg []
where
  go (stepNo : Nat) : Nat → HeapConfig → List (Nat × HeapEvent × HeapConfig) →
      List (Nat × HeapEvent × HeapConfig) × HeapConfig
    | 0, cur, acc => (acc.reverse, cur)
    | k + 1, cur, acc =>
        match heapStepOptAt .one cur.heap cur.term with
        | none => (acc.reverse, cur)
        | some (ev, H', t') =>
            let nxt : HeapConfig := ⟨H', t'⟩
            go (stepNo + 1) k nxt ((stepNo, ev, nxt) :: acc)

/-- Counts total small-step WHNF transitions taken by `stepOpt` up to `fuel`. -/
def evalWithCount (fuel : Nat) (t : Term) : Nat × Term :=
  go 0 fuel t
where
  go (n : Nat) : Nat → Term → Nat × Term
    | 0, cur => (n, cur)
    | k + 1, cur =>
        match stepOpt cur with
        | none    => (n, cur)
        | some t' => go (n + 1) k t'

/-- Deep value normalizer (total, fuel-bounded, 0 `partial`): runs WHNF `stepOpt`, then recursively
normalizes subterms under value constructors (`.roll`, `.pair`, `.inl`, `.inr`, `.isectIntro` witness,
`.ret`) so `eval (bump three).val` prints `4` and `eval twice @0 Nat (fun n => succ n) 0` prints `2`! -/
def evalDeepWithCount (fuel : Nat) (t : Term) : Nat × Term :=
  norm fuel t
where
  norm : Nat → Term → Nat × Term
    | 0, cur => (0, cur)
    | k + 1, cur =>
        let (n0, v) := evalWithCount (k + 1) cur
        let rem := k - n0
        match v with
        | .roll P Pa a =>
            let (n1, a') := norm rem a
            (n0 + n1, .roll P Pa a')
        | .pair q A B a b =>
            let (n1, a') := norm rem a
            let (n2, b') := norm (rem - n1) b
            (n0 + n1 + n2, .pair q A B a' b')
        | .inl A B a =>
            let (n1, a') := norm rem a
            (n0 + n1, .inl A B a')
        | .inr A B b =>
            let (n1, b') := norm rem b
            (n0 + n1, .inr A B b')
        | .isectIntro A B w p =>
            let (n1, w') := norm rem w
            (n0 + n1, .isectIntro A B w' p)
        | .ret e =>
            let (n1, e') := norm rem e
            (n0 + n1, .ret e')
        | other => (n0, other)
  termination_by f _ => f
  decreasing_by all_goals omega

/-- Selects target declarations for `eval` / `heap`: all explicit `eval` declarations if any exist,
otherwise all checked declarations. -/
def selectRunTargets (decls : List CheckedDecl) : List CheckedDecl :=
  let evals := decls.filter (·.isEval)
  if evals.isEmpty then decls else evals

end DisplayedSelf.Surface
