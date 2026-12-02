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
def cliConvFuel : Nat := 24

/-- Default operational step budget for `eval` and `heap` subcommands. -/
def cliEvalFuel : Nat := 260

/-- A checked top-level declaration with its verified closed $O(n)$ `Core.Term`, type, and usage. -/
structure CheckedDecl where
  label  : String
  term   : Term
  ty     : Term
  usage  : Usage
  isEval : Bool := false
  deriving Repr

/-- Lazily materializes transparent inline `def` bindings ONLY when a declaration needs
definitional unfolding (e.g. a type alias `def T : U0 := Nat` or `Eq` over an earlier `def`). -/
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

/-- Parses, elaborates, and certifies every declaration in a `.gds` source string using the
verified `Core.Checker` (`checkQType` / `inferTypeM`).

Top-level `def` chains are checked **contextually in $O(n)$ time** against a growing typing
context `Γ_defs` (each `def` checked once; closed runtime terms assembled via linear-size
`wrapLetTelescope`), falling back to transparent definitional unfolding ONLY if an opaque
contextual check fails (e.g. type aliases or `Eq` proofs over earlier definitions). -/
def checkSource (src : String) (checkFuel : Nat := cliCheckFuel) (convFuel : Nat := cliConvFuel) :
    Except String (List CheckedDecl) := do
  let prog ← parseProgram src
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
    | .defDecl name (some sTy) sBody =>
        -- 1. Fast O(n) contextual path: check once in `ctx` with `.omega` top-level budget!
        let fastOk : Except String (Term × Term × Term × Term) := do
          let tyCtx ← elabTermBi [] names ctx none checkFuel convFuel sTy
          let bodyCtx ← elabTermBi [] names ctx (some tyCtx) checkFuel convFuel sBody
          if checkQType checkFuel convFuel ctx ctxUsage bodyCtx tyCtx then
            pure (tyCtx, bodyCtx, wrapLetTelescope telVals bodyCtx, closeTypeWithTel telVals tyCtx)
          else
            throw "contextual check failed"
        match fastOk with
        | .ok (tyCtx, bodyCtx, closedTerm, closedTy) =>
            names := name :: names
            ctx := tyCtx :: ctx
            telVals := (tyCtx, bodyCtx) :: telVals
            defHistory := (name, some sTy, sBody) :: defHistory
            checked := { label := s!"def {name}", term := closedTerm, ty := closedTy, usage := [] } :: checked
        | .error _ =>
            -- 2. Transparent unfolding fallback (for type aliases / definitional Eq over earlier defs):
            let inlineDefs ← materializeInlineDefs checkFuel convFuel defHistory
            let tyClosed ← elabTermBi inlineDefs [] [] none checkFuel convFuel sTy
            let bodyClosed ← elabTermBi inlineDefs [] [] (some tyClosed) checkFuel convFuel sBody
            if checkQType checkFuel convFuel [] [] bodyClosed tyClosed then
              let shift := ctx.length
              let tyShifted := if shift == 0 then tyClosed else rename (· + shift) tyClosed
              let bodyShifted := if shift == 0 then bodyClosed else rename (· + shift) bodyClosed
              names := name :: names
              ctx := tyShifted :: ctx
              telVals := (tyShifted, bodyShifted) :: telVals
              defHistory := (name, some sTy, sBody) :: defHistory
              checked := { label := s!"def {name}", term := bodyClosed, ty := tyClosed, usage := [] } :: checked
            else
              let hint :=
                match inferTypeM checkFuel convFuel .one [] bodyClosed with
                | some (_, infTy) => s!" (inferred type: {prettyTerm infTy})"
                | none            => " (term failed QTT resource/type synthesis)"
              throw s!"type error in 'def {name}': expected {prettyTerm tyClosed}{hint}"
    | .defDecl name none sBody =>
        let fastOk : Except String (Term × Term × Term × Term) := do
          let bodyCtx ← elabTermBi [] names ctx none checkFuel convFuel sBody
          match inferTypeM checkFuel convFuel .one ctx bodyCtx with
          | some (γ, infTy) =>
              if γ.length == ctxUsage.length then
                pure (infTy, bodyCtx, wrapLetTelescope telVals bodyCtx, closeTypeWithTel telVals infTy)
              else
                throw "usage check failed"
          | none => throw "contextual synthesis failed"
        match fastOk with
        | .ok (tyCtx, bodyCtx, closedTerm, closedTy) =>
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
                let shift := ctx.length
                let tyShifted := if shift == 0 then infTy else rename (· + shift) infTy
                let bodyShifted := if shift == 0 then bodyClosed else rename (· + shift) bodyClosed
                names := name :: names
                ctx := tyShifted :: ctx
                telVals := (tyShifted, bodyShifted) :: telVals
                defHistory := (name, none, sBody) :: defHistory
                checked := { label := s!"def {name}", term := bodyClosed, ty := infTy, usage := γ } :: checked
            | none =>
                throw s!"type error in 'def {name}': failed QTT type/resource synthesis"
    | .checkDecl sTerm sTy =>
        let fastOk : Except String (Term × Term) := do
          let tyCtx ← elabTermBi [] names ctx none checkFuel convFuel sTy
          let tCtx ← elabTermBi [] names ctx (some tyCtx) checkFuel convFuel sTerm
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
              let hint :=
                match inferTypeM checkFuel convFuel .one [] tClosed with
                | some (_, infTy) => s!" (inferred type: {prettyTerm infTy})"
                | none            => " (term failed QTT resource/type synthesis)"
              throw s!"type error in 'check #{idx}': expected {prettyTerm tyClosed}{hint}"
    | .evalDecl sTerm =>
        let fastOk : Except String (Term × Term) := do
          let tCtx ← elabTermBi [] names ctx none checkFuel convFuel sTerm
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
                throw s!"type error in 'eval #{idx}': failed QTT type/resource synthesis"
  pure checked.reverse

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

/-- Counts total small-step transitions taken by `stepOpt` up to `fuel`. -/
def evalWithCount (fuel : Nat) (t : Term) : Nat × Term :=
  go 0 fuel t
where
  go (n : Nat) : Nat → Term → Nat × Term
    | 0, cur => (n, cur)
    | k + 1, cur =>
        match stepOpt cur with
        | none    => (n, cur)
        | some t' => go (n + 1) k t'

/-- Selects target declarations for `eval` / `heap`: all explicit `eval` declarations if any exist,
otherwise all checked declarations. -/
def selectRunTargets (decls : List CheckedDecl) : List CheckedDecl :=
  let evals := decls.filter (·.isEval)
  if evals.isEmpty then decls else evals

end DisplayedSelf.Surface
