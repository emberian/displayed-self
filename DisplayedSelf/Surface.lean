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

Connects the human-readable `.gds` parser, elaborator, and pretty-printer directly to the
kernel-verified `Core.Checker`, `Core.EvalCheck.runSteps`, `Core.Syntax.erase`, and
`Core.HeapSemantics.heapStepOptAt` / `runHeapTrace`.
-/

namespace DisplayedSelf.Surface

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.Checker
open DisplayedSelf.Core.HeapSemantics

/-- Default structural recursion fuel for the verified QTT checker in CLI mode. -/
def cliCheckFuel : Nat := 256

/-- Default complete-development conversion fuel for the verified QTT checker in CLI mode. -/
def cliConvFuel : Nat := 16

/-- Default operational step budget for `eval` and `heap` subcommands. -/
def cliEvalFuel : Nat := 200

/-- A checked top-level declaration with its verified `Core.Term`, checked/inferred type, and usage. -/
structure CheckedDecl where
  label  : String
  term   : Term
  ty     : Term
  usage  : Usage
  isEval : Bool := false
  deriving Repr

/-- Parses, elaborates, and certifies every declaration in a `.gds` source string using the
verified `Core.Checker` (`checkQType` / `inferTypeM`). -/
def checkSource (src : String) (checkFuel : Nat := cliCheckFuel) (convFuel : Nat := cliConvFuel) :
    Except String (List CheckedDecl) := do
  let prog ← parseProgram src
  let decls ← elabProgram prog
  let mut checked : List CheckedDecl := []
  let mut idx : Nat := 0
  for d in decls do
    idx := idx + 1
    match d with
    | .defDecl name (some ty) body =>
        if checkQType checkFuel convFuel [] [] body ty then
          checked := { label := s!"def {name}", term := body, ty := ty, usage := [] } :: checked
        else
          let hint :=
            match inferTypeM checkFuel convFuel .one [] body with
            | some (_, infTy) => s!" (inferred type: {prettyTerm infTy})"
            | none            => " (term failed QTT resource/type synthesis)"
          throw s!"type error in 'def {name}': expected {prettyTerm ty}{hint}"
    | .defDecl name none body =>
        match inferTypeM checkFuel convFuel .one [] body with
        | some (γ, infTy) =>
            checked := { label := s!"def {name}", term := body, ty := infTy, usage := γ } :: checked
        | none =>
            throw s!"type error in 'def {name}': failed QTT type/resource synthesis"
    | .checkDecl term ty =>
        if checkQType checkFuel convFuel [] [] term ty then
          checked := { label := s!"check #{idx}", term := term, ty := ty, usage := [] } :: checked
        else
          let hint :=
            match inferTypeM checkFuel convFuel .one [] term with
            | some (_, infTy) => s!" (inferred type: {prettyTerm infTy})"
            | none            => " (term failed QTT resource/type synthesis)"
          throw s!"type error in 'check #{idx}': expected {prettyTerm ty}{hint}"
    | .evalDecl term =>
        match inferTypeM checkFuel convFuel .one [] term with
        | some (γ, infTy) =>
            checked := { label := s!"eval #{idx}", term := term, ty := infTy, usage := γ, isEval := true } :: checked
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
