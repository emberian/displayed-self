import Lean

namespace DisplayedSelf.CensusCheck
open Lean

/-- Standard Lean 4 kernel axioms allowed in foundational proofs.
    `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and all user-declared
    `axiom`s are strictly rejected. -/
def allowedKernelAxioms : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice]

/-- Strictly constructive kernel axioms (excluding `Classical.choice`). -/
def allowedConstructiveAxioms : List Name :=
  [``propext, ``Quot.sound]

/-- Transitively collect all `ConstantInfo.axiomInfo` names reachable from `root`. -/
def collectAxioms (root : Name) : MetaM (List Name) := do
  return (← Lean.collectAxioms root).toList

/-- Verify every declaration in `decls` exists in the current environment and
    depends on zero `sorryAx` and zero axioms outside `allowedKernelAxioms`. -/
def auditDeclarations (decls : List Name) : MetaM Unit := do
  let env ← getEnv
  for d in decls do
    let some _ := env.find? d
      | throwError s!"[Census] Missing declaration: {d}"
    let axs ← Lean.collectAxioms d
    for ax in axs do
      if ax == ``sorryAx then
        throwError s!"[Census] VIOLATION: {d} depends on sorryAx!"
      if !allowedKernelAxioms.contains ax then
        throwError s!"[Census] VIOLATION: {d} depends on non-standard axiom {ax}!"
  IO.println s!"[Census] Verified {decls.length} headline declarations: 0 sorryAx, 0 custom axioms."

/-- Verify every declaration in `names` exists in the current environment and
    depends on zero `sorryAx`, zero `Classical.choice`, and zero non-standard
    axioms (strictly constructive kernel fragment: at most `propext`, `Quot.sound`). -/
def auditConstructiveDeclarations (names : List Name) : MetaM Unit := do
  let env ← getEnv
  for d in names do
    let some _ := env.find? d
      | throwError s!"[Census] Missing declaration: {d}"
    let axs ← Lean.collectAxioms d
    for ax in axs do
      if ax == ``sorryAx then
        throwError s!"[Census] CONSTRUCTIVE VIOLATION: {d} depends on sorryAx!"
      if ax == ``Classical.choice then
        throwError s!"[Census] CONSTRUCTIVE VIOLATION: {d} depends on Classical.choice!"
      if !allowedConstructiveAxioms.contains ax then
        throwError s!"[Census] CONSTRUCTIVE VIOLATION: {d} depends on non-standard axiom {ax}!"
  IO.println s!"[Census] Verified {names.length} constructive declarations: 0 sorryAx, 0 Classical.choice, 0 custom axioms."

end DisplayedSelf.CensusCheck
