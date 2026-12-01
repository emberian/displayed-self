import Lean

namespace DisplayedSelf.CensusCheck
open Lean

/-- Standard Lean 4 kernel axioms allowed in foundational proofs.
    `sorryAx` and all user-declared `axiom`s are strictly rejected. -/
def allowedKernelAxioms : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice]

/-- Transitively collect all `ConstantInfo.axiomInfo` names reachable from `root`. -/
partial def collectAxioms (env : Environment) (root : Name) : List Name :=
  let (_, st) := go root |>.run ({}, #[])
  st.2.toList
where
  go (n : Name) : StateM (NameSet × Array Name) Unit := do
    let (seen, _) ← get
    if seen.contains n then return
    modify fun (s, acc) => (s.insert n, acc)
    let some info := env.find? n | return
    match info with
    | .axiomInfo _ =>
      modify fun (s, acc) => (s, acc.push n)
    | _ =>
      if let some v := info.value? (allowOpaque := true) then
        for c in v.getUsedConstants do
          go c
      for c in info.type.getUsedConstants do
        go c

/-- Verify every declaration in `decls` exists in `env` and depends on zero `sorryAx`
    and zero custom axioms outside `allowedKernelAxioms`. -/
def auditDeclarations (env : Environment) (decls : List Name) : MetaM Unit := do
  for d in decls do
    let some _ := env.find? d
      | throwError s!"[Census] Missing declaration: {d}"
    let axs := collectAxioms env d
    for ax in axs do
      if ax == ``sorryAx then
        throwError s!"[Census] VIOLATION: {d} depends on sorryAx!"
      if !allowedKernelAxioms.contains ax then
        throwError s!"[Census] VIOLATION: {d} depends on non-standard axiom {ax}!"
  IO.println s!"[Census] Verified {decls.length} headline declarations: 0 sorryAx, 0 custom axioms."

end DisplayedSelf.CensusCheck
