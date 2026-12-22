module

public import Lean

/-! # Check the compiled definitions in the two independently elaborated files

Elaboration can choose different instances in different import contexts.
This local regression test compares every declaration in the two modules,
including the values of auxiliary theorems inside definitions. Only the
proofs selected by comparator.json are expected to differ. The external
Comparator and independent kernels remain separate checks.
-/

open Lean

private def parts (mod : Name) : IO (Array ModuleData) := do
  let f ← findOLean mod
  let entries ← readModuleDataParts
    #[f, OLeanLevel.server.adjustFileName f, OLeanLevel.private.adjustFileName f]
  return entries.map Prod.fst

private def check (tag : String) (a b : ModuleData) (targets : Array Name) : IO Unit := do
  let mut errors := #[]
  for x in a.constants do
    let some y := b.constants.find? (·.name == x.name)
      | throw <| IO.userError s!"{tag} missing {x.name}"
    if x.levelParams != y.levelParams || x.type != y.type then
      errors := errors.push s!"type of {x.name}"
    if targets.contains x.name then continue
    let same := match x, y with
      | .defnInfo p, .defnInfo q => p.value == q.value
      | .thmInfo p, .thmInfo q => p.value == q.value
      | .axiomInfo _, .axiomInfo _ => true
      | _, _ => false
    unless same do
      errors := errors.push s!"value of {x.name}"
  unless errors.isEmpty do
    throw <| IO.userError s!"{tag} differences: {errors}"
  unless a.constants.size == b.constants.size do
    throw <| IO.userError s!"{tag} number of constants differs"
  for n in targets do
    unless a.constNames.contains n do
      throw <| IO.userError s!"{tag} unused target {n}"
  IO.println s!"{tag} checked {a.constants.size} constants and {targets.size} statements"

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let cfg ← IO.ofExcept <| Json.parse (← IO.FS.readFile "comparator.json")
  let targets : Array String ← IO.ofExcept <| cfg.getObjValAs? (Array String) "theorem_names"
  let a ← parts `WindowChallenge
  let b ← parts `WindowSolution
  check "Public" a[0]! b[0]! (targets.map String.toName)
  check "Full" a[2]! b[2]! (targets.map String.toName)
