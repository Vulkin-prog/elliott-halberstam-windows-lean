/-
A second dependency check for the windows article. Run from a checkout of
the versioned project after building WindowSolution:

    lake env lean --run path/to/Reach.lean

The proof graph is traversed without a module filter or a stop at library
boundaries. It includes types, values (also opaque), constructors and
recursors as specified by Lean.ConstantInfo.getUsedConstantsAsSet.
SPDX-License-Identifier: Apache-2.0
-/
import Lean
open Lean

private def src (env : Environment) (n : Name) : Name := Id.run do
  let some i := env.getModuleIdxFor? n | return .anonymous
  return env.header.moduleNames[i.toNat]!

private def tally (x : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat :=
  x.insert k (x.getD k 0 + 1)

private def reach (env : Environment) (roots : Array Name) : IO Json := do
  let mut seen : Std.HashSet Name := {}
  let mut modules : NameSet := {}
  let mut queue := roots
  let mut kinds : Std.HashMap String Nat := {}
  let mut families : Std.HashMap String Nat := {}
  let mut ax : NameSet := {}
  let mut importedProofs : NameSet := {}
  let mut opaqueNames : NameSet := {}
  let mut pos := 0
  let mut links := 0
  for root in roots do
    let some (.thmInfo _) := env.checked.get.find? root
      | throw <| IO.userError s!"Unknown theorem {root}"
    seen := seen.insert root
  while pos < queue.size do
    let n := queue[pos]!
    pos := pos + 1
    let some ci := env.checked.get.find? n
      | throw <| IO.userError s!"Missing constant {n}"
    let m := src env n
    modules := modules.insert m
    let family := (m.toString.splitOn ".").head!
    families := tally families family
    if family == "ErdosGRH" || family == "AffineGRH" then
      importedProofs := importedProofs.insert n
    if let .opaqueInfo _ := ci then
      opaqueNames := opaqueNames.insert n
    if let .axiomInfo _ := ci then
      ax := ax.insert n
    let kind := match ci with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "inductive"
      | .opaqueInfo _ => "opaque"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .quotInfo _ => "quotient"
    kinds := tally kinds kind
    for child in ci.getUsedConstantsAsSet do
      links := links + 1
      if !seen.contains child then
        seen := seen.insert child
        queue := queue.push child
  let obj := fun (m : Std.HashMap String Nat) => Json.mkObj (m.toList.map fun (k,n) => (k,toJson n))
  let sortNames := fun (s : NameSet) => (s.toArray.qsort Name.lt).map Name.toString
  let axs := sortNames ax
  unless axs.size == 3 && axs.all (fun n => #["propext", "Classical.choice", "Quot.sound"].contains n) do
    throw <| IO.userError s!"Unexpected axioms {axs}"
  if seen.contains `New.grh || seen.contains `sorryAx then
    throw <| IO.userError "Unexpected dependency"
  return Json.mkObj [
    ("roots",toJson (roots.map Name.toString)),
    ("declarations",toJson seen.size),("edges",toJson links),
    ("module_count",toJson modules.toArray.size),
    ("axioms",toJson axs),("kinds",obj kinds),("module_groups",obj families),
    ("opaque_constants",toJson (sortNames opaqueNames)),
    ("constants_from_AffineGRH_or_ErdosGRH",toJson (sortNames importedProofs)),
    ("New.grh",toJson (seen.contains `New.grh)),("sorryAx",toJson (seen.contains `sorryAx))]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let cfg ← IO.ofExcept <| Json.parse (← IO.FS.readFile "comparator.json")
  let targets : Array String ← IO.ofExcept <| cfg.getObjValAs? (Array String) "theorem_names"
  unless targets.size == 29 && targets.toList.eraseDups.length == 29 do
    throw <| IO.userError "Expected all 29 distinct theorem names for windows"
  let env ← importModules (loadExts := false) #[{ module := `WindowSolution }] {}
  -- Positive control. The older proof, present in the environment, actually uses New.grh.
  let some ci := env.checked.get.find? `EHWindow.on_line | throw <| IO.userError "No control"
  unless ci.getUsedConstantsAsSet.contains `New.grh && (env.checked.get.find? `New.grh).isSome do
    throw <| IO.userError "The positive control failed"
  let report ← reach env (targets.map String.toName)
  IO.println (Json.mkObj [("positive_control",toJson "EHWindow.on_line uses New.grh"),
    ("all_selected_proofs",report)]).pretty
