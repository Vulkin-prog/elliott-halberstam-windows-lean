module

public import Lean

/-! # References in the compiled proofs

Follow constant types and values in this development, its port of
the Bombieri–Vinogradov theorem and its pinned
prime variance dependency. Include its analytic libraries, stopping
at the named proof of nonvanishing New.grh.
-/

open Lean

private def source (env : Environment) (n : Name) : Name := Id.run do
  let some i := env.getModuleIdxFor? n | return .anonymous
  return env.header.moduleNames[i.toNat]!

private def localModule (m : Name) : Bool :=
  [`WindowSolution, `Direct, `LeanLab, `Windows, `PrimeResults, `PrimeVariance, `PrimeBridge, `PrimeSpectral].any (·.isPrefixOf m)

private def vendor (m : Name) : Bool :=
  (`AffineGRH).isPrefixOf m || (`ErdosGRH).isPrefixOf m || (`Zeta23).isPrefixOf m

public def main (targets : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (loadExts := false) #[{ module := `WindowSolution }] {}
  let mut queue := (targets.map String.toName).toArray
  let mut seen : NameSet := {}
  let mut pos := 0
  while pos < queue.size do
    let name := queue[pos]!
    pos := pos + 1
    if seen.contains name then continue
    seen := seen.insert name
    let mod := source env name
    let some info := env.checked.get.find? name
      | throw <| IO.userError s!"Missing {name}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | _ => "other"
    let mut children := #[]
    if !localModule mod && !vendor mod then
      throw <| IO.userError s!"Unexpected declaration {name}"
    if name != `New.grh then
      children := (info.getUsedConstantsAsSet.toArray.filter fun n =>
        let m := source env n
        localModule m || vendor m).qsort Name.lt
      queue := queue ++ children
    IO.println (toJson (#[name.toString, mod.toString, kind] ++ children.map Name.toString) |>.compress)
