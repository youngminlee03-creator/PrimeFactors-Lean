import Lean
import Lean.Replay

/-! Replay only this project's compiled declarations in an environment
containing the external dependencies but no PrimeFactors module. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `PrimeFactors}] {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut imports : Array Import := #[]
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`PrimeFactors).isPrefixOf mod then
      for imp in md.imports do
        unless (`PrimeFactors).isPrefixOf imp.module || imports.any (fun i => i.module == imp.module) do
          imports := imports.push imp
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then
          throw <| IO.userError s!"Non-replayable declaration {ci.name}"
        if let .axiomInfo .. := ci then
          throw <| IO.userError s!"Project axiom {ci.name}"
        cs := cs.insert ci.name ci
  unless cs.contains `PrimeFactors.theorem11 &&
      cs.contains `PrimeFactors.ford_qian && cs.contains `PrimeFactors.ford_qian_explicit &&
      cs.contains `PrimeFactors.prime_ideal_theorem && cs.contains `PrimeFactors.zero_free &&
      cs.contains `PrimeFactors.Perron.quantitative_pnt && cs.contains `PrimeFactors.ideal_continuation &&
      cs.contains `PrimeFactors.idealA_landau && cs.contains `PrimeFactors.theorem11_elementary &&
      cs.contains `PrimeFactors.main_pointwise && cs.contains `PrimeFactors.bombieri_weil &&
      cs.contains `PrimeFactors.lemma33 && cs.contains `PrimeFactors.lemma34 &&
      cs.contains `PrimeFactors.lemma22_pointwise && cs.contains `PrimeFactors.proposition21_pointwise &&
      cs.contains `PrimeFactors.erdos_turan && cs.contains `PrimeFactors.weighted_prime_roots &&
      cs.contains `PrimeFactors.main_seven_liminf && cs.contains `PrimeFactors.theorem11_from_ford_qian &&
      cs.contains `PrimeFactors.theorem11_averaged &&
      cs.contains `PrimeFactors.main_unconditional && cs.contains `PrimeFactors.proposition21 && cs.contains `PrimeFactors.root_firstMoment do
    throw <| IO.userError "Missing principal theorem"
  let base ← importModules imports {}
  for n in base.header.moduleNames do
    if (`PrimeFactors).isPrefixOf n then
      throw <| IO.userError s!"Project module in base environment {n}"
  -- Independent imports can realize the same compiler-generated lemma.
  -- Only accept an exact match of theorem data outside our namespace.
  for (n, ci) in cs.toList do
    if let some old := base.find? n then
      match ci, old with
      | .thmInfo a, .thmInfo b =>
        if a != b || (`PrimeFactors).isPrefixOf n then
          throw <| IO.userError s!"Conflicting theorem {n}"
        IO.println s!"Identical theorem already supplied by external imports: {n}"
        cs := cs.erase n
      | _, _ => throw <| IO.userError s!"Conflicting declaration {n}"
  let dst ← base.replay cs
  for (n, ci) in cs.toList do
    let some ci' := dst.find? n | throw <| IO.userError s!"Missing declaration {n}"
    unless ci'.type == ci.type do
      throw <| IO.userError s!"Type mismatch {n}"
  IO.println s!"PASS. Kernel replay checked {cs.size} project declarations on top of imported dependencies."
