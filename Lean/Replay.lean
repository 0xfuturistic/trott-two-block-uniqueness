-- Replay in a fresh environment and audit all advertised theorems.
import Lean
import Lean.Replay

open Lean

-- These checks are unconditional. Omitting a branch of the proof must fail.
def required : List Name := [
  `Trott.original_solution, `Trott.disjoint, `Trott.two_blocks_unique,
  `Trott.single_endpoint_unique, `Trott.one_block_overlap,
  `Trott.one_block_example, `Trott.one_block_not_unique,
  `Trott.shared_shape, `Trott.admissible_pair, `Trott.manyBases_iff, `Trott.manyBases_least,
  `Trott.Frequency.sharedPairs_card, `Trott.Frequency.sharedPairs_error,
  `Trott.Frequency.count_asymptotic, `Trott.Frequency.sharedPairs_limit,
  `Trott.power_separation, `Trott.corrected_spacing, `Trott.directed_spacing,
  `Trott.exact_minimum, `Trott.exact_minimum_extended, `Trott.shift_obstruction,
  `Sharp.block_sound, `Sharp.certified, `Sharp.small_spacing, `Sieve.verifyPlain_sound,
  `Pade.double_gap, `Pade.uniform_gap, `PaperBounds.perturbation,
  `PaperBounds.decomposition, `PaperBounds.scaled_value]

/-- Only import the library dependencies. None of the project's compiled
modules are passed to importModules. Replay their declarations from scratch. -/
def main (args : List String) : IO Unit := do
  let mods := args
  initSearchPath (← findSysroot)
  let mut imports : Array Import := #[]
  for mod in mods do
    let (data, _) ← readModuleData (mod ++ ".olean")
    for imp in data.imports do
      if mods.contains imp.module.toString then continue
      unless imp.module == `Init || (`Mathlib).isPrefixOf imp.module do
        throw <| IO.userError s!"Unrecognized external dependency {imp.module}"
      unless imports.any (fun i => i.module == imp.module) do
        imports := imports.push imp
  let mut env ← importModules imports {}
  let mut skipped := 0
  let mut total := 0
  let mut seen : NameSet := ∅
  for mod in mods do
    let (data, _) ← readModuleData (mod ++ ".olean")
    let mut entries : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      if c.isUnsafe || c.isPartial then
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"Unexpected axiom {c.name}"
      if let some prev := env.toKernelEnv.find? c.name then
        -- Sibling modules can both generate exactly the same equation theorem.
        unless seen.contains c.name && c.isTheorem && prev.isTheorem &&
            c.levelParams == prev.levelParams && c.type == prev.type do
          throw <| IO.userError s!"Conflicting declaration {c.name}"
        IO.println s!"Already checked theorem with identical type {c.name}"
        continue
      entries := entries.insert c.name c
      seen := seen.insert c.name
    env ← env.replay entries
    for (n, _) in entries do
      unless (env.toKernelEnv.find? n).isSome do
        throw <| IO.userError s!"Missing after replay {n}"
    total := total + entries.size
    IO.println s!"{mod} replayed {entries.size} logical declarations"

  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for n in required do
    unless seen.contains n && ((env.toKernelEnv.find? n).any (·.isTheorem)) do
      throw <| IO.userError s!"Missing theorem {n}"
    let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO
      { fileName := "Replay.lean", fileMap := default } { env := env }
    for ax in axs do
      unless allowed.contains ax do
        throw <| IO.userError s!"Unexpected axiom {ax} in {n}"
    IO.println s!"{n} depends on {axs}"
  IO.println s!"Checked {required.length} required theorems."
  IO.println s!"Omitted {skipped} unsafe or partial compiler declarations."
  IO.println s!"Fresh kernel accepted {total} logical declarations. No added axioms."
