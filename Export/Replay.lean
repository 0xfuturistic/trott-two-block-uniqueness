import Lean
import Lean.Replay

open Lean

/-- Recheck the definitions and the full proof, omitting the target declaration.
Only Mathlib is imported into the new environment. The original theorem
statement supplies a type for comparison and no value to the kernel. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut env ← importModules #[{module := `Mathlib}] {}
  let mut skipped := 0
  let mut total := 0
  let placeholder := `OMA.S_arxiv_2108_03664.main
  let mut target : Option Expr := none
  let mut seen : NameSet := ∅
  for mod in ["OMAStatements/S_arxiv_2108_03664", "Candidate"] do
    let (data, _) ← readModuleData (mod ++ ".olean")
    let mut entries : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      if c.name == placeholder then
        unless mod == "OMAStatements/S_arxiv_2108_03664" && c.isTheorem do
          throw <| IO.userError "Unexpected declaration for target"
        target := some c.type
        continue
      if c.isUnsafe || c.isPartial then
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"Unexpected axiom {c.name}"
      if (env.toKernelEnv.find? c.name).isSome then
        throw <| IO.userError s!"Repeated declaration {c.name}"
      entries := entries.insert c.name c
      seen := seen.insert c.name
    env ← env.replay entries
    for (n, _) in entries do
      unless (env.toKernelEnv.find? n).isSome do
        throw <| IO.userError s!"Missing after replay {n}"
    total := total + entries.size
    IO.println s!"{mod} replayed {entries.size} logical declarations"
  for n in [`OMA.solution, `Trott.single_endpoint_unique, `Trott.corrected_spacing,
            `Trott.shared_shape, `Trott.two_blocks_unique, `Trott.disjoint,
            `Close.complete, `Pade.gap27, `Pade.large27] do
    unless seen.contains n && (env.toKernelEnv.find? n).isSome do
      throw <| IO.userError s!"Missing theorem {n}"
  if (env.toKernelEnv.find? placeholder).isSome then
    throw <| IO.userError "Problem placeholder unexpectedly present"
  let some proof := env.toKernelEnv.find? `OMA.solution
    | throw <| IO.userError "No OMA.solution"
  unless proof.isTheorem && target == some proof.type do
    throw <| IO.userError "The statement and proof types differ"
  IO.println "OMA.solution has exactly the original target type. The placeholder is absent."
  IO.println s!"Omitted {skipped} unsafe or partial compiler declarations."
  IO.println s!"Fresh kernel accepted {total} logical declarations. No added axioms."
