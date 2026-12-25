import Lean.Replay
import Lean.CoreM

/- Standalone audit tool for the pinned Lean release. Run from the repository
   root after building the libraries. This program is outside the proof graph. -/
open Lean

/-- Read the project index checked by verify.py. The default checks every
    project module. The shorter mode trusts prebuilt imports of the entries. -/
private def targets (entriesOnly : Bool) : IO (Array Name) := do
  let rows := (← IO.FS.readFile "MODULES.tsv").trimAscii.toString.splitOn "\n"
  let mut modules := #[]
  for line in rows.drop 1 do
    let [group, m, _, _] := line.splitOn "\t" | throw <| IO.userError "Malformed module index"
    if !entriesOnly || group == "Paper" ||
        ["VerifyNoPEFinal", "VerifyNoPEUnified433", "VerifyMainPE"].contains m then
      modules := modules.push m.toName
  unless modules.size == (if entriesOnly then 12 else 647) do
    throw <| IO.userError "Incomplete module index"
  return modules

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--entries"] do
    throw <| IO.userError "Usage: lake env lean -s 131072 --run checks/Replay.lean [--entries]"
  initSearchPath (← findSysroot)
  let modules ← targets (!args.isEmpty)
  let names := modules.foldl (fun (s : NameSet) m => s.insert m) {}
  let mut external : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for m in modules do
    let (d, _) ← readModuleData (← findOLean m)
    if d.isModule then throw <| IO.userError s!"Unexpected multi-part object for {m}"
    for i in d.imports do
      if !names.contains i.module then external := external.insert i.module
    for c in d.constants do
      if let .axiomInfo _ := c then throw <| IO.userError s!"Unexpected project axiom {c.name}"
      -- Match Lean.Replay. Unsafe compiler helpers have no role in kernel proofs.
      if c.isUnsafe || c.isPartial then continue
      if let some old := decls[c.name]? then
        unless old.type == c.type && old.levelParams == c.levelParams && old.value? == c.value? do
          throw <| IO.userError s!"Inconsistent declarations for {c.name}"
      decls := decls.insert c.name c
  let imports := external.toList.toArray.map fun n => ({module := n} : Import)
  IO.println s!"Replaying {decls.size} declarations from {modules.size} modules"
  (← IO.getStdout).flush
  let env ← importModules imports {} 0
  for m in env.header.moduleNames do
    if names.contains m then throw <| IO.userError s!"Target module in base environment: {m}"
  let checked ← env.replay decls
  -- Replay adds local declarations directly to the kernel environment.
  let kernel := checked.toKernelEnv
  for (n, c) in decls do
    let some actual := kernel.find? n | throw <| IO.userError s!"Missing declaration {n}"
    unless actual.type == c.type do throw <| IO.userError s!"Declaration type mismatch for {n}"
  IO.println "Kernel replay succeeded"
