module

public import Lean.Replay
public import Lean.Util.Path

/-! Optional independent kernel replay of the project declarations.
Run from this directory after building: lake env lean --run KernelCheck.lean Verified
No Lean source is elaborated on the basis of a generated axiom list.
The base environment contains only external imports. -/

@[expose] public section

open Lean

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "Expected at least one root module."
  initSearchPath (← findSysroot)
  let roots : Array Import := args.toArray.map fun arg => {module := arg.toName}
  let (_, s) ← withImporting (importModulesCore roots |>.run)
  let mut base : ImportState := {}
  let mut imports : Array Import := #[]
  let mut localNames : NameSet := {}
  let mut count := 0
  for name in s.moduleNames, md in s.moduleData, region in s.regions do
    let src : System.FilePath := name.toString ++ ".lean"
    if ← src.pathExists then
      localNames := localNames.insert name
      count := count + 1
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then continue
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"Project axiom: {ci.name}"
    else
      imports := imports.push { module := name }
      base := { base with moduleNames := base.moduleNames.push name
                          moduleNameSet := base.moduleNameSet.insert name
                          moduleData := base.moduleData.push md
                          regions := base.regions.push region }
  for imp in roots do
    unless localNames.contains imp.module do
      throw <| IO.userError s!"No corresponding source in this directory: {imp.module}"
  let env ← withImporting (finalizeImport (leakEnv := false) (loadExts := false) base imports {})
  IO.println s!"Project modules in the dependency closure: {count}"
  let mut current := env
  let mut total := 0
  for modName in s.moduleNames, md in s.moduleData do
    if !localNames.contains modName then continue
    let mut pending : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then continue
      if let some prev := current.toKernelEnv.find? ci.name then
        unless prev.isTheorem && ci.isTheorem && prev.type == ci.type do
          throw <| IO.userError s!"Duplicate constant: {ci.name}"
      else
        pending := pending.insert ci.name ci
    -- Private proofs in distinct modules may share their user-facing
    -- names. Only the kernel environment is shared across module boundaries.
    let checked ← Lean.Environment.replay pending current
    current := Lean.Environment.ofKernelEnv checked.toKernelEnv
    total := total + pending.size
  IO.println s!"Kernel replay complete: {total} safe declarations."
