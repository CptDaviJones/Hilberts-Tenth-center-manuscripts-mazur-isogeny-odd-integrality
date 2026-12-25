import Lean
/-! Read-only proof dependency audit. This file is run separately from the proof.
It traverses the actual kernel declarations, including proof terms of imported
theorems. No extra declarations are installed in the proof environment. -/
open Lean

def closureOf (env : Environment) (root : Name) : IO (Std.HashMap Name ConstantInfo) := do
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut stack := #[root]
  let kernel := env.toKernelEnv
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    let some ci := kernel.find? n | throw (IO.userError s!"Missing {n}")
    seen := seen.insert n ci
    if seen.size % 50000 == 0 then
      IO.println s!"SCANNED {seen.size} declarations"
      (← IO.getStdout).flush
    for x in ci.getUsedConstantsAsSet do
      if !seen.contains x then stack := stack.push x
    match ci with
    | .inductInfo v =>
      for x in v.all do
        if !seen.contains x then stack := stack.push x
    | .ctorInfo v => stack := stack.push v.induct
    | .quotInfo _ =>
      for x in [`Quot,`Quot.mk,`Quot.lift,`Quot.ind,`Eq] do
        if !seen.contains x then stack := stack.push x
    | _ => pure ()
  return seen

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `MazurOdd}] {} 0
  let root := `Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality
  let decls ← closureOf env root
  IO.println s!"ROOT {root}"
  IO.println s!"DECLARATIONS {decls.size}"
  (← IO.getStdout).flush
  let moduleNames := env.header.moduleNames
  let mut usage : Std.HashMap Name Nat := {}
  let mut axioms : NameSet := {}
  let mut special : Nat := 0
  for (n, ci) in decls do
    if let .axiomInfo _ := ci then
      axioms := axioms.insert n
    if ci.isUnsafe || ci.isPartial then special := special + 1
    let some idx := env.getModuleIdxFor? n | throw (IO.userError s!"No module for {n}")
    let m := moduleNames[idx.toNat]!
    let k := usage.getD m 0
    usage := usage.insert m (k + 1)
  for n in axioms do
    IO.println s!"AXIOM {n}"
    if ![`propext,`Classical.choice,`Quot.sound].contains n then
      throw (IO.userError s!"Unexpected axiom {n}")
  IO.println s!"PARTIAL_OR_UNSAFE {special}"
  IO.println s!"MODULES {usage.size}"
  if special != 0 then
    throw (IO.userError "Partial or unsafe declaration in proof dependencies")
  let upstream := fun (m : Name) =>
    [`Definitions, `P2M, `Theorems].any fun n => n.isPrefixOf m
  IO.println s!"FLT_IMPORT_COUNT {(moduleNames.filter upstream).size}"
  IO.println s!"FLT_USED_COUNT {(usage.keys.filter upstream).length}"
  if args.contains "--imports" then
    for m in moduleNames do
      if upstream m then IO.println s!"FLT_IMPORT {m}"
  let stages := [
    `CuspDisk.point_native, `CuspDisk.actual_parameter,
    `MazurDescent.arithmetic_descent, `ModularCurve.eisensteinQuotientInvariantsFiniteAt_heckeModuleBar,
    `CuspDisk.Generic.Fibre.bad_open, `CuspDisk.Generic.Fibre.near_graph,
    `CuspDisk.Generic.Fibre.near_aj, `CuspDisk.Generic.Fibre.cert_proj,
    `CuspDisk.Generic.Fibre.integral_exists, `CuspDisk.Generic.Fibre.uniform_stalk,
    `CuspDisk.Generic.Fibre.stalk_extension, `CuspDisk.Generic.Fibre.stalk_regular,
    `CuspDisk.Generic.Fibre.regular_at_origin, `CuspDisk.Generic.Fibre.from_local_regular,
    `CuspDisk.Generic.Fibre.clean_of_regular, `CuspDisk.Generic.Fibre.arc_of_extension,
    `CuspDisk.Points.point_torsion, `FLTAudit.CuspLog.exists_primeWord_tsum_ne_zero,
    `CuspDisk.Generic.rigid_generic, `CuspDisk.Generic.fixes_specialization,
    `CuspDisk.Generic.two_cusps]
  let mut missing := #[]
  for name in stages do
    IO.println s!"STAGE {name} {decls.contains name}"
    unless decls.contains name do missing := missing.push name
  if args.contains "--modules" then
    for m in usage.keys.toArray.qsort Name.lt do
      IO.println s!"USE {m} {usage.getD m 0}"
  unless missing.isEmpty do
    throw (IO.userError s!"Missing proof stages {missing}")
  IO.println "CLOSURE_OK"
