import RTS
import Lean.Util.CollectAxioms

/-! Audit of every module `RTS.*`. It fails if

* a module declares an axiom, an opaque constant, or an unsafe or partial constant that Lean did not generate itself, or
* any theorem or definition uses an axiom beyond Lean's standard three, directly or through anything it needs. The search
  reads all statements and proofs, those of Mathlib included, so a `sorry` at any depth is found.

It prints how many modules, theorems and constants were audited. `recheck.sh` checks the same proofs with three other kernels. -/

open Lean Elab Command

/-- All constants that the roots use, directly or not, and the axioms among them. -/
def closureAxioms (env : Environment) (roots : Array Name) : Nat × Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  let mut ax : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.find? c | ax := ax.push (`MISSING ++ c)
    if let .axiomInfo _ := i then ax := ax.push c
    for d in i.type.getUsedConstants do
      if !seen.contains d then todo := todo.push d
    if let some v := i.value? (allowOpaque := true) then
      for d in v.getUsedConstants do
        if !seen.contains d then todo := todo.push d
    if let .inductInfo v := i then
      for d in v.ctors do
        if !seen.contains d then todo := todo.push d
  return (seen.size, ax)

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut mods : Nat := 0
  let mut thms : Nat := 0
  let mut roots : Array Name := #[]
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`RTS).isPrefixOf mod do continue
    unless mod == `RTS do mods := mods + 1
    for c in data.constNames do
      let some i := env.find? c | throwError "{c} of {mod} is missing"
      roots := roots.push c
      match i with
      | .axiomInfo _ => throwError "{mod} declares the axiom {c}"
      | .opaqueInfo _ => unless c.isInternalDetail || i.isUnsafe do throwError "{mod} declares the opaque constant {c}"
      | .thmInfo _ => unless c.isInternalDetail do thms := thms + 1
      | _ => pure ()
      if i.isUnsafe || i.isPartial then
        unless c.isInternalDetail do throwError "{mod} declares the unsafe or partial constant {c}"
  if thms == 0 then throwError "no theorems audited"
  let (n, ax) := closureAxioms env roots
  let bad := ax.toList.filter (!allowed.contains ·)
  unless bad.isEmpty do throwError "axioms that are not standard: {bad}"
  -- Lean's own bookkeeping must agree with the search
  for c in roots do
    let some (.thmInfo _) := env.find? c | continue
    if c.isInternalDetail then continue
    let bad := (← liftCoreM (collectAxioms c)).toList.filter (!allowed.contains ·)
    unless bad.isEmpty do throwError "{c} depends on {bad}"
  logInfo m!"audited {thms} theorems in {mods} modules: standard axioms only, also among the {n} constants they use"
