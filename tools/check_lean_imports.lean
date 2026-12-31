import Lean

open Lean

/- Inspect compiled headers without loading the proofs into the environment.
   Run after building the named modules, from the paper's Lean directory. -/
private partial def checkImports (m : Name) (path : List Name) (seen : NameSet) :
    IO NameSet := do
  if seen.contains m then return seen
  let path := m :: path
  if m == `Mathlib || m == `Mathlib.Tactic then
    let chain := String.intercalate " -> " (path.reverse.map toString)
    throw <| IO.userError s!"Replace the umbrella import with specific modules: {chain}"
  let (data, _) ← readModuleData (← findOLean m)
  let mut seen := seen.insert m
  for dep in data.imports do
    seen ← checkImports dep.module path seen
  return seen

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw <| IO.userError "Supply at least one built module name."
  initSearchPath (← findSysroot)
  let mut seen : NameSet := {}
  for root in args do
    seen ← checkImports root.toName [] seen
  IO.println s!"Checked {seen.toArray.size} modules. No imports of Mathlib or Mathlib.Tactic."
