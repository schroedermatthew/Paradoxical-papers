import Lean
import Lean.Replay
open Lean System

/-! Check the Lean proofs of a paper once more, without relying on the files in its folder.

Build first. Then run this program in the folder with the lakefile. Name the root module, and after it the roots
of the other local projects that it uses:

    lake env lean --run ../../../tools/check_lean.lean Paper4 Paper1

Lean's kernel checks every declaration in the modules with these names again. The run fails if

* the kernel rejects a declaration,
* a declaration depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, or
* the folder of the first root contains a Lean file that is not imported, so that no build checks it.

It cannot tell whether a statement says what the paper says. Tested with Lean 4.37.1. -/

def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- The local modules that `m` needs, each after its imports, and the names of all other modules that they import. -/
partial def collect (roots : List Name) (m : Name) (acc : Array (Name × ModuleData) × NameSet × NameSet) :
    IO (Array (Name × ModuleData) × NameSet × NameSet) := do
  let (mods, seen, others) := acc
  if seen.contains m then return acc
  if !roots.contains m.getRoot then return (mods, seen, others.insert m)
  let (data, _) ← readModuleData (← findOLean m)
  if data.isModule then throw (IO.userError s!"{m} is a `module` file, whose proofs are stored apart")
  let mut acc := (mods, seen.insert m, others)
  for i in data.imports do acc ← collect roots i.module acc
  return (acc.1.push (m, data), acc.2)

def main (args : List String) : IO Unit := do
  let roots := args.map String.toName
  let some root := roots.head? | throw (IO.userError "name the root module, for example Paper4")
  initSearchPath (← findSysroot)
  let (mods, seen, others) ← collect roots root (#[], {}, {})

  -- every Lean file in the folder of the root belongs to the build
  let folder : FilePath := root.toString
  if ← folder.isDir then
    for f in ← folder.walkDir do
      if f.extension == some "lean" then
        let m ← moduleNameOfFileName f (some ".")
        unless seen.contains m do throw (IO.userError s!"{root} does not import {m}")
  else
    IO.println s!"There is no folder {folder} here, so unused files were not looked for."

  -- all declarations, also a second proof of the same statement in another module
  let env ← importModules (others.toArray.map fun m => { module := m }) {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut theorems := 0
  for (m, data) in mods do
    for c in data.constants do
      if c.isUnsafe || c.isPartial then
        skipped := skipped + 1
        continue
      if c matches .thmInfo _ then theorems := theorems + 1
      match decls[c.name]? <|> env.find? c.name, c with
      | none, _ => decls := decls.insert c.name c
      | some (.thmInfo a), .thmInfo b =>
        unless a.type == b.type && a.levelParams == b.levelParams do
          throw (IO.userError s!"{m} contains another theorem with the name {c.name}")
        let name := c.name ++ m
        decls := decls.insert name (.thmInfo { b with name, all := [name] })
      | some a, _ =>
        unless a == c do throw (IO.userError s!"{m} contains another declaration with the name {c.name}")

  -- the kernel checks them again
  let checked ← env.toKernelEnv.replay decls
  IO.println s!"The kernel accepts {decls.size} declarations in {mods.size} modules, {theorems} of them theorems."
  if skipped > 0 then IO.println s!"Not checked: {skipped} unsafe or partial definitions. No theorem can use them."

  -- all axioms behind them
  let mut todo := decls.keysArray
  let mut done : Std.HashSet Name := {}
  let mut axs : NameSet := {}
  repeat
    let some n := todo.back? | break
    todo := todo.pop
    if done.contains n then continue
    done := done.insert n
    let some c := checked.find? n | throw (IO.userError s!"unknown constant {n}")
    if c matches .axiomInfo _ then axs := axs.insert n
    for k in c.getUsedConstantsAsSet do
      unless done.contains k do todo := todo.push k
  IO.println s!"They rest on {done.size} constants. Axioms: {axs.toList}"
  for a in axs do
    unless standardAxioms.contains a do throw (IO.userError s!"not one of the three standard axioms: {a}")
  IO.println "Check passed."
