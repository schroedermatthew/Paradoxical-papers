import Lean
import Lean.Replay
open Lean

/-! Run after `lake build`. Walk the built Paper2 and BorelDet import trees, replay its
declarations over the Mathlib modules that the files import, then traverse their full axiom dependencies. -/

/-- Check that the classification actually calls the revised constructions.
An extra imported theorem alone would leave the old proof unchanged. -/
private def checkProof (env : Kernel.Environment) (root : Name)
    (required forbidden : List Name) : IO Unit := do
  let mut todo := #[root]
  let mut seen : Std.HashSet Name := {}
  repeat
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw (IO.userError s!"missing declaration {n}")
    for k in c.getUsedConstantsAsSet do
      if k.getRoot == `Paper2 then todo := todo.push k
  for n in required do
    unless seen.contains n do throw (IO.userError s!"{root} does not use {n}")
  for n in forbidden do
    if seen.contains n then throw (IO.userError s!"unexpected dependency of {root} on {n}")
  IO.println s!"{root}: verified {required.length} required and {forbidden.length} excluded dependencies."

/-- The modules outside the project that its files import. The replay starts from these. -/
private partial def outside (own : List Name) (mod : Name) (seen found : NameSet) :
    IO (NameSet × NameSet) := do
  if seen.contains mod then return (seen, found)
  let (data, _) ← readModuleData (← findOLean mod)
  let mut seen := seen.insert mod
  let mut found := found
  for dep in data.imports do
    if own.contains dep.module.getRoot then
      (seen, found) ← outside own dep.module seen found
    else
      found := found.insert dep.module
  return (seen, found)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (_, base) ← outside [`Paper2, `BorelDet] `Paper2 {} {}
  let env ← importModules (base.toArray.map fun m => {module := m}) {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut thms := 0
  let mut skipped := #[]
  let mut variants : Array ConstantInfo := #[]
  let mut paths := #[`Paper2]
  let mut processed : Std.HashSet Name := {}
  repeat
    let some mod := paths.back? | break
    paths := paths.pop
    if processed.contains mod then continue
    processed := processed.insert mod
    let f ← findOLean mod
    let (data, _) ← readModuleData f
    for dep in data.imports do
      if dep.module.getRoot == `Paper2 || dep.module.getRoot == `BorelDet then
        paths := paths.push dep.module
    if data.isModule then throw (IO.userError s!"requires private parts: {f}")
    modules := modules + 1
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped.push ci.name
        continue
      -- Lean generates helper lemmas wherever they are first needed. Replay such a copy by itself.
      let mut ci := ci
      if let some prev := env.find? ci.name then
        let (.thmInfo a, .thmInfo b) := (ci, prev) | throw (IO.userError s!"preexisting: {ci.name}")
        unless a.type == b.type && a.levelParams == b.levelParams do
          throw (IO.userError s!"preexisting: {ci.name}")
        IO.println s!"Same statement in an imported module, proof to replay: {ci.name}"
        let copy := `Replayed ++ a.name
        ci := .thmInfo { a with name := copy, all := [copy] }
      if let some prev := decls[ci.name]? then
        if ci == prev then
          IO.println s!"Identical duplicate: {ci.name}"
          continue
        if let (.thmInfo a, .thmInfo b) := (ci,prev) then
          if a.type == b.type && a.levelParams == b.levelParams && a.all == b.all then
            IO.println s!"Same statement, extra proof to replay: {ci.name}"
            variants := variants.push ci
            continue
        throw (IO.userError s!"incompatible duplicate: {ci.name}")
      if let .thmInfo _ := ci then thms := thms + 1
      decls := decls.insert ci.name ci
  IO.println s!"Skipped {skipped.size} unsafe or partial constants: {skipped}"
  if decls.isEmpty then throw (IO.userError "no declarations")
  IO.println s!"{modules} modules, {decls.size} constants, {thms} theorem constants"
  let checked ← env.toKernelEnv.replay decls
  for ci in variants do
    discard <| env.toKernelEnv.replay (decls.insert ci.name ci)
  IO.println "Lean kernel replay succeeded"
  let mut todo := decls.keysArray
  for ci in variants do
    for k in ci.getUsedConstantsAsSet do todo := todo.push k
  let mut seen : Std.HashSet Name := {}
  let mut axs : NameSet := {}
  repeat
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := checked.find? n | throw (IO.userError s!"unresolved: {n}")
    if let .axiomInfo _ := ci then axs := axs.insert n
    for k in ci.getUsedConstantsAsSet do
      if !seen.contains k then todo := todo.push k
  IO.println s!"Dependency closure: {seen.size} constants. Axioms: {axs.toList}"
  for n in axs do
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throw (IO.userError s!"unexpected axiom: {n}")
  IO.println "Axiom check passed"
  checkProof checked `Paper2.Printed.theorem1
    [`Paper2.Rooted.Rows.old_charges, `Paper2.Rooted.Scheme.charge,
     `Paper2.Frequencies.uniform, `Paper2.Marks.finite_coloring,
     `Paper2.Rooted.Scheme.realize_marked_ball, `Paper2.Rooted.Scheme.support,
     `Paper2.rational_full_support, `Paper2.Graph.reference, `Paper2.Filling.Fresh.fill,
     `Paper2.Layout.Seed.identifications, `Paper2.Layout.Seed.extend_copies,
     `Paper2.Graph.attach_copies,
     `Paper2.Rooted.Rows.obstruction, `Paper2.Rooted.Menu.integer_values,
     `Paper2.FiniteStars.integer_edge_games] [`Paper2.Rooted.FreeProbability.exists_free]
  checkProof checked `Paper2.Printed.corollary5
    [`Paper2.Rooted.FreeProbability.exists_free, `Paper2.Marks.exists_marking,
     `Paper2.Rooted.Rows.diagonal_lists, `Paper2.Rooted.Menu.integer_values,
     `Paper2.FiniteStars.integer_edge_games] []

  for endpoint in [`Paper2.Rooted.Rows.obstruction, `Paper2.Rooted.Rows.diagonal_lists] do
    checkProof checked endpoint
      [`Paper2.Rooted.Menu.integer_values, `Paper2.FiniteStars.integer_edge_games] []
  checkProof checked `Paper2.theorem6
    [`Paper2.Graph.minimal_of_central, `Paper2.BlockData.band,
     `Paper2.Ambient.countable_ambient, `Paper2.Pairing.Splitting.split_tagged] []
