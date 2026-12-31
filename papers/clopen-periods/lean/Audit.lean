import Lean
import Lean.Replay
open Lean

/-! Run after `lake build`. Walk the local Paper5 import tree, replay its
declarations over the Mathlib modules that the files import, then traverse their full axiom dependencies. -/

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

/-- Follow definitions and proof terms, including local auxiliary lemmas.
An unused imported proof cannot satisfy a dependency check. -/
private def checkCalls (env : Kernel.Environment) (start : Name)
    (wanted excluded : List Name) : IO Unit := do
  for n in wanted ++ excluded do
    unless (env.find? n).isSome do throw (IO.userError s!"unknown dependency name {n}")
  let mut work := #[start]
  let mut reached : Std.HashSet Name := {}
  while !work.isEmpty do
    let name := work.back!
    work := work.pop
    if reached.contains name then continue
    reached := reached.insert name
    let some c := env.find? name | throw (IO.userError s!"unresolved proof constant {name}")
    for k in c.getUsedConstantsAsSet do
      if k.getRoot == `Paper5 || k.getRoot == `_private then
        work := work.push k
  for n in wanted do
    unless reached.contains n do throw (IO.userError s!"{start} does not use {n}")
  for n in excluded do
    if reached.contains n then throw (IO.userError s!"unexpected dependency of {start} on {n}")
  IO.println s!"{start}: {wanted.length} required and {excluded.length} excluded dependencies verified."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (_, base) ← outside [`Paper5, `Paper4, `Paper2, `Paper1, `BorelDet] `Paper5 {} {}
  let env ← importModules (base.toArray.map fun m => {module := m}) {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut thms := 0
  let mut skipped := #[]
  let mut variants : Array ConstantInfo := #[]
  let mut paths := #[`Paper5]
  let mut ownModules := 0
  let mut ownThms := 0
  let mut processed : Std.HashSet Name := {}
  repeat
    let some mod := paths.back? | break
    paths := paths.pop
    if processed.contains mod then continue
    processed := processed.insert mod
    let f ← findOLean mod
    let (data, _) ← readModuleData f
    for dep in data.imports do
      if [`Paper5, `Paper4, `Paper2, `Paper1, `BorelDet].contains dep.module.getRoot then
        paths := paths.push dep.module
    if data.isModule then throw (IO.userError s!"requires private parts: {f}")
    modules := modules + 1
    if mod.getRoot == `Paper5 then ownModules := ownModules + 1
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
      if let .thmInfo _ := ci then
        thms := thms + 1
        if mod.getRoot == `Paper5 then ownThms := ownThms + 1
      decls := decls.insert ci.name ci
  IO.println s!"Paper5: {ownModules} modules, {ownThms} theorem constants"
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
  checkCalls checked `Paper5.period_of_spectrum [`Paper5.theoremA_b] []
  checkCalls checked `Paper5.Model.proposition2
    [`Paper5.Model.build_action, `Paper5.Model.via_spare, `Paper5.Model.conserved_on,
     `Paper5.period_of_spectrum]
    [`Paper5.AE.proposition2, `Paper5.AE.transfer]
  checkCalls checked `Paper5.AE.proposition2
    [`Paper5.period_of_spectrum, `Paper5.Boundary.proposition2_one, `Paper5.AE.clopen_generator,
     `Paper5.AE.from_representative, `Paper5.AE.countable_fullGroup,
     `Paper5.AE.mem_fullGroup_iff, `Paper5.AEMonoid.pattern]
    [`Paper5.Model.proposition2, `Paper5.Model.build_action, `Paper5.Model.via_spare]
  checkCalls checked `Paper5.AE.clopen_generator
    [`Paper5.Model.on_letters, `Paper5.Model.exchange, `Paper5.Model.conserved_on,
     `Paper5.AEMonoid.relation, `Paper5.AEMonoid.descend]
    [`Paper5.Model.proposition2, `Paper5.Model.build_action]
  checkCalls checked `Paper5.AE.from_representative
    [`Paper5.AE.transfer, `Paper5.AE.local_extension, `Paper5.AE.exchange_translate,
     `Paper5.AE.infinite_orbit, `Paper5.AE.Rearranges.change, `Paper5.AE.local_translate]
    [`Paper5.AE.clopen_generator, `Paper5.Model.proposition2]

  -- A theorem must actually use the more precise steps in the manuscript.
  checkCalls checked `Paper5.theoremB_common_action
    [`Paper5.theoremB, `Paper5.transport_topology] []
  checkCalls checked `Paper5.theoremA_c
    [`Paper5.Fits.all, `Paper5.exact_remainder, `Paper5.theoremA_b] []
  checkCalls checked `Paper5.lemma1b
    [`Paper5.Boundary.finite_disagreement, `Paper5.Boundary.integral_atom, `Paper5.Boundary.integral_finite_change] []
  checkCalls checked `Paper5.Charge.productValue
    [`Paper5.ProductCharge.fromBoxes, `Paper5.ProductCharge.invariant, `Paper5.ProductCharge.Partitions.independent,
      `Paper5.ProductCharge.gridValue, `Paper5.ProductCharge.grid_add, `Paper5.ProductCharge.Box.refine]
    [`Paper5.ProductCharge.extend, `Paper5.ProductCharge.productIntegral]
  checkCalls checked `Paper5.Coind.chargeValue
    [`Paper5.Charge.permutedValue, `Paper5.ProductCharge.invariant, `Paper5.ProductCharge.Partitions.independent,
      `Paper5.ProductCharge.gridValue, `Paper5.ProductCharge.grid_add, `Paper5.ProductCharge.Box.refine]
    [`Paper5.ProductCharge.extend, `Paper5.ProductCharge.productIntegral]
  checkCalls checked `Paper5.ProductCharge.Partitions.independent
    [`Paper5.ProductCharge.Partitions.row, `Paper5.ProductCharge.Box.refine, `Paper5.ProductCharge.sum_sides]
    [`Paper5.ProductCharge.extend, `Paper5.ProductCharge.productIntegral, `Paper5.ProductCharge.gridValue]
  checkCalls checked `Paper5.ProductCharge.grid_add
    [`Paper5.ProductCharge.Partitions.independent, `Paper5.ProductCharge.grid_sum]
    [`Paper5.ProductCharge.extend, `Paper5.ProductCharge.productIntegral]
  checkCalls checked `Paper5.proposition6
    [`Paper5.Flow.no_clopen_probability] []
  checkCalls checked `Paper5.theoremB
    [`Paper5.Arrows.build_with_charge, `Paper5.TorsionFactor.charge, `Paper5.Grove.Family.whole_at, `Paper5.Arrows.Family.storeBits] []
  checkCalls checked `Paper5.theoremC
    [`Paper5.TorsionFactor.charge, `Paper5.Fixed.theoremC] []
  checkCalls checked `Paper5.Exterior.Family.lower
    [`Paper5.Exterior.selected_overlap, `Paper5.Shared.agree] []
  checkCalls checked `Paper5.Reduction.Shapes.replant
    [`Paper5.Reduction.Shapes.fill_finite] []
  checkCalls checked `Paper5.Cayley.lemma16
    [`Paper5.Cayley.Routed.erase_loops, `Paper5.Cayley.Routed.Simple.route,
      `Paper5.Cayley.boundary_estimate, `Paper5.Cayley.closed_cuts_of_estimate]
    [`Paper5.Cayley.closed_cut, `Paper5.Cayley.closed_reverse]
  checkCalls checked `Paper5.Exterior.Basis.expansion
    [`Paper5.Exterior.Basis.induced_edges, `Paper5.Exterior.Basis.count_edges] []
  checkCalls checked `Paper5.Reduction.Shapes.Family.to_stage
    [`Paper5.Reduction.Shapes.Family.to_marked_stage, `Paper5.Reduction.Shapes.Family.decode_marks,
     `Paper5.Reduction.Shapes.Placed.admissible] []
  checkCalls checked `Paper5.Reduction.dichotomy
    [`Paper5.Reduction.NoFree.oneEnd_subgroup, `Paper5.Reduction.NoFree.oneEnd_of_expands,
     `Paper5.Reduction.free_of_cut] []
  checkCalls checked `Paper5.Reduction.ambient
    [`Paper5.Reduction.NoFree.oneEnd_of_expands] []
  checkCalls checked `Paper5.TorsionExample.period_two
    [`Paper5.Exterior.free_subshift, `Paper5.Reduction.Subshift.base, `Paper5.Reduction.BasePair.model]
    [`Paper5.theoremD, `Paper5.theoremB_free_subgroup]
  checkCalls checked `Paper5.proposition15
    [`Paper5.Reduction.Shapes.fill_finite, `Paper5.Exterior.selected_overlap] []
  checkCalls checked `Paper5.theoremD
    [`Paper5.proposition15, `Paper5.Reduction.Shapes.fill_finite, `Paper5.Exterior.selected_overlap,
      `Paper5.Cayley.boundary_estimate, `Paper5.Cayley.closed_cuts_of_estimate,
      `Paper5.Exterior.Basis.induced_edges, `Paper5.Reduction.Shapes.Family.decode_marks]
    [`Paper5.Cayley.closed_cut, `Paper5.Cayley.closed_reverse]
