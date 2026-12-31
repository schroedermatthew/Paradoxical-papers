import Lean

/-! After building Paper8, run with lake env lean --run CheckRoutes.lean.
Check selected dependencies of the compiled proofs against the manuscript. -/

open Lean

/-- Follow definitions and proof terms, along local and private names.
An unused imported proof cannot satisfy a dependency check. -/
private def checkCalls (env : Kernel.Environment) (start : Name)
    (wanted excluded : List Name) : IO Unit := do
  let mut work := #[start]
  let mut reached : Std.HashSet Name := {}
  while !work.isEmpty do
    let name := work.back!
    work := work.pop
    if reached.contains name then continue
    reached := reached.insert name
    let some c := env.find? name | throw (IO.userError s!"unresolved proof constant {name}")
    for k in c.getUsedConstantsAsSet do
      if k.getRoot == `Paper8 || k.getRoot == `_private then
        work := work.push k
  for n in wanted do
    unless reached.contains n do throw (IO.userError s!"{start} does not use {n}")
  for n in excluded do
    if reached.contains n then throw (IO.userError s!"unexpected dependency of {start} on {n}")
  IO.println s!"{start}: {wanted.length} required and {excluded.length} excluded dependencies verified."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Paper8}] {}
  let k := env.toKernelEnv
  checkCalls k `Paper8.theoremA_index
    [
      `Paper8.theoremA,
      `Paper8.finiteIndex_comparison,
      `Paper8.minimal_component,
      `Paper8.lift_component,
      `Paper8.Effective.local_of_bounded_orbits,
      `Paper8.OrbitFinite.word_codes,
      `Paper8.growth_packing,
      `Paper8.Greedy.losses,
      `Paper8.Wreath.finiteConjugation,
      `Paper8.move_off_hilbert,
      `Paper8.theoremA_d,
      `Paper8.theoremA_e,
      `Paper8.Layer.finite_quotient,
      `Paper8.Series.limit]
    [
      `Paper8.move_off,
      `Paper8.Wreath.finiteConjugation_all,
      `Paper8.theoremA_c_all_orbits,
      `Paper8.theoremA_finite,
      `Paper8.Orbit.removal]
  checkCalls k `Paper8.theoremB
    [
      `Paper8.theoremB_1,
      `Paper8.theoremB_2,
      `Paper8.theoremB_3,
      `Paper8.Fiber.clopen_comparison,
      `Paper8.Greedy.losses]
    [
      `Paper8.Fiber.minimal_comparison]
  checkCalls k `Paper8.corollary9
    [
      `Paper8.Fiber.minimal_comparison,
      `Paper8.Fiber.clopen_comparison]
    [
      `Paper8.theoremB_1]
  checkCalls k `Paper8.theoremC
    [
      `Paper8.theoremC_dichotomy,
      `Paper8.theoremC_exclusive,
      `Paper8.correct_lifts,
      `Paper8.tower_comparison,
      `Paper8.remove_repetitions,
      `Paper8.expansion_of_not_leftFolner]
    [
      `Paper8.theoremA]
  checkCalls k `Paper8.Covariant.pair
    [
      `Paper8.Covariant.isometry,
      `Paper8.Covariant.orthogonal]
    [
      `Paper8.theoremA]
  checkCalls k `Paper8.Plane.proposition10
    [
      `Paper8.Plane.proposition10_labels,
      `Paper8.Plane.multiplicity_one,
      `Paper8.Rotate.topologically_free,
      `Paper8.Rotate.avoid,
      `Paper8.theoremA_c_all_orbits,
      `Paper8.comparison_of_single]
    []
  checkCalls k `Paper8.Solenoid.first_properties
    [
      `Paper8.Ends.two_fixed,
      `Paper8.Ends.topologically_free]
    []
  checkCalls k `Paper8.Solenoid.second_properties
    [
      `Paper8.Ends.two_fixed,
      `Paper8.Ends.topologically_free]
    []
  checkCalls k `Paper8.Fiber.PacksOn.select
    [
      `Paper8.Fiber.Selection.Triple.select]
    [
      `Paper8.theoremB]
  checkCalls k `Paper8.TopologicallyAmenable.noInvariant_iff
    [
      `Paper8.not_leftFolner_of_noInvariant,
      `Paper8.folner_hall,
      `Paper8.Tower.obstruction]
    []
  checkCalls k `Paper8.theoremA_c_all_orbits_index
    [
      `Paper8.finiteIndex_comparison,
      `Paper8.Wreath.finiteConjugation_all,
      `Paper8.Wreath.all_shifts]
    [
      `Paper8.move_off_hilbert,
      `Paper8.move_off]
  checkCalls k `Paper8.Fiber.PacksOn.reduce
    [
      `Paper8.Fiber.PacksOn.select]
    []
