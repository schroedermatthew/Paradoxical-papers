import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # §2. Baire certificates and a simultaneous bound on a compact set -/
open Set Filter Topology
noncomputable section
open scoped Classical
namespace ExceptionalSets

variable {Z : Type} [TopologicalSpace Z]

/-- At an exceptional point no neighborhood admits an almost-everywhere
(in category) bound on the stage joining both neighbors. -/
def exceptional (W : ℕ → Set Z) :=
  {x | ¬ ∃ U : Set Z, IsOpen U ∧ x ∈ U ∧ ∃ m, ∀ᶠ y in residual Z, y ∈ U → y ∈ W m}

theorem category [BaireSpace Z] {W : ℕ → Set Z} (b : ∀ m, BaireMeasurableSet (W m))
    (cover : ∀ᶠ x in residual Z, ∃ m, x ∈ W m) :
    IsClosed (exceptional W) ∧ IsNowhereDense (exceptional W) := by
  choose U op eq using fun m => (b m).residualEq_isOpen
  apply isClosed_isNowhereDense_iff_compl.mpr
  constructor
  · apply isOpen_iff_forall_mem_open.mpr
    intro x h
    obtain ⟨V,o,hx,e⟩ := not_not.mp h
    exact ⟨V,fun y hy => fun a => a ⟨V,o,hy,e⟩,o,hx⟩
  · apply dense_of_mem_residual
    have ev : ∀ᶠ x in residual Z, ∀ m, x ∈ W m ↔ x ∈ U m :=
      eventually_countable_forall.mpr fun m => eq m
    filter_upwards [cover,ev] with x hx e
    obtain ⟨m,hm⟩ := hx
    exact fun a => a ⟨U m,op m,(e m).mp hm,m,ev.mono fun y hy => (hy m).mpr⟩

theorem uniform {W : ℕ → Set Z} (inc : Monotone W)
    {S : Set Z} (compact : IsCompact S) (avoid : ∀ x ∈ S, x ∉ exceptional W) :
    ∃ m, ∀ᶠ y in residual Z, y ∈ S → y ∈ W m := by
  choose U op mem m good using fun x : S => not_not.mp (avoid x x.prop)
  obtain ⟨T,hT⟩ := compact.elim_finite_subcover U op
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩)
  refine ⟨T.sup m,?_⟩
  filter_upwards [T.finite_toSet.eventually_all.mpr (fun i _ => good i)] with y hy e
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hT e)
  obtain ⟨a,ha⟩ := mem_iUnion.mp hi
  exact inc (Finset.le_sup (f := m) a) (hy i a ha)

/-- Pull back a residual event by all prefix maps of all repetitions. -/
theorem avoid_all [BaireSpace Z] {U : Set Z} (o : IsOpen U) (ne : U.Nonempty)
    {P : Z → Prop} (good : ∀ᶠ y in residual Z, P y)
    {ι : Type} [Countable ι] (f : ι → Z ≃ₜ Z) :
    ∃ x ∈ U, ∀ i, P (f i x) := by
  have ev : ∀ᶠ x in residual Z, ∀ i, P (f i x) :=
    eventually_countable_forall.mpr fun i =>
      (tendsto_residual_of_isOpenMap (f i).continuous (f i).isOpenMap).eventually good
  obtain ⟨x,hx,hu⟩ := (dense_of_mem_residual ev).exists_mem_open o ne
  exact ⟨x,hu,hx⟩

end ExceptionalSets
