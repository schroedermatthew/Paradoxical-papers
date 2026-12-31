import SparseErrors.Borel
import SparseErrors.Density
import SparseErrors.Measure

/-! Section 4. Both conclusions of Theorem B for the same increasing union,
    and the full-orbit conclusion when a listed set meets an orbit finitely. -/

namespace SparseErrors
open MeasureTheory Filter Topology
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [MulAction G X]

/-- Z from Theorem B. Membership tests all ambient moves. -/
def agreement (G : Type*) [Group G] [MulAction G X] (F : X → X → Prop) : Set X :=
  {x | ∀ g : G, F x (g • x)}

theorem agreement_iff {F : X → X → Prop}
    (sub : ∀ x y, F x y → y ∈ MulAction.orbit G x) (x : X) :
    x ∈ agreement G F ↔ {y | F x y} = MulAction.orbit G x := by
  constructor
  · intro hx
    refine Set.Subset.antisymm (fun y hy => sub x y hy) ?_
    intro y hy
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
    exact hx g
  · intro he g
    exact (Set.ext_iff.mp he (g • x)).mpr (MulAction.mem_orbit x g)

/-- Success at one point propagates to its entire orbit. -/
theorem agreement_invariant {F : X → X → Prop} (e : Equivalence F) (g : G)
    {x : X} (hx : x ∈ agreement G F) : g • x ∈ agreement G F := by
  intro k
  have h := hx (k * g)
  rw [mul_smul] at h
  exact e.trans (e.symm (hx g)) h

/-- Section 4.2, the complement of Z is the union of single-move errors. -/
theorem agreement_sdiff (A : Set X) (F : X → X → Prop) :
    A \ agreement G F = ⋃ g : G, A ∩ errors F {g} := by
  ext x
  simp [agreement, errors, Set.mem_iUnion]

variable [MeasurableSpace X] {A : ℕ → Set X}

/-- Theorem B(a) with (4) as input, using only the row for A₀. -/
theorem Stages.uniform (s : Stages G A) (S : Finset G) (B : ℕ → Finset G)
    (hf : LeftFolner B) :
    Tendsto (fun j => density (errors (unionRel s.R) S) (B j)) atTop (𝓝 0) := by
  refine theoremB_a s.R s.T s.L s.tests s.exhaustive s.one ?_ S B hf
  intro n hn
  obtain ⟨m, ht⟩ := s.transfer n hn 0 (Nat.zero_le n)
  exact ⟨m, by simpa only [s.whole, Set.univ_inter] using ht.toIsTransfer⟩

/-- The finite approximations restrict to an exhaustion of E on Z. -/
theorem Stages.hyperfinite_agreement (s : Stages G A) :
    Hyperfinite (fun x y : agreement G (unionRel s.R) => y.val ∈ MulAction.orbit G x.val) := by
  have he := s.exhausts.restrict (agreement G (unionRel s.R))
  refine ⟨_, { he with covers := ?_ }⟩
  intro x y
  exact (Set.ext_iff.mp ((agreement_iff s.suborbit x.val).mp x.property) y.val).symm

variable [MeasurableConstSMul G X]

/-- Section 4.2. If a listed set meets an orbit in a finite nonempty set,
    the whole orbit lies in Z. Use h equal to the size plus one. -/
theorem Stages.finite_hits (s : Stages G A) (i : ℕ) (x : X)
    (hf : (A i ∩ MulAction.orbit G x).Finite) (hne : (A i ∩ MulAction.orbit G x).Nonempty) :
    MulAction.orbit G x ⊆ agreement G (unionRel s.R) := by
  obtain ⟨z, hz, ho⟩ := hne
  have good : z ∈ agreement G (unionRel s.R) := by
    intro g
    by_contra hbad
    obtain ⟨L, m, ht⟩ := s.final_transfer i {g} (hf.toFinset.card + 1) (Nat.succ_pos _)
    have hs : ↑({z} : Finset X) ⊆ A i ∩ errors (unionRel s.R) {g} := by
      intro y hy
      obtain rfl := Finset.mem_singleton.mp hy
      exact ⟨hz, g, Finset.mem_singleton_self _, hbad⟩
    have hc := ht.toIsTransfer.expansion {z} hs
    rw [Finset.card_singleton, mul_one] at hc
    refine Nat.not_succ_le_self _ (hc.trans (Finset.card_le_card ?_))
    intro y hy
    obtain ⟨hL, ha⟩ := Finset.mem_filter.mp hy
    obtain ⟨l, _, u, hu, rfl⟩ := Finset.mem_smul.mp hL
    obtain rfl := Finset.mem_singleton.mp hu
    exact hf.mem_toFinset.mpr ⟨ha, MulAction.mem_orbit_of_mem_orbit l ho⟩
  intro y hy
  rw [← MulAction.orbit_eq_iff.mpr ho] at hy
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
  exact agreement_invariant s.exhausts.equivalence g good

variable [MeasurableEq X]

/-- The finite-stage estimate holds for every invariant probability of
    the restriction, with no ambient invariance required. -/
theorem Stages.stage_measure (s : Stages G A) (n i : ℕ) (hn : 0 < n) (hi : i ≤ n)
    (ν : Measure X) [IsProbabilityMeasure ν] (hinv : PartialInvariant G (A i) ν) :
    ν (A i ∩ errors (s.R n) (s.T n)) ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
  obtain ⟨m, hm⟩ := s.transfer n hn i hi
  exact hm.toIsTransfer.measure_le hm.measurable ((s.sets i).inter
    ((s.borel n).errors_measurable _)) hinv

theorem Stages.error_null (s : Stages G A) (i : ℕ) (T : Finset G)
    (ν : Measure X) [IsProbabilityMeasure ν] (hinv : PartialInvariant G (A i) ν) :
    ν (A i ∩ errors (unionRel s.R) T) = 0 := by
  refine measure_zero_of_transfers ((s.sets i).inter
    (s.exhausts.borel_union.errors_measurable T)) hinv ?_
  intro h hh
  obtain ⟨L, m, hm⟩ := s.final_transfer i T h hh
  exact ⟨L, m, hm.toIsTransfer, hm.measurable⟩

/-- Theorem B(b) from the finite stages. One invariant Borel set Z works
    for every listed set and every probability invariant on its restriction. -/
theorem theoremB_b [Countable G] (s : Stages G A) :
    let F := unionRel s.R
    let Z := agreement G F
    (∀ x, x ∈ Z ↔ {y | F x y} = MulAction.orbit G x) ∧
    MeasurableSet Z ∧ (∀ (g : G) x, x ∈ Z → g • x ∈ Z) ∧
    (∀ i (ν : Measure X) [IsProbabilityMeasure ν], ν (A i) = 1 →
      PartialInvariant G (A i) ν → ν (A i ∩ Z) = 1) ∧
    Hyperfinite (fun x y : Z => y.val ∈ MulAction.orbit G x.val) := by
  refine ⟨agreement_iff s.suborbit, ?_,
    fun g _ => agreement_invariant s.exhausts.equivalence g, ?_, s.hyperfinite_agreement⟩
  · unfold agreement
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun g =>
      s.exhausts.borel_union.preimage (measurable_id.prodMk (measurable_const_smul g))
  · intro i ν _ ha hi
    have hz : ν (A i \ agreement G (unionRel s.R)) = 0 := by
      rw [agreement_sdiff]
      exact measure_iUnion_null fun g => s.error_null i {g} ν hi
    have he := measure_sdiff_null (s := A i) hz
    rwa [Set.sdiff_sdiff_right, Set.sdiff_self, Set.empty_union, ha] at he

end SparseErrors
