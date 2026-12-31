import RandomFinitePartitions.Fixed
import Mathlib.Probability.UniformOn
import Mathlib.GroupTheory.Perm.Fin

/-! # §3.2. The first label of any nonempty set is uniform -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Fixed
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}

open ProbabilityTheory

abbrev Orders (n : ℕ) := Equiv.Perm (Fin n)

scoped instance (n : ℕ) : MeasurableSpace (Orders n) := ⊤
scoped instance (n : ℕ) : MeasurableSingletonClass (Orders n) := ⟨fun _ => trivial⟩

variable {n : ℕ}

def draws (n : ℕ) : Source where
  Ω := Orders n
  μ := uniformOn univ

def wins (U : Finset (Fin n)) (i : Fin n) :=
  {σ : Orders n | i ∈ U ∧ ∀ j ∈ U, σ i ≤ σ j}

theorem winner (U : Finset (Fin n)) (u : U.Nonempty) (σ : Orders n) :
    ∃ i, σ ∈ wins U i := U.exists_min_image σ u

theorem unique {U : Finset (Fin n)} {σ : Orders n} {i j : Fin n}
    (a : σ ∈ wins U i) (b : σ ∈ wins U j) : i = j :=
  σ.injective (le_antisymm (a.2 _ b.1) (b.2 _ a.1))

theorem equal_chances {U : Finset (Fin n)} {i j : Fin n} (hi : i ∈ U) (hj : j ∈ U) :
    (uniformOn (univ : Set (Orders n))).real (wins U i) = (uniformOn (univ : Set (Orders n))).real (wins U j) := by
  let f := Equiv.mulRight (Equiv.swap i j)
  have mem (k : Fin n) (hk : k ∈ U) : Equiv.swap i j k ∈ U := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  have h : wins U i = f ⁻¹' wins U j := by
    ext σ
    change (i ∈ U ∧ ∀ k ∈ U, σ i ≤ σ k) ↔
      (j ∈ U ∧ ∀ k ∈ U, σ (Equiv.swap i j j) ≤ σ (Equiv.swap i j k))
    rw [Equiv.swap_apply_right]
    exact ⟨fun a => ⟨hj,fun k hk => a.2 _ (mem k hk)⟩,fun b => ⟨hi,
      fun k hk => by simpa using b.2 _ (mem k hk)⟩⟩
  have measurable (S : Set (Orders n)) : MeasurableSet S := (Set.to_countable S).measurableSet
  rw [h,measureReal_def,measureReal_def,uniformOn_univ,uniformOn_univ,
    Measure.count_apply (measurable _),Measure.count_apply (measurable _),
    Set.encard_preimage_of_bijective f.bijective]

theorem chance {U : Finset (Fin n)} {i : Fin n} (hi : i ∈ U) :
    (uniformOn (univ : Set (Orders n))).real (wins U i) = 1 / (U.card : ℝ) := by
  have d : Set.PairwiseDisjoint (U : Set (Fin n)) (wins U) :=
    fun _ _ _ _ ne => Set.disjoint_left.mpr fun _ a b => ne (unique a b)
  have full : (⋃ j ∈ U, wins U j) = univ := by
    apply Set.eq_univ_of_forall
    intro σ
    obtain ⟨j,hj⟩ := winner U ⟨_,hi⟩ σ
    exact Set.mem_iUnion₂.mpr ⟨_,hj.1,hj⟩
  have eq : 1 = ∑ _j ∈ U, (uniformOn (univ : Set (Orders n))).real (wins U i) := by
    have all : (uniformOn (univ : Set (Orders n))).real (⋃ j ∈ U, wins U j) = 1 := by
      rw [full,probReal_univ]
    rw [← all,
      measureReal_biUnion_finset d (fun j _ => (Set.to_countable _).measurableSet)
        (fun _ _ => measure_ne_top _ _)]
    apply Finset.sum_congr rfl
    intro j hj
    exact equal_chances (i := j) (j := i) (U := U) hj hi
  rw [Finset.sum_const,nsmul_eq_mul] at eq
  exact (eq_div_iff (by exact_mod_cast (Finset.card_pos.mpr ⟨i,hi⟩).ne')).mpr
    ((mul_comm _ _).trans eq.symm)

theorem bad_bound {U V : Finset (Fin n)} (sub : V ⊆ U) {A : Set (Orders n)}
    (bad : ∀ σ ∈ A, ∃ i ∈ V, σ ∈ wins U i) :
    (uniformOn (univ : Set (Orders n))).real A ≤ V.card / (U.card : ℝ) := by
  have h : A ⊆ ⋃ i ∈ V, wins U i := by
    intro σ h
    obtain ⟨i,v,w⟩ := bad σ h
    exact mem_iUnion₂.mpr ⟨i,v,w⟩
  refine (measureReal_mono h (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have eq : ∑ i ∈ V, (uniformOn (univ : Set (Orders n))).real (wins U i) = ∑ _i ∈ V, 1 / (U.card : ℝ) :=
    Finset.sum_congr rfl fun _ hi => chance (sub hi)
  rw [eq,Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]

end RandomFinitePartitions.Fixed
