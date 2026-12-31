import Paper9.AbsorbSparse

/-! §6.3. Put a sequence of closed null sets into the saturation
of a single closed null set, by moving the nth set into a ball of
radius 1/(n+1) and adjoining the limiting point. -/

open Set Filter Topology MeasureTheory
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X]

lemma closed_cluster (p : X) (K : ℕ → Set X) (c : ∀ i, IsClosed (K i))
    (small : ∀ i, K i ⊆ Metric.ball p (1 / ((i : ℝ)+1))) :
    IsClosed (insert p (⋃ i, K i)) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  have n : x ≠ p := fun e => hx (e.symm ▸ mem_insert _ _)
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (dist_pos.mpr n)
  have far : ∀ᶠ z in 𝓝 x, 1 / ((k : ℝ)+1) < dist z p :=
    (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hk)
  have miss : ∀ᶠ z in 𝓝 x, ∀ i ∈ Set.Iio k, z ∉ K i := by
    apply (Set.finite_Iio k).eventually_all.mpr
    exact fun i _ => (c i).isOpen_compl.mem_nhds
      (fun hi => hx (mem_insert_of_mem _ (mem_iUnion.mpr ⟨i,hi⟩)))
  filter_upwards [far,miss] with z hz m
  have pos : 0 < (k : ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  rintro (rfl|h)
  · exact (dist_pos.mp ((one_div_pos.mpr pos).trans hz)) rfl
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  by_cases b : i < k
  · exact m i b hi
  · have le : (k : ℝ)+1 ≤ (i : ℝ)+1 :=
      add_le_add_left (Nat.cast_le.mpr (le_of_not_gt b)) _
    exact (Metric.mem_ball.mp (small i hi)).not_ge
      ((one_div_le_one_div_of_le pos le).trans hz.le)

variable [CompactSpace X] [Nonempty X] [PerfectSpace X] [TotallyDisconnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] {R : X → X → Prop}

/-- Lemma 16. -/
theorem lemma16 (hr : MinimalAF R) (C : ℕ → Set X) (hc : ∀ i, IsClosed (C i))
    (ht : ∀ i, Thin R (C i)) :
    ∃ Y, IsClosed Y ∧ Thin R Y ∧ ∀ i, C i ⊆ sat R Y := by
  obtain ⟨p⟩ := ‹Nonempty X›
  let U (i : ℕ) := Metric.ball p (1 / ((i : ℝ)+1))
  have ne (i) : (U i).Nonempty := ⟨p,Metric.mem_ball_self (one_div_pos.mpr
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos))⟩
  choose f cf m img using fun i => select (P := fun _ y => y ∈ U i) hr
    (fun x => (hr.dense x).exists_mem_open Metric.isOpen_ball (ne i))
    (fun h _ h' => (Metric.isOpen_ball.preimage h.continuous).mem_nhds h')
  let K (i) := f i '' C i
  have c (i) : IsClosed (K i) := ((hc i).isCompact.image (cf i)).isClosed
  have small (i) : K i ⊆ U i := by
    rintro _ ⟨x,_,rfl⟩
    exact img i x
  refine ⟨_,closed_cluster p K c small,?_,?_⟩
  · intro μ hp hi
    have zp : μ {p} = 0 := sparse_thin hr isClosed_singleton
      (fun _ a _ b _ => (mem_singleton_iff.mp a).trans (mem_singleton_iff.mp b).symm) μ hp hi
    have z (i) : μ (K i) = 0 := by
      refine measure_mono_null ?_ (sat_null hr hi (hc i) (ht i μ hp hi))
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,hr.eqv.symm (m i x)⟩
    rw [← singleton_union]
    exact measure_union_null zp (measure_iUnion_null z)
  · intro i x hx
    exact ⟨_,mem_insert_of_mem _ (mem_iUnion.mpr ⟨i,x,hx,rfl⟩),m i x⟩

end Paper9.Absorb
