import Paper9.TowerPull

/-! §7.1, Lemma 18. Capture a finite set of required moves
while extending an arbitrary existing tower. -/

open Set MeasureTheory
open scoped Pointwise
namespace Paper9.Tower
variable {X G : Type} [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    [Group G] [MulAction G X] [ContinuousConstSMul G X] {R S : X → X → Prop}
    [MeasurableSpace X] [Nonempty X]

omit [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X] [ContinuousConstSMul G X] [Nonempty X] in
lemma Miss.mono {T : Finset G} {δ} (h : Miss R T δ) (sub : R ≤ S) : Miss S T δ := by
  intro μ hp hi
  refine lt_of_le_of_lt (measure_mono ?_) (h μ hp hi)
  exact fun x n r => n (fun g hg => sub _ _ (r g hg))

/-- Lemma 18. The chart agreement follows from inclusion, since
the later tower separates different points locally. -/
theorem lemma18 (cap : Capture G X) (hr : GTower G R) (F : Finset G)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ S : X → X → Prop, GTower G S ∧ R ≤ S ∧ Miss S F δ := by
  classical
  obtain ⟨b⟩ := base_map hr
  obtain ⟨P,hp⟩ := b.bound
  obtain ⟨T,ht,m⟩ := cap (P ∪ P*F) δ pos
  refine ⟨b.pull T,b.pull_tower hr ht,fun x y e => ?_,?_⟩
  · unfold BaseMap.pull
    rw [b.same e]
    exact ht.tower.equiv.refl _
  intro μ prob inv
  refine lt_of_le_of_lt (measure_mono ?_) (m μ prob inv)
  intro x bad ok
  apply bad
  intro g hg
  obtain ⟨a,ha,ea⟩ := hp x
  obtain ⟨c,hc,ec⟩ := hp (g • x)
  unfold BaseMap.pull
  rw [ea,ec,← mul_smul]
  exact ht.tower.equiv.trans (ht.tower.equiv.symm (ok a (Finset.mem_union_left _ ha)))
    (ok _ (Finset.mem_union_right _ (Finset.mem_mul.mpr ⟨c,hc,g,hg,rfl⟩)))

end Paper9.Tower
