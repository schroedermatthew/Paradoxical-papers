import Paper9.SweepLevels

/-! Sweep all shapes over compact regular centers. Each estimate
persists, since the set of available points can only shrink. -/
open Set TopologicalSpace MeasureTheory Filter
open scoped Classical Pointwise Topology
noncomputable section
namespace Paper9.Tower.Sweep
variable {X G : Type} [Group G] [MetricSpace X] [MulAction G X] [MeasurableSpace X]
    {T S D : Finset G} {η : ℝ}

variable {F : Finset G} {K : Set X}

def Regular (T F : Finset G) (x : X) :=
  ∀ᶠ y in 𝓝 x, ∀ g ∈ F, ∀ h ∈ F, ∀ t ∈ T,
    (t*g) • x = h • x ↔ (t*g) • y = h • y

omit [MetricSpace X] [MeasurableSpace X] in
lemma Thin.mono (a : 0 < η) {P Q : Set X} {x : X}
    (h : Thin η S D P x) (l : P ⊆ Q) : Thin η S D Q x :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (less l S x)) a.le).trans h

omit [MeasurableSpace X] in
lemma shaped (one : 1 ∈ T) (s : S ⊆ F) {x : X} (h : Regular T F x) :
    ∀ᶠ y in 𝓝 x, Shape T S D x ↔ Shape T S D y := by
  filter_upwards [h] with y hy
  have same (g) (hg : g ∈ S) (k) (hk : k ∈ S) : g • x = k • x ↔ g • y = k • y := by
    simpa only [one_mul] using hy g (s hg) k (s hk) 1 one
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun g hg k hk e => a hg hk ((same _ hg _ hk).mpr e),?_⟩
    intro g hg d t ht
    obtain ⟨k,hk,e⟩ := b _ hg d t ht
    exact ⟨k,hk,(hy _ (s hg) _ (s hk) t ht).mp e⟩
  rintro ⟨a,b⟩
  refine ⟨fun g hg k hk e => a hg hk ((same _ hg _ hk).mp e),?_⟩
  intro g hg d t ht
  obtain ⟨k,hk,e⟩ := b _ hg d t ht
  exact ⟨k,hk,(hy _ (s hg) _ (s hk) t ht).mpr e⟩

variable [ContinuousConstSMul G X] [BorelSpace X] [ZeroDimensionalSpace X]

lemma settle (a : 0 < η) (one : 1 ∈ T) (symm : ∀ t ∈ T, t⁻¹ ∈ T)
    (s : S ⊆ F) (D : Finset G) (k : IsCompact K) (reg : ∀ x ∈ K, Regular T F x) :
    ∀ p : State T η X, ∃ q : State T η X, p.P ⊆ q.P ∧
      ∀ x ∈ K, Shape T S D x → Thin η S D q.P x := by
  let P (U : Set X) := ∀ p : State T η X, ∃ q : State T η X, p.P ⊆ q.P ∧
    ∀ x ∈ U, Shape T S D x → Thin η S D q.P x
  apply k.induction_on (p := P)
  · exact fun p => ⟨p,Subset.rfl,by simp⟩
  · intro U V sub h p
    obtain ⟨q,b,c⟩ := h p
    exact ⟨q,b,fun x hx => c _ (sub hx)⟩
  · intro U V h j p
    obtain ⟨q,b,c⟩ := h p
    obtain ⟨r,d,e⟩ := j q
    refine ⟨r,b.trans d,fun x hx l => ?_⟩
    rcases hx with i|i
    · exact (c x i l).mono a d
    exact e x i l
  intro x hx
  obtain ⟨N,cn,m,en⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
    (shaped (D := D) one s (reg x hx))
  by_cases h : Shape T S D x
  · obtain ⟨V,v,d⟩ := (finite_range fun g : ↥S => g.val • x).t2_separation
    have ev : {y : X | ∀ g : ↥S, g.val • y ∈ V (g.val • x)} ∈ 𝓝 x :=
      eventually_all.mpr fun g => (continuous_const_smul g.val).continuousAt
        ((v _).2.mem_nhds (v _).1)
    obtain ⟨U,c,u,r⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
      (inter_mem (cn.2.mem_nhds m) ev)
    have dis : Apart S U := by
      intro g hg l hl y hy z hz e
      apply h.1 hg hl
      by_contra ne
      exact disjoint_left.mp (d (mem_range_self (⟨g,hg⟩ : ↥S))
        (mem_range_self (⟨l,hl⟩ : ↥S)) ne) ((r hy).2 ⟨g,hg⟩)
        (e.symm ▸ (r hz).2 ⟨l,hl⟩)
    refine ⟨U,mem_nhdsWithin_of_mem_nhds (c.2.mem_nhds u),fun p => ?_⟩
    obtain ⟨q,b,j⟩ := all_levels symm c dis (fun y hy => (en (r hy).1).mp h) S.powerset
      (fun _ m => Finset.mem_powerset.mp m) p
    exact ⟨q,b,fun y hy _ => j y hy (Finset.mem_powerset.mpr (Finset.filter_subset _ _))⟩
  exact ⟨N,mem_nhdsWithin_of_mem_nhds (cn.2.mem_nhds m),fun p =>
    ⟨p,Subset.rfl,fun _ hy l => (h ((en hy).mpr l)).elim⟩⟩

end Paper9.Tower.Sweep
