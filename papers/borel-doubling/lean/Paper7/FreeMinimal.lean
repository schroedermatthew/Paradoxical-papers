import Mathlib.Dynamics.Minimal
import Mathlib.Topology.Perfect
import Paper7.FreeClosure

/-! # Paper 7, §7.5. Singleton fibers and minimality of the compact extension -/

open Function Set TopologicalSpace Topology Filter
namespace Paper7.Extension.Data
variable {G Y Z : Type} [Group G] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G Y] [MulAction G Z] [ContinuousConstSMul G Z] (A : Data G Y Z)

theorem free (g : G) (hg : g ≠ 1) (x : A.K) : g • x ≠ x := by
  let p (z : Z × (G → G → Color)) := (z.2 g 1,z.2 g g⁻¹)
  have hp : Continuous p :=
    ((continuous_apply 1).comp ((continuous_apply g).comp continuous_snd)).prodMk
      ((continuous_apply g⁻¹).comp ((continuous_apply g).comp continuous_snd))
  let V := {t : Color × Color | t.1 ≠ t.2}
  have sub : range A.graph ⊆ p ⁻¹' V := by
    rintro _ ⟨y,rfl⟩
    change A.code g ((1:G)⁻¹ • y) ≠ A.code g ((g⁻¹)⁻¹ • y)
    simpa using A.separates g hg y
  have sep : x.val.2 g 1 ≠ x.val.2 g g⁻¹ :=
    closure_minimal sub ((isClosed_discrete V).preimage hp) x.property
  intro h
  apply sep
  have he := congrArg (fun z : A.K => z.val.2 g 1) h
  change x.val.2 g (g⁻¹ * 1) = x.val.2 g 1 at he
  simpa using he.symm

variable [Countable G] [MetrizableSpace Z] [ContinuousConstSMul G Y]
omit [ContinuousConstSMul G Z] in
theorem fiber (y : Y) (x : A.K) (h : A.proj x = A.j y) : x = A.lift y := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp x.property
  choose v hv using hu
  have g : Tendsto (A.graph ∘ v) atTop (𝓝 x.val) := by
    rw [show A.graph ∘ v = u from funext hv]
    exact ht
  have t : Tendsto v atTop (𝓝 y) := by
    apply A.emb.tendsto_nhds_iff.mpr
    rw [← h]
    exact (continuous_fst.tendsto _).comp g
  exact Subtype.ext (tendsto_nhds_unique g ((A.continuous_graph.tendsto _).comp t))

variable [CompactSpace Z] [MulAction.IsMinimal G Z]

theorem minimal : MulAction.IsMinimal G A.K := by
  constructor
  intro x z
  let C := closure (MulAction.orbit G x)
  have cl : IsClosed (A.proj '' C) :=
    (isClosed_closure.isCompact.image A.continuous_proj).isClosed
  have all (v : Z) : v ∈ A.proj '' C := by
    apply closure_minimal _ cl (MulAction.dense_orbit G (A.proj x) v)
    rintro _ ⟨g,rfl⟩
    exact ⟨g • x,subset_closure ⟨g,rfl⟩,rfl⟩
  apply closure_minimal (s := range A.lift) _ isClosed_closure (A.dense_lift z)
  rintro _ ⟨y,rfl⟩
  obtain ⟨a,ha,he⟩ := all (A.j y)
  exact A.fiber y a he ▸ ha

omit [Countable G] in
theorem perfect_of_minimal {W : Type} [TopologicalSpace W] [CompactSpace W]
    [MulAction G W] [ContinuousConstSMul G W] [MulAction.IsMinimal G W] [Infinite G]
    (free : ∀ g : G, g ≠ 1 → ∀ w : W, g • w ≠ w) : PerfectSpace W := by
  constructor
  intro x _
  apply accPt_iff_nhds.mpr
  intro U hu
  by_contra nh
  have op : IsOpen ({x} : Set W) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ rfl
    exact mem_of_superset hu fun y hy => by
      by_contra he
      exact nh ⟨y,⟨hy,trivial⟩,he⟩
  let S (g : G) := (fun z : W => g • z) ⁻¹' {x}
  have cover : univ ⊆ ⋃ g : G, S g := by
    intro z _
    obtain ⟨v,hv,h⟩ := (MulAction.dense_orbit G z).inter_open_nonempty _ op
      (singleton_nonempty x)
    have e : v ∈ MulAction.orbit G z := by assumption
    have hx : v = x := by assumption
    obtain ⟨g,rfl⟩ := e
    exact mem_iUnion.mpr ⟨g,hx⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover S
    (fun g => op.preimage (continuous_const_smul g)) cover
  obtain ⟨g,hg⟩ := Infinite.exists_notMem_finset s
  obtain ⟨h,hh,e⟩ := mem_iUnion₂.mp (hs (mem_univ (g⁻¹ • x)))
  exact free (h*g⁻¹) (by rw [Ne,mul_inv_eq_one]; exact fun a => hg (a ▸ hh)) x
    (by rw [mul_smul]; exact e)

end Paper7.Extension.Data
