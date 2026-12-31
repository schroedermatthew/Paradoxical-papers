import Paper9.OrbitGSmall

/-! The reduced action in G(b) can be the faithful image of the
component stabilizer. Its E₀ embedding will be inherited by restriction. -/

open Set MeasureTheory
noncomputable section
namespace Paper9.OrbitG
open Embed

variable {G Q X : Type} [Group G] [Group Q]

theorem quotient_series [Countable G] (M : Subgroup G) (p : VirtuallyPolycyclic M)
    (localIdx : LocalIndex M) (k : ℕ) (full : FullConj M (chain G k))
    (π : G →* Q) (sur : Function.Surjective π) :
    ∃ D : ℕ → Subgroup Q, Monotone D ∧ (∀ g, ∃ n, g ∈ D n) ∧
      (∀ n, VirtuallyPolycyclic (D n)) ∧ (Monotone fun n => radIn (D n)) ∧
      (∀ n, (M.map π).IsFiniteRelIndex (D n)) ∧ (∀ n, FullConj (M.map π) (D n)) := by
  have := p.fg
  obtain ⟨S,hs⟩ := Subgroup.exists_of_isMulFG M
  obtain ⟨l,h⟩ := stage S
  let t (n : ℕ) := n + k + l
  let D (n : ℕ) := (chain G (t n)).map π
  have inc : Monotone D := fun i j ij => Subgroup.map_mono (chain_mono G (by dsimp [t]; omega))
  have sub (i) : M.map π ≤ D i := by
    apply Subgroup.map_mono
    rw [← hs]
    exact (Subgroup.closure_le _).mpr (fun g hg => chain_mono G (by dsimp [t]; omega) (h g hg))
  have idx (i) := (localIdx _ (chain_fg G (t i))).map π
  refine ⟨D,inc,?_,fun i => (localIdx.local_poly p _ (chain_fg G (t i))).image _
    (π.subgroupMap_surjective _),?_,idx,?_⟩
  · intro g
    obtain ⟨u,rfl⟩ := sur g
    exact ⟨Embed.idx u + 1, u, chain_mem G _ _ (by dsimp [t]; omega),rfl⟩
  · intro i j hij
    have := idx j
    have := Subgroup.isFiniteRelIndex_of_le_left (D j) (sub i)
    exact rad_mono (inc hij)
  intro i g
  obtain ⟨u,rfl⟩ := sur g
  obtain ⟨d,hd,e⟩ := full u
  refine ⟨π d,⟨d,chain_mono G (by dsimp [t]; omega) hd,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  simpa only [map_mul,map_inv] using congrArg π (e _ hv)

variable [Countable G] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X] [TotallyDisconnectedSpace X]
  [Nonempty X] [PerfectSpace X]

theorem reduced_gb (M : Subgroup G) [M.Normal] (p : VirtuallyPolycyclic M)
    (localIdx : LocalIndex M) (k : ℕ) (full : FullConj M (chain G k))
    (x₀ : X) (kernel : ∀ m ∈ M, m • x₀ = x₀ → ∀ x : X, m • x = x)
    (hm : MulAction.IsMinimal G X) (embed : EmbedsE0 (Orbit G (X := X))) :
    SingleHomeomorphism (Orbit G (X := X)) := by
  let f := MulAction.toPermHom G X
  let Q := f.range
  let π : G →* Q := f.rangeRestrict
  have sur : Function.Surjective π := f.rangeRestrict_surjective
  have : Countable Q := sur.countable
  let : MulAction Q X := MulAction.compHom X Q.subtype
  have act (g : G) (x : X) : π g • x = g • x := rfl
  have : ContinuousConstSMul Q X := ⟨by
    intro q
    obtain ⟨g,rfl⟩ := sur q
    exact continuous_const_smul g⟩
  have mQ : MulAction.IsMinimal Q X := ⟨fun x => (hm.dense_orbit x).mono (by
    rintro _ ⟨g,rfl⟩
    exact ⟨π g,rfl⟩)⟩
  have eq : Orbit G (X := X) = Orbit Q (X := X) := by
    ext x y
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨π g,rfl⟩
    rintro ⟨q,rfl⟩
    obtain ⟨g,rfl⟩ := sur q
    exact ⟨g,rfl⟩
  rw [eq] at embed ⊢
  have free : ∀ m ∈ M.map π, m • x₀ = x₀ → m = 1 := by
    rintro _ ⟨m,h,rfl⟩ u
    exact Subtype.ext (Equiv.ext (kernel m h u))
  obtain ⟨D,inc,ex,vp,up,idx,fc⟩ := quotient_series M p localIdx k full π sur
  have := Subgroup.Normal.map (inferInstance : M.Normal) _ sur
  have small (i) : Small (D i) X := by
    have := idx i
    exact stage_small mQ _ (p.image _ (π.subgroupMap_surjective M)) x₀ free (D i) (fc i)
  have a : Amenable Q := amenable_section (localIdx.local_poly p).amenable ⊤
    (π.comp (⊤ : Subgroup G).subtype) (by
      intro q
      obtain ⟨g,rfl⟩ := sur q
      exact ⟨⟨g,trivial⟩,rfl⟩)
  exact (corollary32N a mQ (condition_rad D inc ex vp up small)).mpr embed

end Paper9.OrbitG
