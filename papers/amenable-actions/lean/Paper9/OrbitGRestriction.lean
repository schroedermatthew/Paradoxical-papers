import Paper9.OrbitGBranch

/-! The restriction of the ambient E₀ embedding is already the
one needed on the clopen component. -/

open Set
noncomputable section
namespace Paper9.OrbitG
open Embed

variable {G X : Type} [Group G] [Countable G] [MetricSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [CompactSpace X] [Nonempty X] [PerfectSpace X]
  [TotallyDisconnectedSpace X] {J : Subgroup G} {V : Set X}

omit [Countable G] [ContinuousConstSMul G X] [CompactSpace X] [Nonempty X]
  [PerfectSpace X] [TotallyDisconnectedSpace X] in
theorem Component.embed (c : Component J V) (embed : EmbedsE0 (Orbit G (X := X))) :
    let := c.action
    EmbedsE0 (Orbit J (X := V)) := by
  let := c.action
  obtain ⟨f,cf,i,h⟩ := embed
  refine ⟨fun x => f x.val,cf.comp continuous_subtypeVal,i.comp Subtype.val_injective,?_⟩
  intro x y
  rw [← h]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  rintro ⟨g,e⟩
  have hg := (c.ret g _ x.property).mp (e.symm ▸ y.property)
  exact ⟨⟨g,hg⟩,Subtype.ext e⟩

omit [Nonempty X] in
theorem Component.reduced (c : Component J V) (hm : MulAction.IsMinimal G X)
    (embed : EmbedsE0 (Orbit G (X := X))) (M : Subgroup G) [M.Normal]
    (p : VirtuallyPolycyclic M) (localIdx : LocalIndex M) (k : ℕ)
    (s : Simulates M J (chain J k)) (x₀ : V)
    (kernel : ∀ m ∈ M, m • x₀.val = x₀.val → ∀ x ∈ V, m • x = x) :
    let := c.action
    SingleHomeomorphism (Orbit J (X := V)) := by
  let := c.action
  have : ContinuousConstSMul J V := c.continuous
  have : Nonempty V := ⟨x₀⟩
  have : CompactSpace V := isCompact_iff_compactSpace.mp c.cl.1.isCompact
  have := c.perfect
  let := borel V
  have : BorelSpace V := ⟨rfl⟩
  let B := M.comap J.subtype
  let j : B →* M := (J.subtype.comp B.subtype).codRestrict M fun x => x.property
  have p' := p.subgroup j (fun x y h => Subtype.ext (Subtype.ext (congrArg M.subtype h)))
  have i : LocalIndex B := by
    intro D fg
    exact Subgroup.isFiniteRelIndex_comap_iff.mpr (localIdx _ (fg_image _ _))
  have full : FullConj B (chain J k) := by
    intro g
    obtain ⟨d,hd,e⟩ := s g
    exact ⟨d,hd,fun u h => Subtype.ext (e _ h)⟩
  have := Subgroup.Normal.comap (inferInstance : M.Normal) J.subtype
  refine reduced_gb B p' i k full x₀ ?_ (c.minimal hm) (c.embed embed)
  intro m a h x
  exact Subtype.ext (kernel m.val a (congrArg Subtype.val h) _ x.property)

end Paper9.OrbitG
