import Paper9.EtaleAtlas
import Paper9.CutTheorems
import Paper9.CoverMass

/-! §3.2. Topological amenability in the positive, compactly
supported Reiter formulation. Arrows are summed on range fibers. -/
open Set Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut.Etale

variable {X D I : Type} [TopologicalSpace X] [TopologicalSpace D] (E : Etale X D)

structure ReiterFunction (F : Set D) (ε : ℝ) (w : D → ℝ) : Prop where
  cont : Continuous w
  nonneg : ∀ d, 0 ≤ w d
  supp : ∃ K : Set D, IsCompact K ∧ ∀ d, w d ≠ 0 → d ∈ K
  mass : ∀ x, ∃ S : Finset D, (∀ d, d ∈ S ↔ E.dst d = x ∧ w d ≠ 0) ∧ ∑ d ∈ S, w d = 1
  approx : ∀ g ∈ F, ∀ S : Finset D, (∀ d ∈ S, E.dst d = E.src g) →
    ∑ d ∈ S, w d ≤ ∑ d ∈ S.image (E.mul g), w d + ε

def TopAmenable : Prop :=
  ∀ F : Set D, IsCompact F → ∀ ε : ℝ, 0 < ε → ∃ w, E.ReiterFunction F ε w

abbrev Deck (I : Type) := E.Full × Equiv.Perm I
abbrev Units (X I : Type) := (X × Bool) × I

variable [TopologicalSpace I] [DiscreteTopology I] [T2Space D]
def book (I : Type) [TopologicalSpace I] [DiscreteTopology I] :
    Atlas (E.Deck I) (Units X I) ((D × Bool) × I) where
  arrow y g := (E.arrow y.1 g.1,g.2 y.2)
  endpoint := by
    intro y g h e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact Prod.ext (E.endpoint a) b
  cancel := by
    intro y g h k
    simp only [Prod.mk.injEq,Prod.fst_mul,Prod.snd_mul,Equiv.Perm.mul_apply,
      Equiv.apply_eq_iff_eq]
    exact and_congr (E.atlas.cancel _) Iff.rfl
  localEq := by
    intro g h
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    have a := ((E.local_arrow g.1 h.1).comp_continuous continuous_fst).eventually_eq y
    have b : ∀ᶠ z in 𝓝 y, z.2 = y.2 :=
      continuousAt_snd ((isOpen_discrete {y.2}).mem_nhds (mem_singleton _))
    filter_upwards [a,b] with z ha hb
    simp only [Function.comp_apply] at ha
    simp only [Prod.mk.injEq,hb,ha]

def incoming (y : Units X I) (g : E.Deck I) : D :=
  E.label (g.1⁻¹ • y.1) g.1

omit [TopologicalSpace I] [DiscreteTopology I] [T2Space D] in
theorem dst_incoming (y : Units X I) (g : E.Deck I) : E.dst (E.incoming y g) = y.1.1 := by
  simp [incoming,E.target]

omit [DiscreteTopology I] [T2Space D] in
theorem continuous_incoming (g : E.Deck I) : Continuous (fun y => E.incoming y g) :=
  (E.label_continuous g.1).comp ((continuous_const_smul g.1⁻¹).comp continuous_fst)

omit [DiscreteTopology I] in
lemma incoming_eq (g h : E.Deck I) :
    IsLocallyConstant (fun y => E.incoming y g = E.incoming y h) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases e : E.incoming x g = E.incoming x h
  · obtain ⟨u,m,l⟩ := E.dst_local (E.incoming x g)
    have n : E.incoming x h ∈ u.source := e ▸ m
    filter_upwards [(E.continuous_incoming g).continuousAt (u.open_source.mem_nhds m),
      (E.continuous_incoming h).continuousAt (u.open_source.mem_nhds n)] with y a b
    exact propext (iff_of_true (u.injOn a b (by rw [← l,E.dst_incoming,E.dst_incoming])) e)
  filter_upwards [(isClosed_eq (E.continuous_incoming g)
    (E.continuous_incoming h)).isOpen_compl.mem_nhds e] with y hy
  exact propext (iff_of_false hy e)

end Paper9.Cut.Etale
