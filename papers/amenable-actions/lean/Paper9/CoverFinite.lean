import Paper9.CoverCharts
import Paper9.EtaleCover

/-! Cover a compact set of arrows by finitely many full bisections
from the fixed source sheet to both output sheets. -/
open Set Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut.Etale
variable {X D I : Type} [TopologicalSpace X] [TopologicalSpace D] (E : Etale X D)

variable [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X]

theorem finite_labels {K : Set D} (hK : IsCompact K) (b : Bool) :
    ∃ T : Finset E.Full, ∀ d ∈ K, ∃ g ∈ T, E.label (E.src d,false) g = d ∧
      g • (E.src d,false) = (E.dst d,b) := by
  let z (d : D) := (E.src d,false)
  have c : Continuous z := E.src_local.continuous.prodMk continuous_const
  let V (g : E.Full) := {d : D | E.label (z d) g = d ∧ (g • z d).2 = b}
  have o (g) : IsOpen (V g) := by
    rw [isOpen_iff_mem_nhds]
    rintro d ⟨l,t⟩
    have eq := E.local_label ((E.label_continuous g).comp c).continuousAt
      (continuousAt_id (x := d)) (Eventually.of_forall fun y => E.source (z y) g) l
    have k : Continuous (fun y => (g • z y).2) := continuous_snd.comp
      ((continuous_const_smul g).comp c)
    have m : ∀ᶠ y in 𝓝 d, (g • z y).2 = b :=
      k.continuousAt ((isOpen_discrete {b}).mem_nhds t)
    exact eq.and m
  have cov : K ⊆ ⋃ g, V g := by
    intro d _
    obtain ⟨g,a,h⟩ := E.cover d false b
    exact mem_iUnion.mpr ⟨g,a,congrArg Prod.snd h⟩
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover V o cov
  refine ⟨T,fun d hd => ?_⟩
  obtain ⟨g,hg,l,t⟩ := mem_iUnion₂.mp (hT hd)
  exact ⟨g,hg,l,Prod.ext ((E.target (z d) g).symm.trans (congrArg E.dst l)) t⟩

theorem finite_deck [Finite I] {K : Set D} (hK : IsCompact K) (i : I) :
    ∃ T : Finset (E.Deck I), ∀ y : Units X I, ∀ d ∈ K, E.dst d = y.1.1 →
      ∃ s : T, E.valid i y s.val ∧ E.incoming y s.val = d := by
  let := Fintype.ofFinite (Equiv.Perm I)
  choose R hr using E.finite_labels hK
  let T := (R false ∪ R true) ×ˢ (Finset.univ : Finset (Equiv.Perm I))
  refine ⟨T,?_⟩
  rintro ⟨⟨x,b⟩,j⟩ d hd e
  change E.dst d = x at e
  subst x
  obtain ⟨g,m,l,h⟩ := hr b d hd
  have mu : g ∈ R false ∪ R true := by
    cases b
    · exact Finset.mem_union_left _ m
    · exact Finset.mem_union_right _ m
  have t : (g,Equiv.swap i j) ∈ T := Finset.mem_product.mpr ⟨mu,Finset.mem_univ _⟩
  refine ⟨⟨_,t⟩,?_,?_⟩
  · change (g⁻¹ • (E.dst d,b)).2 = false ∧ (Equiv.swap i j)⁻¹ j = i
    rw [← h,inv_smul_smul]
    simp
  · change E.label (g⁻¹ • (E.dst d,b)) g = d
    rwa [← h,inv_smul_smul]

end Paper9.Cut.Etale
