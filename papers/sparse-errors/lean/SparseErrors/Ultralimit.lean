import SparseErrors.Additive
import SparseErrors.Dyadic
import SparseErrors.Boxes

/-! # §5.1. Ultrafilter limits, and a countable union of null errors with full charge -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Charge

omit [MeasurableSpace X] in
theorem visit_shift (x : X) (B : Finset G) (D : Set X) (g : G) :
    visits D B (· • x) ≤ visits {y | g⁻¹ • y ∈ D} B (· • x) + (boundary g B).card := by
  let a := B.filter fun b => b • x ∈ D
  let b := B.filter fun t => g⁻¹ • t • x ∈ D
  have sub : a.image (g * ·) ⊆ b ∪ boundary g B := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hz,h⟩ := Finset.mem_filter.mp hz
    by_cases e : g*z ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨e,by simpa [mul_smul]⟩)
    exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (.inl
      ⟨Finset.mem_image.mpr ⟨z,hz,rfl⟩,e⟩))
  have n := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ (mul_right_injective g)] at n
  exact n

theorem invariant {B : ℕ → Finset G} (f : LeftFolner B) (x : X) :
    ∃ μ : Charge X, Preserved G μ Set.univ := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let F := (U : Filter ℕ)
  let a (D : Set X) (j : ℕ) := (visits D (B j) (· • x) : ℝ) / (B j).card
  have ex (D) : ∃ t ∈ Set.Icc (0:ℝ) 1, Tendsto (a D) F (𝓝 t) := by
    have h : Set.Icc (0:ℝ) 1 ∈ U.map (a D) := by
      apply Ultrafilter.mem_map.mpr
      exact Filter.mem_of_superset Filter.univ_mem (by
        intro j _
        have p : (0:ℝ) < (B j).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (f.nonempty _))
        exact ⟨div_nonneg (Nat.cast_nonneg _) p.le,(div_le_iff₀ p).mpr
          (by rw [one_mul,Nat.cast_le]; exact Finset.card_filter_le _ _)⟩)
    obtain ⟨t,ht,lim⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
    rw [Ultrafilter.coe_map] at lim
    exact ⟨t,ht,lim⟩
  choose p bound limit using ex
  have normalized : p Set.univ = 1 := by
    apply tendsto_nhds_unique (limit _)
    have eq : a Set.univ = fun _ => (1:ℝ) := by
      funext j
      simp [a,visits,div_self (Nat.cast_ne_zero (R := ℝ) |>.mpr
        (Finset.card_pos.mpr (f.nonempty j)).ne')]
    rw [eq]
    exact tendsto_const_nhds
  have add (D E : Set X) (dis : Disjoint D E) : p (D ∪ E) = p D + p E := by
    apply tendsto_nhds_unique (limit _)
    apply ((limit D).add (limit E)).congr'
    apply Eventually.of_forall
    intro j
    dsimp only [a,visits]
    rw [← add_div,← Nat.cast_add,← Finset.card_union_of_disjoint]
    · have eq : ((B j).filter (fun b => b • x ∈ D) ∪
          (B j).filter (fun b => b • x ∈ E)) = (B j).filter (fun b => b • x ∈ D ∪ E) := by
        ext
        simp [and_or_left]
      rw [eq]
      congr 3
      ext
      simp
    exact Finset.disjoint_left.mpr fun b u v => Set.disjoint_left.mp dis
      (Finset.mem_filter.mp u).2 (Finset.mem_filter.mp v).2
  have le (g : G) (D : Set X) : p D ≤ p {y | g⁻¹ • y ∈ D} := by
    have q := (f.tends g).mono_left (show F ≤ atTop from Ultrafilter.of_le _)
    rw [← add_zero (p {y | g⁻¹ • y ∈ D})]
    apply le_of_tendsto_of_tendsto (limit D) ((limit _).add q)
    apply Eventually.of_forall
    intro j
    dsimp only [a]
    rw [← add_div,← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (visit_shift _ _ _ _)) (Nat.cast_nonneg _)
  refine ⟨⟨p,fun D _ => (bound D).1,normalized,fun D E _ _ => add D E⟩,?_⟩
  intro g D _ _
  exact le_antisymm (le g D) (by simpa using le g⁻¹ {y | g⁻¹ • y ∈ D})

end Charge
namespace Axis

theorem full_union : (⋃ t : Move, errors same {t}) = Set.univ := by
  have a := agreement_sdiff Set.univ same (G := Move)
  simpa [no_agreement] using a.symm

theorem null_errors (μ : Charge Plane) (inv : Charge.Preserved Move μ Set.univ)
    (T : Finset Move) : μ.p (errors same T) = 0 := by
  let : MeasurableConstSMul Move Plane := ⟨fun _ => measurable_of_countable _⟩
  apply Charge.vanish inv (Set.Countable.measurableSet (Set.to_countable _))
  intro h p
  obtain ⟨i,m,t⟩ := example5 T false h p
  have eq : region false = Set.univ := by ext; simp [region]
  rw [eq,Set.univ_inter] at t
  exact ⟨_,m,t⟩

theorem example_charge : ∃ μ : Charge Plane, Charge.Preserved Move μ Set.univ ∧
    (∀ T : Finset Move, μ.p (errors same T) = 0) ∧ μ.p (⋃ t : Move, errors same {t}) = 1 := by
  obtain ⟨μ,v⟩ := Charge.invariant box_folner (0 : Plane)
  exact ⟨μ,v,null_errors μ v,by rw [full_union,μ.whole]⟩

end Axis
end SparseErrors
