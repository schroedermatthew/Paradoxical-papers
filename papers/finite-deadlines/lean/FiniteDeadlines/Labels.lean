import FiniteDeadlines.Tails

/-! # §2.1. Choosing the maximum-mass cell and bounding its fibers

The enumeration depends only on the finite support. Its first occurrences
linearly order the support. The label is a point in the selected cell, so
equality of labels as cells is tested by the original setoid.
-/

noncomputable section
open scoped Classical
namespace FiniteDeadlines.Sample

variable {G : Type*}

theorem support_nonempty (μ : Sample G) : μ.support.Nonempty := by
  by_contra! h
  have e := μ.total
  simp [h] at e

def addresses (s : Finset G) (h : s.Nonempty) : ℕ → s :=
  let _ : Nonempty s := h.to_subtype
  (exists_surjective_nat s).choose

def address (μ : Sample G) := addresses μ.support μ.support_nonempty

theorem addresses_onto (s : Finset G) (h : s.Nonempty) :
    Function.Surjective (addresses s h) := by
  let _ : Nonempty s := h.to_subtype
  exact (exists_surjective_nat s).choose_spec

variable {X : Type*} [Group G] [MulAction G X]
variable (μ : Sample G) (R : Setoid X)

theorem attains (x : X) : ∃ i,
    μ.mass x (cell R ((μ.address i).val • x)) = μ.M R x := by
  obtain ⟨C,hC,h⟩ := Finset.exists_mem_eq_sup' (μ.cells_nonempty R x) (μ.mass x)
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨i,hi⟩ := addresses_onto μ.support μ.support_nonempty ⟨g,hg⟩
  exact ⟨i,by rw [address,hi]; exact h.symm⟩

/-- The first maximizing address in the fixed enumeration of the support. -/
def pick (x : X) : X := (μ.address (Nat.find (μ.attains R x))).val • x

theorem pick_mem (x : X) : ∃ g ∈ μ.support, μ.pick R x = g • x :=
  ⟨_,(μ.address (Nat.find (μ.attains R x))).property,rfl⟩

theorem pick_mass (x : X) : μ.mass x (cell R (μ.pick R x)) = μ.M R x :=
  Nat.find_spec (μ.attains R x)

theorem pick_measurable [MeasurableSpace X] [MeasurableConstSMul G X]
    (hr : Measurable fun z : X × X => R z.1 z.2) : Measurable (μ.pick R) := by
  have hm (g : G) : Measurable fun x : X => μ.mass x (cell R (g • x)) := by
    unfold mass
    apply Finset.measurable_sum
    intro a _
    exact Measurable.ite
      ((hr.comp ((measurable_const_smul g).prodMk (measurable_const_smul a))).setOf)
      measurable_const measurable_const
  have mi : Measurable fun x => Nat.find (μ.attains R x) :=
    measurable_find (μ.attains R) fun i =>
      ((hm (μ.address i).val).eq (μ.measurable_scores R hr).1).setOf
  exact (measurable_from_prod_countable_right
    (f := fun p : ℕ × X => (μ.address p.1).val • p.2)
    (fun i => measurable_const_smul (μ.address i).val)).comp (mi.prodMk measurable_id)

/-- A labeled point comes from a cell point and a support address by
inverse translation. Freeness of the action is unnecessary. -/
theorem pick_count {b : ℕ} (size : ∀ x, (cell R x).encard ≤ ↑b) (y : X) :
    {x | R y (μ.pick R x)}.encard ≤ ↑(b*μ.support.card) := by
  let recover (z : X × G) := z.2⁻¹ • z.1
  have sub : {x | R y (μ.pick R x)} ⊆ recover '' (cell R y ×ˢ (μ.support : Set G)) := by
    intro x hx
    obtain ⟨g,hg,eq⟩ := μ.pick_mem R x
    exact ⟨(μ.pick R x,g),⟨hx,hg⟩,by simp [recover,eq]⟩
  refine (Set.encard_le_encard sub).trans ((Set.encard_image_le _ _).trans ?_)
  rw [Set.encard_prod,Set.encard_coe_eq_coe_finsetCard,ENat.natCast_mul]
  exact mul_le_mul_of_nonneg_right (size y) zero_le

/-- Strict inequality excludes the case of d+2 equal shares. -/
theorem heavy (x : X) (d : ℕ) :
    {C | C ∈ μ.cells R x ∧ 1/((d:ℝ)+2) < μ.mass x C}.encard ≤ ↑(d+1) := by
  let H := (μ.cells R x).filter fun C => 1/((d:ℝ)+2) < μ.mass x C
  rw [← Finset.coe_filter,Set.encard_coe_eq_coe_finsetCard,ENat.natCast_le_natCast]
  change H.card ≤ d+1
  by_contra! many
  have nonempty := Finset.card_pos.mp (show 0 < H.card by omega)
  have le : ∑ C ∈ H, μ.mass x C ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun C _ _ => μ.mass_nonneg x C)).trans (μ.mass_sum R x).le
  have lt : ∑ _C ∈ H, 1/((d:ℝ)+2) < 1 :=
    (Finset.sum_lt_sum_of_nonempty nonempty fun _ h => (Finset.mem_filter.mp h).2).trans_le le
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at lt
  have pos : 0 < (d:ℝ)+2 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg d) (by norm_num)
  have bound : (H.card : ℝ) < d + 2 := by
    simpa only [one_mul] using (div_lt_iff₀ pos).mp lt
  have bad : H.card < d + 2 := by exact_mod_cast bound
  omega

end FiniteDeadlines.Sample
