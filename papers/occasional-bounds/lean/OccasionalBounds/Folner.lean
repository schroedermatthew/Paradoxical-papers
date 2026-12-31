import OccasionalBounds.Sample
import Mathlib.Data.Finset.SymmDiff

/-! # §5. Uniform probabilities on right Følner sets

A right translate by h changes the mass of every test set by at most the
same normalized symmetric difference. The estimate is uniform in the test.
-/

noncomputable section
open Filter Topology
open scoped Classical symmDiff

namespace OccasionalBounds
variable {G : Type}

namespace Sample

/-- Enumerate a nonempty finite set once and give every address equal mass. -/
def uniform (F : Finset G) (hne : F.Nonempty) : Sample G where
  n := F.card - 1
  move i := ((Finset.equivFinOfCardEq
    (Nat.sub_add_cancel (Finset.card_pos.mpr hne)).symm).symm i).val
  w _ := 1 / (F.card : ℝ)
  pos _ := div_nonneg zero_le_one (Nat.cast_nonneg _)
  total := by
    have hp : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.sub_add_cancel (Finset.card_pos.mpr hne), nsmul_eq_mul, mul_one_div, div_self hp.ne']

theorem uniform_sum (F : Finset G) (hne : F.Nonempty) (A : G → Prop) :
    (uniform F hne).mass A = ∑ g ∈ F, if A g then 1 / (F.card : ℝ) else 0 := by
  let e := (Finset.equivFinOfCardEq (Nat.sub_add_cancel (Finset.card_pos.mpr hne)).symm).symm
  refine Finset.sum_bij (fun i _ => (e i).val) (fun i _ => (e i).property)
    (fun _ _ _ _ he => e.injective (Subtype.ext he)) ?_ (fun _ _ => rfl)
  intro g hg
  obtain ⟨i,hi⟩ := e.surjective ⟨g,hg⟩
  exact ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩

/-- The mass of any test is its relative cardinality in the sample. -/
theorem uniform_mass (F : Finset G) (hne : F.Nonempty) (A : G → Prop) :
    (uniform F hne).mass A = ((F.filter A).card : ℝ) / F.card := by
  rw [uniform_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem filtered_difference (S T : Finset G) (A : G → Prop) :
    ((S.filter A).card : ℝ) - (T.filter A).card ≤ (S ∆ T).card := by
  have sub : S.filter A ⊆ (S ∆ T) ∪ T.filter A := by
    intro g hg
    obtain ⟨hs,ha⟩ := Finset.mem_filter.mp hg
    by_cases ht : g ∈ T
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,ha⟩)
    · exact Finset.mem_union_left _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hs,ht⟩))
  rw [sub_le_iff_le_add, ← Nat.cast_add, Nat.cast_le]
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

/-- Substitution u = gh in the first term counts the test on Fh. -/
theorem uniform_error [Group G] (F : Finset G) (hne : F.Nonempty) (h : G) (A : G → Prop) :
    |(uniform F hne).mass (fun g => A (g*h)) - (uniform F hne).mass A| ≤
      (((F.image fun g => g*h) ∆ F).card : ℝ) / F.card := by
  let T := F.image (fun g => g*h)
  have he : (uniform F hne).mass (fun g => A (g*h)) =
      ((T.filter A).card : ℝ) / F.card := by
    rw [uniform_sum, ← mul_one_div ((T.filter A).card : ℝ), ← nsmul_eq_mul,
      ← Finset.sum_const, Finset.sum_filter]
    unfold T
    rw [Finset.sum_image (mul_left_injective h).injOn]
  rw [he,uniform_mass,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg F.card : (0 : ℝ) ≤ F.card)]
  refine div_le_div_of_nonneg_right (abs_sub_le_iff.mpr ⟨filtered_difference T F A,?_⟩)
    (Nat.cast_nonneg _)
  simpa only [symmDiff_comm F T] using filtered_difference F T A

end Sample

/-- Nonempty right Følner samples with the cardinal symmetric-difference test. -/
structure RightFolner [Group G] (F : ℕ → Finset G) : Prop where
  nonempty : ∀ j, (F j).Nonempty
  tends : ∀ h : G, Tendsto (fun j =>
    ((((F j).image fun g => g*h) ∆ F j).card : ℝ) / (F j).card) atTop (𝓝 0)

/-- Section 5. The uniform probabilities on a right Følner sequence are right Reiter. -/
theorem RightFolner.reiter [Group G] {F : ℕ → Finset G} (hf : RightFolner F) :
    RightReiter (fun j => Sample.uniform (F j) (hf.nonempty j)) := by
  intro h ε hε
  filter_upwards [(tendsto_order.mp (hf.tends h)).2 ε hε] with j hj
  exact fun A => (Sample.uniform_error _ (hf.nonempty j) h A).trans_lt hj

/-- A singleton group permits the same nonempty sample at every step. -/
theorem singleton_folner : RightFolner (fun _ => ({1} : Finset Unit)) := by
  refine ⟨fun _ => Finset.singleton_nonempty _,fun h => ?_⟩
  have he : h = 1 := Subsingleton.elim ..
  simp [he]

example : RightReiter (fun j => Sample.uniform ({1} : Finset Unit)
    (singleton_folner.nonempty j)) := singleton_folner.reiter

end OccasionalBounds
