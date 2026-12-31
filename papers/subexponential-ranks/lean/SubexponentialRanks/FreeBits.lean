import SubexponentialRanks.BinaryGap
import SubexponentialRanks.Sharpness

/-! # §6.2. The free part of the binary shift is conull -/

open Set MeasureTheory Filter Paper10
open scoped Classical ENNReal symmDiff unitInterval
noncomputable section
namespace SubexponentialRanks.Shift

namespace Binary
open Topology
instance : IsProbabilityMeasure law := by unfold law; infer_instance

instance : Infinite Γ := by
  apply Infinite.of_injective (fun n : ℕ => generator true ^ n)
  intro i j e
  have t := congrArg (fun g => (height g).toAdd) e
  simpa [height,generator] using t

theorem pairs {g : Γ} (e : g ≠ 1) (n : ℕ) :
    ∃ A : Finset Γ, A.card = n ∧ ∀ x ∈ A, g*x ∉ A := by
  induction n with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    obtain ⟨A,c,h⟩ := ih
    have t := ((A.finite_toSet.union (A.finite_toSet.image (g * ·))).union
      (A.finite_toSet.image (g⁻¹ * ·)))
    obtain ⟨a,b⟩ := t.exists_notMem
    have d : a ∉ A := fun m => b (.inl (.inl m))
    refine ⟨insert a A,by rw [Finset.card_insert_of_notMem d,c],?_⟩
    intro x hx hy
    rcases Finset.mem_insert.mp hx with rfl|k <;> rcases Finset.mem_insert.mp hy with z|l
    · exact e (mul_right_cancel (z.trans (one_mul _).symm))
    · exact b (.inr ⟨_,l,inv_mul_cancel_left _ _⟩)
    · exact b (.inl (.inr ⟨x,k,z⟩))
    · exact h x k l

theorem fixed_bound {g : Γ} (e : g ≠ 1) (n : ℕ) :
    law.real {x | shift g x = x} ≤ (1/2)^n := by
  obtain ⟨A,c,h⟩ := pairs e n
  let B := A ∪ A.image (g * ·)
  have b : B.card = n + n := by
    have d : Disjoint A (A.image (g * ·)) := by
      apply Finset.disjoint_left.mpr
      intro z k m
      obtain ⟨x,a,rfl⟩ := Finset.mem_image.mp m
      exact h x a k
    rw [Finset.card_union_of_disjoint d,Finset.card_image_of_injective _
      (fun _ _ t => mul_left_cancel t),c]
  let v (w : ↥A → Bool) (i : Γ) :=
    if q : i ∈ A then w ⟨i,q⟩ else if l : g⁻¹*i ∈ A then w ⟨_,l⟩ else false
  let T (w : ↥A → Bool) := Set.pi (↑B : Set Γ) fun i => {v w i}
  have cost (w) : law.real (T w) = (1/2)^(n+n) := by
    unfold T
    rw [measureReal_def,law,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
      ENNReal.toReal_prod]
    change ∏ i ∈ B, coin.real {v w i} = _
    simp_rw [fair,Finset.prod_const,b]
  have sub : {x | shift g x = x} ⊆ ⋃ w ∈ (Finset.univ : Finset (↥A → Bool)), T w := by
    intro x hx
    refine mem_iUnion₂.mpr ⟨fun j => x j.val,Finset.mem_univ _,?_⟩
    intro i hi
    change x i = v (fun j => x j.val) i
    rcases Finset.mem_union.mp hi with q|q
    · simp [v,q]
    obtain ⟨y,l,rfl⟩ := Finset.mem_image.mp q
    have eq : x (g⁻¹*(g*y)) = x (g*y) := congrFun (show shift g x = x from hx) _
    simp [v,h y l,l] at eq ⊢
    exact eq.symm
  refine (measureReal_mono sub (measure_ne_top law _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  simp_rw [cost,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,c,nsmul_eq_mul,pow_add]
  push_cast
  rw [← mul_assoc,← mul_pow]
  norm_num

theorem conull : law {x | ∃ g, g ≠ 1 ∧ shift g x = x} = 0 := by
  have z (g : Γ) (e : g ≠ 1) : law {x | shift g x = x} = 0 := by
    apply (measureReal_eq_zero_iff).mp
    exact le_antisymm (ge_of_tendsto'
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
      (fixed_bound e)) measureReal_nonneg
  exact measure_mono_null (show _ ⊆ ⋃ g : Γ, ⋃ _ : g ≠ 1, {x | shift g x = x} from
    fun _ ⟨g,e,a⟩ => mem_iUnion₂.mpr ⟨g,e,a⟩)
    (measure_iUnion_null fun g => measure_iUnion_null (z g))

end Binary
end SubexponentialRanks.Shift
