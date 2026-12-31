import SparseErrors.Main
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # §3. From a left Følner sequence to common right translates in (6) -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Priority
/-- A common part I of all the right translates. A subset of the full
intersection suffices. The last inequality is the strict form of (6). -/
structure Shape (V : Finset G) (h : ℕ) where
  Q : Finset G
  I : Finset G
  one : 1 ∈ Q
  shared : ∀ v ∈ V, I ⊆ Q.image (fun q => q*v)
  ratio : 2*h*((Q*V).card-I.card) < (Q*V).card

theorem small_boundary {B : ℕ → Finset G} (f : LeftFolner B) (V : Finset G) (h : ℕ) :
    ∃ j, 4*h*(V.biUnion fun v => boundary v (B j)).card < (B j).card := by
  have tend := tendsto_finsetSum (s := V)
    (f := fun g j => ((boundary g (B j)).card : ℝ) / (B j).card)
    (a := fun _ => (0 : ℝ)) (fun g _ => f.tends g)
  have ht := (tendsto_const_nhds (x := ((4*h : ℕ) : ℝ))).mul tend
  simp only [Finset.sum_const_zero,mul_zero] at ht
  obtain ⟨j,hj⟩ := ((tendsto_order.mp ht).2 1 zero_lt_one).exists
  have b : (0 : ℝ) < (B j).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (f.nonempty j))
  rw [← Finset.sum_div,← mul_div_assoc,div_lt_iff₀ b,one_mul,← Nat.cast_sum,← Nat.cast_mul,
    Nat.cast_lt] at hj
  exact ⟨j,lt_of_le_of_lt (Nat.mul_le_mul_left _ Finset.card_biUnion_le) hj⟩

/-- The inversion is followed by a common left translation to put one in Q. -/
theorem shape {B : ℕ → Finset G} (f : LeftFolner B) (V : Finset G) (one : 1 ∈ V)
    (h : ℕ) : Nonempty (Shape V h) := by
  obtain ⟨j,hj⟩ := small_boundary f V⁻¹ h
  let S := B j
  let bad := V⁻¹.biUnion fun v => boundary v S
  obtain ⟨a,ha⟩ := f.nonempty j
  let φ (b : G) := a*b⁻¹
  have inj : Function.Injective φ := fun _ _ e => inv_injective (mul_left_cancel e)
  let Q := S.image φ
  let I := (S \ bad).image φ
  have inter (v : G) (hv : v ∈ V) : I ⊆ Q.image (fun q => q*v) := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨bs,bn⟩ := Finset.mem_sdiff.mp hb
    have e : b ∈ S.image (fun t => v⁻¹*t) := by
      by_contra no
      exact bn (Finset.mem_biUnion.mpr ⟨v⁻¹,Finset.mem_inv.mpr ⟨v,hv,rfl⟩,
        Finset.mem_symmDiff.mpr (.inr ⟨bs,no⟩)⟩)
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp e
    exact Finset.mem_image.mpr ⟨φ t,Finset.mem_image_of_mem _ ht,by simp [φ,mul_assoc]⟩
  refine ⟨⟨Q,I,Finset.mem_image.mpr ⟨a,ha,by simp [φ]⟩,inter,?_⟩⟩
  have lo : S.card ≤ (Q*V).card := by
    have sub : Q ⊆ Q*V := fun q hq => Finset.mem_mul.mpr ⟨q,hq,1,one,mul_one _⟩
    exact (Finset.card_image_of_injective S inj).symm.le.trans (Finset.card_le_card sub)
  have hi : (Q*V).card ≤ S.card + bad.card := by
    have sub : Q*V ⊆ (S ∪ bad).image φ := by
      intro z hz
      obtain ⟨q,hq,v,hv,rfl⟩ := Finset.mem_mul.mp hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
      refine Finset.mem_image.mpr ⟨v⁻¹*b,?_,by simp [φ,mul_assoc]⟩
      by_cases e : v⁻¹*b ∈ S
      · exact Finset.mem_union_left _ e
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v⁻¹,Finset.mem_inv.mpr ⟨v,hv,rfl⟩,
        Finset.mem_symmDiff.mpr (.inl ⟨Finset.mem_image.mpr ⟨b,hb,rfl⟩,e⟩)⟩)
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (Finset.card_union_le _ _))
  have sub : S.card ≤ I.card + bad.card := by
    unfold I
    rw [Finset.card_image_of_injective _ inj,Finset.card_sdiff,Finset.inter_comm bad S]
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := bad))
    omega
  have lm : (Q*V).card-I.card ≤ 2*bad.card := by omega
  refine lt_of_le_of_lt (Nat.mul_le_mul_left (2*h) lm) ?_
  rw [← Nat.mul_assoc, Nat.mul_right_comm 2 h, show 2*2 = 4 by rfl]
  exact hj.trans_le lo

end Priority
end SparseErrors
