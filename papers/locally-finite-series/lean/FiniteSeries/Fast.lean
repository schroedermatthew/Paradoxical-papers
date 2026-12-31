import FiniteSeries.Tests
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! # §6.2. Reflection witnesses forcing the failure of the growth tests -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Paint

open DihedralGroup
variable {Q : Type} [Group Q] {π : G →* Q}

/-- The two entries at a distinguished site force the projected
subgroup to contain a full-order rotation. Their product already suffices. -/
theorem site {p : ℕ} (L H : Subgroup G) (f : (↑H : Set G).Finite)
    (e : L →* DihedralGroup p) (x y : L) (hx : x.val ∈ H) (hy : y.val ∈ H)
    (a : e x = sr 0) (b : e y = sr (-1)) :
    p ≤ (↑H : Set G).ncard := by
  let U := H.subgroupOf L
  have fi : (↑U : Set L).Finite := Set.Finite.of_injOn
    (f := L.subtype) (fun _ h => h) L.subtype_injective.injOn f
  have fe : (↑(U.map e) : Set (DihedralGroup p)).Finite := fi.image _
  have v : r (1 : ZMod p) ∈ U.map e := Subgroup.mem_map.mpr
    ⟨_,U.mul_mem (x := y) (y := x) hy hx,by rw [map_mul,b,a,sr_mul_sr];simp⟩
  have z := (U.map e).orderOf_le_card fe v
  rw [orderOf_r_one] at z
  change p ≤ Nat.card (↑(U.map e) : Set (DihedralGroup p)) at z
  rw [Nat.card_coe_set_eq,Subgroup.coe_map] at z
  apply (z.trans (Set.ncard_image_le fi)).trans
  rw [← Set.ncard_image_of_injective _ L.subtype_injective]
  exact Set.ncard_le_ncard (Set.image_subset_iff.mpr fun _ h => h) f

def Forward (t x : G) (n : ℕ) := t^n*x*(t^n)⁻¹

def Fast (t c e : G) :=
  ∀ n : ℕ, 0 < n → ∀ H : Subgroup G, (↑H : Set G).Finite →
    Forward t c n ∈ H → Forward t⁻¹ e n ∈ H →
      4*n^2 < logStar (↑H : Set G).ncard

theorem fast_slow {t c e : G} (loc : LocallyFinite π) (hc : c ∈ π.ker) (he : e ∈ π.ker)
    (fast : Fast t c e) : ¬ Slow ⊥ π.ker := by
  intro r
  let S := Alphabet.symmetrize ({t} : Finset G)
  have ht : t ∈ S.T := Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp))
  let U := ({c,e} : Finset G)
  have u : ∀ g ∈ U, g ∈ π.ker := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact hc
    exact (Finset.mem_singleton.mp h).symm ▸ he
  obtain ⟨n,p,Y,v,b⟩ := r U u S 1 1
  rw [one_mul] at v
  have a : (↑(Gen U S n) : Set G) ⊆ ↑Y := by
    intro g h
    obtain ⟨y,hy,l⟩ := v.2 _ h
    rw [Subgroup.mem_bot,mul_inv_eq_one] at l
    exact l.symm ▸ hy
  have x : logStar (↑(Gen U S n) : Set G).ncard ≤ n := star_le.mpr
    ((Set.ncard_le_ncard a).trans (by simpa using b))
  have y := fast n p _ (gen_finite loc le_rfl u S n)
    (Subgroup.subset_closure ⟨_,Finset.pow_mem_pow (n := n) ht,c,by simp [U],rfl⟩)
    (Subgroup.subset_closure ⟨_,Finset.pow_mem_pow (n := n) (S.inv _ ht),e,by simp [U],rfl⟩)
  nlinarith

theorem fast_ball {t c e : G} (loc : LocallyFinite π) (hc : c ∈ π.ker) (he : e ∈ π.ker)
    (fast : Fast t c e) {A : Alphabet G} (h : Generates A) :
    ¬ Ratio (fun n => (↑(short A π.ker n) : Set G).ncard) :=
  fun r => fast_slow loc hc he fast (from_ball loc h r)

theorem fast_chain {t c e : G} (loc : LocallyFinite π) (hc : c ∈ π.ker) (he : e ∈ π.ker)
    (fast : Fast t c e) {A : Alphabet G} (h : Generates A)
    (H : ℕ → Subgroup G) (fin : ∀ i, (↑(H i) : Set G).Finite)
    (inc : Monotone H) (ex : ∀ g ∈ π.ker, ∃ a, g ∈ H a) (s : Stepwise A H) :
    ¬ Ratio (fun n => (↑(H n) : Set G).ncard) :=
  fun r => fast_slow loc hc he fast (from_stepwise loc h H fin inc ex s r)

end Paint
end FiniteSeries
