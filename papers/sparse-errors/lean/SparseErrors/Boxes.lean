import SparseErrors.Squares
import SparseErrors.Agreement

/-! # §5.1. The positive squares are Følner and agreement is empty -/

noncomputable section
namespace SparseErrors.Axis
open scoped Classical Pointwise
open Set Filter Topology

local instance : DecidableEq Move := fun a b => Classical.propDecidable (a = b)

def box (n : ℕ) := (square n 0).image Multiplicative.ofAdd

theorem box_card (n) : (box n).card = n*n := by
  rw [box,Finset.card_image_of_injective _ Multiplicative.ofAdd.injective,square_card]

theorem box_iff (n) (g : Move) : g ∈ box n ↔ g.toAdd ∈ square n 0 :=
  ⟨fun h => by obtain ⟨a,e,rfl⟩ := Finset.mem_image.mp h; exact e,
    fun h => Finset.mem_image.mpr ⟨_,h,rfl⟩⟩

theorem box_boundary (g : Move) (n : ℕ) :
    (boundary g (box n)).card ≤ (4*size g+4*size g⁻¹)*n := by
  let U := (rim n (size g) 0).image (fun x => g * Multiplicative.ofAdd x)
  let V := (rim n (size g⁻¹) 0).image Multiplicative.ofAdd
  have sub : boundary g (box n) ⊆ U ∪ V := by
    intro t ht
    rcases Finset.mem_symmDiff.mp ht with ⟨a,b⟩|⟨a,b⟩
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp a
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z.toAdd,?_,rfl⟩)
      exact leaves_square n _ _ _ g ((box_iff _ _).mp hz) le_rfl
        (fun m => b ((box_iff _ _).mpr m))
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t.toAdd,?_,rfl⟩)
    exact leaves_square n _ _ _ g⁻¹ ((box_iff _ _).mp a) le_rfl
      (fun m => b (Finset.mem_image.mpr ⟨g⁻¹*t,(box_iff _ _).mpr m,mul_inv_cancel_left _ _⟩))
  rw [Nat.add_mul]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_image_le.trans (rim_card _ _ _)) (Finset.card_image_le.trans (rim_card _ _ _))))

theorem box_folner : LeftFolner (fun j => box (j+1)) := by
  refine ⟨fun j => Finset.card_pos.mp (by rw [box_card]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)),?_⟩
  intro g
  have t : Tendsto (fun j : ℕ => ((j+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (t.const_div_atTop ((4*size g+4*size g⁻¹ : ℕ) : ℝ))
    (fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  intro j
  have a := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (box_boundary g (j+1)))
    (Nat.cast_nonneg (α := ℝ) ((box (j+1)).card))
  rw [box_card,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))] at a
  simpa only [box_card,Nat.cast_mul] using a

theorem no_agreement : agreement Move same = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  let y : Plane := (if x.1 < 0 then 0 else -1,0)
  have e : same x (y-x+x) := hx (Multiplicative.ofAdd (y-x))
  rw [sub_add_cancel] at e
  have h := e.1
  by_cases a : x.1 < 0 <;> simp [y,a] at h

end SparseErrors.Axis
