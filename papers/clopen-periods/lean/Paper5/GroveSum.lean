import Paper5.GroveExact
import Paper5.GroveSlot

/-!
# Subtracting the contributions with a fixed number of stops
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical TopologicalSpace Filter Topology Set Paper5.Fixed

variable {Γ X ι : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {A : Family Γ X ι}
local notation "W" => V Γ ι
local notation "Z" => A.Stopped
namespace Window

variable {U D T : Finset (V Γ ι)} {r : ℕ}
  {z w : A.Stopped} {f : C(A.Stopped,ℤ)}
variable [ContinuousConstSMul Γ X]

def frames (D : Finset W) (r : ℕ) :=
  (((locations D ×ˢ D).image (fun v => v.1⁻¹ • v.2)).powersetCard r).filter
    (fun T => (1 : Γ) ∈ locations T)

theorem info (i : ↥(frames D r)) : i.val.card = r ∧ (1 : Γ) ∈ locations i.val :=
  ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp i.property).1).2,
    (Finset.mem_filter.mp i.property).2⟩

variable (R : ∀ i : ↥(frames D r), Clearing A U D i.val f) (c : Finset (V Γ ι) → C(X,ℕ))

def correction := ∑ i, (R i).part c

theorem exact_corr (hr : 0 < r) : correction R c ∈ Exact A :=
  AddSubgroup.sum_mem _ fun i _ => (R i).part_exact c (info i).1 hr

theorem read_corr (h : Reads U f) : Reads U (correction R c) := by
  intro z w he hv
  rw [correction,sum_apply,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Clearing.part,sum_apply,sum_apply]
  exact Finset.sum_congr rfl fun g hg => (R i).slot_reads c h hg z w he hv

theorem count_corr (e : correction R c z ≠ 0) :
    ∃ T : Finset W, T.card = r ∧ T ⊆ D ∧ (T : Set W) ⊆ Seen U z := by
  rw [correction,sum_apply] at e
  obtain ⟨i,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  rw [Clearing.part,sum_apply] at h
  obtain ⟨g,hg,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨shift g i.val,(shift_card _ _).trans (info i).1, ((R i).slot_info c hg h).2⟩

theorem normalize (ht : T.card = r) (hd : T ⊆ D) {p : Γ} (hp : p ∈ locations T) :
    shift p⁻¹ T ∈ frames D r := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨?_,(shift_card _ _).trans ht⟩,?_⟩
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨(v.pos,u),Finset.mem_product.mpr ⟨loc (hd hv),hd hu⟩,rfl⟩
  · exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hv,inv_mul_cancel v.pos⟩

omit [ContinuousConstSMul Γ X] in
theorem normalized_active {p : Γ} (hs : (T : Set W) ⊆ Seen U z)
    (h : ∀ a ∈ locations T, c (shift p⁻¹ T) (p⁻¹ • A.stopProj z) ≤ c (shift a⁻¹ T) (a⁻¹ • A.stopProj z)) :
    active c (shift p⁻¹ T) (p⁻¹ • z) := by
  constructor
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    exact (A.stop_act _ _ _).mpr (hs ha).1
  intro t ht
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
  change c (shift p⁻¹ T) (p⁻¹ • A.stopProj z) ≤
    c (shift (p⁻¹*a.pos)⁻¹ (shift p⁻¹ T)) ((p⁻¹*a.pos)⁻¹ • p⁻¹ • A.stopProj z)
  rw [mul_inv_rev,inv_inv,shift_mul,mul_inv_cancel_right,mul_smul,smul_inv_smul]
  exact h _ (loc ha)

end Window
end Paper5.Grove.Family
