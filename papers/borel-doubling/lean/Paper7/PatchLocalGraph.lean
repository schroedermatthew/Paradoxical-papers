import Paper7.PatchBase

/-! # Paper 7, §11.1. The finite neighborhood needed to reproduce an array

Remember every tagged arrow touching the prescribed set. The prior links
also include every edge internal to the set, including unused colors.
-/

noncomputable section
open Classical Function Set
open Paper7.Arrows (Rule)
open Paper7.TreeGame (X)
open Paper7.Arrays.Example (Γ T Alphabet step step_mul_self)
namespace Paper7.Patch
variable {n : ℕ}

namespace Local
variable (y : T n) (F : Finset (Γ n))

def arrows : Finset (Γ n × Fin n) :=
  F ×ˢ Finset.univ ∪ (F ×ˢ Finset.univ).image (physical y).symm

def vertices : Finset (Γ n) :=
  F ∪ ((arrows y F).image Prod.fst ∪ (arrows y F).image (fun a => (physical y a).1))

theorem subset_vertices : F ⊆ vertices y F := Finset.subset_union_left

theorem arrow_iff (a) : a ∈ arrows y F ↔ a.1 ∈ F ∨ (physical y a).1 ∈ F := by
  simp only [arrows,Finset.mem_union,Finset.mem_product,Finset.mem_image,
    Finset.mem_univ,and_true]
  refine or_congr_right ⟨?_,?_⟩
  · rintro ⟨b,hb,rfl⟩
    rwa [Equiv.apply_symm_apply]
  · exact fun h => ⟨_,h,Equiv.symm_apply_apply _ _⟩

theorem endpoints {a} (ha : a ∈ arrows y F) :
    a.1 ∈ vertices y F ∧ (physical y a).1 ∈ vertices y F := by
  exact ⟨Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl
    (Finset.mem_image.mpr ⟨_,ha,rfl⟩)))),
    Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr
      (Finset.mem_image.mpr ⟨_,ha,rfl⟩))))⟩

def edge (g : Γ n) (i : Alphabet n) : Prop :=
  ∃ a ∈ arrows y F, a.1 = g ∧ (y.val a.1 a.2).1 = i

def active (g : Γ n) (i : Alphabet n) : Prop :=
  (g ∈ F ∧ g * step n i ∈ F) ∨ edge y F g i ∨ edge y F (g * step n i) i

theorem back (g : Γ n) (i : Alphabet n) : g * step n i * step n i = g := by
  rw [mul_assoc,step_mul_self,mul_one]

theorem rev {g i} (h : active y F g i) : active y F (g * step n i) i := by
  unfold active
  rw [back]
  exact h.imp And.symm Or.symm

theorem origin {g i} (h : active y F g i) : g ∈ vertices y F := by
  rcases h with h|⟨a,ha,rfl,_⟩|⟨a,ha,he,hi⟩
  · exact subset_vertices y F h.1
  · exact (endpoints y F ha).1
  · have hh : (physical y a).1 = g := by
      rw [physical_apply]
      change a.1 * step n (y.val a.1 a.2).1 = g
      rw [hi,he,back]
    exact hh ▸ (endpoints y F ha).2

theorem forward {g i} (h : active y F g i) : g * step n i ∈ vertices y F :=
  origin y F (rev y F h)

theorem incident {g i} (h : active y F g i) (hg : g ∉ F) :
    ∃ a ∈ arrows y F, (a.1 = g ∨ (physical y a).1 = g) ∧ (y.val a.1 a.2).1 = i := by
  rcases h with h|⟨a,ha,he,hi⟩|⟨a,ha,he,hi⟩
  · exact (hg h.1).elim
  · exact ⟨a,ha,.inl he,hi⟩
  · refine ⟨a,ha,.inr ?_,hi⟩
    change a.1 * step n (y.val a.1 a.2).1 = g
    rw [hi,he,back]

end Local
end Paper7.Patch
