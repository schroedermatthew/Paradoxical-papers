import Paper7.PatchTheorem
import Paper7.TreeSharp

/-! # Paper 7, §13.1. Dense but meagre image on a clopen set -/

open Set Function Filter
open Paper7.Arrays.Example (Γ T)
namespace Paper7.Barrier
variable {G Y : Type} [Group G] [Countable G] [MulAction G Y] [TopologicalSpace Y]
  [ContinuousConstSMul G Y] [MeasurableSpace Y] [BorelSpace Y] [MeasurableEq Y]
  [ZeroDimensionalSpace Y] [BaireSpace Y] [Nonempty Y]

theorem dense_meagre (f : Y → Y) (hf : Measurable f) (S : Finset G)
    (step : ∀ x, ∃ g ∈ S, g • x = f x) (hit : ∀ x, ∃ g : G, g • x ∉ range f)
    (hd : DenseRange f) :
    ∃ C : Set Y, IsClopen C ∧ C.Nonempty ∧ IsMeagre (C ∩ range f) ∧
      C ⊆ closure (C ∩ range f) := by
  obtain ⟨U,hu,he⟩ := (omitted_measurable S step hf).residualEq_isOpen
  have hh : U.Nonempty := by
    by_contra h
    apply complete_nonmeagre (D := (range f)ᶜ) hit
    rw [IsMeagre]
    filter_upwards [he.mem_iff] with x hx
    exact fun e => h ⟨x,hx.mp e⟩
  obtain ⟨x,hx⟩ := hh
  obtain ⟨V,hv,hx,sub⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp (hu.mem_nhds hx)
  have h : IsClopen V := hv
  refine ⟨V,h,⟨x,hx⟩,?_,?_⟩
  · rw [IsMeagre]
    filter_upwards [he.mem_iff] with y hy
    exact fun e => hy.mpr (sub e.1) e.2
  · intro y hy
    rw [inter_comm,mem_closure_iff_frequently]
    exact (mem_closure_iff_frequently.mp (hd y)).and_eventually (h.2.mem_nhds hy)

end Paper7.Barrier

namespace Paper7.TreeGame
variable {n : ℕ}

theorem category_tree (hn : 2 ≤ n) (f : X n → X n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (step : ∀ x, ∃ g ∈ S, g • x = f x)
    (hit : ∀ x, ∃ g : Γ n, g • x ∉ range f) :
    ∃ C : Set (X n), IsClopen C ∧ C.Nonempty ∧ IsMeagre (C ∩ range f) ∧
      C ⊆ closure (C ∩ range f) := by
  let : NeZero n := ⟨by omega⟩
  let : Countable (Γ n) := Arrays.Example.countable n
  exact Barrier.dense_meagre f hf S step hit (dense_image_of_moves hn f hf hi S step)

theorem category_array (hn : 2 ≤ n) (f : T n → T n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (step : ∀ x, ∃ g ∈ S, g • x = f x)
    (hit : ∀ x, ∃ g : Γ n, g • x ∉ range f) :
    ∃ C : Set (T n), IsClopen C ∧ C.Nonempty ∧ IsMeagre (C ∩ range f) ∧
      C ⊆ closure (C ∩ range f) := by
  let : Nonempty (T n) := Arrays.Example.nonempty n (by omega)
  let : Countable (Γ n) := Arrays.Example.countable n
  exact Barrier.dense_meagre f hf S step hit (Patch.array_dense_image hn f hf hi S step)

end Paper7.TreeGame
