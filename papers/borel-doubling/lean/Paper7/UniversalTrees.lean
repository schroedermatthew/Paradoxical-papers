import Paper7.RadiusComparison
import Paper7.AutoRelative
import Paper7.BarrierTheorem
import Paper7.BarrierVolume

/-! # Paper 7, Theorem C. Universal compression tests and radii -/

noncomputable section
open Set Function Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ T)
namespace Paper7.TreeGame
variable {n : ℕ}

theorem within_iff (n : ℕ) (Y : Type) [MulAction (Γ n) Y] [MeasurableSpace Y]
    [MeasurableEq Y] (hg : ∀ g : Γ n, Measurable (fun y : Y => g • y)) :
    Auto.FiniteCompression (Γ n) Y ↔ ∃ (d : ℕ) (f : Y → Y), Within n d f := by
  constructor
  · rintro ⟨w,hf,hm,hi,ho⟩
    let := Arrays.Example.countable n
    choose p hp using (as_word (n := n))
    refine ⟨hf.toFinset.sup (fun g => (p g).length),fun y => w y • y,
      Ordering.measurable_switch (a := w) hm (fun g y => g • y) hg,hi,ho,fun y => ?_⟩
    exact ⟨p (w y),Finset.le_sup (f := fun g => (p g).length)
      (hf.mem_toFinset.mpr (mem_range_self _)),by rw [hp]⟩
  · rintro ⟨d,f,h⟩
    obtain ⟨w,hf,hm,_,e⟩ := Lists.first_move hg h.1 (S := products n d) h.moves
    refine ⟨w,hf,hm,?_⟩
    rw [show (fun x => w x • x) = f from funext e]
    exact ⟨h.2.1,h.2.2.1⟩

theorem compression_equiv [NeZero n] :
    Auto.FiniteCompression (Γ n) (X n) ↔ Auto.FiniteCompression (Γ n) (T n) := by
  let := Arrays.Example.countable n
  rw [within_iff n (X n) (fun g => (continuous_const_smul g).measurable),
    within_iff n (T n) (fun g => (continuous_const_smul g).measurable)]
  constructor
  · rintro ⟨d,f,h⟩
    exact ⟨2*d,double_radius h⟩
  · rintro ⟨d,f,h⟩
    obtain ⟨F,b,_⟩ := restrict_compression h
    exact ⟨d,F,b⟩

open Paper7.Barrier

theorem distance_both [NeZero n] (hn : 2 ≤ n) (build : StationaryInteriors n) (d : ℕ) :
    (∀ (F : X n → X n) (a : Within n d F), ∃ K, Tracks (move n) a.complete.dist K) ∧
    (∀ (F : T n → T n) (a : Within n d F), ∃ K, Tracks (move n) a.complete.dist K) := by
  have root (F : X n → X n) (a : Within n d F) :
      ∃ K, Tracks (move n) a.complete.dist K := by
    have eq : (move n : Palette n → X n → X n) = turn :=
      funext fun i => funext fun x => generator_turn i x
    have h := a.complete
    revert h
    suffices ∀ b : Complete (move n) (range F)ᶜ, ∃ K, Tracks (move n) b.dist K from
      fun b => this b
    rw [eq]
    intro b
    obtain ⟨K,_,hK,_⟩ := distance_and_records hn build F a.1 a.2.1 _ a.moves b
    exact ⟨K,hK⟩
  exact ⟨root,fun _ a => array_transfer a root⟩

end Paper7.TreeGame

namespace Paper7.Auto
/-- Theorem C. These are two equivalent questions, with no assumption
of the existence of a compression on either family of test spaces. -/
theorem universal_iff_trees : UniversalCompression ↔ TreeTest := by
  rw [universal_iff_arrays]
  refine ⟨ArrayTest.trees,fun h n hn => ?_⟩
  let : NeZero n := ⟨by omega⟩
  exact TreeGame.compression_equiv.mp (h n hn)
end Paper7.Auto
