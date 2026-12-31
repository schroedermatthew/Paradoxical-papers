import Mathlib.Topology.Baire.LocallyCompactRegular
import Paper7.TreeSelector
import Paper7.BarrierRegular

/-! # Paper 7, Theorem B(b) and the regularity consequences of §11 on X -/

open Paper7.Pairing Paper7.Threshold Set Function Filter Topology
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame
variable {n : ℕ}

def Graph (n : ℕ) : SimpleGraph (X n) := orbitGraph (generator (n := n))

/-- Sharpness for the actual orbit graph, all radii in the clopen assertion. -/
theorem theoremB_b (n : ℕ) (hn : 2 ≤ n) :
    (∃ f : X n → X n, Measurable f ∧ Involutive f ∧
      ∀ x, (square (Graph n)).Adj x (f x)) ∧
    (¬ ∃ f : X n → X n, Measurable f ∧ Involutive f ∧
      ∀ x, (Graph n).Adj x (f x)) ∧
    (¬ ∃ w : X n → Γ n, IsLocallyConstant w ∧ Involutive (fun x => w x • x) ∧
      ∀ x, w x • x ≠ x) := by
  let : NeZero n := ⟨by omega⟩
  have no : ¬ Flow.HasProbability (Γ n) (X n) :=
    probability_criterion.mpr ⟨n,(tree_upper n).packs⟩
  obtain ⟨w,_,hm,hi,ha,_⟩ := theoremB_a generator as_word no
  refine ⟨⟨_,hm,hi,ha⟩,?_,?_⟩
  · rintro ⟨f,hf,hj,h⟩
    apply no_neighbor hn f hf hj (fun x => (h x).1.symm)
    intro x
    obtain ⟨c,hc⟩ := (h x).2
    refine ⟨c,?_⟩
    simp only [generator_turn] at hc
    exact hc.elim id fun e => (congrArg (turn c) e).symm.trans (invol c _)
  · rintro ⟨l,hl,hj,hf⟩
    exact no_clopen hn l hl hj hf

/-- §11. Every finite Borel compression on X omits a set which is not
Fσ and is discontinuous throughout a nonempty open set. -/
theorem compression_regularity (hn : 2 ≤ n) (f : X n → X n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (step : ∀ x, ∃ g ∈ S, g • x = f x)
    (hit : ∀ x, ∃ g : Γ n, g • x ∉ range f) :
    DenseRange f ∧ (∀ K : ℕ → Set (X n), (∀ i, IsClosed (K i)) → (range f)ᶜ ≠ ⋃ i, K i) ∧
    (∃ U : Set (X n), IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, ¬ContinuousAt f x) ∧
    (¬ ∃ v : ℕ → X n → X n, (∀ i, Continuous (v i)) ∧
      ∀ x, Tendsto (fun i => v i x) atTop (𝓝 (f x))) := by
  let : NeZero n := ⟨by omega⟩
  let : Countable (Γ n) := Arrays.Example.countable n
  have d := dense_image_of_moves hn f hf hi S step
  refine ⟨d,Barrier.omitted_not_Fsigma d hit,Barrier.discontinuous_open S step d hit,?_⟩
  rintro ⟨v,hv,e⟩
  exact Barrier.not_baire_one S step d hit v hv e

end Paper7.TreeGame
