import SparseErrors.Main

/-! # §2. Measurable finite-rational functions and sums without repeated sites -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Accounting

structure Good {X : Type} [MeasurableSpace X] (f : X → ℝ) : Prop where
  meas : Measurable f
  finite : ∃ Q : Finset ℚ, ∀ x, ∃ q ∈ Q, f x = (q : ℝ)

namespace Good
variable {f g : X → ℝ}

theorem const (q : ℚ) : Good (fun _ : X => (q : ℝ)) :=
  ⟨measurable_const,{q},fun _ => ⟨q,Finset.mem_singleton_self _,rfl⟩⟩

theorem zero : Good (fun _ : X => (0 : ℝ)) := by simpa using const (X := X) 0
theorem one : Good (fun _ : X => (1 : ℝ)) := by simpa using const (X := X) 1

theorem comp {Y : Type} [MeasurableSpace Y] {a : Y → X} (h : Good f) (m : Measurable a) :
    Good (fun y => f (a y)) := by
  obtain ⟨Q,hq⟩ := h.finite
  exact ⟨h.meas.comp m,Q,fun y => hq _⟩

theorem pair (h : Good f) (k : Good g) (a : ℚ → ℚ → ℚ) (b : ℝ → ℝ → ℝ)
    (agree : ∀ u v : ℚ, b u v = (a u v : ℝ)) (m : Measurable fun x => b (f x) (g x)) :
    Good (fun x => b (f x) (g x)) := by
  obtain ⟨Q,hq⟩ := h.finite
  obtain ⟨T,ht⟩ := k.finite
  refine ⟨m,(Q ×ˢ T).image (Function.uncurry a),fun x => ?_⟩
  obtain ⟨q,eq,z⟩ := hq x
  obtain ⟨t,et,w⟩ := ht x
  exact ⟨a q t,Finset.mem_image.mpr ⟨(q,t),Finset.mem_product.mpr ⟨eq,et⟩,rfl⟩,
    by rw [z,w,agree]⟩

theorem add (h : Good f) (k : Good g) : Good fun x => f x + g x :=
  h.pair k (·+·) (·+·) (by simp) (h.meas.add k.meas)
theorem mul (h : Good f) (k : Good g) : Good fun x => f x * g x :=
  h.pair k (·*·) (·*·) (by simp) (h.meas.mul k.meas)
theorem div (h : Good f) (k : Good g) : Good fun x => f x / g x :=
  h.pair k (·/·) (·/·) (by simp) (h.meas.div k.meas)

theorem branch {p : X → Prop} [DecidablePred p] (m : MeasurableSet {x | p x})
    (h : Good f) (k : Good g) : Good (fun x => if p x then f x else g x) := by
  obtain ⟨Q,hq⟩ := h.finite
  obtain ⟨T,ht⟩ := k.finite
  refine ⟨Measurable.ite m h.meas k.meas,Q ∪ T,fun x => ?_⟩
  split
  · obtain ⟨q,eq,z⟩ := hq x
    exact ⟨q,Finset.mem_union_left _ eq,z⟩
  · obtain ⟨q,eq,z⟩ := ht x
    exact ⟨q,Finset.mem_union_right _ eq,z⟩

theorem sum {I : Type} (s : Finset I) (u : I → X → ℝ) (h : ∀ i, Good (u i)) :
    Good (fun x => ∑ i ∈ s, u i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (X := X))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

/-- Apply the first-move rule to suppress stabilizer repetitions when summing. -/
theorem sites [MeasurableEq X] [MeasurableConstSMul G X] {Y : Type} [MeasurableSpace Y]
    {a : Y → X} (ma : Measurable a) (S : Finset G) (f : Y → X → ℝ)
    (hf : ∀ g : G, Good fun y => f y (g • a y)) :
    Good (fun y => ∑ x ∈ S.image (· • a y), f y x) := by
  simp_rw [← sum_first]
  apply sum
  intro i
  exact branch ((measurable_first S i).preimage ma) (hf i) zero
end Good

end Accounting
end SparseErrors
