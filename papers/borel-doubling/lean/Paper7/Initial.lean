import Paper7.Compression

/-! # Paper 7, §10.2. Initial points and the weaker omission test -/

open Filter Set Function
namespace Paper7.Lists

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] {S : Finset G}
    {b : ∀ k, Block (Allowed (X := X) S) k} {f : X → X}

/-- All possible predecessors lie in a single finite set. Even without
a bound on positions, initial-point status eventually agrees with omission. -/
theorem first_iff (h : ∀ x, ∀ᶠ k in atTop, (b k).pos x + 1 < k+2 ∧ (b k).next x = f x)
    (x : X) : ∀ᶠ k in atTop, (b k).pos x = 0 ↔ x ∉ range f := by
  have hall : ∀ᶠ k in atTop, ∀ g : S, (b k).next (g.val⁻¹ • x) = f (g.val⁻¹ • x) :=
    eventually_all.mpr fun g => (h (g.val⁻¹ • x)).mono fun _ hk => hk.2
  by_cases hx : x ∈ range f
  · obtain ⟨y,rfl⟩ := hx
    filter_upwards [h y] with k hk
    have he := (b k).rise y hk.1
    rw [hk.2] at he
    simp [he]
  · filter_upwards [hall] with k hk
    refine iff_of_true ?_ hx
    by_contra hpos
    obtain ⟨y,hy,rfl⟩ := (b k).prev x hpos
    obtain ⟨g,hg,he⟩ := (b k).step y hy
    have hu : (b k).next y = f y := by
      have hh := hk ⟨g,hg⟩
      simpa only [← he,inv_smul_smul] using hh
    exact hx ⟨y,hu.symm⟩

/-- A point first infinitely often in each orbit suffices for compression.
This statement uses the fixed-length lists, with no bound on their positions. -/
theorem frequent_compression [MeasurableEq X]
    (hg : ∀ g : G, Measurable (fun x : X => g • x)) (hs : Stable b)
    (hf : ∀ x : X, ∃ g : G, ∃ᶠ k in atTop, (b k).pos (g • x) = 0) :
    ∃ w : X → G, (range w).Finite ∧ (∀ g, MeasurableSet {x | w x = g}) ∧
      (∀ x, w x ∈ S) ∧ Injective (fun x => w x • x) ∧
      ∀ x, ∃ g : G, g • x ∉ range (fun y => w y • y) := by
  obtain ⟨f,hm,hi,step,he⟩ := hs.limit
  obtain ⟨w,hw,hb,ha,hv⟩ := first_move hg hm step
  refine ⟨w,hw,hb,ha,?_⟩
  rw [show (fun x => w x • x) = f from funext hv]
  refine ⟨hi, fun x => ?_⟩
  obtain ⟨g,hg⟩ := hf x
  obtain ⟨k,hk,hk'⟩ := (hg.and_eventually (first_iff he (g • x))).exists
  exact ⟨g,hk'.mp hk⟩

end Paper7.Lists
