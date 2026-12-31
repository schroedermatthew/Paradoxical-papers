import Paper5.ShapePlacement

/-! # Preserving the witnesses and buffers under extension of the shape list -/

namespace Paper5.Reduction.Shapes
open Finset

variable {G : Type} [Group G] {S : Finset G} {k : ℕ} {H : ℤ}
  {D : Proper S} {J K : ℕ → Shape G} {F L : ℕ → Space S k H} {n : ℕ}

theorem admissible_transfer (e : ∀ i < n, K i = J i) (e' : ∀ i < n, L i = F i)
    {m : ℕ} (hle : m ≤ n) {z : Space S k H × Marks G}
    (h : admissible D J F m z) : admissible D K L m z := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    rw [e _ (hi.trans_le hle)]
    exact h.1.nested i hi
  · intro i j hij hj a ha b hb ne
    simpa only [hole,e i (hij.trans_lt (hj.trans_le hle)),e j (hj.trans_le hle)]
      using h.1.far _ _ hij hj _ ha _ hb ne
  · intro i hi
    rw [e _ (hi.trans_le hle)]
    exact h.1.cover i hi
  · intro i hi
    rw [e _ (hi.trans_le hle),e' _ (hi.trans_le hle)]
    exact h.2 i hi

theorem History.succ (hh : History D J F n)
    (e : ∀ i < n, K i = J i) (e' : ∀ i < n, L i = F i)
    {B : Finset G} {Λ : Finset (Mark G)} {f : Space S k H} {m : Marks G}
    (hB : (K n).B = B) (hΛ : (K n).inner = Λ) (hf : L n = f)
    (cov : Covered D J n B Λ) (hm : admissible D J F n (f,m))
    (hw : ∀ g i, (g,i) ∈ Λ → g ∈ markedAt m i) :
    History D K L (n+1) := by
  constructor
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · rw [e i lt]
      exact (hh.covers _ lt).transfer e lt.le
    · rw [hB,hΛ]
      exact cov.transfer e le_rfl
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · obtain ⟨p,hp,w⟩ := hh.witness i lt
      rw [e i lt,e' i lt]
      exact ⟨p,admissible_transfer e e' lt.le hp,w⟩
    · rw [hΛ,hf]
      exact ⟨m,admissible_transfer e e' le_rfl hm,hw⟩

omit [Group G] in
theorem loss_succ (e : ∀ i < n, K i = J i) {δ} (hδ : (K n).δ = δ) :
    loss K (n+1) = loss J n + δ := by
  rw [loss,sum_range_succ,hδ]
  exact congrArg (· + δ) (sum_congr rfl fun i hi => congrArg Shape.δ (e i (mem_range.mp hi)))

end Paper5.Reduction.Shapes
