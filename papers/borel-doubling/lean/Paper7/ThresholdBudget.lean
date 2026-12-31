import Paper7.ThresholdMinimal

/-! # Paper 7, §§7.2–7.4. Charging the positive levels

Only finitely many levels can have nonzero scores. The cost estimate uses
the exact dyadic allowance from §5.3, with all denominators cleared.
-/

noncomputable section
namespace Paper7.Threshold

/-- The finite geometric bound with the last unspent fraction kept in
the inductive statement. The cost of a departure can be negative. -/
theorem dyadic_cost {D W : ℤ} (hW : 0 ≤ W) (m : ℕ) (c : ℕ → ℤ)
    (h : ∀ j < m, D * 2^(j+1) * c j ≤ W) :
    D * (∑ j ∈ Finset.range m, c j) ≤ W := by
  have step : (2:ℤ)^m * (D * (∑ j ∈ Finset.range m, c j)) ≤ (2^m - 1)*W := by
    induction m with
    | zero => simp
    | succ m ih =>
      have last := h m (by omega)
      specialize ih (fun j hj => h j (by omega))
      rw [Finset.sum_range_succ, pow_succ]
      rw [pow_succ] at last
      linarith only [ih, last]
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℤ)^m by positivity)
  linarith only [step, hW]

namespace Levels

variable {n k R : ℕ} (L : Levels n)

/-- The costs on a target patch before summing the positive levels. N counts
the vertices, S is the sum of the older mᵢDᵢ, and c l is the total charged at
positive level l+1 across the patch. Unused levels carry zero charge. -/
def PatchCosts (k : ℕ) (t : ℤ) : Prop :=
  ∀ j, ∃ (N : ℕ) (S : ℤ), L.T j = (n:ℤ) + 3 + 2*N + N*S ∧
    ∀ i : Fin (L.d j), ∃ r : Fin (L.d j), i ≠ r ∧
      ∀ I : Finset (Fin (L.d j)), r ∉ I → ∃ (m : ℕ) (c : ℕ → ℤ),
        (∀ l < m, L.E l * c l ≤ (N:ℤ) * L.W k (t-1)) ∧
        (∑ a ∈ I, (L.upper j t a).v) ≤
          (k:ℤ)*N + ((∑ l ∈ Finset.range m, c l) + N*S*L.W k (t-1))

theorem target_of_costs (hn : 0 < n) (eps : ∀ j, L.E j = 4*(n:ℤ) * 2^(j+1))
    {t : ℤ} (hW : (k:ℤ) ≤ L.W k (t-1)) (patch : L.PatchCosts k t) :
    L.TargetTests k t := by
  intro j i
  obtain ⟨N,S,hT,h⟩ := patch j
  obtain ⟨r,hr,hcost⟩ := h i
  refine ⟨r,hr,fun I hi => ?_⟩
  obtain ⟨m,c,hc,ha⟩ := hcost I hi
  simp only [eps] at hc
  have h₀ : 0 ≤ L.W k (t-1) := by omega
  have hd := dyadic_cost (mul_nonneg (Int.natCast_nonneg N) h₀) m c hc
  rw [hT]
  apply patch_budget (Int.natCast_nonneg n) (Int.natCast_nonneg N)
    (show 1 ≤ 4*(n:ℤ) by omega) (Int.natCast_nonneg k) hW ha
  linarith only [hd]

/-- Uncharged singleton inequality (8) on the base and arbitrary choices of
one positive departure per level. If a positive departure is already in z,
skip its level in the remaining sum. -/
def RawTest (k R : ℕ) (t : ℤ) (a b : ℕ) (reserved : Finset (Palette n)) (z : ℤ)
    (skip : Option ℕ) : Prop :=
  ∀ I O : Finset (Palette n), I.card = a → O.card = b → Disjoint I O →
    Disjoint reserved I → Disjoint reserved O →
    ∀ g : (j : ℕ) → Fin (L.d j), ∃ m : ℕ,
      (∑ i ∈ I, L.V t i) - (∑ i ∈ O, (L.base (t-1) i).w) + z -
        (∑ j ∈ Finset.range m, if skip = some j then 0 else (L.upper j t (g j)).w) ≤
        cutoff k R t

structure RawSingles (k R : ℕ) (t : ℤ) : Prop where
  plain : L.RawTest k R t n (n+1) ∅ 0 none
  incoming : ∀ i, L.RawTest k R t (n-1) (n+1) {i} (L.base t i).v none
  outgoing : ∀ i, L.RawTest k R t n n {i} (-(L.base (t-1) i).w) none
  higher : ∀ j i, L.RawTest k R t n (n+1) ∅ (-(L.upper j t i).w) (some j)

/-- Charge the positive departures against the dyadic budget. -/
theorem charge (eps : ∀ j, L.E j = 4*(n:ℤ) * 2^(j+1))
    {t z : ℤ} (hW : 0 ≤ L.W k (t-1)) (cheap : L.Cheap k t)
    {a b : ℕ} {r : Finset (Palette n)} {skip : Option ℕ}
    (raw : L.RawTest k R t a b r z skip) : L.Test k R t a b r z := by
  intro I O hi ho hd hri hro
  have available (j : ℕ) : ∃ i, L.E j * (L.upper j t i).w ≤ L.W k (t-1) := by
    obtain ⟨i,h⟩ := Finset.card_pos.mp (lt_of_lt_of_le (show 0 < 2 by omega) (cheap j))
    exact ⟨i, (mul_le_mul_of_nonneg_left (L.upper j t i).w_le_v (L.hE j).le).trans
      (Finset.mem_filter.mp h).2⟩
  choose g hg using available
  obtain ⟨m,hem⟩ := raw I O hi ho hd hri hro g
  let c := fun j => if skip = some j then (0:ℤ) else (L.upper j t (g j)).w
  have hc : ∀ j < m, 4*(n:ℤ) * 2^(j+1) * c j ≤ L.W k (t-1) := by
    intro j _
    rw [← eps j]
    unfold c
    split
    · simpa using hW
    · exact hg j
  apply le_trans _ (dyadic_cost hW m c hc)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold c
  linarith only [hem]

/-- The signed threshold contradiction before summing the level costs. -/
theorem signed_obstruction (hk : k < n) (hk' : 0 < k)
    (eps : ∀ j, L.E j = 4*(n:ℤ) * 2^(j+1))
    (low : ∀ t < -(R:ℤ), L.ZeroAt t)
    (high : ∀ i, L.V ((R:ℤ)+1) i = L.V R i)
    (patch : ∀ t, -(R:ℤ) ≤ t → (∀ s < t, L.Good k s) → L.PatchCosts k t)
    (raw : ∀ t, -(R:ℤ) ≤ t → L.RawSingles k R t) : False := by
  apply L.minimal_obstruction hk hk' low high
  · intro t ht ih
    have prev := (ih (t-1) (by omega)).nonpos
    exact L.target_of_costs (by omega) eps (by unfold W; omega) (patch t ht ih)
  · intro t ht hw hc
    have single := raw t ht
    exact ⟨L.charge eps hw hc single.plain, fun i => L.charge eps hw hc (single.incoming i),
      fun i => L.charge eps hw hc (single.outgoing i),
      fun j i => L.charge eps hw hc (single.higher j i)⟩

end Levels
end Paper7.Threshold
