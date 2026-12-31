import Paper5.ColorCut

/-!
# Both residual capacity estimates in (36)

The cut in §14.2 need not be closed under free steps. Its edges away
from the holes contribute exactly C after adding their unused capacity.
For the reverse inequality apply the same estimate to -f and -k.
-/

noncomputable section
namespace Paper5.Cayley

open scoped Classical

variable {Γ : Type*} [Group Γ]

/-- The printed c(U). The reverse capacity c'(U) uses -f in place of f. -/
def residualCapacity (S : Finset Γ) (C : ℤ) (P : Set Γ) (f : Γ → Γ → ℤ) (U : Finset Γ) : ℤ :=
  ∑ e ∈ arcs S U (U : Set Γ)ᶜ, if e.1 * e.2 ∈ P then 0 else C - f e.1 e.2

variable {S : Finset Γ} {C k : ℤ} {P : Set Γ} {f : Γ → Γ → ℤ} {U : Finset Γ}

/-- The first half of (36), allowing either sign of the target divergence. -/
theorem outward_estimate (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hf : Valid S C f)
    {l : ℝ} (hg : Good S (C : ℝ) l P) (hl : (k : ℝ) < l)
    (hne : U.Nonempty) (hu : ∀ x ∈ U, x ∉ P) :
    ∑ x ∈ U, defect S k f x < residualCapacity S C P f U := by
  let B := arcs S U (U : Set Γ)ᶜ
  have hfilter : B.filter (fun e => e.1 * e.2 ∈ P) = arcs S U P := by
    ext ⟨x, s⟩
    simp only [B, Finset.mem_filter, mem_arcs, Set.mem_compl_iff, Finset.mem_coe]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => hu _ h' h.2⟩, h.2⟩⟩
  have lower : spareBoundary S (C : ℝ) U P ≤
      ((∑ x ∈ U, divAt S f x) + residualCapacity S C P f U : ℤ) := by
    rw [sum_div hsym hf, residualCapacity, ← Finset.sum_add_distrib, Int.cast_sum]
    calc
      _ = ∑ e ∈ B, ((C : ℝ) - (if e.1 * e.2 ∈ P then 2 * (C : ℝ) else 0)) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hfilter, Finset.sum_const,
          Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, spareBoundary, boundary, edges, edges]
        unfold B
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        rintro ⟨x, s⟩ he
        have lb := (abs_le.mp (hf x s ((mem_arcs _ _ _ _ _).mp he).1.2).1).1
        by_cases h : x * s ∈ P
        · simp only [h, ite_true, add_zero]
          have hh : -(C : ℝ) ≤ f x s := by exact_mod_cast lb
          linarith
        · simp only [h, ite_false, sub_zero, add_sub_cancel, le_refl]
  have bound := (mul_lt_mul_of_pos_right hl
    (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))).trans_le ((hg U hu).trans lower)
  simp only [defect, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [sub_lt_iff_lt_add, mul_comm, add_comm]
  exact_mod_cast bound

/-- Both inequalities in (36), for every nonempty finite exterior set. -/
theorem boundary_estimate (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hf : Valid S C f)
    {l : ℝ} (hg : Good S (C : ℝ) l P) (hl : (k : ℝ) < l) (hk : 0 ≤ k)
    (hne : U.Nonempty) (hu : ∀ x ∈ U, x ∉ P) :
    (∑ x ∈ U, defect S k f x) < residualCapacity S C P f U ∧
    -(∑ x ∈ U, defect S k f x) < residualCapacity S C P (-f) U := by
  refine ⟨outward_estimate hsym hf hg hl hne hu, ?_⟩
  have hneg : ((-k : ℤ) : ℝ) < l := by
    rw [Int.cast_neg]
    linarith [show (0 : ℝ) ≤ k by exact_mod_cast hk]
  have h := outward_estimate hsym hf.neg hg hneg hne hu
  have he (x : Γ) : defect S (-k) (-f) x = -defect S k f x := by
    simp [defect, divAt, Finset.sum_neg_distrib, sub_eq_neg_add, add_comm]
  simpa only [he, Finset.sum_neg_distrib] using h

/-- No outward free edge means zero unused capacity. -/
theorem residualCapacity_zero (hf : Valid S C f) (hu : ∀ x ∈ U, x ∉ P)
    (hout : ∀ x ∈ U, ∀ y, FreeStep S C P f x y → y ∈ U) :
    residualCapacity S C P f U = 0 := by
  apply Finset.sum_eq_zero
  rintro ⟨x, s⟩ he
  obtain ⟨⟨hx,hs⟩,hn⟩ := (mem_arcs _ _ _ _ _).mp he
  split
  · rfl
  next hp =>
    have lo : C ≤ f x s := le_of_not_gt fun hlt =>
      hn (hout x hx _ ⟨hu x hx, hp, s, hs, rfl, hlt⟩)
    exact sub_eq_zero.mpr (le_antisymm lo (abs_le.mp (hf x s hs).1).2)

/-- Specializing (36) recovers the two closed-cut tests used for reachability. -/
theorem closed_cuts_of_estimate (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hf : Valid S C f)
    {l : ℝ} (hg : Good S (C : ℝ) l P) (hl : (k : ℝ) < l) (hk : 0 ≤ k)
    (hne : U.Nonempty) (hu : ∀ x ∈ U, x ∉ P) :
    ((∀ x ∈ U, ∀ y, FreeStep S C P f x y → y ∈ U) → ∑ x ∈ U, defect S k f x < 0) ∧
    ((∀ x ∈ U, ∀ y, FreeStep S C P f y x → y ∈ U) → 0 < ∑ x ∈ U, defect S k f x) := by
  obtain ⟨outward,inward⟩ := boundary_estimate hsym hf hg hl hk hne hu
  constructor
  · intro hout
    rwa [residualCapacity_zero hf hu hout] at outward
  · intro hin
    have zero := residualCapacity_zero hf.neg hu (fun x hx y h => hin x hx y (neg_step hsym hf h))
    rwa [zero, neg_lt_zero] at inward

/-- The outward closed-cut consequence holds for targets of either sign. -/
theorem closed_cut (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hf : Valid S C f)
    {l : ℝ} (hg : Good S (C : ℝ) l P) (hl : (k : ℝ) < l)
    {U : Finset Γ} (hne : U.Nonempty) (hu : ∀ x ∈ U, x ∉ P)
    (hout : ∀ x ∈ U, ∀ y, FreeStep S C P f x y → y ∈ U) :
    ∑ x ∈ U, defect S k f x < 0 := by
  simpa only [residualCapacity_zero hf hu hout] using outward_estimate hsym hf hg hl hne hu

/-- A finite set outside the holes with no inward free step has
strictly positive total defect. -/
theorem closed_reverse (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hf : Valid S C f)
    {l : ℝ} (hg : Good S (C : ℝ) l P) (hl : (k : ℝ) < l) (hk : 0 ≤ k)
    {U : Finset Γ} (hne : U.Nonempty) (hu : ∀ x ∈ U, x ∉ P)
    (hin : ∀ x ∈ U, ∀ y, FreeStep S C P f y x → y ∈ U) :
    0 < ∑ x ∈ U, defect S k f x := by
  exact (closed_cuts_of_estimate hsym hf hg hl hk hne hu).2 hin

end Paper5.Cayley
