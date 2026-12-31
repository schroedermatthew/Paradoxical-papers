import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Paper8.TowerDefs

/-! Section 3. Removing the labels by open conditions at the destination.
A tag is one of the p interior grid points of the unit interval. -/

open Finset
noncomputable section
namespace Paper8.Tower

private lemma grid {p : ℕ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 1 / ((p:ℝ)+1) < b) (hab : a+b ≤ 1) :
    ∃ k : Fin p, a * ((p:ℝ)+1) < (k.val:ℝ)+1 ∧
      (k.val:ℝ)+1 < (a+b) * ((p:ℝ)+1) := by
  have h : 1 < b * ((p:ℝ)+1) := (div_lt_iff₀ (by positivity)).mp hb
  have h' : (a+b) * ((p:ℝ)+1) ≤ (p:ℝ)+1 := mul_le_of_le_one_left (by positivity) hab
  have ha' : 0 ≤ a * ((p:ℝ)+1) := by positivity
  have hk : ⌊a * ((p:ℝ)+1)⌋₊ < p := (Nat.floor_lt ha').mpr (by linarith)
  refine ⟨⟨_,hk⟩, Nat.lt_floor_add_one _, ?_⟩
  change (⌊a * ((p:ℝ)+1)⌋₊ : ℝ) + 1 < _
  linarith [Nat.floor_le ha']

variable {X I : Type} [TopologicalSpace X] [Fintype I]

/-- A label heavier than the grid spacing gets at least one tag.
At a fixed point, each tag identifies at most one label. -/
theorem tags (p : ℕ) (w : I → X → ℝ) (hw : ∀ i, Continuous (w i))
    (hn : ∀ i x, 0 ≤ w i x) (hs : ∀ x, ∑ i, w i x ≤ 1) :
    ∃ W : I → Fin p → Set X,
      (∀ i k, IsOpen (W i k)) ∧
      (∀ i x, 1 / ((p:ℝ)+1) < w i x → ∃ k, x ∈ W i k) ∧
      ∀ i j k x, x ∈ W i k → x ∈ W j k → i = j := by
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let P (i : I) := univ.filter (· < i)
  let a (i : I) (x : X) := ∑ j ∈ P i, w j x
  have ha (i) : Continuous (a i) := continuous_finsetSum _ fun j _ => hw j
  have ha' (i x) : 0 ≤ a i x := sum_nonneg fun j _ => hn j x
  have he (i x) : a i x + w i x = ∑ j ∈ insert i (P i), w j x := by
    rw [sum_insert (by simp [P]), add_comm]
  have hb (i x) : a i x + w i x ≤ 1 := by
    rw [he]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hn j x)).trans (hs x)
  have sep (i j) (h : i < j) (x : X) : a i x + w i x ≤ a j x := by
    rw [he]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hn k x)
    intro k hk
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hk with rfl | hk
    · exact h
    · exact ((mem_filter.mp hk).2).trans h
  let W (i : I) (k : Fin p) := {x | a i x * ((p:ℝ)+1) < (k.val:ℝ)+1 ∧
    (k.val:ℝ)+1 < (a i x + w i x) * ((p:ℝ)+1)}
  have disj (i j : I) (h : i < j) (k : Fin p) (x : X)
      (hi : x ∈ W i k) (hj : x ∈ W j k) : False :=
    (hj.1.trans hi.2).not_ge
      (mul_le_mul_of_nonneg_right (sep i j h x) (show 0 ≤ (p:ℝ)+1 by positivity))
  refine ⟨W, ?_, fun i x h => grid (ha' i x) h (hb i x), ?_⟩
  · intro i k
    have hd : Continuous (fun _ : X => (p:ℝ)+1) := continuous_const
    have hk : Continuous (fun _ : X => (k.val:ℝ)+1) := continuous_const
    exact (isOpen_lt ((ha i).mul hd) hk).inter
      (isOpen_lt hk (((ha i).add (hw i)).mul hd))
  · intro i j k x hi hj
    exact le_antisymm (le_of_not_gt fun h => disj j i h k x hj hi)
      (le_of_not_gt fun h => disj i j h k x hi hj)

end Paper8.Tower
