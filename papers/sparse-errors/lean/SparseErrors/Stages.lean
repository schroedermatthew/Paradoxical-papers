import SparseErrors.Transfers
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-! Sections 1.2 and 3. Transfer estimates descend from the finite stages
    to their union, by keeping only the rows that still miss a move. -/

namespace SparseErrors
open scoped Classical Pointwise
open Filter
variable {G X : Type*} [Group G] [MulAction G X]

/-- The set U in Section 1, using the action on the left. -/
def errors (F : X → X → Prop) (T : Finset G) : Set X :=
  {x | ∃ g ∈ T, ¬ F x (g • x)}

theorem errors_mono {F H : X → X → Prop} {T S : Finset G}
    (hF : ∀ x y, F x y → H x y) (hT : T ⊆ S) : errors H T ⊆ errors F S := by
  rintro x ⟨g, hg, h⟩
  exact ⟨g, hT hg, fun h' => h (hF _ _ h')⟩

/-- Erase all rows whose sources are outside D. -/
noncomputable def keep (D : Set X) (m : X → X → ℝ) (x y : X) : ℝ :=
  if x ∈ D then m x y else 0

/-- Row restriction also permits a weaker incoming bound. -/
theorem IsTransfer.restrict {L : Finset G} {C A : Set X} {n : ℕ} {m : X → X → ℝ}
    (t : IsTransfer L C A n m) {D : Set X} (hs : D ⊆ C) {h : ℕ}
    (hh : 0 < h) (hn : h ≤ n) : IsTransfer L D A h (keep D m) := by
  refine ⟨hh, hs.trans t.subset, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases hx : x ∈ D <;> simp [keep, hx, t.nonneg]
  · intro x y hxy
    by_cases hx : x ∈ D
    · exact ⟨hx, (t.support x y (by simpa [keep, hx] using hxy)).2⟩
    · simp [keep, hx] at hxy
  · intro x
    by_cases hx : x ∈ D
    · simp [keep, hx, t.row, hs hx]
    · simp [keep, hx]
  · intro y
    refine le_trans (Finset.sum_le_sum ?_) ((t.col y).trans ?_)
    · intro x _
      by_cases hx : x ∈ D <;> simp [keep, hx, t.nonneg]
    · exact div_le_div_of_nonneg_left (by split <;> simp)
        (Nat.cast_pos.mpr hh) (Nat.cast_le.mpr hn)

omit [Group G] in
/-- A fixed finite test is eventually covered by an increasing exhaustion. -/
theorem eventually_covers (T : ℕ → Finset G) (inc : Monotone T)
    (exh : ∀ g, ∃ n, g ∈ T n) (S : Finset G) :
    ∀ᶠ n in atTop, S ⊆ T n := by
  change ∀ᶠ n in atTop, ∀ ⦃g⦄, g ∈ S → g ∈ T n
  refine (S.eventually_all (p := fun g n => g ∈ T n)).mpr ?_
  intro g _
  obtain ⟨n, hn⟩ := exh g
  exact (eventually_ge_atTop n).mono fun _ hn' => inc hn' hn

/-- The final relation of Section 1.2. -/
def unionRel (R : ℕ → X → X → Prop) (x y : X) : Prop := ∃ n, R n x y

/-- Section 1.2, the transfer and expansion conclusions of Theorem A from
    the pointwise version of (4), simultaneously for all listed sets. -/
theorem expansion_of_stages (R : ℕ → X → X → Prop) (A : ℕ → Set X)
    (T L : ℕ → Finset G) (inc : Monotone T) (exh : ∀ g, ∃ n, g ∈ T n)
    (stages : ∀ n, 0 < n → ∀ i, i ≤ n → ∃ m,
      IsTransfer (L n) (A i ∩ errors (R n) (T n)) (A i) n m)
    (i : ℕ) (S : Finset G) (h : ℕ) (hh : 0 < h) :
    ∃ n m, i ≤ n ∧ h ≤ n ∧ S ⊆ T n ∧
      IsTransfer (L n) (A i ∩ errors (unionRel R) S) (A i) h m ∧
      ∀ Y : Finset X, ↑Y ⊆ A i ∩ errors (unionRel R) S →
        h * Y.card ≤ ((L n • Y).filter (· ∈ A i)).card := by
  obtain ⟨n, hs, hi, hn⟩ := ((eventually_covers T inc exh S).and
    ((eventually_ge_atTop i).and (eventually_ge_atTop h))).exists
  obtain ⟨m, hm⟩ := stages n (hh.trans_le hn) i hi
  have sub : A i ∩ errors (unionRel R) S ⊆ A i ∩ errors (R n) (T n) :=
    Set.inter_subset_inter_right _ (errors_mono (fun _ _ hxy => ⟨n, hxy⟩) hs)
  have ht := hm.restrict sub hh hn
  exact ⟨n, _, hi, hn, hs, ht, ht.expansion⟩

end SparseErrors
