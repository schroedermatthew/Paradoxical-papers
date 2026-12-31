import Mathlib.Basic.Countable.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Paper 11: the marks (Sections 3.2 and 6.1)

The marks are the integers and a point at infinity, with the topology of the one-point compactification. Two marks at one vertex are related by
`Near h`: they are both infinite, or they are different integers with distance at most `h`. This relation is closed. For `h + 1` slots it says that the
marks are all infinite or the members of one block `{k, …, k + h}`, each once.
-/

namespace Paper11

open Set Function Filter Topology OnePoint

/-- The space of marks `K'`. -/
abbrev Mk := OnePoint ℤ

namespace Mk

instance : Countable Mk := inferInstanceAs (Countable (Option ℤ))

theorem isOpen_singleton (n : ℤ) : IsOpen ({(n : Mk)} : Set Mk) := by
  have h := (isOpenEmbedding_coe (X := ℤ)).isOpenMap _ (isOpen_discrete {n})
  rwa [image_singleton] at h

theorem isClopen_singleton (n : ℤ) : IsClopen ({(n : Mk)} : Set Mk) := ⟨isClosed_singleton, isOpen_singleton n⟩

/-- The complement of finitely many integers is a neighborhood of infinity. -/
theorem isOpen_compl_finite {s : Set ℤ} (hs : s.Finite) : IsOpen ((fun n : ℤ => (n : Mk)) '' s)ᶜ := (hs.image _).isClosed.isOpen_compl

/-- Convergence to infinity: every integer is left eventually. -/
theorem tendsto_infty {ι : Type*} {l : Filter ι} {f : ι → Mk} : Tendsto f l (𝓝 ∞) ↔ ∀ n : ℤ, ∀ᶠ i in l, f i ≠ n := by
  constructor
  · intro h n
    exact h.eventually ((isClopen_singleton n).compl.2.mem_nhds (infty_ne_coe n))
  · intro h
    rw [tendsto_def]
    intro U hU
    -- the integers outside an open neighborhood form a finite set
    obtain ⟨V, hVU, hV, hinf⟩ := mem_nhds_iff.1 hU
    have h1 : ({n : ℤ | (n : Mk) ∉ V}).Finite := by
      have h2 := ((isOpen_iff_of_mem hinf).1 hV).2
      exact isCompact_iff_finite.1 h2
    have h3 : ∀ᶠ i in l, ∀ n ∈ {n : ℤ | (n : Mk) ∉ V}, f i ≠ n := (eventually_all_finite h1).2 fun n _ => h n
    filter_upwards [h3] with i hi
    refine hVU ?_
    by_contra hcon
    induction hx : f i using OnePoint.rec with
    | infty => rw [hx] at hcon; exact hcon hinf
    | coe n => exact hi n (by rw [hx] at hcon; exact hcon) hx

instance : SecondCountableTopology Mk := by
  classical
  -- the tests for equality with an integer embed the space into a countable product
  let e : Mk → ℤ → Bool := fun x n => decide (x = n)
  have he : Continuous e := continuous_pi fun n => by
    rw [continuous_iff_continuousAt]
    intro x
    refine ContinuousAt.congr (f := fun _ => decide (x = (n : Mk))) continuousAt_const ?_
    by_cases hx : x = n
    · filter_upwards [(isOpen_singleton n).mem_nhds hx] with y hy
      rw [hx, show y = n from hy]
    · filter_upwards [(isClopen_singleton n).compl.2.mem_nhds hx] with y hy
      have h1 : y ≠ n := hy
      change decide (x = (n : Mk)) = decide (y = (n : Mk))
      rw [decide_eq_false hx, decide_eq_false h1]
  have hinj : Injective e := fun x y h => by
    induction x using OnePoint.rec with
    | infty =>
      induction y using OnePoint.rec with
      | infty => rfl
      | coe n => simpa [e] using congrFun h n
    | coe m =>
      have h1 := congrFun h m
      simp only [e, decide_true, true_eq_decide_iff] at h1
      exact h1.symm
  exact (he.isClosedEmbedding hinj).isEmbedding.secondCountableTopology

instance : TotallyDisconnectedSpace Mk := inferInstance

instance : MeasurableSpace Mk := borel Mk
instance : BorelSpace Mk := ⟨rfl⟩

end Mk

/-- Two different marks at one vertex: both infinite, or different integers with distance at most `h`. -/
def Near (h : ℕ) (a b : Mk) : Prop := (a = ∞ ∧ b = ∞) ∨ ∃ m n : ℤ, a = m ∧ b = n ∧ m ≠ n ∧ |m - n| ≤ h

namespace Near

variable {h : ℕ} {a b : Mk}

theorem symm (hab : Near h a b) : Near h b a := by
  rcases hab with ⟨h1, h2⟩ | ⟨m, n, h1, h2, h3, h4⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr ⟨n, m, h2, h1, h3.symm, by rwa [abs_sub_comm]⟩

theorem infty_iff (hab : Near h a b) : a = ∞ ↔ b = ∞ := by
  rcases hab with ⟨h1, h2⟩ | ⟨m, n, h1, h2, -, -⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · rw [h1, h2]; exact ⟨fun h => absurd h (coe_ne_infty m), fun h => absurd h (coe_ne_infty n)⟩

/-- The relation is closed. -/
theorem isClosed (h : ℕ) : IsClosed {p : Mk × Mk | Near h p.1 p.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨a, b⟩ hab
  have hfar : ∀ n : ℤ, IsOpen ((fun k : ℤ => (k : Mk)) '' {k | |k - n| ≤ h})ᶜ := fun n => Mk.isOpen_compl_finite
    ((Set.finite_Icc (n - h) (n + h)).subset fun k hk => by have h1 := abs_le.1 (show |k - n| ≤ h from hk); exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => exact absurd (Or.inl ⟨rfl, rfl⟩) hab
    | coe n =>
      have h1 : (∞ : Mk) ∈ ((fun k : ℤ => (k : Mk)) '' {k | |k - n| ≤ h})ᶜ := fun ⟨k, _, hk⟩ => coe_ne_infty k hk
      refine mem_of_superset (prod_mem_nhds ((hfar n).mem_nhds h1) ((Mk.isOpen_singleton n).mem_nhds rfl)) ?_
      rintro ⟨x, y⟩ ⟨hx, rfl⟩ (⟨-, h3⟩ | ⟨m, n', h3, h4, -, h5⟩)
      · exact coe_ne_infty n h3
      · refine hx ⟨m, ?_, h3.symm⟩
        rw [coe_injective h4]; exact h5
  | coe m =>
    induction b using OnePoint.rec with
    | infty =>
      have h1 : (∞ : Mk) ∈ ((fun k : ℤ => (k : Mk)) '' {k | |k - m| ≤ h})ᶜ := fun ⟨k, _, hk⟩ => coe_ne_infty k hk
      refine mem_of_superset (prod_mem_nhds ((Mk.isOpen_singleton m).mem_nhds rfl) ((hfar m).mem_nhds h1)) ?_
      rintro ⟨x, y⟩ ⟨rfl, hy⟩ (⟨h3, -⟩ | ⟨m', n', h3, h4, -, h5⟩)
      · exact coe_ne_infty m h3
      · refine hy ⟨n', ?_, h4.symm⟩
        change |n' - m| ≤ h
        rw [coe_injective h3, abs_sub_comm]; exact h5
    | coe n =>
      refine mem_of_superset (prod_mem_nhds ((Mk.isOpen_singleton m).mem_nhds rfl) ((Mk.isOpen_singleton n).mem_nhds rfl)) ?_
      rintro ⟨x, y⟩ ⟨rfl, rfl⟩ h3
      exact hab h3

end Near

end Paper11
