import LampQueries.Action

/-! # §2. A threshold selected from an unbounded integer rank -/
open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
namespace LampQueries

variable {u : X → ℤ} {δ : ℝ}

def Rank (u : X → ℤ) (δ : ℝ) := Measurable u ∧
    ν.real {x | u (act t x) ≤ u x} ≤ δ ∧ ν.real {x | u (act (t*a) x) ≤ u x} ≤ δ

def upper (u : X → ℤ) (k : ℤ) := {x | k < u x}

/-- The atom bound follows by comparing two nested upper tails. -/
theorem drop (h : Rank u δ) (k : ℤ) :
    ν.real (upper u (k-1)) ≤ ν.real (upper u k) + δ := by
  have inc : upper u (k-1) ⊆ act t ⁻¹' upper u k ∪ {x | u (act t x) ≤ u x} := by
    intro x hx
    change k-1 < u x at hx
    change k < u (act t x) ∨ u (act t x) ≤ u x
    omega
  refine (measureReal_mono inc).trans ((measureReal_union_le _ _).trans ?_)
  rw [pull t (show MeasurableSet (upper u k) from h.1 measurableSet_Ioi)]
  exact add_le_add le_rfl h.2.1

theorem atom (h : Rank u δ) (k : ℤ) : ν.real {x | u x = k} ≤ δ := by
  have e : upper u (k-1) = {x | u x = k} ∪ upper u k := by
    ext x
    simp only [upper,mem_ofPred_eq,mem_union]
    omega
  have b := drop h k
  rw [e,measureReal_union _ (show MeasurableSet (upper u k) from h.1 measurableSet_Ioi)] at b
  · linarith
  exact disjoint_left.mpr fun x hx hy => (ne_of_gt (show k < u x from hy)) hx

theorem window (u : X → ℤ) : ∃ n : ℕ, 1/2 < ν.real {x | |u x| < n} := by
  let A := fun n : ℕ => {x | |u x| < n}
  have e : ⋃ n, A n = univ := by
    ext x
    exact iff_of_true (mem_iUnion.mpr ⟨(u x).natAbs+1,by simp [A]⟩) (mem_univ x)
  have m : Monotone A := fun _ _ le _ h => lt_of_lt_of_le h (Int.ofNat_le.mpr le)
  have b : ENNReal.ofReal (1/2) < ⨆ n, ν (A n) := by
    rw [← m.measure_iUnion,e,measure_univ]
    norm_num
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp b
  exact ⟨n,(ENNReal.ofReal_lt_iff_lt_toReal (by norm_num : (0:ℝ) ≤ 1/2) (measure_ne_top ν (A n))).mp hn⟩

theorem rank_threshold (h : Rank u δ) :
    ∃ k, |ν.real (upper u k)-1/2| ≤ δ/2 := by
  obtain ⟨n,b⟩ := window u
  have big : 1/2 < ν.real (upper u (-n)) := b.trans_le (measureReal_mono
    fun x hx => (abs_lt.mp (show |u x| < n from hx)).1)
  have small : ν.real (upper u n) < 1/2 := by
    have inc : upper u n ⊆ {x | |u x| < n}ᶜ := fun x hx hy =>
      (not_lt_of_ge (le_abs_self (u x))) (lt_trans hy hx)
    have a := measureReal_mono (μ := ν) inc
    rw [probReal_compl_eq_one_sub (show MeasurableSet {x | |u x| < n} from h.1 (Set.to_countable {x : ℤ | |x| < n}).measurableSet)] at a
    linarith
  have ex : ∃ j : ℕ, ν.real (upper u (-n+j)) ≤ 1/2 := by
    exact ⟨2*n,by rw [show -(n:ℤ)+↑(2*n:ℕ) = n by omega]; exact small.le⟩
  let j := Nat.find ex
  let k : ℤ := -n+j
  have low : ν.real (upper u k) ≤ 1/2 := Nat.find_spec ex
  have jp : 0 < j := by
    by_contra! a
    have : k = -n := by unfold k; omega
    rw [this] at low
    linarith
  have hi : 1/2 < ν.real (upper u (k-1)) := by
    rw [show k-1 = -n+↑(j-1:ℕ) by unfold k; omega]
    exact lt_of_not_ge (Nat.find_min ex (show j-1 < j by omega))
  have step := drop h k
  by_cases a : 1/2-δ/2 ≤ ν.real (upper u k)
  · exact ⟨k,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  exact ⟨k-1,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end LampQueries
