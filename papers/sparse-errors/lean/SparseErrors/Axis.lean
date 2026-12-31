import SparseErrors.Borel

/-! # §5.1. The limiting dyadic partition and the relative error count -/

namespace SparseErrors.Axis
open scoped Classical

/-- Same dyadic interval for this coordinate. -/
def interval (n : ℕ) (x y : ℤ) := x / (2:ℤ)^n = y / (2:ℤ)^n

theorem interval_large (x : ℤ) (n : ℕ) (h : x.natAbs < 2^n) :
    x / (2:ℤ)^n = if x < 0 then -1 else 0 := by
  have z : (x.natAbs : ℤ) < (2:ℤ)^n := by exact_mod_cast h
  have pos : (0:ℤ) < 2^n := by omega
  split
  · have lo : -1 ≤ x / (2:ℤ)^n := (Int.le_ediv_iff_mul_le pos).mpr (by simp; omega)
    have hi : x / (2:ℤ)^n < 0 := (Int.ediv_lt_iff_lt_mul pos).mpr (by simp; omega)
    omega
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

def same (x y : ℤ × ℤ) : Prop :=
  (x.1 < 0 ↔ y.1 < 0) ∧ (x.2 < 0 ↔ y.2 < 0)

/-- Two points are in one square at some level exactly when both coordinates
have the same negative versus nonnegative status. -/
theorem limit (x y : ℤ × ℤ) :
    (∃ n, interval n x.1 y.1 ∧ interval n x.2 y.2) ↔ same x y := by
  constructor
  · rintro ⟨n,h,k⟩
    have pos : (0:ℤ) < 2^n := pow_pos (by decide) _
    have e (z : ℤ) : z < 0 ↔ z / (2:ℤ)^n < 0 := by
      rw [Int.ediv_lt_iff_lt_mul pos,zero_mul]
    unfold interval at h k
    exact ⟨by rw [e x.1,e y.1,h],by rw [e x.2,e y.2,k]⟩
  intro h
  let n := x.1.natAbs+x.2.natAbs+y.1.natAbs+y.2.natAbs
  have b := Nat.lt_two_pow_self (n := n)
  refine ⟨n,?_,?_⟩
  · unfold interval
    rw [interval_large _ _ (by omega),interval_large y.1 _ (by omega)]
    simp only [h.1]
  unfold interval
  rw [interval_large _ _ (by omega),interval_large y.2 _ (by omega)]
  simp only [h.2]

/-- Every visit to the half-plane in the square at the origin is an error. -/
theorem visits (j : ℕ) :
    let B := Finset.range j ×ˢ Finset.range j
    let a := fun t : ℕ × ℕ => ((t.1 : ℤ),(t.2 : ℤ))
    let inside := fun t => (a t).2 ≤ 0
    let missed := fun t => ¬ same (a t) (a t + (0,-1))
    (B.filter inside).card = j ∧ (B.filter (fun t => inside t ∧ missed t)).card = j := by
  classical
  intro B a inside missed
  have sub : B.filter inside = Finset.range j ×ˢ ({0} : Finset ℕ) := by
    ext ⟨u,v⟩
    simp only [B,Finset.mem_filter,Finset.mem_product,Finset.mem_range,
      Finset.mem_singleton,inside,a]
    omega
  have eq : B.filter (fun t => inside t ∧ missed t) = B.filter inside := by
    apply Finset.filter_congr
    intro t _
    refine ⟨And.left,fun e => ⟨e,?_⟩⟩
    simp only [inside,a] at e
    simp only [missed,same,a,Prod.snd_add,Prod.fst_add]
    omega
  rw [eq,sub]
  simp

end SparseErrors.Axis
