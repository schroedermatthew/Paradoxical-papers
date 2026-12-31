import LampQueries.Length

/-! # §4. A radius cutoff leaves finitely many addresses -/
open scoped Classical
noncomputable section
namespace LampQueries

theorem finite_words (k : ℕ) : Set.Finite {x | HasLength x k} := by
  induction k with
  | zero =>
    refine (Set.finite_singleton (1:W)).subset ?_
    rintro x ⟨w,h,_,rfl⟩
    simp [List.length_eq_zero_iff.mp h]
  | succ k ih =>
    have fin : Set.Finite {x | letters x} := by
      have a : {x | letters x} = {a,a⁻¹,t,t⁻¹} := by ext; simp [letters]
      rw [a]
      exact Set.toFinite _
    refine (fin.image2 (· * ·) ih).subset ?_
    rintro y ⟨w,h,ok,rfl⟩
    cases w with
    | nil => simp at h
    | cons x w =>
      exact ⟨x,ok x (by simp),w.prod,⟨w,by simpa using h,
        fun j hj => ok j (List.mem_cons_of_mem _ hj),rfl⟩,rfl⟩

def radius (n : ℕ) : ℝ := 3*n*((n:ℝ)-1)/16

theorem finite_ball (n : ℕ) : Set.Finite {x | (wordLength x : ℝ) < radius n} := by
  let m := ⌊radius n⌋₊
  refine ((Set.finite_Iic m).biUnion (fun i _ => finite_words i)).subset ?_
  intro x hx
  exact Set.mem_iUnion₂.mpr ⟨_,Nat.le_floor (le_of_lt (show (wordLength x:ℝ) < _ from hx)),
    length_spec x⟩

def shortBall (n : ℕ) := (finite_ball n).toFinset

theorem mem_shortBall (x : W) (n : ℕ) : x ∈ shortBall n ↔ (wordLength x:ℝ) < radius n :=
  Set.Finite.mem_toFinset _

end LampQueries
