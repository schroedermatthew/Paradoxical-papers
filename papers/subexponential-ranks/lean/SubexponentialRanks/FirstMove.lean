import SubexponentialRanks.Growth

/-! # §7.1. Prepending the chosen edge, with the same cost for every cap -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace SubexponentialRanks
variable {X : Type} {R : X → X → Prop}

/-- One extra step in the tested length preserves zero logarithmic growth. -/
theorem slow_shift {a b : ℕ → ℕ} (h : Slow b) (le : ∀ n, a n ≤ b (n+1)) : Slow a := by
  let t (n : ℕ) := Real.logb 2 (1 + (b n : ℝ)) / n
  have lim : Tendsto (fun n => 2*t (n+1)) atTop (𝓝 0) := by
    have l : Tendsto t atTop (𝓝 0) := h
    simpa only [Function.comp_def,mul_zero] using
      (l.comp (tendsto_add_atTop_nat 1)).const_mul (2:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun n => div_nonneg
      (Real.logb_nonneg (by norm_num) (by simp)) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have nc : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have a1 : (a n : ℝ) ≤ b (n+1) := by exact_mod_cast le n
  have r : 0 ≤ Real.logb 2 (1+(b (n+1):ℝ)) := Real.logb_nonneg (by norm_num) (by simp)
  refine (div_le_div_of_nonneg_right (Real.logb_le_logb_of_le (by norm_num)
    (by positivity) (add_le_add_right a1 1)) pos.le).trans ?_
  unfold t
  rw [Nat.cast_add,Nat.cast_one,← mul_div_assoc,div_le_div_iff₀ pos (by positivity)]
  nlinarith

def through (R : X → X → Prop) (w : X → ℕ) (i n : ℕ) (x y : X) :=
  {v ∈ prefixes R univ w i n x | ∀ j : Fin (n+1), j.val = 1 → v j = y}

def firstMove (R : X → X → Prop) (w : X → ℕ) (x y : X) :=
  ∀ i, 0 < i → Slow fun n => (through R w i n x y).ncard

theorem pass_after_edge [MeasurableSpace X] (G : LocallyFinite R) (A : Set X)
    (w : X → ℕ) {x y : X} (e : R x y) (h : firstMove R w x y) : Pass R A w y := by
  intro i hi
  let k := max i (w x)
  apply slow_shift (h k (lt_of_lt_of_le hi (le_max_left _ _)))
  intro n
  let f (v : Fin (n+1) → X) : Fin (n+2) → X := Fin.cons x v
  have hf : (through R w k (n+1) x y).Finite :=
    (prefixes_finite G univ w k (n+1) x).subset (fun _ a => a.1)
  apply ncard_le_ncard_of_injOn f _ _ hf
  · rintro v ⟨z,hz,ray,good,eq⟩
    let u : ℕ → X := fun m => Nat.casesOn m x z
    refine ⟨⟨u,rfl,?_,?_,?_⟩,?_⟩
    · rintro (_|m)
      · change R x (z 0)
        rwa [hz]
      · exact ray m
    · rintro (_|m)
      · exact ⟨trivial,le_max_right _ _⟩
      · exact ⟨trivial,(good m).2.trans (le_max_left _ _)⟩
    · intro j
      refine Fin.cases ?_ (fun a => ?_) j
      · exact Fin.cons_zero ..
      · unfold f
        rw [Fin.cons_succ]
        exact eq a
    · intro j hj
      have je : j = (0 : Fin (n+1)).succ := Fin.ext hj
      rw [je]
      simpa only [f,Fin.cons_succ] using (eq 0).trans hz
  · intro v _ u _ h
    funext j
    simpa only [f,Fin.cons_succ] using congrFun h j.succ

/-- The first-move hypothesis yields the exact list condition of Theorem A.
At a branching point allow a different cost on each successful edge. -/
theorem corollary9_tests [MeasurableSpace X] (G : LocallyFinite R) (w : ℕ → X → ℕ)
    (m : ∀ i, Measurable (w i))
    (h : ∀ x y z, R x y → R x z → y ≠ z →
      (∃ j, firstMove R (w j) x y) ∨ ∃ j, firstMove R (w j) x z) :
    Tests R := by
  refine ⟨w,m,?_⟩
  rintro A ⟨v,hv⟩ _
  by_cases uniq : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, R x y → R x z → y = z
  · exact ⟨v,hv,0,.inl (pass_of_unique G A uniq _ _)⟩
  push Not at uniq
  obtain ⟨x,_,y,hy,z,hz,e,b,d⟩ := uniq
  rcases h x y z e b d with ⟨j,a⟩|⟨j,a⟩
  · exact ⟨y,hy,j,.inl (pass_after_edge G A _ e a)⟩
  · exact ⟨z,hz,j,.inl (pass_after_edge G A _ b a)⟩

end SubexponentialRanks
