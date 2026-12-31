import Paper7.ProfileHoles

/-! # Paper 7, §12.5. The constant and linear profiles from a common root -/

open Filter Topology
namespace Paper7.Barrier

variable {C Y : Type} {s : C → Y → Y} {d : Y → ℕ} {B : ℕ} {x : Y}

/-- The zero profile gives bounded distances and the identity profile
gives distance growing at speed one, with the original error bound. -/
theorem ProfilesAt.two_walks (h : ProfilesAt s d B x) :
    ∃ y z : ℕ → Y, y 0 = x ∧ z 0 = x ∧
      (∀ j, ∃ i, s i (y j) = y (j+1)) ∧ (∀ j, ∃ i, s i (z j) = z (j+1)) ∧
      (∀ j, 1 ≤ d (y j) ∧ d (y j) ≤ B) ∧
      (∀ j, j + 1 ≤ d (z j) ∧ d (z j) ≤ j + B) ∧
      Tendsto (fun j => (d (z j) : ℝ) / j) atTop (𝓝 1) := by
  have h₀ : Profile (fun _ => 0) := ⟨rfl,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  have h₁ : Profile (fun j => j) :=
    ⟨rfl,fun j => ⟨le_rfl,Nat.le_succ_of_le (Nat.le_succ j)⟩⟩
  obtain ⟨y,hy,ys,yb⟩ := h _ h₀
  obtain ⟨z,hz,zs,zb⟩ := h _ h₁
  refine ⟨y,z,hy,hz,ys,zs,by simpa using yb,zb,?_⟩
  have small : Tendsto (fun j : ℕ => (B : ℝ) / j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have upper : Tendsto (fun j : ℕ => 1 + (B : ℝ) / j) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
    apply (one_le_div (by positivity : (0 : ℝ) < j)).mpr
    exact_mod_cast (Nat.le_succ j).trans (zb j).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
    calc
      _ ≤ ((j : ℝ) + B) / j := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (zb j).2
      _ = _ := by rw [add_div,div_self (by positivity)]

end Paper7.Barrier
