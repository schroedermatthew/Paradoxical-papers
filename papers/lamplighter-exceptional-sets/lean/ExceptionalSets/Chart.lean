import ExceptionalSets.Collision

/-! §2. Residue calculus and the coordinates on a smaller ball. -/
open Set Filter Topology
noncomputable section
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {s d : ℕ} {x y : ℤ_[p]}

theorem residue (s : ℕ) (x y : ℤ_[p]) :
    y ∈ ball s x ↔ (p : ℤ_[p])^s ∣ y-x := by
  rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero]
  rfl

theorem coarser (h : s ≤ d) (e : y ∈ ball d x) : y ∈ ball s x :=
  (residue _ _ _).mpr (dvd_trans (pow_dvd_pow _ h) ((residue _ _ _).mp e))

theorem same_ball (e : y ∈ ball s x) : ball s y = ball s x := by
  unfold ball
  rw [show PadicInt.toZModPow s y = PadicInt.toZModPow s x from e]

theorem iso_ball (f : iso p) (hf : Isometry f) :
    f y ∈ ball s (f x) ↔ y ∈ ball s x := by
  rw [ball_closed,ball_closed,Metric.mem_closedBall,Metric.mem_closedBall,hf.dist_eq]

theorem ball_basis {S : Set ℤ_[p]} (h : S ∈ 𝓝 x) : ∃ d, ball d x ⊆ S := by
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨d,small⟩ := PadicInt.exists_pow_neg_lt p pos
  refine ⟨d,fun y hy => sub (Metric.mem_ball.mpr ?_)⟩
  rw [ball_closed,Metric.mem_closedBall] at hy
  exact hy.trans_lt small

def chart (x : ℤ_[p]) (d : ℕ) (y : ℤ_[p]) := x + (p : ℤ_[p])^d * y

theorem chart_cont (x : ℤ_[p]) (d : ℕ) : Continuous (chart x d) :=
  continuous_const.add (continuous_const.mul continuous_id)

theorem chart_mem (x : ℤ_[p]) (d : ℕ) (y : ℤ_[p]) : chart x d y ∈ ball d x := by
  rw [residue,chart,add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem chart_onto (h : y ∈ ball d x) : ∃ z, chart x d z = y := by
  obtain ⟨z,hz⟩ := (residue _ _ _).mp h
  exact ⟨z,by rw [chart,← hz,add_sub_cancel]⟩

theorem scale_ne (p : ℕ) [h : Fact p.Prime] (d : ℕ) : (p : ℤ_[p])^d ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr h.out.ne_zero)

theorem chart_ball (c : ℤ_[p]) (d s : ℕ) (x y : ℤ_[p]) :
    chart c d y ∈ ball (d+s) (chart c d x) ↔ y ∈ ball s x := by
  rw [residue,residue,chart,chart,add_sub_add_left_eq_sub,← mul_sub,pow_add]
  exact mul_dvd_mul_iff_left (scale_ne p d)

theorem lift_ball (c : ℤ_[p]) (d s : ℕ) (v : iso p) (hv : Isometry v)
    (h : y ∈ ball (d+s) (v (chart c d x))) :
    ∃ z ∈ ball s x, v (chart c d z) = y := by
  have h' : v.symm y ∈ ball (d+s) (chart c d x) := by
    rw [← iso_ball v hv,Homeomorph.apply_symm_apply]
    exact h
  have h0 := coarser (Nat.le_add_right d s) h'
  rw [same_ball (chart_mem _ _ _)] at h0
  obtain ⟨z,hz⟩ := chart_onto h0
  exact ⟨z,(chart_ball _ _ _ _ _).mp (hz.symm ▸ h'),by rw [hz,Homeomorph.apply_symm_apply]⟩

end ExceptionalSets
