import ExceptionalSets.Category

/-! # §2. Residue cylinders and paths, including inverse steps -/
noncomputable section
open Set Filter Topology
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime]

abbrev iso (p : ℕ) [Fact p.Prime] := ℤ_[p] ≃ₜ ℤ_[p]
abbrev Pair (p : ℕ) [Fact p.Prime] := Bool → iso p

def ball (s : ℕ) (x : ℤ_[p]) := {y | PadicInt.toZModPow s y = PadicInt.toZModPow s x}

theorem ball_closed (s : ℕ) (x : ℤ_[p]) :
    ball s x = Metric.closedBall x ((p : ℝ)^(-(s : ℤ))) := by
  ext y
  rw [Metric.mem_closedBall,dist_eq_norm_sub,PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero]
  rfl

theorem ball_compact (s : ℕ) (x : ℤ_[p]) : IsCompact (ball s x) := by
  rw [ball_closed]
  exact isCompact_closedBall _ _

theorem ball_open (s : ℕ) (x : ℤ_[p]) : IsOpen (ball s x) := by
  have eq : ball s x = Metric.ball x ((p : ℝ)^(-(s : ℤ)+1)) := by
    rw [ball_closed]
    ext y
    rw [Metric.mem_closedBall,Metric.mem_ball,dist_eq_norm_sub,
      PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
  rw [eq]
  exact Metric.isOpen_ball

/-- Prefixes, in chronological order. The relation on consecutive prefixes
allows both a forward move and a step using its inverse. -/
structure Path (T : Pair p) where
  len : ℕ
  atTime : ℕ → iso p
  start : ∀ x, atTime 0 x = x
  step : ∀ n, n < len → ∃ b, (∀ x, atTime (n+1) x = T b (atTime n x)) ∨
    (∀ x, atTime n x = T b (atTime (n+1) x))
  metric : ∀ n, n ≤ len → Isometry (atTime n)

variable {T : Pair p}
namespace Path
variable (w : Path T)

def trace (s : ℕ) (x : ℤ_[p]) := ⋃ i : Fin (w.len+1), ball s (w.atTime i x)

theorem compact (s : ℕ) (x : ℤ_[p]) : IsCompact (w.trace s x) :=
  isCompact_iUnion fun _ => ball_compact _ _

theorem in_trace {s : ℕ} {x y : ℤ_[p]} (h : y ∈ ball s x) {i : ℕ} (hi : i ≤ w.len) :
    w.atTime i y ∈ w.trace s x := by
  apply mem_iUnion.mpr
  refine ⟨⟨i,Nat.lt_succ_of_le hi⟩,?_⟩
  rw [ball_closed,Metric.mem_closedBall,(w.metric i hi).dist_eq]
  rwa [ball_closed,Metric.mem_closedBall] at h

def returns (s : ℕ) (δ : ℤ_[p]) := δ ≠ 0 ∧ PadicInt.toZModPow s δ = 0 ∧
  ∀ x, w.atTime w.len x = x + δ

end Path

def Blocks (T : Pair p) (Y : Set ℤ_[p]) :=
  ∀ s : ℕ, 1 ≤ s → ∀ w : Path T, ∀ δ, w.returns s δ →
    ∀ x, (Y ∩ w.trace s x).Nonempty

end ExceptionalSets
