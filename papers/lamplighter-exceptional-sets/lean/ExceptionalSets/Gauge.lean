import ExceptionalSets.Box

/-! # §4.3. A positive lower bound for the gauge cost of finite ball covers -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace ExceptionalSets

def Gauge {p : ℕ} [Fact p.Prime] (S : Set ℤ_[p]) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (ι : Type) [Fintype ι] (n : ι → ℕ) (x : ι → ℤ_[p]),
      S ⊆ ⋃ i, ball (n i) (x i) →
      c ≤ ∑ i, (p:ℝ)^(-(n i : ℤ)) * Real.exp (C * Real.sqrt ((n i:ℝ)+1))

end ExceptionalSets
