import ExceptionalSets.Gauge

/-! # §§4.2–4.3. Passing from finite to countable covers using compactness -/

noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {S U : Set ℤ_[p]}

def ballCost (p : ℕ) (C : ℝ) (n : ℕ) : ℝ :=
  (p:ℝ)^(-(n:ℤ)) * Real.exp (C * Real.sqrt ((n:ℝ)+1))

theorem ballCost_pos (C : ℝ) (n : ℕ) : 0 < ballCost p C n := by
  have v : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  unfold ballCost
  positivity

/-- The nonnegative sum in (2) is allowed to be infinite. -/
def CoverCost (S : Set ℤ_[p]) (C c : ℝ) :=
  ∀ (ι : Type) [Countable ι] (n : ι → ℕ) (x : ι → ℤ_[p]),
    S ⊆ ⋃ i, ball (n i) (x i) →
    ENNReal.ofReal c ≤ ∑' i, ENNReal.ofReal (ballCost p C (n i))

def CountableGauge (S : Set ℤ_[p]) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ CoverCost S C c

theorem Gauge.mono (h : Gauge S) (sub : S ⊆ U) : Gauge U := by
  obtain ⟨C,c,a,b,q⟩ := h
  exact ⟨C,c,a,b,fun ι _ n x e => q ι n x (sub.trans e)⟩

theorem CoverCost.mono {C c : ℝ} (h : CoverCost S C c) (sub : S ⊆ U) :
    CoverCost U C c := fun ι _ n x e => h ι n x (sub.trans e)

theorem CountableGauge.mono (h : CountableGauge S) (sub : S ⊆ U) :
    CountableGauge U := by
  obtain ⟨C,c,a,b,q⟩ := h
  exact ⟨C,c,a,b,q.mono sub⟩

theorem coverCost_of_compact (hc : IsCompact S) {C c : ℝ}
    (h : ∀ (ι : Type) [Fintype ι] (n : ι → ℕ) (x : ι → ℤ_[p]),
      S ⊆ ⋃ i, ball (n i) (x i) → c ≤ ∑ i, ballCost p C (n i)) : CoverCost S C c := by
  intro ι _ n x e
  obtain ⟨F,f⟩ := hc.elim_finite_subcover _ (fun i => ball_open (n i) (x i)) e
  have sub : S ⊆ ⋃ i : ↥F, ball (n i.val) (x i.val) := by
    intro a ha
    obtain ⟨i,m⟩ := Set.mem_iUnion.mp (f ha)
    obtain ⟨hi,u⟩ := Set.mem_iUnion.mp m
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,u⟩
  have g := ENNReal.ofReal_le_ofReal (h _ _ _ sub)
  rw [Finset.sum_coe_sort F (fun i => ballCost p C (n i)),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => (ballCost_pos _ _).le)] at g
  exact g.trans (sum_le_tsum F)

theorem Gauge.countable (h : Gauge S) (hc : IsCompact S) : CountableGauge S := by
  obtain ⟨C,c,a,b,q⟩ := h
  exact ⟨C,c,a,b,coverCost_of_compact hc q⟩

#print axioms Gauge.countable
end ExceptionalSets
