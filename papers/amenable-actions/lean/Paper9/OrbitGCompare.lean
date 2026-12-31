import Paper9.OrbitGReserve
import Paper9.OrbitGRatio
import Mathlib.Tactic.Positivity

/-! Comparing the measures of the bad classes and the reserved levels. -/

open Set Filter MeasureTheory Topology
open scoped ENNReal
noncomputable section
namespace Paper9.OrbitG
open Tower Absorb
variable {G X : Type} [Group G] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X] [TotallyDisconnectedSpace X]

variable [Countable G] [Nonempty X] {R : X → X → Prop}

omit [TotallyDisconnectedSpace X] [Nonempty X] [Countable G] [MeasurableSpace X] [BorelSpace X] in
theorem control_of_tower (h : GTower G R) : Control (⊤ : Subgroup G) ⊥ R := by
  obtain ⟨I,i⟩ := uniform_moves h
  refine ⟨h.tower.equiv,h.tower.closed,⟨I,fun _ _ => Subgroup.mem_top _,i⟩,?_,?_,?_⟩
  · intro x y r
    obtain ⟨g,e,m⟩ := h.local_move r
    exact ⟨g,Subgroup.mem_top _,e,m⟩
  · intro x
    obtain ⟨U,o,hx,thin⟩ := h.tower.separated x
    exact ⟨U,o.mem_nhds hx,fun z hz w hw r =>
      ⟨1,Subgroup.one_mem _,(one_smul _ _).trans (thin _ hz _ hw r)⟩⟩
  · intro u hu x _
    rw [Subgroup.mem_bot.mp hu]
    exact Eventually.of_forall fun z => by rw [one_smul]; exact h.tower.equiv.refl _

omit [TotallyDisconnectedSpace X] in
theorem along (h : GTower G R) (μ : Measure X) (inv : SMulInvariantMeasure G X μ) :
    Invariant R μ := by
  let f (g : G) := Homeomorph.smul (α := X) g
  apply invariant_charts h.tower.equiv (countable_range f)
  · intro x y r
    obtain ⟨g,e,_⟩ := h.local_move r
    exact ⟨_,mem_range_self g,e⟩
  · rintro _ ⟨g,rfl⟩
    ext s hs
    rw [Measure.map_apply (f g).continuous.measurable hs]
    exact measure_preimage_smul _ g _

def tol (n : ℕ) : ℝ := 1 / (((1+2*(2*n))*(2*n) : ℕ) : ℝ)

theorem tol_pos {n : ℕ} (hn : 0 < n) : 0 < tol n := by
  unfold tol
  positivity

omit [TotallyDisconnectedSpace X] in
theorem pool_compare {A B C : Set X} {n : ℕ} (hn : 0 < n)
    (h : GTower G R) (hc : IsClopen C) (P : Pool R C A B n)
    (μ : Measure X) (hp : IsProbabilityMeasure μ) (inv : SMulInvariantMeasure G X μ)
    (bound : μ C < ENNReal.ofReal (tol n)) : μ A < μ B := by
  obtain ⟨L⟩ := graphs (control_of_tower h)
  have lo := L.ratio h.tower.equiv (fin h.tower) (along h μ inv)
    P.ca.1.measurableSet hc.1.measurableSet P.bad
  have hi := L.ratio h.tower.equiv (fin h.tower) (along h μ inv)
    P.ca.1.measurableSet.compl P.cb.1.measurableSet P.rich
  let r := 2*n
  by_contra bad
  have ba : μ B ≤ μ A := le_of_not_gt bad
  have le : 1 ≤ (((1 + 2*r) * r : ℕ) : ℝ≥0∞) * μ C := by
    calc
      1 = μ A + μ Aᶜ := by rw [measure_add_measure_compl P.ca.1.measurableSet,measure_univ]
      _ ≤ μ A + ((2*r : ℕ) : ℝ≥0∞) * μ A :=
        add_le_add_right (hi.trans (mul_le_mul_right ba _)) _
      _ = ((1+2*r : ℕ) : ℝ≥0∞) * μ A := by rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      _ ≤ ((1+2*r : ℕ) : ℝ≥0∞) * ((r : ℝ≥0∞)* μ C) := mul_le_mul_right lo _
      _ = _ := by rw [Nat.cast_mul (1 + 2*r),mul_assoc]
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (measure_ne_top μ C)) le
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_one] at hl
  have lt := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr bound
  rw [ENNReal.toReal_ofReal (tol_pos hn).le] at lt
  apply lt.not_ge
  unfold tol
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact hl

end Paper9.OrbitG
