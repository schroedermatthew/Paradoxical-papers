import Paper9.TowerDefect

/-! §7.2. Quantitative slots on good classes and the estimate
for the union of the three bad parts. -/
open Set Filter Topology MeasureTheory
namespace Paper9.Tower
open Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    {R T : X → X → Prop} {A B C D : Set X}

variable {e : ℝ} {L : ℕ} {P : Set X}

def Bad (T : X → X → Prop) (A B : Set X) (e : ℝ) (L : ℕ) :=
  {x | (fiber T x).ncard < L} ∪ Excess T A B e ∪ Excess T B A e

lemma bad_clopen (t : AFTower T) (a : IsClopen A) (b : IsClopen B) :
    IsClopen (Bad T A B e L) := by
  refine IsClopen.union (IsClopen.union (clopen_of_near ?_) (excess_clopen t a b))
    (excess_clopen t b a)
  intro x
  filter_upwards [near_size t x] with z h
  simp only [h]

omit [CompactSpace X] [TotallyDisconnectedSpace X] in
lemma bad_stable (t : AFTower T) : Stable T (Bad T A B e L) := by
  intro x y h
  simp only [Bad,Excess,mem_union,mem_ofPred_eq,qty,fiber_eq t.equiv h]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

lemma slot_bounds (t : AFTower T) (hi : Invariant T μ) (d : IsClopen D) (s : Stable T D)
    (h : IsClopen P) (q : ∀ x, qty T x P = (fiber T x).ncard / L)
    (l : ∀ x ∈ D, L ≤ (fiber T x).ncard) (p : 0 < L) :
    μ.real D ≤ 2 * L * μ.real (P ∩ D) ∧ L * μ.real (P ∩ D) ≤ μ.real D := by
  have r (x : X) : L * (qty T x P) ≤ (fiber T x).ncard := by
    rw [q]
    exact Nat.mul_div_le _ _
  have u (x : X) (hx : x ∈ D) : (fiber T x).ncard ≤ 2 * L * (qty T x P) := by
    let n := (fiber T x).ncard
    have k : 1 ≤ n / L := (Nat.le_div_iff_mul_le p).mpr (by rw [one_mul]; exact l _ hx)
    have a := Nat.mul_le_mul_left L k
    have b := Nat.mod_add_div n L
    have c := Nat.mod_lt n p
    rw [q,mul_assoc]
    change n ≤ 2 * (L * (n/L))
    rw [mul_one] at a
    omega
  constructor
  · have y := real_counts t hi (isClopen_univ.inter d) (h.inter d) isClopen_univ 1
      (-(2 * L)) 0 (fun x => by
        rw [cut_qty s,cut_qty s]
        by_cases hx : x ∈ D
        · have v : ((fiber T x).ncard : ℝ) ≤ 2 * L * qty T x P := by exact_mod_cast u x hx
          simp only [ite_eq_left hx,qty,inter_univ] at *
          linarith only [v]
        simp [hx])
    rw [univ_inter] at y
    linarith only [y]
  have y := real_counts t hi (isClopen_univ.inter d) (h.inter d) isClopen_univ (-1)
    L 0 (fun x => by
      rw [cut_qty s,cut_qty s]
      by_cases hx : x ∈ D
      · have v : (L : ℝ) * qty T x P ≤ (fiber T x).ncard := by exact_mod_cast r x
        simp only [ite_eq_left hx,qty,inter_univ] at *
        linarith only [v]
      simp [hx])
  rw [univ_inter] at y
  linarith only [y]

omit [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
lemma threshold (ep : 0 < e) (L : ℕ) : ∃ η : ℝ, 0 < η ∧ ∀ x y z : ℝ,
    x < η → y ≤ x + x/e + x/e → 1 - y ≤ 2 * L * z → y < z := by
  have n : 0 < 2 * (L : ℝ) + 1 := by positivity
  have d : 0 < 1 + 1/e + 1/e := by positivity
  refine ⟨(1 / (2 * L + 1 : ℝ)) / (1 + 1/e + 1/e),by positivity,?_⟩
  intro x y z hx hy hz
  have lim := (lt_div_iff₀ d).mp hx
  simp only [mul_add,← mul_div_assoc,mul_one] at lim
  have q : y < 1 / (2 * L + 1 : ℝ) := by linarith only [lim,hy]
  have k := (lt_div_iff₀ n).mp q
  by_contra! no
  have r := mul_le_mul_of_nonneg_left no (show (0 : ℝ) ≤ 2 * L by positivity)
  linarith only [r,k,hz]

end Paper9.Tower
