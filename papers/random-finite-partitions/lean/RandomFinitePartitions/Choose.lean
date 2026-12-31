import RandomFinitePartitions.Overlap
import RandomFinitePartitions.Compact

/-! # §2.2. Select a rational row jointly in the parameter and vertex -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Coupling

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

variable [StandardBorelSpace X] {B : Geometry E} {r : ℕ} {a : Source}

theorem loss_bound (U : Palette B r) (p : Kernel E) (k : ℕ)
    {x y : X} (w : y ∈ B.W r x) {δ : ℝ} (d : 0 < δ) (large : (2:ℝ)*r ≤ δ*k)
    (pos : 0 < k) {u v : Report} (l : Good (U.row p (k+2*r) x) δ u)
    (h : Good (U.row p (k+2*r) y) δ v) : loss u v ≤ phi (p.defect x y) + 6*δ := by
  let L := k+2*r
  let A := U.row p L x
  let B' := U.row p L y
  have le := min_le u.nonneg v.nonneg u.total
  have ht : 0 < L := by unfold L; omega
  have s := min_triangle u.nonneg (U.nonneg p L x) (U.nonneg p L y) u.total (U.total p L ht x)
  have q := min_triangle u.nonneg (U.nonneg p L y) v.nonneg u.total (U.total p L ht y)
  have sym : overlap v.w B' = overlap B' v.w :=
    tsum_congr fun c => min_comm _ _
  refine phi_add (show 0 ≤ 2 * (1-overlap u.w v.w) by linarith) (p.defect_nonneg _ _)
    (by positivity) ?_
  have ll : 1-δ ≤ overlap u.w A := l.2
  have hh : 1-δ ≤ overlap v.w B' := h.2
  have b : 1-p.defect x y/2-δ ≤ overlap A B' := U.bound _ _ w d large pos
  change overlap u.w A + overlap A B' ≤ 1 + overlap u.w B' at s
  change overlap u.w B' + overlap B' v.w ≤ 1 + overlap u.w v.w at q
  change 2 * (1-overlap u.w v.w) ≤ p.defect x y + 6*δ
  linarith

/-- A finite set of potential winners for each parameter and vertex. -/
structure Plan (B : Geometry E) (a : Source) (p : a.Ω → Kernel E) (r : ℕ) (ε : ℝ) where
  U : Palette B r
  report : a.Ω × X → Report
  test : Measurable report
  legal : ∀ ω x c, c ∈ (report (ω,x)).active → U.fits c x (U.center c x)
  estimate : ∀ ω x y, y ∈ B.W r x →
    loss (report (ω,x)) (report (ω,y)) ≤ phi ((p ω).defect x y) + ε

theorem plan (B : Geometry E) (a : Source) (p : a.Ω → Kernel E)
    (m : Measurable fun z : a.Ω × X × X => (p z.1).p z.2.1 z.2.2)
    (r : ℕ) {ε : ℝ} (e : 0 < ε) : Nonempty (Plan B a p r ε) := by
  let δ := min 1 (ε/6)
  have d : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt ((2:ℝ)*r/δ)
  have big : (2:ℝ)*r ≤ δ*k := by rw [mul_comm δ]; exact ((div_lt_iff₀ d).mp hk).le
  have pos : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hk)
  let U := palette B r
  let v (s : a.Ω × X) := U.row (p s.1) (k+2*r) s.2
  obtain ⟨w,mw,good⟩ := select v (U.measurable p m _) (fun s => U.nonneg _ _ _)
    (fun s => U.total _ _ (by omega) _) d (min_le_left _ _)
  refine ⟨U,w,mw,?_,?_⟩
  · intro ω x c t
    have positive := (good (ω,x)).1 c t
    by_contra no
    have n : ¬ U.enabled (k+2*r) x c := fun h => no h.1
    change 0 < U.row (p ω) (k+2*r) x c at positive
    rw [Palette.row,ite_eq_right n] at positive
    exact lt_irrefl _ positive
  · intro ω x y t
    apply (loss_bound U (p ω) k t d big pos (good _) (good _)).trans
    have z : δ ≤ ε/6 := min_le_right _ _
    linarith

end RandomFinitePartitions.Coupling
