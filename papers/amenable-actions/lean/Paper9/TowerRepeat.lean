import Paper9.TowerDrop
import Paper9.TowerTall

/-! The number of rounds and every intermediate height bound
can be chosen before fixing the mass of the discarded pieces. -/
open Set MeasureTheory Topology Filter
open scoped Classical
namespace Paper9.Tower
open Absorb
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] {A B D P E : Set X}

namespace Columns
variable {d : Columns G X} {N H k : ℕ} {δ η : ℝ}

variable [CompactSpace X] [TotallyDisconnectedSpace X] [ContinuousConstSMul G X]
    [Nonempty X]

variable [MeasurableSpace X] [BorelSpace X] [Countable G] {v : Test G X}

lemma descend [PerfectSpace X] (hm : MulAction.IsMinimal G X) (cmp : Strict G X)
    (p : 0 < η) (le : k ≤ N) (z : Level v d N H k δ) :
    ∃ w : Columns G X, d.T ≤ w.T ∧ Level v w N ((N+1)^k*H) 0 (δ+k*η) := by
  induction k generalizing d H δ with
  | zero => exact ⟨d,le_rfl,by simpa using z⟩
  | succ k ih =>
    have h : k ≤ N := Nat.le_of_succ_le le
    obtain ⟨u,t,y⟩ := drop_level hm cmp z h p
    obtain ⟨w,i,a⟩ := ih h y
    refine ⟨w,t.trans i,?_⟩
    rw [pow_succ,mul_assoc,Nat.cast_succ,
      show δ + ((k : ℝ)+1)*η = δ + η + k*η by linarith]
    exact a

lemma enlarge (cmp : Strict G X) (z : Tall v d N H k δ)
    (p : 0 ≤ δ) (n : ℕ) (gap : (↑(2^n*H : ℕ) : ℝ) * (δ+δ) < 1) :
    ∃ w : Columns G X, d.T ≤ w.T ∧ Tall v w N (2^n*H) (k+n) δ := by
  induction n generalizing d H k with
  | zero => exact ⟨d,le_rfl,by simpa using z⟩
  | succ n ih =>
    have l : H ≤ 2^(n+1)*H := Nat.le_mul_of_pos_left _ (by positivity)
    have g := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr l) (add_nonneg p p)) gap
    obtain ⟨u,t,y⟩ := grow cmp z g
    rw [pow_succ,mul_assoc] at gap
    obtain ⟨w,i,a⟩ := ih y gap
    refine ⟨w,t.trans i,?_⟩
    rw [pow_succ,mul_assoc,show k+n.succ = (k+1)+n by omega]
    exact a

omit [Group G] [MetricSpace X] [MulAction G X] [CompactSpace X] [TotallyDisconnectedSpace X]
    [ContinuousConstSMul G X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [Countable G] in
lemma small_parameter (D N : ℕ) : ∃ η : ℝ, 0 < η ∧
    (D : ℝ) * (((N:ℝ)+1)*(N*η) + ((N:ℝ)+1)*(N*η)) < 1 := by
  let c := (D : ℝ)*2*(N+1)*N
  have h : 0 < c+1 := by unfold c; positivity
  refine ⟨1/(c+1),one_div_pos.mpr h,?_⟩
  have q : c / (c+1) < 1 := (div_lt_one h).mpr (lt_add_one _)
  rw [div_eq_mul_inv] at q
  unfold c at q
  rw [one_div]
  linarith only [q]

variable [PerfectSpace X]

lemma dilute (hm : MulAction.IsMinimal G X) (cmp : Strict G X) (v : Test G X)
    (d : Columns G X) (height : ∀ x, d.height x ≤ N) (n : ℕ) :
    ∃ w : Columns G X, d.T ≤ w.T ∧ ∀ x,
      (-(N : ℤ) ≤ w.score v.A v.B x ∧ w.score v.A v.B x ≤ N) ∧
      (w.score v.A v.B x ≠ 0 → n ≤ w.height x) := by
  let H := (N+1)^N*N
  obtain ⟨η,p,g⟩ := small_parameter (2^n*H) N
  have bounds (x) : -(N : ℤ) ≤ d.score v.A v.B x ∧ d.score v.A v.B x ≤ N := by
    have u := d.score_bound (A := v.A) (B := v.B) x
    have y := height x
    omega
  have start : Level v d N N N 0 := by
    refine ⟨height,bounds,?_⟩
    intro μ hp hi
    have e : side v d (fun s => (N : ℤ) < s) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x h => (bounds x).2.not_gt h.2
    rw [e]
    simp
  obtain ⟨u,du,z⟩ := descend hm cmp p le_rfl start
  rw [zero_add] at z
  have tall : Tall v u N H 0 ((N+1 : ℝ)*(N*η)) :=
    ⟨z.height,z.bound,unresolved v z,fun _ _ => Nat.zero_le _⟩
  obtain ⟨w,uw,a⟩ := enlarge cmp tall (by positivity) n g
  rw [zero_add] at a
  exact ⟨w,du.trans uw,fun x => ⟨a.bound x,a.tall x⟩⟩

end Columns
end Paper9.Tower
