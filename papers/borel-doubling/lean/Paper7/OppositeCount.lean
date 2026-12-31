import Paper7.OppositeCountLabel

/-!
# Paper 7, §15.2. Counting opposite crossings

Both estimates hold on one and the same orbit. The full count allows
arbitrarily late centers. The half count reaches a center in exactly
D steps, giving an exponential lower bound in all sufficiently large
balls about the fixed root.
-/

noncomputable section
open Function Set Classical MeasureTheory Filter Topology Paper7.Layer Paper7.Threshold
open scoped ENNReal Paper7.TreeGame.Fine
namespace Paper7.TreeGame
variable {n : ℕ}

namespace Fine.Choice
variable {R : ℕ} {f : X n → X n} (s : Choice n R f)

/-- In exactly D steps we can reach a center whose predecessors at a
single depth carry the indicated number of distinct marked types. -/
def Centered (x : X n) : Prop :=
  ∀ D ≥ R, ∃ w : List (Palette n), w.length = D ∧
    ∃ a : ℕ, D-R ≤ a ∧ a < D ∧ ∃ A : Finset (X n), n^(D-R) ≤ 2*(R*A.card) ∧
      ∀ y ∈ A, InputsBelow a ((w.map generator).prod • x) y ∧ s.Marked y

def BallGrowth (x : X n) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2*R ≤ r → ∃ A : Finset (X n),
    c * (n : ℝ)^((r : ℝ)/2) ≤ A.card ∧
      ∀ y ∈ A, s.Marked y ∧ ∃ w : List (Palette n),
        w.length ≤ r ∧ (w.map generator).prod • x = y

private theorem half_power (hn : 2 ≤ n) (hr : 0 < R) {r m : ℕ} (le : 2*R ≤ r)
    (bound : n^(r/2-R) ≤ 2*(R*m)) :
    1 / (2 * (R:ℝ) * (n:ℝ)^(R+1)) * (n : ℝ)^((r : ℝ)/2) ≤ m := by
  have pos : 0 < n := by omega
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),
    show (r : ℝ)/2 = r * (1/2 : ℝ) by ring,Real.rpow_natCast_mul (by positivity),
    ← Real.sqrt_eq_rpow]
  calc
    _ ≤ (n:ℝ)^(r/2+1) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [← pow_mul]
      exact_mod_cast (Nat.pow_le_pow_right pos (show r ≤ (r/2+1)*2 by omega))
    _ = (n:ℝ)^(r/2-R) * (n:ℝ)^(R+1) := by
      rw [← pow_add,show r/2-R+(R+1) = r/2+1 by omega]
    _ ≤ (2*((R:ℝ)*m)) * (n:ℝ)^(R+1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity)
    _ = _ := by ring

theorem growth (hn : 2 ≤ n) (hr : 0 < R) {x : X n} (h : s.Centered x) :
    s.BallGrowth x := by
  have pos : 0 < n := by omega
  refine ⟨1 / (2 * (R:ℝ) * (n:ℝ)^(R+1)),by positivity,fun r le => ?_⟩
  obtain ⟨w,l,a,_,ha,A,count,mem⟩ := h (r/2) (by omega)
  refine ⟨A,half_power hn hr le count,fun y hy => ?_⟩
  obtain ⟨below,mark⟩ := mem y hy
  obtain ⟨v,lv,eq⟩ := below.word
  exact ⟨mark,v ++ w,by rw [List.length_append]; omega,by
    rw [List.map_append,List.prod_append,mul_smul,eq]⟩

variable [NeZero n]

/-- Section 15.2, for the supplied Borel choice of routing words.
Multiplying through by R or 2R keeps the counting bounds integral. -/
theorem counting (hn : 2 ≤ n) (hr : 0 < R) (h : Within n R f) :
    ∃ x, s.Deep x ∧ s.Centered x ∧ s.BallGrowth x := by
  obtain ⟨g,t,P,best⟩ := scored_propagation hn h.1 h.2.1 _ h.moves
    (complete_of_hits h.2.2.1) (s.routes.net s.routes.R) (s.routes.measurable_net _)
    (s.div_indicator h.2.1) s.crossingScore s.measurable_crossingScore
    (fun x i _ => s.crossingScore_pos i x)
  obtain ⟨Y,μ,prob,⟨M⟩⟩ := successive_meetings P
  obtain ⟨k,z,late,valid⟩ := M.common_label P R
  have center : s.Centered (M.vertex k z) := by
    intro D hD
    obtain ⟨U,size,good⟩ := valid (D-R)
    obtain ⟨a,lo,up,A,count,marks⟩ := Meetings.count_blocks s hn hr h.2.1 M best k (D-R) z U good
    obtain ⟨w,l,eq⟩ := M.along k D z
    refine ⟨w,l,a,lo,by omega,A,size.trans (Nat.mul_le_mul_left 2 count),?_⟩
    rw [eq,show k+D = k+R+(D-R) by omega]
    exact marks
  exact ⟨_,s.deep_of_late hn hr h.2.1 M best z late k,center,s.growth hn hr center⟩

end Fine.Choice
end Paper7.TreeGame
