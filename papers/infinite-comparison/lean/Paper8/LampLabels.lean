import Paper8.WreathValues
import Paper8.TowerTags

/-! §5.2. The abelian lamp simplification and the least-tag caution. -/
open Paper8 Paper8.Wreath

namespace Paper8.LampLabels

/-- Under abelianity the common finite set in §§5.2, 10.1 and 11 can be T. -/
theorem unchanged {G Q I : Type} [CommGroup G] [Group Q] [MulAction Q I]
    (s t : Wreath G Q I) (hs : projection G Q I s = 1)
    (ht : projection G Q I t = 1) (q : Q) :
    shiftConjugate s t q = t := by
  have h : lampConjugate s.left t.left q = t.left := by
    apply Subtype.ext
    funext i
    rw [lampConjugate_apply, mul_comm, inv_mul_cancel_left]
  rw [shiftConjugate_eq s t hs ht q,h]
  symm
  exact SemidirectProduct.ext rfl ht

/-- Middle interval from §3, with just the two marks at 1/3 and 2/3. -/
def middle (t x : ℝ) := 1/3+t < x ∧ x < 5/6+t

def secondFirst := {t : ℝ | middle t (2/3) ∧ ¬ middle t (1/3)}

theorem least_tag_not_open : ¬ IsOpen secondFirst := by
  intro h
  have zero : (0:ℝ) ∈ secondFirst := by norm_num [secondFirst, middle]
  obtain ⟨ε,he,hball⟩ := Metric.isOpen_iff.mp h 0 zero
  let d := min (ε / 2) (1 / 12)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have small : d ≤ ε/2 := min_le_left _ _
  have bound : d ≤ 1/12 := min_le_right _ _
  have hm : -d ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hd]
    linarith
  exact (hball hm).2 (by unfold middle; constructor <;> linarith)

end Paper8.LampLabels
