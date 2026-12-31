import Paper8.ExampleMatrices
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Group.Equiv.TypeTags

/-! §11.1. Assign a distinct coordinate to every matrix. For a
unimodular pair of columns, choose the column with larger absolute
first coordinate. Parity makes the choice unambiguous. -/

namespace Paper8.Plane

private theorem even_det (y z : V) (h : y.1 % 2 = z.1 % 2)
    (h' : y.2 % 2 = z.2 % 2) : det y z % 2 = 0 := by
  unfold det
  rw [Int.sub_emod,Int.mul_emod,Int.mul_emod y.2,h,h',mul_comm (z.1 % 2)]
  simp

private theorem partner (x y z : V)
    (odd : det x y = 1 ∧ det x z = 1 ∨ det x y = -1 ∧ det x z = -1)
    (even : det y z % 2 = 0)
    (hy : y.1.natAbs < x.1.natAbs) (hz : z.1.natAbs < x.1.natAbs) : y=z := by
  have one : (det x y).natAbs = 1 := by rcases odd with h|h <;> simp [h.1]
  have eq : det x z = det x y := by rcases odd with h|h <;> rw [h.1,h.2]
  have h₁ : det y z * x.1 = (y.1 - z.1) * det x y := by
    rw [sub_mul]
    calc
      _ = y.1 * det x z - z.1 * det x y := by unfold det; ring
      _ = _ := by rw [eq]
  have h₂ := congrArg Int.natAbs h₁
  rw [Int.natAbs_mul,Int.natAbs_mul,one,mul_one] at h₂
  have hd : det y z = 0 := by
    by_contra hn
    have ge : 2 ≤ (det y z).natAbs := by omega
    have h := Nat.mul_le_mul_right x.1.natAbs ge
    rw [h₂] at h
    have := Int.natAbs_sub_le y.1 z.1
    omega
  have h₃ : det y z * x.2 = (y.2 - z.2) * det x y := by
    calc
      _ = y.2 * det x z - z.2 * det x y := by unfold det; ring
      _ = _ := by rw [eq,sub_mul]
  have hne : det x y ≠ 0 := by omega
  rw [hd,zero_mul] at h₁ h₃
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁.symm).resolve_right hne))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₃.symm).resolve_right hne))

private theorem determined (p q : Q)
    (h₁ : site p e₁ = site q e₁) (h₂ : site p e₂ = site q e₂) : p = q := by
  apply inv_injective
  apply Subtype.ext
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  intro v
  have he : v = v.1 • e₁ + v.2 • e₂ := by ext <;> simp [e₁,e₂]
  unfold site at h₁ h₂
  rw [he]
  simp only [map_add,map_zsmul,h₁,h₂]

def large (q : Q) : V :=
  if (site q e₁).1.natAbs > (site q e₂).1.natAbs then e₁ else e₂

theorem large_mem (q : Q) : large q = e₁ ∨ large q = e₂ := by
  unfold large
  split <;> simp

/-- A direct global injection, with no choice of roots for the forest. -/
theorem distinct : Function.Injective fun q => site q (large q) := by
  intro p q he
  have props (a : Q) : det (site a e₁) (site a e₂) = 1 ∧
      (site a e₁).1 % 2 = 1 ∧ (site a e₁).2 % 2 = 0 ∧
      (site a e₂).1 % 2 = 0 ∧ (site a e₂).2 % 2 = 1 :=
    ⟨(preserves a⁻¹ e₁ e₂).1, (preserves a⁻¹ e₁ e₂).2.1,
      (preserves a⁻¹ e₁ e₂).2.2,(preserves a⁻¹ e₂ e₁).2⟩
  obtain ⟨dp,p₁,p₂,p₃,p₄⟩ := props p
  obtain ⟨dq,q₁,q₂,q₃,q₄⟩ := props q
  dsimp only [large] at he
  split at he <;> split at he
  · apply determined _ _ he
    rw [he] at dp
    exact partner (site q e₁) _ _ (Or.inl ⟨dp,dq⟩)
      (even_det _ _ (p₃.trans q₃.symm) (p₄.trans q₄.symm)) (by rwa [← he])
      (by assumption)
  · rw [he] at p₁; omega
  · rw [he] at p₃; omega
  · refine determined _ _ ?_ he
    have ny : (site p e₁).1.natAbs < (site p e₂).1.natAbs := by omega
    have nz : (site q e₁).1.natAbs < (site q e₂).1.natAbs := by omega
    have flip (a : Q) (h : det (site a e₁) (site a e₂) = 1) :
        det (site a e₂) (site a e₁) = -1 := by
      rw [← h]; unfold det; ring
    have hp := flip p dp
    rw [he] at hp ny
    exact partner _ _ _ (Or.inr ⟨hp,flip q dq⟩)
      (even_det _ _ (p₁.trans q₁.symm) (p₂.trans q₂.symm)) ny nz

end Paper8.Plane
