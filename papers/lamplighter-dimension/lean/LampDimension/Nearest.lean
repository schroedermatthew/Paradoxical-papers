import LampDimension.Families

/-! # §5.3. One selected cell per family in a half-radius neighborhood -/
open scoped Classical
noncomputable section
namespace LampDimension.Cover
open Bernoulli
variable {s : ℕ} {D : ℝ} {ι : Type} (c : Cover s D W ι)

theorem reaches (x : W) (i : ι) :
    ∃ k : ℕ, k = s+1 ∨ ∃ y ∈ c.A i, short k (x*y⁻¹) :=
  ⟨s+1,Or.inl rfl⟩

/-- Distance to the family domain, capped at s+1 even for empty domains. -/
def dist (x : W) (i : ι) := Nat.find (c.reaches x i)

theorem dist_le (x : W) (i : ι) {y : W} (mem : y ∈ c.A i) {k : ℕ}
    (cost : short k (x*y⁻¹)) : c.dist x i ≤ k :=
  Nat.find_min' (c.reaches x i) (.inr ⟨y,mem,cost⟩)

theorem dist_zero {x : W} {i : ι} (mem : x ∈ c.A i) : c.dist x i = 0 :=
  Nat.eq_zero_of_le_zero (c.dist_le x i mem (by rw [mul_inv_cancel]; exact short_one _))

theorem exists_foot (x : W) (i : ι) : ∃ y, c.dist x i ≤ s →
    y ∈ c.A i ∧ short (c.dist x i) (x*y⁻¹) := by
  have a : c.dist x i = s+1 ∨ ∃ y ∈ c.A i, short (c.dist x i) (x*y⁻¹) :=
    Nat.find_spec (c.reaches x i)
  rcases a with e | ⟨y,h⟩
  · exact ⟨x,fun h => by omega⟩
  exact ⟨y,fun _ => h⟩

def foot (x : W) (i : ι) := (c.exists_foot x i).choose

theorem foot_ok (x : W) (i : ι) (le : c.dist x i ≤ s) :
    c.foot x i ∈ c.A i ∧ short (c.dist x i) (x*(c.foot x i)⁻¹) :=
  (c.exists_foot x i).choose_spec le

def anchor (x : W) (i : ι) :=
  if 2*c.dist x i ≤ s then c.center i (c.foot x i) else x

theorem localized (x : W) (i : ι) :
    short (s/2+⌊D⌋₊) (x*(c.anchor x i)⁻¹) := by
  unfold anchor
  split
  · rename_i h
    have a := (c.foot_ok x i (by omega)).2
    have b := short_mul (short_mono a (show c.dist x i ≤ s/2 by omega))
      (c.displacement i (c.foot x i))
    rw [mul_assoc,inv_mul_cancel_left] at b
    exact b
  rw [mul_inv_cancel]
  exact short_one _

theorem layer {x y : W} {b : ℕ} (move : short b (y*x⁻¹)) (small : 4*b ≤ s)
    (i : ι) (good : 4*c.dist x i ≤ s) :
    c.dist y i ≤ c.dist x i + b ∧ 2*c.dist y i ≤ s ∧ c.anchor x i = c.anchor y i := by
  obtain ⟨mx,hx⟩ := c.foot_ok x i (by omega)
  have k := short_mul move hx
  rw [mul_assoc,inv_mul_cancel_left] at k
  have ynear := c.dist_le y i mx k
  obtain ⟨my,hy⟩ := c.foot_ok y i (by omega)
  refine ⟨by omega,by omega,?_⟩
  rw [anchor,anchor,ite_eq_left (by omega),ite_eq_left (by omega)]
  apply c.joint mx my
  have a := short_mul (short_inverse hy) k
  rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] at a
  exact short_mono a (by omega)

end LampDimension.Cover
