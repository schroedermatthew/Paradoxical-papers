import Paper9.DimGrid

/-! Integer cubes are sums of unit cubes. Coarsening the
coordinates of a cube of radius k*r gives a number of colors
independent of r, each of diameter at most r. -/
open Set
namespace Paper9.Dim
variable {I : Type} {x y : I → ℤ} {r s : ℕ}

def Cube (r : ℕ) (x : I → ℤ) := ∀ i, -(r : ℤ) ≤ x i ∧ x i ≤ r

lemma Cube.zero (r : ℕ) : Cube r (0 : I → ℤ) := fun _ => by simp

lemma Cube.neg (p : Cube r x) : Cube r (-x) := by
  intro i
  have h := p i
  simp only [Pi.neg_apply]
  omega

lemma Cube.add (p : Cube r x) (q : Cube s y) : Cube (r+s) (x+y) := by
  intro i
  have h := p i
  have g := q i
  simp only [Pi.add_apply]
  omega

lemma Cube.split (p : Cube (r+1) x) :
    ∃ y z, Cube r y ∧ Cube 1 z ∧ x = y + z := by
  let z (i : I) : ℤ := if x i < 0 then -1 else if 0 < x i then 1 else 0
  refine ⟨x-z,z,?_,?_,(sub_add_cancel x z).symm⟩
  · intro i
    have h := p i
    simp only [Pi.sub_apply,z]
    split_ifs <;> omega
  intro i
  unfold z
  split_ifs <;> omega

lemma Cube.finite [Finite I] (r : ℕ) : {x : I → ℤ | Cube r x}.Finite :=
  Set.Finite.pi' (t := fun _ => Set.Icc (-(r : ℤ)) r) fun _ => Set.finite_Icc _ _

lemma bound_vectors {J : Type} [Finite I] [Finite J] (x : J → I → ℤ) :
    ∃ r : ℕ, 0 < r ∧ ∀ j, Cube r (x j) := by
  let f (p : J × I) := (x p.1 p.2).natAbs
  obtain ⟨n,hn⟩ := (Set.finite_range f).bddAbove
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  intro j i
  have a : (x j i).natAbs ≤ n := hn (mem_range_self (f := f) (j,i))
  omega

lemma bins (p : 0 < r) (q : Cube (s*r) x) : Cube s (fun i => x i / r) := by
  intro i
  have h := q i
  rw [Nat.cast_mul] at h
  have a : 0 < (r : ℤ) := by omega
  exact ⟨(Int.le_ediv_iff_mul_le a).mpr (by rw [neg_mul]; exact h.1),
    Int.ediv_le_of_le_mul a h.2⟩

lemma bin_width (p : 0 < r) (eq : (fun i => x i / (r : ℤ)) = fun i => y i / (r : ℤ)) :
    Cube r (x + -y) := by
  intro i
  have a : 0 < (r : ℤ) := by omega
  have hx := Int.emod_add_mul_ediv (x i) r
  have hy := Int.emod_add_mul_ediv (y i) r
  rw [show x i / r = y i / r from congrFun eq i] at hx
  have xe := Int.emod_nonneg (x i) a.ne'
  have ye := Int.emod_nonneg (y i) a.ne'
  have xl := Int.emod_lt_of_pos (x i) a
  have yl := Int.emod_lt_of_pos (y i) a
  simp only [Pi.add_apply,Pi.neg_apply]
  omega

end Paper9.Dim
