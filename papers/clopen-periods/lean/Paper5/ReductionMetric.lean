import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Basic.Countable.Defs
import Paper5.ColorBuffer

/-!
# A proper integral left-invariant distance (§11.1)

For the ball of radius n take products of at most n steps from S,
the first n enumerated group elements, and their inverses. These balls
are finite and exhaust the group. Products add the radii at most.
-/

namespace Paper5.Reduction
open Classical Cayley Finset
open scoped Pointwise
variable {G : Type} [Group G]

structure Proper (S : Finset G) extends Distance S where
  eq : ∀ x y, d x y = 0 → x = y
  left : ∀ g x y, d (g*x) (g*y) = d x y
  finite : ∀ x n, {y | d x y ≤ n}.Finite

theorem metric [Countable G] (S : Finset G) : Nonempty (Proper S) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat G
  let R (n : ℕ) := S ∪ (range n).image f
  let T (n : ℕ) := insert 1 (R n ∪ (R n)⁻¹)
  let B (n : ℕ) := T n ^ n
  have one (n) : 1 ∈ T n := mem_insert_self _ _
  have mono {n m} (h : n ≤ m) : T n ⊆ T m := by
    have hr : R n ⊆ R m := union_subset_union (Subset.refl _) (image_subset_image (range_mono h))
    refine insert_subset_insert 1 (union_subset_union hr ?_)
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_inv.mp ha
    exact mem_inv.mpr ⟨u,hr hu,rfl⟩
  have invT (n) {x : G} (h : x ∈ T n) : x⁻¹ ∈ T n := by
    rcases mem_insert.mp h with rfl|h
    · rw [inv_one]; exact one _
    refine mem_insert_of_mem (mem_union.mpr ?_)
    rcases mem_union.mp h with h|h
    · exact .inr (mem_inv.mpr ⟨_,h,rfl⟩)
    obtain ⟨u,hu,rfl⟩ := mem_inv.mp h
    rw [inv_inv]
    exact .inl hu
  have invpow (n m : ℕ) (x : G) (h : x ∈ T n ^ m) : x⁻¹ ∈ T n ^ m := by
    induction m generalizing x with
    | zero => simpa using h
    | succ m ih =>
      rw [pow_succ] at h
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp h
      rw [mul_inv_rev,pow_succ']
      exact mem_mul.mpr ⟨_,invT n hv,_,ih _ hu,rfl⟩
  have ex (x : G) : ∃ n, x ∈ B n := by
    obtain ⟨n,rfl⟩ := hf x
    refine ⟨n+1,pow_subset_pow_right (one _) (show 1 ≤ n+1 by omega) ?_⟩
    rw [pow_one]
    exact mem_insert_of_mem (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨n,mem_range.mpr (by omega),rfl⟩)))
  let l (x : G) := Nat.find (ex x)
  have mem (x : G) : x ∈ B (l x) := Nat.find_spec (ex x)
  have le (x : G) (n : ℕ) : l x ≤ n ↔ x ∈ B n :=
    ⟨fun h => pow_subset_pow (mono h) (one _) h (mem x),Nat.find_min' (ex x)⟩
  have sym (x : G) : l x⁻¹ ≤ l x := (le _ _).mpr (invpow _ _ _ (mem x))
  let d := fun x y : G => l (x⁻¹*y)
  refine ⟨⟨⟨d,?_,?_,?_,?_⟩,?_,?_,?_⟩⟩
  · intro x
    exact Nat.eq_zero_of_le_zero ((le _ _).mpr (by simp [B]))
  · intro x y
    exact le_antisymm (by simpa using sym (y⁻¹*x)) (by simpa using sym (x⁻¹*y))
  · intro x y z
    apply (le _ _).mpr
    unfold B
    rw [pow_add]
    exact mem_mul.mpr ⟨_,pow_subset_pow_left (mono (Nat.le_add_right _ _)) (mem (x⁻¹*y)),
      _,pow_subset_pow_left (mono (Nat.le_add_left _ _)) (mem (y⁻¹*z)),by simp [mul_assoc]⟩
  · intro x s hs
    exact (le _ _).mpr (by simp [B,T,R,hs])
  · intro x y h
    have := mem (x⁻¹*y)
    rw [show l (x⁻¹*y) = 0 from h] at this
    simpa [B,inv_mul_eq_one] using this
  · intro g x y
    simp [d,mul_assoc]
  · intro x n
    exact ((B n).finite_toSet.preimage (mul_right_injective x⁻¹).injOn).subset
      (fun y h => (le _ n).mp h)

end Paper5.Reduction
