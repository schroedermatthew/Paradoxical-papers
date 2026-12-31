import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.SetTheory.Cardinal.Order

/-!
# Splitting onto an image over the integers (§7.4)

There is no finite-rank hypothesis on the free abelian groups of chains.
Well-order a basis. At each index take a vector whose last coefficient
generates the ideal of possible coefficients at that index. The nonzero
pivots give a basis of the submodule.
-/

noncomputable section
namespace Paper5.Regular
open Module Submodule Classical

variable {B I : Type*} [AddCommGroup B]

theorem triangular [LinearOrder I] [WellFoundedLT I] (b : Basis I ℤ B)
    (N : Submodule ℤ B) : Module.Free ℤ N := by
  let c (i : I) : N →ₗ[ℤ] ℤ := (b.coord i).comp N.subtype
  let low (i : I) : Submodule ℤ N := {
    carrier := {x | ∀ j, i < j → c j x = 0}
    zero_mem' := fun j _ => map_zero _
    add_mem' := fun {x y} hx hy j hj => by rw [map_add,hx j hj,hy j hj,zero_add]
    smul_mem' := fun r x hx j hj => by rw [map_smul,hx j hj,smul_zero] }
  let J (i : I) : Ideal ℤ := (low i).map (c i)
  choose v hv he using fun i => Submodule.mem_map.mp
    (show IsPrincipal.generator (J i) ∈ (low i).map (c i) from IsPrincipal.generator_mem _)
  let T := {i : I // c i (v i) ≠ 0}
  let w : T → N := fun i => v i.val
  have upper (i j : I) (h : i < j) : c j (v i) = 0 := hv i j h
  have li : LinearIndependent ℤ w := by
    apply linearIndependent_iff'.mpr
    intro s g hg i hi
    by_contra hn
    let t := s.filter fun j => g j ≠ 0
    have ht : t.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
    let j := t.max' ht
    obtain ⟨hj,hnj⟩ := Finset.mem_filter.mp (t.max'_mem ht)
    have eq := congrArg (c j.val) hg
    rw [map_sum,Finset.sum_eq_single_of_mem j hj,map_zero, map_smul,smul_eq_mul] at eq
    · exact (mul_ne_zero hnj j.property) eq
    · intro a ha ne
      rw [map_smul]
      by_cases h : g a = 0
      · rw [h, zero_smul]
      have lt : a < j := lt_of_le_of_ne (t.le_max' a (Finset.mem_filter.mpr ⟨ha,h⟩)) ne
      rw [show c j.val (w a) = 0 from upper a.val j.val lt, smul_zero]
  let U := Submodule.span ℤ (Set.range w)
  have top_index (x : N) (hx : x ∉ U) : ∃ i, x ∈ low i ∧ c i x ≠ 0 := by
    have hn : (b.repr x.val).support.Nonempty := by
      by_contra h
      have hz : x = 0 := Subtype.ext (b.repr.injective (by
        change b.repr x.val = b.repr 0
        rw [map_zero]
        exact Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)))
      exact hx (hz ▸ U.zero_mem)
    let i := (b.repr x.val).support.max' hn
    refine ⟨i,?_,Finsupp.mem_support_iff.mp (Finset.max'_mem _ hn)⟩
    intro j hj
    by_contra ne
    exact hj.not_ge (Finset.le_max' _ j (Finsupp.mem_support_iff.mpr ne))
  apply Module.Free.of_basis (Basis.mk li ?_)
  intro x _
  change x ∈ U
  by_contra hx
  let D := {i : I | ∃ y ∉ U, y ∈ low i ∧ c i y ≠ 0}
  obtain ⟨i,hi,hn⟩ := top_index x hx
  have hd : D.Nonempty := ⟨i,x,hx,hi,hn⟩
  let j := wellFounded_lt.min D hd
  obtain ⟨y,hy,hl,hc⟩ := wellFounded_lt.min_mem D hd
  have hdiv : c j (v j) ∣ c j y := by
    rw [he, ← IsPrincipal.mem_iff_generator_dvd]
    exact ⟨y,hl,rfl⟩
  have nz : c j (v j) ≠ 0 := fun h => hc (zero_dvd_iff.mp (h ▸ hdiv))
  have hmem : v j ∈ U := Submodule.subset_span (Set.mem_range_self (f := w) ⟨j,nz⟩)
  obtain ⟨a,ha⟩ := hdiv
  let z := y - a • v j
  have hz : z ∉ U := fun h => hy ((sub_add_cancel y (a • v j)) ▸ U.add_mem h (U.smul_mem _ hmem))
  obtain ⟨k,hk,hz'⟩ := top_index z hz
  have le : j ≤ k := le_of_not_gt (wellFounded_lt.not_lt_min D (x := k) ⟨z,hz,hk,hz'⟩)
  apply hz'
  dsimp [z]
  rw [map_sub,map_smul]
  rcases le.eq_or_lt with h | h
  · rw [← h,ha,smul_eq_mul,mul_comm,sub_self]
  · rw [show c k y = 0 from hl k h,upper j k h, smul_zero,sub_self]

theorem free_submodule [Module.Free ℤ B] (N : Submodule ℤ B) : Module.Free ℤ N := by
  let I := Module.Free.ChooseBasisIndex ℤ B
  obtain ⟨_,_⟩ := exists_wellFoundedLT I
  exact triangular (I := I) (Module.Free.chooseBasis ℤ B) N

variable {A : Type*} [AddCommGroup A] [Module.Free ℤ B]

theorem section_image (d : A →+ B) :
    ∃ s : d.toIntLinearMap.range →+ A, ∀ x, d (s x) = x.val := by
  let f := d.toIntLinearMap
  let _ := free_submodule f.range
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  exact ⟨s.toAddMonoidHom,fun x => congrArg Subtype.val (LinearMap.congr_fun hs x)⟩

end Paper5.Regular
