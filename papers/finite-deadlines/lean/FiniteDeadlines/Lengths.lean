import FiniteDeadlines.Actual
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # §1. Existence and choice of the finite balls, the countable case and the square test -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines
namespace Samples

open scoped Pointwise
variable {G X : Type*} [Group G]

theorem proper_balls (G : Type*) [Group G] [Countable G] :
    ∃ B : Balls G, B.K 0 = {1} := by
  obtain ⟨a,onto⟩ := exists_surjective_nat G
  let T n := (range n).image a
  let S n := insert 1 (T n ∪ (T n)⁻¹)
  have one (n) : 1 ∈ S n := mem_insert_self ..
  have mono : Monotone S := by
    intro i j h
    have m : T i ⊆ T j := image_mono a (range_mono h)
    exact insert_subset_insert 1 (union_subset_union m (inv_subset_inv m))
  have inv (n) (g) (hg : g ∈ S n) : g⁻¹ ∈ S n := by
    rcases mem_insert.mp hg with rfl|hg
    · simpa using one n
    apply mem_insert_of_mem
    rcases mem_union.mp hg with h|h
    · exact mem_union_right _ (mem_inv.mpr ⟨_,h,rfl⟩)
    obtain ⟨x,hx,rfl⟩ := mem_inv.mp h
    rw [inv_inv]
    exact mem_union_left _ hx
  have symm (n m : ℕ) (g) (hg : g ∈ (S n)^m) : g⁻¹ ∈ (S n)^m := by
    induction m generalizing g with
    | zero => simpa using hg
    | succ k ih =>
      rw [pow_succ] at hg
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hg
      rw [mul_inv_rev,pow_succ']
      exact mul_mem_mul (inv n _ hy) (ih _ hx)
  refine ⟨⟨fun n => S n ^ n,fun _ j h => pow_subset_pow (mono h) (one j) h,
    fun n => one_mem_pow (one n),fun {n g} h => symm n n g h,?_,?_⟩,?_⟩
  · intro i j g h x y
    rw [pow_add]
    exact mul_mem_mul (pow_subset_pow_left (mono (Nat.le_add_right i j)) x)
      (pow_subset_pow_left (mono (Nat.le_add_left j i)) y)
  · intro g
    obtain ⟨n,rfl⟩ := onto g
    exact ⟨n+1,subset_pow (one _) (by omega) (mem_insert_of_mem (mem_union_left _
      (mem_image_of_mem a (mem_range.mpr (Nat.lt_succ_self n)))))⟩
  · change S 0 ^ 0 = _
    rw [pow_zero]
    rfl

theorem balls (G : Type*) [Group G] [Countable G] : Nonempty (Balls G) :=
  (proper_balls G).nonempty

variable [MulAction G X] [MeasurableSpace X]

theorem transfer (B C : Balls G) (d : ℕ) (Y : Set X) (h : AsdimB B Y d) :
    AsdimB C Y d := by
  refine ⟨h.1,fun r _ => ?_⟩
  obtain ⟨l,le⟩ := B.finite_radius (C.K r)
  obtain ⟨R,m,t,w,u⟩ := h.2 (l+1) (by omega)
  obtain ⟨n,v⟩ := C.finite_radius (B.K m)
  refine ⟨R,n,t,?_,fun x => le_trans (Set.encard_mono (Set.image_mono ?_)) (u x)⟩
  · intro x y e
    obtain ⟨g,hg,a⟩ := w e
    exact ⟨g,v hg,a⟩
  rintro y ⟨g,hg,e⟩
  exact ⟨g,B.mono (Nat.le_succ l) (le hg),e⟩

theorem countable_zero [Nonempty X] [Countable X] [MeasurableSingletonClass X] (B : Balls G) :
    DimensionLE B X 0 := by
  obtain ⟨a,onto⟩ := exists_surjective_nat X
  refine ⟨fun n => {a n},fun n => ⟨measurableSet_singleton _,fun r _ => ?_⟩,
    fun x => ?_⟩
  · refine ⟨⊤,0,measurable_const,fun x y _ => ?_,fun x => ?_⟩
    · obtain ⟨g,hg,e⟩ := B.stay 0 (a n)
      exact ⟨g,hg,by rw [show x.val = a n from x.prop,show y.val = a n from y.prop,e]⟩
    simpa using (Set.encard_le_one_iff_subsingleton.mpr
      (show (cell (⊤ : Setoid ({a n} : Set X)) ''
        {y | B.close r x.val y.val}).Subsingleton from by
          rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩
          exact cell_eq (R := ⊤) trivial))
  obtain ⟨j,rfl⟩ := onto x
  exact ⟨j,rfl⟩

open FiniteDeadlines.Lattice Binary Topology

theorem opening {P : ℕ → Setoid (part (Grid 2))} (adm : ∀ n, Admissible (Grid 2) (P n)) :
    ∃ x, ∃ᶠ n in atTop, (squares 2 n).M (P n) x < 1/2 := by
  obtain ⟨B⟩ := balls (Grid 2)
  obtain ⟨x,hx⟩ := (dense_of_mem_residual
    (residual_upper (B := B) (fun {_} big {_} d => Binary.lemma3_shift d.1 big d.asdim)
      (cubes_reiter 2) adm false)).nonempty
  refine ⟨x,?_⟩
  rw [(rank B).2.2] at hx
  by_contra h
  have hi : ∀ᶠ n in atTop, score false (squares 2 n) (P n) x ≤ 1 :=
    Eventually.of_forall fun n => (score_range false _ _ _).2.2
  have lo : (1:ℝ)/2 ≤ entry false (squares 2) P x := by
    apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hi)
    exact (not_frequently.mp h).mono fun _ e => le_of_not_gt e
  norm_num at hx
  linarith

end Samples
end FiniteDeadlines
