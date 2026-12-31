import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.GroupTheory.GroupAction.Blocks
import Paper8.OrbitOpen

/-! §5, finite orbits. The points with fewer than n images under a
subgroup form a closed set. For a normal subgroup this set is invariant.
Minimality therefore makes every finite orbit size uniform. -/

open Set MulAction
open scoped Pointwise

namespace Paper8

variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- A witness to at least n images remains a witness on a neighborhood. -/
theorem orbit_lt_closed (A : Subgroup G) (n : ℕ) :
    IsClosed {x : X | (orbit A x).encard < n} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨f,hf,hi⟩ := (le_encard_iff_exists_fin_injective (orbit A x) n).mp (not_lt.mp hx)
  choose v hv using fun i => mem_orbit_iff.mp (hf i)
  let w (i : Fin n) : G := (v i).val
  have he : (fun i => w i • x) = f := funext hv
  obtain ⟨U,hxU,ho,sep⟩ := separate_orbit w (x := x) (he.symm ▸ hi)
  refine ⟨U,?_,ho,hxU⟩
  intro y hy
  change ¬ (orbit A y).encard < n
  apply not_lt.mpr
  exact (le_encard_iff_exists_fin_injective (orbit A y) n).mpr
    ⟨fun i => w i • y,fun i => mem_orbit_iff.mpr ⟨v i,rfl⟩,fun i j => sep i j y hy y hy⟩

variable (A : Subgroup G) [A.Normal]

omit [MetricSpace X] [ContinuousConstSMul G X] in
/-- Normality transports the orbit bound along the ambient action. -/
theorem orbit_lt_invariant (n : ℕ) (g : G) :
    g • {x : X | (orbit A x).encard < n} ⊆ {x : X | (orbit A x).encard < n} := by
  rintro _ ⟨x,hx,rfl⟩
  change (orbit A (g • x)).encard < n
  rw [← smul_orbit_eq_orbit_smul,encard_smul_set]
  exact hx

/-- §5, finite orbits. For every normal subgroup, either every orbit
is infinite, or each orbit can be listed without repetitions using
the same finite number of points. -/
theorem normal_orbit_dichotomy (hm : MulAction.IsMinimal G X) :
    (∀ x : X, (orbit A x).Infinite) ∨
      ∃ b : ℕ, ∀ x : X, ∃ R : Finset X, (↑R : Set X) = orbit A x ∧ R.card = b := by
  have transfer (x y : X) (n : ℕ) (hx : (orbit A x).encard < n) :
      (orbit A y).encard < n := by
    let S := {z : X | (orbit A z).encard < n}
    have hs : S.Nonempty := ⟨x,hx⟩
    have h := (isMinimal_iff_isClosed_smul_invariant G).mp hm S
      (orbit_lt_closed A n) (orbit_lt_invariant A n)
    have hy : y ∈ S := (h.resolve_left hs.ne_empty).symm ▸ mem_univ y
    exact hy
  by_cases h : ∀ x : X, (orbit A x).Infinite
  · exact Or.inl h
  obtain ⟨x,hx⟩ := not_forall.mp h
  obtain ⟨b,hb⟩ := (not_not.mp hx : (orbit A x).Finite).exists_encard_eq_coe
  refine Or.inr ⟨b,fun y => ?_⟩
  have up := transfer x y (b+1) (by rw [hb]; exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _))
  have fin : (orbit A y).Finite := finite_of_encard_le_coe up.le
  have hle : fin.toFinset.card ≤ b := by
    rw [fin.encard_eq_coe_toFinset_card] at up
    exact Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp up)
  refine ⟨fin.toFinset,fin.coe_toFinset,hle.antisymm ?_⟩
  apply le_of_not_gt
  intro hlt
  have down := transfer y x b (by
    rw [fin.encard_eq_coe_toFinset_card]
    exact ENat.natCast_lt_natCast.mpr hlt)
  exact (ne_of_lt down) hb

end Paper8
