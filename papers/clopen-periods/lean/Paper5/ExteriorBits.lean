import Paper5.ExteriorOrient
import Paper5.GroveBalance
import Paper5.GroveDetect

/-! # The exterior rank and the added divergence (§13.3)

The rank is the prescribed deficit, including at inactive vertices.
The antisymmetric correction has this divergence by (8).
-/

noncomputable section
namespace Paper5.Exterior.Family
open Classical Finset
open scoped Grove

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {k : ℕ} {d : Basis G k} (F : Family d X)

theorem outdegree (x : X) (v : G) :
    ((F.grove.nbr (site v)).filter (F.grove.edge x (site v))).card =
      ((F.data x).selected v).card := by
  let target := fun i => site (v*d.pos i)
  have inj : Function.Injective target := by
    intro i j e
    exact (Prod.mk.inj (d.injective (mul_left_cancel (site_inj e)))).1
  have e : (F.grove.nbr (site v)).filter (F.grove.edge x (site v)) =
      ((F.data x).selected v).image target := by
    ext w
    constructor
    · intro h
      obtain ⟨i,hi,he⟩ := (mem_filter.mp h).2
      exact mem_image.mpr ⟨i,hi,congrArg site he.symm⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have e : F.grove.edge x (site v) (target i) := ⟨i,hi,rfl⟩
      exact mem_filter.mpr ⟨F.grove.bound (.inl e),e⟩
  rw [e,card_image_of_injective _ inj]

theorem rank_eq (x : X) (v : G) : F.grove.r x (site v) = (F.data x).b v := by
  rw [Grove.Family.r,F.active_iff,F.outdegree]
  by_cases h : v ∈ (F.data x).P
  · simp [h,Input.b,(F.data x).fixed v h]
  rw [ite_eq_left h,((F.data x).spec h).2.1]
  have := (F.data x).room h
  have := (F.data x).hk
  omega

def correction (z : F.Omega) (v s : G) : ℤ :=
  F.grove.bit (site v,site (v*s)) z.val - F.grove.bit (site (v*s),site v) z.val

theorem skew (z : F.Omega) (v s : G) :
    F.correction z (v*s) s⁻¹ = -F.correction z v s := by
  simp [correction]

theorem divergence (z : F.Omega) (v : G) :
    Cayley.divAt d.S (F.correction z) v = (F.data (F.proj z)).b v := by
  have h := F.grove.balance z.val (site v) _ (Finset.Subset.refl _)
  have inj : Function.Injective (fun s : G => site (v*s)) :=
    site_inj.comp (mul_right_injective v)
  rw [ite_eq_right (z.property _),add_zero,F.rank_eq] at h
  unfold Cayley.divAt correction
  rw [← sum_image (f := fun w => F.grove.bit (site v,w) z.val -
    F.grove.bit (w,site v) z.val) inj.injOn]
  exact h

theorem no_reverse (x : X) (v : G) (i : Index k) :
    ¬ F.grove.edge x (site (v*d.pos i)) (site v) := by
  rintro ⟨j,_,e⟩
  change v = v * d.pos i * d.pos j at e
  have he : d.step (j,true) = d.step (i,false) := by
    rw [d.step_true,d.step_false]
    apply mul_left_cancel (a := v*d.pos i)
    rw [← e,mul_inv_cancel_right]
  exact (by decide : true ≠ false) (Prod.mk.inj (d.injective he)).2

theorem corr_pos (z : F.Omega) (v : G) (i : Index k) :
    F.correction z v (d.pos i) =
      if F.grove.edge (F.proj z) (site v) (site (v*d.pos i)) ∧
         z.val.val.2 (site v) ≠ some (site (v*d.pos i)) then 1 else 0 := by
  simp only [correction,F.grove.bit_apply,F.no_reverse,false_and,↓reduceIte,sub_zero]
  rfl

end Paper5.Exterior.Family
