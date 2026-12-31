import FiniteSeries.Words
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Set.Finite.Basic

/-! # §7. The integer lamp kernel is not locally finite -/

namespace FiniteSeries

theorem integer_lamps :
    ¬ (∀ S : Set (ℤ →₀ ℤ), S.Finite →
      (↑(AddSubgroup.closure S) : Set (ℤ →₀ ℤ)).Finite) := by
  intro h
  let e : ℤ →₀ ℤ := Finsupp.single 0 1
  let H := AddSubgroup.closure ({e} : Set (ℤ →₀ ℤ))
  have he : e ∈ H := AddSubgroup.subset_closure (Set.mem_singleton _)
  let := (h {e} (Set.finite_singleton e)).to_subtype
  let f (i : ℤ) : H := ⟨_,H.zsmul_mem he i⟩
  have inj : Function.Injective f := by
    intro i j g
    have t := congrArg (fun a : H => a.val 0) g
    simpa [f,e] using t
  have ff : Finite ℤ := Finite.of_injective f inj
  exact (Set.infinite_univ : (Set.univ : Set ℤ).Infinite) (Set.toFinite _)

#print axioms integer_lamps
end FiniteSeries
