import LampQueries.Targets

/-! # §5. One integer output supplies all the targets -/
open MeasureTheory
open scoped Classical
noncomputable section
namespace LampQueries

variable {m : ℕ} {δ : ℝ} {u : X → ℤ}

def modOut (hm : 2 ≤ m) (z : ℤ) : Fin m :=
  ⟨(z % (m:ℤ)).toNat,by
    have a := Int.emod_lt_of_pos z (show 0 < (m:ℤ) by omega)
    omega⟩

theorem increment_mod (hm : 2 ≤ m) (z : ℤ) :
    (modOut hm (z+1)).val = ((modOut hm z).val+1)%m := by
  have h : (m:ℤ) ≠ 0 := by omega
  apply Int.ofNat_inj.mp
  simp only [modOut,Int.toNat_of_nonneg (Int.emod_nonneg _ h),Int.natCast_emod,
    Int.natCast_add,Int.natCast_one,Int.emod_add_emod]

def Correct (u : X → ℤ) (δ : ℝ) := Measurable u ∧
    ∀ s : W, s = t ∨ s = a ∨ s = t*a →
      ν.real {x | u (act s x) ≠ u x + s.height} ≤ δ

theorem Correct.rank (h : Correct u δ) : Rank u δ := by
  have good (s : W) (one : s.height = 1) (e : s = t ∨ s = a ∨ s = t*a) :
      ν.real {x | u (act s x) ≤ u x} ≤ δ := by
    refine (measureReal_mono ?_).trans (h.2 _ e)
    intro x hx p
    change u (act s x) ≤ u x at hx
    omega
  exact ⟨h.1,good t rfl (.inl rfl),good (t*a) rfl (.inr (.inr rfl))⟩

theorem Correct.cyclic (h : Correct u δ) (hm : 2 ≤ m) : Cyclic (modOut hm ∘ u) δ := by
  refine ⟨(measurable_of_countable _).comp h.1,?_,?_⟩
  · refine (measureReal_mono ?_).trans (h.2 t (.inl rfl))
    intro x hx p
    apply hx
    simp only [Function.comp_apply,p]
    exact increment_mod hm _
  refine (measureReal_mono ?_).trans (h.2 a (.inr (.inl rfl)))
  intro x hx p
  apply hx
  simp only [Function.comp_apply,p,show a.height = 0 from rfl,add_zero]

end LampQueries
