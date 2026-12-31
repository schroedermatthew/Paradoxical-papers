import Paper8.AllOrbits
import Paper8.FreeTowers
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.GroupTheory.Perm.Basic

/-! Tests for fixed coordinates. Comparison still follows. The
displacement property fails and one cannot always take Z = T with
pure lifts when the lamps do not commute. -/

namespace Paper8
open SemidirectProduct

/-- The quotient acts on one coordinate. Even its only orbit is finite. -/
theorem fixed_coordinate (G : Type) [Group G] [Countable G] :
    ComparisonProperty (Wreath G (FreeGroup (Fin 2)) Unit) :=
  theoremA_c_all_orbits G Unit ⟨2,by decide,free_towers⟩

theorem fixed_no_displacement (Q : Type) [Group Q] :
    ¬ ∃ r : Q, ∀ i ∈ ({()} : Finset Unit), r • i ∉ ({()} : Finset Unit) := by
  rintro ⟨r,h⟩
  exact h () (Finset.mem_singleton_self _) (Finset.mem_singleton.mpr (Subsingleton.elim _ _))

namespace FixedLamp
abbrev L := Equiv.Perm (Fin 3)

def single (g : L) : lamps L Unit :=
  ⟨fun _ => g,Set.toFinite _⟩

def a : L := Equiv.swap 0 1
def b : L := Equiv.swap 1 2

/-- No pure quotient shift of the first lamp makes it commute with
the second. Thus the original choice Z = {b} fails for these lifts. -/
theorem singleton_fails (Q : Type) [Group Q] (q : Q) :
    Wreath.shiftConjugate (inl (single a) : Wreath L Q Unit) (inl (single b)) q ≠
      inl (single b) := by
  rw [Wreath.shiftConjugate_eq _ _ rfl rfl]
  intro he
  have hl := inl_injective he
  have hv := congrArg (fun f : lamps L Unit => f.val ()) hl
  simp only [Wreath.lampConjugate_apply,left_inl] at hv
  change a * b * a⁻¹ = b at hv
  have h := congrArg (fun g : L => g 0) hv
  exact (by decide : (a * b * a⁻¹) 0 ≠ b 0) h

end FixedLamp
end Paper8
