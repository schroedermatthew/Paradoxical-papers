import Paper9.Binary
import Paper9.Partitions
import Paper9.FiniteIndex
import Paper9.Extension

/-! §5. The dynamical characterization, together with the finite-index step
that carries the algebraic conditions from the central subgroup to G. -/

namespace Paper9
variable {G : Type} [Group G]

theorem central_finiteIndex (A : Subgroup G) (cen : A ≤ Subgroup.center G) [A.FiniteIndex]
    (hf : LocallyFiniteGroup A) (h : ConditionI A) : LocallyFiniteGroup G ∧ ConditionI G := by
  let : A.Normal := Subgroup.normal_of_le_center cen
  let f := QuotientGroup.mk' A
  have hk : f.ker = A := QuotientGroup.ker_mk' A
  have hc : f.ker ≤ Subgroup.center G := hk.symm ▸ cen
  have ha : ConditionI f.ker := by rw [hk]; exact h
  exact ⟨finiteIndex_local A hf, ConditionI.extension f (QuotientGroup.mk'_surjective A)
    hc ha (conditionI_of_finite _) isOfFinOrder_of_finite⟩

variable [Countable G]

theorem universal_of_conditions (hf : LocallyFiniteGroup G) (h : ConditionI G) :
    Universal G := by
  intro X _ _ _ _ _ _
  obtain ⟨R,_,hR,inc,exh⟩ := universal_exhaustion (X := X) hf h
  exact ⟨R,hR,inc,exh⟩

theorem binary_iff_conditions :
    Binary G ↔ LocallyFiniteGroup G ∧ ConditionI G :=
  ⟨fun h => h.localTest.necessary, fun h => (universal_of_conditions h.1 h.2).binary⟩

theorem localTest_iff_universal : LocalTest G ↔ Universal G :=
  ⟨fun h => universal_of_conditions h.necessary.1 h.necessary.2, fun h => h.binary.localTest⟩

end Paper9
