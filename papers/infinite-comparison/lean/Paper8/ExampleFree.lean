import Paper8.ExamplePlane
import Paper8.FreeTowers
import Mathlib.GroupTheory.CoprodI
import Mathlib.Tactic.FinCases

/-! §§10.3 and 11. A direct ping-pong proof for the two even shears.
The invariant parity class rules out diagonal ties. Points on the
horizontal axis belong to the positive horizontal cone. -/

namespace Paper8.Plane
open scoped Pointwise
noncomputable section

abbrev P := {v : V // v.1 % 2 = 1 ∧ v.2 % 2 = 0}

instance : MulAction Q P where
  smul q v := ⟨q.val.toAdd v.val,((preserves q v.val e₁).2.1.trans v.property.1),
    ((preserves q v.val e₁).2.2.trans v.property.2)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def vertical : Q := ⟨Multiplicative.ofAdd W,Subgroup.subset_closure (by simp)⟩

def gen (i : Fin 2) : Q := if i = 0 then shear else vertical

private def pos (i : Fin 2) : Set P := {v | if i = 0 then
    v.val.1 > v.val.2 ∧ v.val.2 ≥ 0 ∨ v.val.1 < v.val.2 ∧ v.val.2 ≤ 0
  else v.val.2 > v.val.1 ∧ v.val.1 > 0 ∨ v.val.2 < v.val.1 ∧ v.val.1 < 0}

private def neg (i : Fin 2) : Set P := {v | if i = 0 then
    v.val.1 > -v.val.2 ∧ v.val.2 < 0 ∨ v.val.1 < -v.val.2 ∧ v.val.2 > 0
  else v.val.2 > -v.val.1 ∧ v.val.1 < 0 ∨ v.val.2 < -v.val.1 ∧ v.val.1 > 0}

private theorem ping (i : Fin 2) : gen i • (neg i)ᶜ ⊆ pos i := by
  rintro _ ⟨v,hv,rfl⟩
  have := v.property
  fin_cases i
  · have h : (gen 0 • v).val = (v.val.1 + 2*v.val.2,v.val.2) := rfl
    simp [pos,neg,h] at hv ⊢
    omega
  · have h : (gen 1 • v).val = (v.val.1,v.val.2 + 2*v.val.1) := rfl
    simp [pos,neg,h] at hv ⊢
    omega

private theorem pong (i : Fin 2) : gen⁻¹ i • (pos i)ᶜ ⊆ neg i := by
  rintro _ ⟨v,hv,rfl⟩
  have := v.property
  fin_cases i
  · have h : ((gen 0)⁻¹ • v).val = (v.val.1 - 2*v.val.2,v.val.2) := rfl
    simp [pos,neg,h] at hv ⊢
    omega
  · have h : ((gen 1)⁻¹ • v).val = (v.val.1,v.val.2 - 2*v.val.1) := rfl
    simp [pos,neg,h] at hv ⊢
    omega

/-- The four parts as the text describes them. There are no ties. The
horizontal parts have |x| > |y| and the vertical ones |x| < |y|. The sign
of xy separates positive from negative. -/
theorem parts (v : P) : |v.val.1| ≠ |v.val.2| ∧
    (v ∈ pos 0 ↔ |v.val.2| < |v.val.1| ∧ 0 ≤ v.val.1 * v.val.2) ∧
    (v ∈ neg 0 ↔ |v.val.2| < |v.val.1| ∧ v.val.1 * v.val.2 < 0) ∧
    (v ∈ pos 1 ↔ |v.val.1| < |v.val.2| ∧ 0 ≤ v.val.1 * v.val.2) ∧
    (v ∈ neg 1 ↔ |v.val.1| < |v.val.2| ∧ v.val.1 * v.val.2 < 0) := by
  have := v.property
  simp only [pos,neg,Set.mem_ofPred_eq,abs_eq_max_neg,mul_nonneg_iff,mul_neg_iff,
    ite_true,one_ne_zero,ite_false,Fin.isValue]
  omega

/-- The points (1,0), (3,-2), (1,2) and (1,-2) witness the parts for
U, its inverse, W and its inverse. -/
theorem witnesses : (⟨(1,0),by decide⟩ : P) ∈ pos 0 ∧ (⟨(3,-2),by decide⟩ : P) ∈ neg 0 ∧
    (⟨(1,2),by decide⟩ : P) ∈ pos 1 ∧ (⟨(1,-2),by decide⟩ : P) ∈ neg 1 := by
  simp [pos,neg]

theorem faithful : Function.Injective (FreeGroup.lift gen) := by
  refine FreeGroup.injective_lift_of_ping_pong gen pos neg ?_ ?_ ?_ ?_ ping pong
  · intro i
    fin_cases i
    · exact ⟨⟨e₁,by decide⟩,by simp [pos,e₁]⟩
    · exact ⟨⟨(1,2),by decide⟩,by simp [pos]⟩
  · intro i j ne
    refine Set.disjoint_left.mpr (fun v a b => ?_)
    fin_cases i <;> fin_cases j <;> simp [pos] at a b ne <;> omega
  · intro i j ne
    refine Set.disjoint_left.mpr (fun v a b => ?_)
    fin_cases i <;> fin_cases j <;> simp [neg] at a b ne <;> omega
  · intro i j
    refine Set.disjoint_left.mpr (fun v a b => ?_)
    fin_cases i <;> fin_cases j <;> simp [pos,neg] at a b <;> omega

theorem onto : Function.Surjective (FreeGroup.lift gen) := by
  let f := FreeGroup.lift gen
  have gen_mem (i : Fin 2) : (gen i).val ∈ (matrices.subtype.comp f).range :=
    ⟨FreeGroup.of i,by simp [f]⟩
  have sub : matrices ≤ (matrices.subtype.comp f).range := by
    change Subgroup.closure ({Multiplicative.ofAdd U, Multiplicative.ofAdd W} : Set M) ≤ _
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl|h
    · exact gen_mem 0
    · rw [Set.mem_singleton_iff.mp h]; exact gen_mem 1
  intro q
  obtain ⟨w,hw⟩ := sub q.property
  exact ⟨w,Subtype.ext hw⟩

def freeEquiv : FreeGroup (Fin 2) ≃* Q := MulEquiv.ofBijective _ ⟨faithful,onto⟩

end
end Paper8.Plane
