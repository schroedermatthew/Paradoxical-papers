import Paper5.TwoForestsUpper

/-! # Keeping the same subgroup for every upper equation (§14.1) -/

namespace Paper5.Arrows.Family

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [CompactSpace X] [ContinuousConstSMul Γ X] {n k : ℕ} (A : Family Γ X n k)

local instance (H : Subgroup Γ) : ContinuousConstSMul H A.Omega :=
  ⟨fun g => continuous_const_smul g.val⟩

/-- The equation from §8.4 only uses the displacements of the forest edges.
Restrict the finite sum to those in the given subgroup. -/
theorem upper_subgroup (H : Subgroup Γ)
    (h : ∀ x l c, (A.edge x ⟨1,l⟩ c).pos ∈ H) :
    (k : ℤ) • (1 : C(A.Omega,ℤ)) ∈ differences H A.Omega := by
  classical
  obtain ⟨S,hs,hr⟩ := A.radius
  let T := S ∩ (H : Set Γ)
  let _ : Fintype T := (hs.inter_of_left _).fintype
  have ht : ∀ x w c, w.pos⁻¹ * (A.edge x w c).pos ∈ T := by
    intro x w c
    refine ⟨hr x w c,?_⟩
    have e : w.pos⁻¹ • w = Site.mk 1 w.layer := by
      change Site.mk (w.pos⁻¹ * w.pos) w.layer = _
      rw [inv_mul_cancel]
    have hg := A.eqv w.pos⁻¹ x w c
    rw [e] at hg
    change (w.pos⁻¹ • A.edge x w c).pos ∈ H
    rw [← hg]
    exact h _ _ _
  let F := fun (i : (Levels n × Fin (k+1)) × T) j =>
    A.part i.1.1 i.1.2 i.2.val j
  have e : k • (1 : C(A.Omega,ℤ)) =
      ∑ i, ∑ j, (F i j - pull i.2.val (F i j)) := by
    ext p
    simp only [nsmul_eq_mul,mul_one,sum_apply,sub_apply,pull_apply,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ (α := (Levels n × Fin (k+1)) × T))
      (t := Finset.univ (α := Levels n)) (f := fun i j => F i j (i.2.val • p))]
    unfold F
    simp_rw [A.incoming ht]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [A.outgoing ht, ← Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub,p.property.2]
    rw [← Finset.sum_mul,coeff_sum,one_mul]
    simp
  rw [natCast_zsmul,e]
  exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.sum_mem _ fun j _ =>
    sub_pull_mem (⟨i.2.val,i.2.property.2⟩ : H) (F i j)

end Paper5.Arrows.Family
