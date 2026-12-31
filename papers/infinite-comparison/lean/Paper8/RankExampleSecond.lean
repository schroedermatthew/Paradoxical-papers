import Paper8.RankExampleDetect

/-! §10.3. The expanding pair and the two basis translations in
the second example lie in the same solvable normal subgroup. -/

open SemidirectProduct Paper8.Plane Finset
open scoped Classical
namespace Paper8.Dyadic

theorem second_certificate : Certificate (rightHom : Second →* Q).ker := by
  have ker (x : N) : (inl x : Second) ∈ rightHom.ker := rfl
  constructor
  · rw [← range_inl_eq_ker_rightHom]
    exact sol_range _ sol_N
  · rw [← range_inl_eq_ker_rightHom]
    exact tf_N.range inl_injective
  · refine ⟨_,ker (inr z),_,ker (inl (vec e₁)),?_,?_⟩
    · intro e
      have eq : vec e₁ = 1 := congrArg (fun b : Second => b.left.left) e
      have ne := vec_inj (eq.trans vec_zero.symm)
      exact one_ne_zero (show (1:ℤ) = 0 from congrArg Prod.fst ne)
    · have rel : (inr z : N)*inl (vec e₁) = (inl (vec e₁))^2*inr z :=
        pair _ (scale₂_z _)
      rw [← map_mul,rel,map_mul,map_pow]
  · refine ⟨{translation e₁,translation e₂},?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact ker _
      · rw [mem_singleton.mp h]
        exact ker _
    intro g hg
    exact detect g (hg _ (mem_insert_self _ _)) (hg _ (mem_insert_of_mem (mem_singleton_self _)))

end Paper8.Dyadic
