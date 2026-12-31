import Paper8.RankExampleFirst
import Paper8.RankExampleSecond
import Paper8.RankExampleRank
import Paper8.ExampleNormal
import Paper8.ExampleTowers
import Paper8.SeriesKernels

/-! §10.3. Explicit examples satisfying A(c) and A(d) respectively
while violating A(a) and A(b), including on every finite-index
subgroup. The quantifier in A(a) ranges over *all* tower quotients. -/

open Paper8.Plane SemidirectProduct
namespace Paper8.Dyadic

theorem radical : FiniteRadical := by
  intro L _ A _ _ p ht
  exact finite_solvable_normal A ht

theorem first_outside : Outside First := first_certificate.outside radical

theorem second_outside : Outside Second := second_certificate.outside radical

local instance : Countable Z := inferInstanceAs (Countable ℤ)
local instance : Countable Line := inferInstanceAs (Countable D)
local instance : Countable PlaneD := inferInstanceAs (Countable (D × D))

theorem countable_BS : Countable BS := Countable.of_equiv _ SemidirectProduct.equivProd.symm
theorem countable_N : Countable N := Countable.of_equiv _ SemidirectProduct.equivProd.symm
theorem countable_second : Countable Second := by
  let : Countable N := countable_N
  let : Countable Q := distinct.countable
  exact Countable.of_equiv _ SemidirectProduct.equivProd.symm

theorem first_comparison : ComparisonProperty First := by
  let : Countable Q := distinct.countable
  let : Infinite Q := Infinite.of_injective _ shear_injective
  let : Countable BS := countable_BS
  exact theoremA_c_regular BS ⟨2,by decide,matrix_towers⟩

theorem second_comparison : ComparisonProperty Second := by
  let : Countable Q := distinct.countable
  let : Infinite Q := Infinite.of_injective _ shear_injective
  let : Countable Second := countable_second
  exact theoremA_d (rightHom : Second →* Q) rightHom_surjective ⟨2,by decide,matrix_towers⟩
    (Or.inr ⟨second_certificate.sol,3,rank_projection⟩)

theorem examples : (ComparisonProperty First ∧ Outside First) ∧
    (ComparisonProperty Second ∧ Outside Second) :=
  ⟨⟨first_comparison,first_outside⟩,⟨second_comparison,second_outside⟩⟩

end Paper8.Dyadic
