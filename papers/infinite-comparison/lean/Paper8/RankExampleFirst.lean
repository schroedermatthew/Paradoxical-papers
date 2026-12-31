import Paper8.RankExampleKernel

/-! §10.3, first example. A single lamp detects every nonidentity
regular shift. The same lamp, raised to any positive power, works as well. -/

open SemidirectProduct Paper8.Plane Finset
open scoped Classical
noncomputable section
namespace Paper8.Dyadic

def single : BS →* lamps BS Q :=
  MonoidHom.mk' (fun x => ⟨fun q => if q = 1 then x else 1,by
    apply (Set.finite_singleton (1:Q)).subset
    intro q h
    by_contra hn
    exact h (ite_eq_right hn)⟩) fun x y => Subtype.ext (funext fun i => by
      change (if i = 1 then x*y else 1) = (if i = 1 then x else 1)*(if i = 1 then y else 1)
      split <;> simp)

theorem single_one (x : BS) : (single x).val 1 = x := ite_eq_left rfl

theorem single_inj : Function.Injective single := by
  intro x y e
  rw [← single_one x,← single_one y,e]

def lamp : BS := inl (Multiplicative.ofAdd u)

theorem lamp_ne : lamp ≠ 1 := by
  intro e
  apply u_ne
  exact congrArg (fun b : BS => b.left.toAdd) e

theorem shift_detect (g : First) (k : ℕ) (hk : 0 < k)
    (he : g * (inl (single lamp))^k = (inl (single lamp))^k * g) : g.right = 1 := by
  by_contra hn
  rw [← map_pow,← map_pow] at he
  have eq := congrArg (fun x : First => x.left.val 1) he
  change g.left.val 1 * (single (lamp^k)).val (g.right⁻¹ * 1) =
    (single (lamp^k)).val 1 * g.left.val ((1:Q)⁻¹ * 1) at eq
  have ns : (single (lamp^k)).val g.right⁻¹ = 1 := ite_eq_right (by simpa using hn)
  rw [single_one,mul_one,ns,mul_one,inv_one,mul_one] at eq
  have tr : lamp^k = 1 := mul_right_cancel (eq.symm.trans (one_mul _).symm)
  exact lamp_ne (tf_BS _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,tr⟩))

theorem first_certificate : Certificate (rightHom : First →* Q).ker := by
  have ker (x : BS) : (inl (single x) : First) ∈ rightHom.ker := rfl
  constructor
  · rw [← range_inl_eq_ker_rightHom]
    exact sol_range _ sol_lamps
  · rw [← range_inl_eq_ker_rightHom]
    exact tf_lamps.range inl_injective
  · refine ⟨_,ker (inr z),_,ker lamp,?_,?_⟩
    · intro e
      exact lamp_ne (single_inj (inl_injective (e.trans (by rw [map_one,map_one]))))
    · have rel : (inr z : BS)*lamp = lamp^2*inr z := pair _ (scale_z _)
      exact (show (inl (single (inr z)) : First)*inl (single lamp) =
          (inl (single lamp))^2*inl (single (inr z)) from by
        rw [← map_mul,← map_mul,rel,map_mul,map_pow,map_mul,map_pow])
  · refine ⟨{inl (single lamp)},?_,?_⟩
    · exact fun x hx => mem_singleton.mp hx ▸ ker _
    intro g hg
    obtain ⟨k,hk,he⟩ := hg _ (mem_singleton_self _)
    exact shift_detect g k hk he

end Paper8.Dyadic
