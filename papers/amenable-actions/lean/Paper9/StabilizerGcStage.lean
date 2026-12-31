import Paper9.OrbitGRadical
import Paper9.EmbedTheoremF
import Mathlib.GroupTheory.Schreier

/-! §9. Theorem G(c) after reduction. A finitely generated
stage meets the central subgroup in a finite-index subgroup. -/

open Set
namespace Paper9.OrbitG.Gc
variable {G D : Type} [Group G] [Group D] [IsMulFG D]
    {P W : Subgroup G} [P.Normal]

theorem stageIndex (lf : LocallyFiniteGroup (G ⧸ P)) (f : D →* G) :
    (P.comap f).FiniteIndex := by
  let q := (QuotientGroup.mk' P).comp f
  have : IsMulFG q.range := IsMulFG.of_surjective _ q.rangeRestrict_surjective
  obtain ⟨S,hs⟩ := Subgroup.isMulFG_iff.mp this
  have : Finite q.range := by rw [← hs]; exact (lf S).to_subtype
  have : Finite (D ⧸ q.ker) := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange q).symm.toEquiv
  have e : P.comap f = q.ker := by
    ext x
    exact (QuotientGroup.eq_one_iff (N := P) (f x)).symm
  rw [e]
  exact Subgroup.finiteIndex_of_finite_quotient

theorem stage (sub : P ≤ W) (com : ∀ w ∈ W, ∀ p ∈ P, w*p = p*w)
    (lf : LocallyFiniteGroup (G ⧸ P)) (f : D →* G) (inj : Function.Injective f) :
    VirtuallyPolycyclic D := by
  let A := P.comap f
  let : A.FiniteIndex := stageIndex lf f
  let : IsMulFG A := A.fg_of_index_ne_zero
  let : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun x y => Subtype.ext (inj (by
      rw [Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul]
      exact com _ (sub x.property) _ y.property)) }
  exact ⟨A,inferInstance,Polycyclic.abelian _⟩

theorem stab {X : Type} [MulAction G X] [MulAction D X]
    (lf : LocallyFiniteGroup (G ⧸ P)) (free : ∀ p ∈ P, ∀ x : X, p • x = x → p = 1)
    (f : D →* G) (inj : Function.Injective f)
    (act : ∀ g : D, ∀ x : X, f g • x = g • x) (x : X) :
    (MulAction.stabilizer D x : Set D).Finite := by
  let A := P.comap f
  let : A.FiniteIndex := stageIndex lf f
  let S := MulAction.stabilizer D x
  have fin : Finite S := by
    apply Finite.of_injective (fun g : S => (g.val : D ⧸ A))
    intro u v e
    have a : f (u.val⁻¹*v.val) ∈ P := QuotientGroup.eq.mp e
    have b : (u.val⁻¹*v.val) • x = x := S.mul_mem (S.inv_mem u.property) v.property
    have c := free _ a x ((act _ x).trans b)
    rw [← map_one f] at c
    exact Subtype.ext (inv_mul_eq_one.mp (inj c))
  exact Set.toFinite (S : Set D)

end Paper9.OrbitG.Gc
