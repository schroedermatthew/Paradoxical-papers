import Paper9.StabilizerGcBeta
import Paper9.OrbitGSeries

/-! §9. Persistence of the radicals. Torsion values of the
commutator lie in the new finite radical, since the central
subgroup of the stage has finite index. -/

open Set
namespace Paper9.OrbitG.Gc

variable {G : Type} [Group G] {P W D E : Subgroup G} [P.Normal]

theorem beta_torsion {u : D} (h : u ∈ radical D) {p : G} (hp : p ∈ D) :
    IsOfFinOrder (beta u.val p) := by
  let y : D := ⟨p,hp⟩
  have m : y*u*y⁻¹*u⁻¹ ∈ radical D :=
    (radical D).mul_mem (Subgroup.Normal.conj_mem _ h y) ((radical D).inv_mem h)
  exact tor_image D.subtype ((mem_radical _).mp m).1

theorem persist (sub : P ≤ W) (com : ∀ w ∈ W, ∀ p ∈ P, w*p = p*w)
    (lf : LocallyFiniteGroup (G ⧸ P)) [IsMulFG E] (test : Tested P D) (le : D ≤ E) :
    radIn D ≤ radIn E := by
  rintro _ ⟨u,hu,rfl⟩
  let j := Subgroup.inclusion le
  let A := P.comap E.subtype
  have : A.FiniteIndex := stageIndex lf E.subtype
  have : Finite (radical E) := radical_finite (stage sub com lf E.subtype E.subtype_injective)
  have tors := test u.val (fun p _ hp => beta_torsion hu hp)
  refine ⟨j u,⟨tor_image j ((mem_radical u).mp hu).1,enlarge_conj _ A ?_⟩,rfl⟩
  apply ((Set.toFinite (radical E : Set E)).image (fun v => v * j u)).subset
  rintro _ ⟨v,rfl⟩
  let t : E := v.val * j u * v.val⁻¹ * (j u)⁻¹
  have m : t.val ∈ P := beta_mem u.val (show v.val.val ∈ P from v.property)
  have f : IsOfFinOrder t := by
    obtain ⟨n,hn,e⟩ := (tors v.val.val v.property).exists_pow_eq_one
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext ?_⟩
    rw [Subgroup.coe_pow]
    exact e
  refine ⟨t,lemma33b f A ?_,?_⟩
  · intro g hg
    exact Subtype.ext (com _ (sub hg) _ m)
  · unfold t
    exact inv_mul_cancel_right _ _

end Paper9.OrbitG.Gc
