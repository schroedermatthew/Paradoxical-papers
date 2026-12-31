import Paper8.AbelianIndex
import Paper8.AbelianOperators

/-! §6.1. Modulo torsion and mA the orbit of a direction is finite.
Keep the representatives in the original orbit to make it possible
to remove the torsion errors in a second step. -/

open Finset
open scoped Classical Pointwise IsMulCommutative
noncomputable section
namespace Paper8.Abelian

theorem finite_reps {A V W I : Type} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (p : A →+ V) (tor : ∀ a, p a = 0 → IsOfFinAddOrder a)
    (e : W →+ V) (v : I → A) (h : ∀ i, p (v i) ∈ Set.range e)
    {m : ℕ} (hm : 0 < m) :
    ∃ F : Finset I, ∀ i, ∃ j ∈ F, ∃ a t, IsOfFinAddOrder t ∧
      v i = v j + t + m • a := by
  let M := p.range.comap e
  let N := (nsmulAddMonoidHom (α := M) m).range
  let : Finite (M ⧸ N) := quotient_finite M hm
  choose w hw using h
  let u (i : I) : M := ⟨w i, v i,(hw i).symm⟩
  let key (i : I) := QuotientAddGroup.mk' N (u i)
  choose g hg using fun k : Set.range key => k.property
  refine ⟨(Set.finite_range g).toFinset,fun i => ?_⟩
  let k : Set.range key := ⟨key i, Set.mem_range_self i⟩
  have eq : key (g k) = key i := hg k
  obtain ⟨x,hx⟩ := QuotientAddGroup.eq.mp eq
  obtain ⟨a,ha⟩ : e x.val ∈ p.range := x.property
  have he : m • x.val = -w (g k) + w i := congrArg Subtype.val hx
  have hp : m • p a = -p (v (g k)) + p (v i) := by
    rw [ha,← map_nsmul,he,map_add,map_neg,hw,hw]
  refine ⟨g k,(Set.finite_range g).mem_toFinset.mpr (Set.mem_range_self k),
    a,v i - v (g k) - m • a,tor _ ?_,by abel⟩
  rw [map_sub,map_sub,map_nsmul,hp]
  abel

variable {Γ : Type} [Group Γ] (A : Subgroup Γ) [A.Normal] [IsMulCommutative A]
    (S : Finset Γ)

theorem orbit_reps (op : FiniteOperatorSpan A S) {m : ℕ} (hm : 0 < m) (x : Additive A) :
    ∃ F : Finset (Additive A), x ∈ F ∧ ∀ s ∈ S ∪ S⁻¹, ∀ r ∈ F, ∃ r' ∈ F,
      ∃ a t, IsOfFinAddOrder t ∧ act A s r = r' + t + m • a := by
  let H := Subgroup.closure (S : Set Γ)
  let : FiniteDimensional ℚ (space A S) := op
  let v (g : H) := act A g.val x
  let e := (ev A S (rat A x)).toAddMonoidHom
  have hit (g : H) : rat A (v g) ∈ Set.range e :=
    ⟨⟨operator A g.val,operator_mem A S g.property⟩,(rat_act A _ x).symm⟩
  obtain ⟨F,hF⟩ := finite_reps (W := space A S) (rat A) (fun a => (rational_kernel a).mp) e v hit hm
  refine ⟨(insert (1 : H) F).image v,?_,fun s hs r hr => ?_⟩
  · exact mem_image.mpr ⟨1,mem_insert_self _ _,by simp only [v,act,Subgroup.coe_one,map_one]; rfl⟩
  have sh : s ∈ H := by
    rcases mem_union.mp hs with h|h
    · exact Subgroup.subset_closure h
    obtain ⟨t,ht,rfl⟩ := mem_inv.mp h
    exact H.inv_mem (Subgroup.subset_closure ht)
  obtain ⟨g,_,rfl⟩ := mem_image.mp hr
  obtain ⟨j,hj,a,t,ht,he⟩ := hF (⟨s,sh⟩ * g)
  refine ⟨v j,mem_image_of_mem _ (mem_insert_of_mem hj),a,t,ht,?_⟩
  rw [← he]
  simp only [v,act,Subgroup.coe_mul,map_mul]
  rfl

end Paper8.Abelian
