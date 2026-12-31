import Paper8.AbelianOrbit

/-! §6.1. Each generator or its inverse moves each representative into
one of the chosen classes up to a torsion error. Close this finite set
of errors under conjugation, then induct on words. -/

open Finset
open scoped Classical Pointwise IsMulCommutative
noncomputable section
namespace Paper8
variable {Γ : Type} [Group Γ] (A : Subgroup Γ) [A.Normal] [IsMulCommutative A]
    (S : Finset Γ)

namespace Abelian

theorem symmetric_torsion
    (ht : ∀ x ∈ A, IsOfFinOrder x →
      (Set.range fun g : Subgroup.closure (S : Set Γ) => g.val * x * g.val⁻¹).Finite) :
    FiniteTorsionOrbits (fun s : ↥(S ∪ S⁻¹) => act A s.val) := by
  apply torsion_orbits
  intro x hx ht'
  apply (ht x hx ht').subset
  have le : Subgroup.closure ((S ∪ S⁻¹ : Finset Γ) : Set Γ) ≤ Subgroup.closure (S : Set Γ) := by
    apply (Subgroup.closure_le _).mpr
    intro s hs
    rcases mem_union.mp hs with h|h
    · exact Subgroup.subset_closure h
    obtain ⟨t,ht,rfl⟩ := mem_inv.mp h
    exact (Subgroup.closure (S : Set Γ)).inv_mem (Subgroup.subset_closure ht)
  rintro _ ⟨g,rfl⟩
  exact ⟨⟨g.val,le g.property⟩,rfl⟩

theorem absorb_transition {X ι : Type} [AddCommGroup X] [Fintype ι] {u : ι → AddAut X}
    (ht : FiniteTorsionOrbits u) {F : Finset X} {m : ℕ}
    (h : ∀ i, ∀ r ∈ F, ∃ r' ∈ F, ∃ a t, IsOfFinAddOrder t ∧ u i r = r' + t + m • a) :
    ∃ T : Finset X, F ⊆ T ∧ ∀ i, ∀ r ∈ T, ∃ r' ∈ T, ∃ a, u i r = r' + m • a := by
  choose v hv a t ht' he using fun i (r : F) => h i r.val r.property
  let E := univ.image fun p : ι × F => t p.1 p.2
  have good : ∀ y ∈ E, IsOfFinAddOrder y := by
    intro y hy
    obtain ⟨p,_,rfl⟩ := mem_image.mp hy
    exact ht' _ _
  obtain ⟨U,hu,sub,inv⟩ := invariant ht E good
  refine ⟨F + hu.toFinset,fun x hx => ?_,fun i r hr => ?_⟩
  · exact mem_add.mpr ⟨_,hx,0,hu.mem_toFinset.mpr U.zero_mem,add_zero x⟩
  obtain ⟨f,hf,q,hq,rfl⟩ := mem_add.mp hr
  let b : F := ⟨f,hf⟩
  have hb : t i b ∈ U := sub _ (mem_image_of_mem _ (mem_univ (i,b)))
  have mem : t i b + u i q ∈ U := U.add_mem hb (inv i _ (hu.mem_toFinset.mp hq))
  refine ⟨v i b + (t i b + u i q),
    mem_add.mpr ⟨_,hv i b,_,hu.mem_toFinset.mpr mem,rfl⟩,a i b,?_⟩
  rw [map_add,show u i f = _ from he i b]
  abel

theorem orbit_from_transition {x : Additive A} {T : Finset (Additive A)} {m : ℕ}
    (hx : x ∈ T)
    (h : ∀ s : ↥(S ∪ S⁻¹), ∀ r ∈ T, ∃ r' ∈ T, ∃ a, act A s.val r = r' + m • a)
    (g : Γ) (hg : g ∈ Subgroup.closure (S : Set Γ)) :
    ∃ r ∈ T, ∃ a, act A g x = r + m • a := by
  have step (s : Γ) (hs : s ∈ S ∪ S⁻¹) (u : Γ)
      (hu : ∃ r ∈ T, ∃ a, act A u x = r + m • a) :
      ∃ r ∈ T, ∃ a, act A (s*u) x = r + m • a := by
    obtain ⟨r,hr,a,ha⟩ := hu
    obtain ⟨v,hv,b,hb⟩ := h ⟨s,hs⟩ r hr
    refine ⟨v,hv,b + act A s a,?_⟩
    have comp : act A (s*u) x = act A s (act A u x) := by unfold act; rw [map_mul]; rfl
    rw [comp,ha,map_add,map_nsmul,show act A s r = _ from hb,nsmul_add,add_assoc]
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨x,hx,0,by simp only [act,map_one,smul_zero,add_zero]; rfl⟩
  | mul_left s hs u _ ih => exact step s (mem_union_left _ hs) u ih
  | inv_mul_cancel s hs u _ ih =>
    exact step s⁻¹ (mem_union_right _ (mem_inv.mpr ⟨s,hs,rfl⟩)) u ih

end Abelian

open Abelian

/-- Finiteness of the conjugation orbit modulo mA. Representatives
and residual m-th powers both come from the abelian layer. -/
theorem orbit_mod_multiples
    (ht : ∀ x ∈ A, IsOfFinOrder x →
      (Set.range fun g : Subgroup.closure (S : Set Γ) => g.val * x * g.val⁻¹).Finite)
    (op : FiniteOperatorSpan A S) {m : ℕ} (hm : 0 < m) (c : Γ) (hc : c ∈ A) :
    ∃ T : Finset Γ, (∀ t ∈ T, t ∈ A) ∧
      ∀ g ∈ Subgroup.closure (S : Set Γ), ∃ t ∈ T, ∃ a ∈ A, g*c*g⁻¹ = t * a^m := by
  let x : Additive A := Additive.ofMul ⟨c,hc⟩
  obtain ⟨F,hx,hF⟩ := orbit_reps A S op hm x
  obtain ⟨T,hT,step⟩ := absorb_transition (symmetric_torsion A S ht) (m := m)
    (F := F) (fun i => hF i.val i.property)
  refine ⟨T.image (val A),?_,fun g hg => ?_⟩
  · intro t ht'
    obtain ⟨r,_,rfl⟩ := mem_image.mp ht'
    exact r.toMul.property
  obtain ⟨r,hr,a,ha⟩ := orbit_from_transition A S (hT hx) step g hg
  refine ⟨val A r,mem_image_of_mem _ hr,val A a,a.toMul.property,?_⟩
  have he := congrArg (val A) ha
  rw [act_val] at he
  exact he

end Paper8
