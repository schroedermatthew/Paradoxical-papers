import Paper9.GermSwap
import Paper9.EmbedDefs
import Mathlib.Algebra.Group.Subgroup.Lattice

/-! Conditions (C1)–(C4). The neighborhood version of (C3)
is equivalent to the sequence condition in metric spaces. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.OrbitG

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {D N : Subgroup G} {R F : X → X → Prop}

open Germ

def Near (N : Subgroup G) (R : X → X → Prop) : Prop :=
  ∀ x, ∃ U ∈ 𝓝 x, ∀ z ∈ U, ∀ w ∈ U, R z w → ∃ u ∈ N, u • z = w

structure Control (D N : Subgroup G) (R : X → X → Prop) : Prop where
  eqv : Equivalence R
  closed : IsClosed {p : X × X | R p.1 p.2}
  bound : ∃ J : Finset G, (∀ g ∈ J, g ∈ D) ∧ ∀ x y, R x y → ∃ g ∈ J, g • x = y
  loc : ∀ x y, R x y → ∃ g ∈ D, g • x = y ∧ ∀ᶠ z in 𝓝 x, R z (g • z)
  near : Near N R
  fix : ∀ u ∈ N, ∀ x : X, u • x = x → ∀ᶠ z in 𝓝 x, R z (u • z)

theorem diagonal (G : Type) [Group G] (X : Type) [TopologicalSpace X]
    [T2Space X] [MulAction G X] : Control (⊥ : Subgroup G) ⊥ (Eq : X → X → Prop) := by
  refine ⟨⟨fun _ => rfl,Eq.symm,Eq.trans⟩,isClosed_eq continuous_fst continuous_snd,
    ⟨{1},?_,?_⟩,?_,?_,?_⟩
  · simp
  · rintro x _ rfl; exact ⟨1,by simp,one_smul _ _⟩
  · rintro x _ rfl
    exact ⟨1,Subgroup.one_mem _,one_smul _ _,Eventually.of_forall fun _ => (one_smul _ _).symm⟩
  · intro x
    refine ⟨univ,univ_mem,?_⟩
    rintro z _ _ _ rfl; exact ⟨1,Subgroup.one_mem _,one_smul _ _⟩
  · intro u hu x _
    rw [Subgroup.mem_bot.mp hu]
    exact Eventually.of_forall fun _ => (one_smul _ _).symm

variable {f : H X} {u : Set X}

theorem swap {x} (hx : x ∈ u) (hu : IsClopen u) (hd : Disjoint u (f '' u))
    (eq : Equivalence R) (hf : ∀ z ∈ u, R z (f z)) :
    ∃ g : H X, g x = f x ∧ ∀ z, R z (g z) := by
  classical
  let b (z) := if z ∈ u then f z else if z ∈ f '' u then f.symm z else z
  have left (z) (h : z ∈ u) : b z = f z := ite_eq_left h
  have right (z) (h : z ∈ f '' u) : b z = f.symm z := by
    have hn : z ∉ u := fun hz => disjoint_left.mp hd hz h
    unfold b; rw [ite_eq_right hn,ite_eq_left h]
  have out (z) (h : z ∉ u ∪ f '' u) : b z = z := by
    unfold b; rw [ite_eq_right (show z ∉ u from fun a => h (.inl a)),
      ite_eq_right (show z ∉ f '' u from fun a => h (.inr a))]
  have invol : Function.Involutive b := by
    intro z
    by_cases h : z ∈ u ∪ f '' u
    · rcases h with h|h
      · rw [left _ h,right _ (mem_image_of_mem _ h),f.symm_apply_apply]
      · obtain ⟨w,hw,rfl⟩ := h
        rw [right _ (mem_image_of_mem _ hw),f.symm_apply_apply,left _ hw]
    · rw [out _ h,out _ h]
  have loc (z : X) : ∃ a : H X, R z (a z) ∧ b =ᶠ[𝓝 z] a := by
    by_cases h : z ∈ u ∪ f '' u
    · rcases h with h|h
      · refine ⟨f,hf _ h,?_⟩
        filter_upwards [hu.2.mem_nhds h] with w hw using left _ hw
      · obtain ⟨w,hw,rfl⟩ := h
        refine ⟨f.symm,by rw [f.symm_apply_apply]; exact eq.symm (hf w hw),?_⟩
        filter_upwards [(clopen_image f hu).2.mem_nhds (mem_image_of_mem _ hw)]
          with z hz using right _ hz
    · refine ⟨Homeomorph.refl X,eq.refl _,?_⟩
      filter_upwards [(hu.1.union (clopen_image f hu).1).isOpen_compl.mem_nhds h]
        with w hw using out _ hw
  have hb : Continuous b := continuous_iff_continuousAt.mpr fun z => by
    obtain ⟨a,_,e⟩ := loc z
    exact a.continuous.continuousAt.congr_of_eventuallyEq e
  let g : H X := ⟨⟨b,b,invol,invol⟩,hb,hb⟩
  refine ⟨g,left _ hx,?_⟩
  intro z
  obtain ⟨a,ha,e⟩ := loc z
  change R z (b z); rwa [e.eq_of_nhds]



variable [ContinuousConstSMul G X] [T2Space X] [ZeroDimensionalSpace X]

def Control.tame (c : Control D N R) : Tame X := by
  have fin : (∀ x, {y | R x y}.Finite) ∧ (∃ n, ∀ x, {y | R x y}.ncard ≤ n) := by
    obtain ⟨J,_,h⟩ := c.bound
    have sub (x : X) : {y | R x y} ⊆ (fun g => g • x) '' (J : Set G) := fun _ r => h _ _ r
    exact ⟨fun x => (J.finite_toSet.image _).subset (sub x),
      ⟨(J : Set G).ncard,fun x => (ncard_le_ncard (sub x) (J.finite_toSet.image _)).trans
        (ncard_image_le (hs := J.finite_toSet))⟩⟩
  refine ⟨R,c.eqv,c.closed,fin.1,fin.2,?_⟩
  intro x y r
  by_cases e : x = y
  · exact ⟨Homeomorph.refl _,e,c.eqv.refl⟩
  obtain ⟨g,_,rfl,h⟩ := c.loc _ _ r
  let f : H X := Homeomorph.smul g
  obtain ⟨V,W,hv,hw,xv,yw,d⟩ := t2_separation e
  obtain ⟨B,hb,xb,b⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
    (inter_mem h (inter_mem (hv.mem_nhds xv) (f.continuous.continuousAt (hw.mem_nhds yw))))
  refine swap (f := f) xb hb (Disjoint.mono (fun _ h => (b h).2.1) ?_ d)
    c.eqv (fun _ h => (b h).1)
  rintro _ ⟨z,hz,rfl⟩
  exact (b hz).2.2

end Paper9.OrbitG
