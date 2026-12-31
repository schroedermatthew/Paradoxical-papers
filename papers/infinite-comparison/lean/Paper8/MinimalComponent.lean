import Mathlib.Dynamics.Minimal
import Mathlib.GroupTheory.Index
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Order.Zorn

/-! Section 4.3. Minimal components of finite-index subgroups.
Finitely many closed translates cover the original space. One of
them has interior, and minimality inside the component then makes
the entire component open. -/

open Set
open scoped Classical
noncomputable section
namespace Paper8

variable {G X : Type} [Group G] [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MulAction G X] [ContinuousConstSMul G X]

theorem minimal_closed (H : Subgroup G) :
    ∃ P : Set X, IsClosed P ∧ P.Nonempty ∧ (∀ h : H, ∀ x ∈ P, (h:G) • x ∈ P) ∧
      ∀ x ∈ P, ∀ V : Set X, IsOpen V → (P ∩ V).Nonempty → ∃ h : H, (h:G) • x ∈ V := by
  let S := {P : Set X | IsClosed P ∧ P.Nonempty ∧ ∀ h : H, ∀ x ∈ P, (h:G) • x ∈ P}
  have chain (c : Set (Set X)) (sub : c ⊆ S) (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
      ∃ P ∈ S, ∀ T ∈ c, P ⊆ T := by
    have : Nonempty c := hne.to_subtype
    have dir : DirectedOn (· ⊇ ·) c := by
      intro A hA B hB
      rcases hc.total hA hB with h | h
      · exact ⟨A,hA,Subset.rfl,h⟩
      · exact ⟨B,hB,h,Subset.rfl⟩
    have closed (T) (hT : T ∈ c) : IsClosed T := (sub hT).1
    have nonempty := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed dir
      (fun _ hT => (sub hT).2.1) (fun _ hT => (closed _ hT).isCompact) closed
    refine ⟨⋂₀ c,⟨isClosed_sInter closed,nonempty,?_⟩,fun _ hT => sInter_subset_of_mem hT⟩
    intro h x hx
    exact mem_sInter.mpr fun T hT => (sub hT).2.2 h x (mem_sInter.mp hx T hT)
  obtain ⟨P,_,minimal⟩ := zorn_superset_nonempty S chain univ
    ⟨isClosed_univ, univ_nonempty, fun _ _ _ => trivial⟩
  obtain ⟨closed,ne,inv⟩ := minimal.prop
  refine ⟨P,closed,ne,inv,?_⟩
  intro x hx V hv hV
  by_contra! bad
  let R := P ∩ ⋂ h : H, (fun y : X => h.val • y) ⁻¹' Vᶜ
  have sub : R ⊆ P := inter_subset_left
  have mem : R ∈ S := by
    refine ⟨closed.inter (isClosed_iInter (fun _ => hv.isClosed_compl.preimage
      (continuous_const_smul _))), ⟨x,hx,mem_iInter.mpr bad⟩, ?_⟩
    intro h y hy
    refine ⟨inv h y hy.1,mem_iInter.mpr fun g => ?_⟩
    change g.val • h.val • y ∉ V
    rw [← mul_smul]
    exact mem_iInter.mp hy.2 (g*h)
  obtain ⟨y,hy,hyV⟩ := hV
  have hyR : y ∈ R := (minimal.eq_of_le mem sub).symm ▸ hy
  have miss : (1 : G) • y ∉ V := mem_iInter.mp hyR.2 (1 : H)
  exact miss (by simpa)

private lemma finite_translates (H : Subgroup G) [H.FiniteIndex]
    (hm : MulAction.IsMinimal G X) {P : Set X} (hc : IsClosed P) (hne : P.Nonempty)
    (inv : ∀ h : H, ∀ x ∈ P, (h:G) • x ∈ P) :
    (interior P).Nonempty ∧ ∃ F : Finset G, ∀ x : X, ∃ g ∈ F, g⁻¹ • x ∈ P := by
  let : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  choose c h using (QuotientGroup.mk_surjective (s := H))
  let V (i : G ⧸ H) := (fun x : X => (c i)⁻¹ • x) ⁻¹' P
  have closed (i) : IsClosed (V i) := hc.preimage (continuous_const_smul _)
  have cover : (⋃ i, V i) = univ := by
    obtain ⟨y,hy⟩ := hne
    have sub : MulAction.orbit G y ⊆ ⋃ i, V i := by
      rintro _ ⟨g,rfl⟩
      refine mem_iUnion.mpr ⟨↑g,?_⟩
      change (c ↑g)⁻¹ • g • y ∈ P
      rw [← mul_smul]
      exact inv ⟨_,QuotientGroup.eq.mp (h (↑g))⟩ y hy
    exact (isClosed_iUnion_of_finite closed).closure_eq.symm.trans
      ((MulAction.dense_orbit G y).mono sub).closure_eq
  constructor
  · obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed closed cover
    have sub : (fun z : X => (c i)⁻¹ • z) '' interior (V i) ⊆ P := by
      rintro _ ⟨y,hy,rfl⟩
      exact show y ∈ V i from interior_subset hy
    exact ⟨_,interior_maximal sub (isOpenMap_smul _ _ isOpen_interior) ⟨x,hx,rfl⟩⟩
  · refine ⟨Finset.univ.image c,fun x => ?_⟩
    obtain ⟨i,hi⟩ := iUnion_eq_univ_iff.mp cover x
    exact ⟨c i,Finset.mem_image_of_mem _ (Finset.mem_univ i),hi⟩

/-- A finite-index subgroup has a clopen minimal component. Finitely many
translates cover X, with no requirement that they be disjoint. -/
theorem minimal_component (H : Subgroup G) [H.FiniteIndex] (hm : MulAction.IsMinimal G X) :
    ∃ P : Set X, IsClopen P ∧ P.Nonempty ∧ (∀ h : H, ∀ x ∈ P, (h:G) • x ∈ P) ∧
      (∀ x ∈ P, ∀ V : Set X, IsOpen V → (P ∩ V).Nonempty → ∃ h : H, (h:G) • x ∈ V) ∧
      ∃ F : Finset G, ∀ x : X, ∃ g ∈ F, g⁻¹ • x ∈ P := by
  obtain ⟨P,hc,hn,inv,hits⟩ := minimal_closed (X := X) H
  obtain ⟨hint,cov⟩ := finite_translates H hm hc hn inv
  have ho : IsOpen P := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨y,hy⟩ := hint
    obtain ⟨h,hh⟩ := hits x hx (interior P) isOpen_interior ⟨y,interior_subset hy,hy⟩
    refine ⟨(fun z : X => h.val • z) ⁻¹' interior P, ?_,
      isOpen_interior.preimage (continuous_const_smul _), hh⟩
    intro z hz
    exact (inv_smul_smul h.val z) ▸ inv h⁻¹ _ (interior_subset hz)
  exact ⟨P,⟨hc,ho⟩,hn,inv,hits,cov⟩

end Paper8
