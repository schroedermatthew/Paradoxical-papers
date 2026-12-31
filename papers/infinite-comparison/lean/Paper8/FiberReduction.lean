import Paper8.TowerDefs
import Paper8.Labels

/-! §8.1. Reducing comparison to one fiber, and choosing a sequence
of translates whose projected destinations are pairwise disjoint. -/

open Set
namespace Paper8

/-- The compact-source version of comparison in §1.1. The open sets
are open in the ambient space, even when the source has empty interior. -/
def ComparesOn (G : Type) {X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    (P V : Set X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (U : I → Set X) (g : I → G),
    (∀ i, IsOpen (U i)) ∧ (∀ x ∈ P, ∃ i, x ∈ U i) ∧
    (∀ i x, x ∈ U i → g i • x ∈ V) ∧
    ∀ i j x y, x ∈ U i → y ∈ U j → g i • x = g j • y → i = j

variable {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]

namespace Fiber

def Apart (D : Finset G) (y : Y) (t : ℕ → G) : Prop :=
  ∀ i j : ℕ, ∀ a ∈ D, ∀ b ∈ D, a • t i • y = b • t j • y → i = j

variable [MetricSpace X] [CompactSpace X] [MetricSpace Y] {ρ : X → Y}

omit [CompactSpace X] in
/-- §8.1. The old translates exclude only finitely many points of the
factor. Minimality allows us to move the chosen factor point off them. -/
theorem apart_sequence [Infinite Y] (hm : MulAction.IsMinimal G X)
    (hc : Continuous ρ) (hs : Function.Surjective ρ)
    (he : ∀ (g : G) x, ρ (g • x) = g • ρ x) (D : Finset G) (y : Y) :
    ∃ t, Apart D y t := by
  obtain ⟨x,hx⟩ := hs y
  let R (u v : G) := ∀ a ∈ D, ∀ b ∈ D, a • u • y ≠ b • v • y
  have fresh (S : Finset G) (_ : ∀ _ ∈ S, True) : ∃ v, True ∧ ∀ u ∈ S, R u v := by
    let bad (p : D × D × S) := p.2.1.val⁻¹ • p.1.val • p.2.2.val • y
    obtain ⟨z,hz⟩ := (finite_range bad).exists_notMem
    obtain ⟨w,hw⟩ := hs z
    obtain ⟨v,hv⟩ := (minimal_iff_hits G X).mp hm x (ρ ⁻¹' (range bad)ᶜ)
      ((finite_range bad).isClosed.isOpen_compl.preimage hc) ⟨w,show ρ w ∉ range bad by rwa [hw]⟩
    refine ⟨v,trivial,fun u hu a ha b hb eq => ?_⟩
    apply hv
    refine ⟨(⟨a,ha⟩,⟨b,hb⟩,⟨u,hu⟩),?_⟩
    change b⁻¹ • a • u • y = ρ (v • x)
    rw [he,hx,eq,inv_smul_smul]
  obtain ⟨t,_,ht⟩ := exists_seq_of_forall_finset_exists (fun _ => True) R fresh
  refine ⟨t,fun i j a ha b hb eq => ?_⟩
  rcases lt_trichotomy i j with lt|eq'|gt
  · exact (ht i j lt a ha b hb eq).elim
  · exact eq'
  · exact (ht j i gt b hb a ha eq.symm).elim

/-- Comparison into every neighborhood of y in the factor and one
comparison of the fiber into V give comparison of the entire space. -/
theorem reduce [ContinuousConstSMul G X] (hc : Continuous ρ)
    (he : ∀ (g : G) x, ρ (g • x) = g • ρ x) {y : Y}
    (hy : ∀ W : Set Y, IsOpen W → W.Nonempty → Compares G W)
    {V : Set X} (h : ComparesOn G (ρ ⁻¹' {y}) V) : Compares G V := by
  obtain ⟨I,fi,U,d,ho,cov,into,sep⟩ := h
  let W := (ρ '' (⋃ i, U i)ᶜ)ᶜ
  have hw : IsOpen W := ((isOpen_iUnion ho).isClosed_compl.isCompact.image hc).isClosed.isOpen_compl
  have yw : y ∈ W := by
    rintro ⟨x,hx,e⟩
    exact hx (mem_iUnion.mpr (cov x e))
  obtain ⟨J,fj,T,g,op,cover,inside,apart⟩ := hy W hw ⟨y,yw⟩
  let L (p : J × I) := (ρ ⁻¹' T p.1) ∩ ((fun x => g p.1 • x) ⁻¹' U p.2)
  refine ⟨J × I,inferInstance,L,fun p => d p.2 * g p.1,?_,?_,?_,?_⟩
  · exact fun p => ((op _).preimage hc).inter ((ho _).preimage (continuous_const_smul _))
  · intro x
    obtain ⟨j,hj⟩ := cover (ρ x)
    have hm : g j • x ∈ ⋃ i, U i := by
      by_contra hn
      exact inside j _ hj ⟨_,hn,he _ _⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact ⟨(j,i),hj,hi⟩
  · intro p x hx
    rw [mul_smul]
    exact into _ _ hx.2
  · rintro ⟨j,i⟩ ⟨l,k⟩ x z hx hz eq
    change (d i * g j) • x = (d k * g l) • z at eq
    rw [mul_smul,mul_smul] at eq
    have e := sep i k _ _ hx.2 hz.2 eq
    subst k
    refine Prod.ext (apart j l (ρ x) (ρ z) hx.1 hz.1 ?_) rfl
    rw [← he,← he,smul_left_cancel _ eq]

end Fiber
end Paper8
