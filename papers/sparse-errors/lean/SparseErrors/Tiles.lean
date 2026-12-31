import SparseErrors.Spread
import SparseErrors.Block
import SparseErrors.Selection

/-! # §3.1. From small-boundary partitions to enlargement on the whole space -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Tiles
open Accounting

def edge (S : Finset G) {L : Finset G} (u : Approximation X L) (x : X) :=
  (block u x).filter fun z => ∃ s ∈ S, ¬ u.rel z (s • z)

variable [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- Pull back the partition by old representatives. A failing source
is a D-translate of a point in the boundary of its target part. -/
theorem step {D T L S : Finset G} {h : ℕ} (pos : 0 < h) (inc : D*T*D ⊆ S)
    (r : Approximation X D) (u : Approximation X L)
    (small : ∀ z, h * D.card * (edge S u z).card ≤ (block u z).card) :
    ∃ s : Approximation X (D*L*D), (∀ x y, r.rel x y → s.rel x y) ∧
      ∃ m, BorelTransfer (L*D) (errors s.rel T) Set.univ h m := by
  obtain ⟨p,mp,reaches,same⟩ := Priority.representatives r
  have hit (x) := r.moves _ _ (reaches x)
  let s : Approximation X (D*L*D) := {
    rel := fun x y => u.rel (p x) (p y)
    eqv := ⟨fun x => u.eqv.refl _,u.eqv.symm,u.eqv.trans⟩
    borel := u.borel.preimage ((mp.comp measurable_fst).prodMk (mp.comp measurable_snd))
    moves := by
      intro x y e
      obtain ⟨a,ha,ea⟩ := hit x
      obtain ⟨b,hb,eb⟩ := hit y
      obtain ⟨l,hl,el⟩ := u.moves _ _ e
      exact ⟨_,Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr ⟨_,r.symm b hb,_,hl,rfl⟩,_,ha,rfl⟩,
        by rw [mul_smul,ea,mul_smul,el,← eb,inv_smul_smul]⟩
    one := Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr ⟨_,r.one,_,u.one,rfl⟩,_,r.one,by simp⟩
    symm := by
      intro g hg
      obtain ⟨ab,k,c,hc,rfl⟩ := Finset.mem_mul.mp hg
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp k
      exact Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr
        ⟨_,r.symm _ hc,_,u.symm _ hb,rfl⟩,_,r.symm _ ha,by simp [mul_assoc]⟩ }
  refine ⟨s,fun x y e => (show u.rel (p x) (p y) by rw [same x y e]; exact u.eqv.refl _),?_⟩
  let sources (y : X) := D • edge S u y
  apply uniform_transfer (s.borel.errors_measurable T) (Set.subset_univ _) _ _ pos
    (fun x => block u (p x)) sources
  · simp only [mem_block]
    exact u.borel.mem.comp ((mp.comp measurable_fst).prodMk measurable_snd)
  · exact fun _ _ => ⟨_,(mem_block _ _ _).mpr (u.eqv.refl _)⟩
  intro x hx y hy
  obtain ⟨a,ha,ea⟩ := hit x
  have e := (mem_block u _ _).mp hy
  obtain ⟨l,hl,el⟩ := u.moves _ _ e
  refine ⟨trivial,Finset.mem_image.mpr ⟨_,Finset.mem_mul.mpr ⟨_,hl,_,ha,rfl⟩,
    by rw [mul_smul,ea,el]⟩,?_,?_⟩
  · obtain ⟨t,ht,fail⟩ := hx
    obtain ⟨b,hb,eb⟩ := hit (t • x)
    have bad : p x ∈ edge S u y := by
      refine Finset.mem_filter.mpr ⟨(mem_block _ _ _).mpr (u.eqv.symm e),_,
        inc (Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr ⟨_,hb,_,ht,rfl⟩,_,r.symm _ ha,rfl⟩),?_⟩
      rw [mul_smul,← ea,inv_smul_smul,mul_smul,eb,ea]
      exact fail
    have w := Finset.smul_mem_smul (r.symm _ ha) bad
    rwa [← ea,inv_smul_smul] at w
  · have eq : block u (p x) = block u y := by
      ext z
      rw [mem_block,mem_block]
      exact ⟨u.eqv.trans (u.eqv.symm e),u.eqv.trans e⟩
    rw [eq]
    exact (Nat.mul_le_mul_left h (Finset.card_smul_le ..)).trans (by
      rw [← Nat.mul_assoc]
      exact small y)

end Tiles
end SparseErrors
