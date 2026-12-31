import Mathlib.GroupTheory.Coset.Basic
import Paper8.TowerDefs

/-! Section 4.1. Extend towers of H to the ambient group along right
cosets, retaining disjointness at each fixed coset label. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8.SubgroupCase

variable {G : Type} [Group G]

/-- Select a representative of the inverse left coset. This produces
a retraction up to the choice on H, equivariant for left H-translations. -/
lemma coordinate (H : Subgroup G) :
    ∃ r : G → H, ∀ (a : H) (x : G), r (a.val * x) = a * r x := by
  choose c hc using (QuotientGroup.mk_surjective (s := H))
  have h (x : G) : x * c (↑x⁻¹) ∈ H := by
    simpa using (QuotientGroup.eq.mp (hc (↑x⁻¹)).symm)
  refine ⟨fun x => ⟨_,h x⟩, ?_⟩
  intro a x
  apply Subtype.ext
  change a.val * x * c (↑(a.val * x)⁻¹) = a.val * (x * c (↑x⁻¹))
  rw [mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (H.inv_mem a.property), mul_assoc]

/-- If L is contained in H S, the inverse translates of tower levels
split into |S| families of pairwise disjoint subsets of G. -/
theorem cosets {H : Subgroup G} {p : ℕ} (tower : Towers H p) (S L : Finset G)
    (rep : ∀ z ∈ L, ∃ (a : H) (s : S), z = a.val * s.val) :
    ∃ (A : Fin p → Set G) (q : Fin p → G) (color : L → S),
      (∀ z : G, ∃ i, (q i)⁻¹ * z ∈ A i) ∧
      ∀ (l m : L) i j z, color l = color m →
        l.val * z ∈ A i → m.val * z ∈ A j → l = m ∧ i = j := by
  choose a s he using fun l : L => rep l.val l.property
  obtain ⟨r, hr⟩ := coordinate H
  let u (l : L) := (a l)⁻¹
  obtain ⟨B,q,sep,cov⟩ := tower (univ.image u)
  refine ⟨fun i => r ⁻¹' B i, fun i => (q i).val, s, ?_, ?_⟩
  · intro z
    obtain ⟨i,x,hx,hz⟩ := cov (r z)
    refine ⟨i, ?_⟩
    change r ((q i)⁻¹.val * z) ∈ B i
    rwa [hr, ← hz, inv_mul_cancel_left]
  · intro l m i j z hs hl hm
    have eq (k : L) : u k * r (k.val * z) = r ((s k).val * z) := by
      rw [he k, mul_assoc, hr]
      exact inv_mul_cancel_left _ _
    obtain ⟨ha,hij⟩ := sep _ (mem_image_of_mem u (mem_univ l)) _
      (mem_image_of_mem u (mem_univ m)) i j _ hl _ hm
      ((eq l).trans (by rw [hs, eq]))
    have heq : a l = a m := inv_injective ha
    exact ⟨Subtype.ext (by rw [he l, he m, heq, hs]), hij⟩

end Paper8.SubgroupCase
