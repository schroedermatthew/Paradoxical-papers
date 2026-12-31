import Paper9.WorldLamp
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Countable
import Mathlib.Data.Fintype.Sigma

/-! Finite mask boxes, countability and explicit left Følner sets. -/
open Set Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.UniversalCase.Lamp
variable {G K : Type} [Group G] [Group K]

def box (S : Finset (Site G)) (u : G × (↥S → K)) : Lamp G K :=
  ⟨u.1,fun i => if h : i ∈ S then u.2 ⟨i,h⟩ else 1,
    S.finite_toSet.subset (by intro i hi; by_contra h; exact hi (dite_eq_right h))⟩

lemma box_inj (S : Finset (Site G)) : Function.Injective (box (K := K) S) := by
  intro a b h
  refine Prod.ext (congrArg Lamp.move h) ?_
  funext i
  simpa [box,i.property] using congrArg (fun z => z.mask i.val) h

lemma inside (S : Finset (Site G)) (a : Lamp G K) (h : ∀ i, i ∉ S → a.mask i = 1) :
    box S (a.move,fun i => a.mask i.val) = a := by
  refine Lamp.ext rfl ?_
  funext i
  by_cases hi : i ∈ S <;> simp [box,hi,h]

instance [Countable G] [Finite K] : Countable (Lamp G K) := by
  let f : (Σ S : Finset (Site G), G × (↥S → K)) → Lamp G K := fun z => box z.1 z.2
  have sur : Function.Surjective f := by
    intro a
    let S := a.support.toFinset
    refine ⟨⟨S,a.move,fun i => a.mask i.val⟩,inside S a ?_⟩
    exact fun i hi => not_ne_iff.mp fun h => hi (a.support.mem_toFinset.mpr h)
  exact sur.countable

theorem amenable [Finite K] (h : Amenable G) : Amenable (Lamp G K) := by
  let := Fintype.ofFinite K
  intro T ht ε pos
  obtain ⟨F,hf,b⟩ := h (T.image Lamp.move) (mem_image_of_mem _ ht) ε pos
  let S := T.biUnion fun a => F.biUnion fun g => a.support.toFinset.image (go g⁻¹)
  let B (A : Finset G) := (A ×ˢ (Finset.univ : Finset (↥S → K))).image (box S)
  have card (A : Finset G) : (B A).card = A.card * Fintype.card (↥S → K) := by
    unfold B
    rw [Finset.card_image_of_injective _ (box_inj S),card_product,card_univ]
  refine ⟨B F,(hf.product univ_nonempty).image _,?_⟩
  have sub : T * B F ⊆ B (T.image Lamp.move * F) := by
    intro z hz
    obtain ⟨a,ha,c,hc,rfl⟩ := mem_mul.mp hz
    obtain ⟨⟨g,k⟩,u,rfl⟩ := mem_image.mp hc
    have hg := (mem_product.mp u).1
    let d := a * box S (g,k)
    refine mem_image.mpr ⟨(d.move,fun i => d.mask i.val),
      mem_product.mpr ⟨mem_mul.mpr ⟨_,mem_image_of_mem _ ha,g,hg,rfl⟩,mem_univ _⟩,
      inside S d ?_⟩
    intro i hi
    have e : a.mask (go g i) = 1 := by
      by_contra ne
      exact hi (mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr ⟨g,hg,
        mem_image.mpr ⟨_,a.support.mem_toFinset.mpr ne,by simp⟩⟩⟩)
    simp [d,box,hi,e]
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card sub)) ?_
  rw [card,card,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  exact mul_lt_mul_of_pos_right b (by positivity)

end Paper9.UniversalCase.Lamp
