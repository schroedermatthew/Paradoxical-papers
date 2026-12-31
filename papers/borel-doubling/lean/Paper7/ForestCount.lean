import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Paper 7, §13.3. Edge counting in a forest

Count adjacencies from A to B with both endpoints tagged. On forgetting
the tags each ordered edge is counted at most once on the union and
once more on the intersection. Both induced subgraphs are forests.
-/

noncomputable section
open SimpleGraph Finset Classical
namespace Paper7.Comeager
variable {V : Type} (G : SimpleGraph V)

def links (A B : Finset V) :=
  (A ×ˢ B).filter fun p => G.Adj p.1 p.2

@[simp] theorem mem_links {A B : Finset V} {x y : V} :
    (x,y) ∈ links G A B ↔ (x ∈ A ∧ y ∈ B) ∧ G.Adj x y := by
  simp [links]

theorem swap_links (A B : Finset V) :
    (links G A B).card = (links G B A).card := by
  apply card_bij (fun p _ => p.swap)
  · rintro ⟨x,y⟩ h
    obtain ⟨⟨hx,hy⟩,he⟩ := (mem_links G).mp h
    exact (mem_links G).mpr ⟨⟨hy,hx⟩,he.symm⟩
  · exact fun _ _ _ _ eq => Prod.swap_injective eq
  · rintro ⟨y,x⟩ h
    obtain ⟨⟨hy,hx⟩,he⟩ := (mem_links G).mp h
    exact ⟨(x,y),(mem_links G).mpr ⟨⟨hx,hy⟩,he.symm⟩,rfl⟩

theorem forest_count (h : G.IsAcyclic) (s : Finset V) :
    (links G s s).card ≤ 2 * s.card := by
  let H := G.induce (s : Set V)
  have a : H.IsAcyclic := h.induce _
  have le : H.edgeSet.ncard ≤ Nat.card s :=
    le_of_le_of_eq (Nat.le_add_right _ _) a.ncard_edgeSet_add_card_connectedComponent
  have card : H.edgeFinset.card ≤ s.card := by
    rw [edgeFinset_card,Set.fintypeCard_eq_ncard]
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using le
  apply le_trans _ (Nat.mul_le_mul_left 2 card)
  rw [two_mul_card_edgeFinset]
  apply le_of_eq
  symm
  refine card_bij (fun p _ => (p.1.val,p.2.val)) ?_ ?_ ?_
  · rintro ⟨x,y⟩ e
    exact (mem_links G).mpr ⟨⟨x.property,y.property⟩,(mem_filter.mp e).2⟩
  · intro p _ q _ e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  · rintro ⟨x,y⟩ hxy
    obtain ⟨⟨hx,hy⟩,e⟩ := (mem_links G).mp hxy
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩

/-- The finite two-sided incidence bound. No disjointness assumption
on the two sets of underlying vertices is needed. -/
theorem forest_links (h : G.IsAcyclic) (A B : Finset V) :
    (links G A B).card ≤ A.card + B.card := by
  have u : links G A B ∪ links G B A ⊆ links G (A ∪ B) (A ∪ B) := by
    rintro ⟨x,y⟩
    simp only [mem_union,mem_links]
    tauto
  have i : links G A B ∩ links G B A ⊆ links G (A ∩ B) (A ∩ B) := by
    rintro ⟨x,y⟩
    simp only [mem_inter,mem_links]
    tauto
  have h₁ := (card_le_card u).trans (forest_count G h _)
  have h₂ := (card_le_card i).trans (forest_count G h _)
  have e := card_union_add_card_inter (links G A B) (links G B A)
  have f := card_union_add_card_inter A B
  have g := swap_links G A B
  omega

end Paper7.Comeager
