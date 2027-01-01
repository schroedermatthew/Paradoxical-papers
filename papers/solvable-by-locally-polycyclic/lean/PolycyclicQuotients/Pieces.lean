import PolycyclicQuotients.Window

/-! # Representatives for finite groups -/

noncomputable section
namespace PolycyclicQuotients
open scoped Classical Pointwise
variable {G : Type} [Group G]

/-- **Lemma 8.** For a finite group `D` one representative rule handles every move of `D`.
No auxiliary families are needed. -/
theorem finite_grid (D : Subgroup G) (fin : (↑D : Set G).Finite)
    (X : Type) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y) :
    ∃ rep : X → G, Reads G f rep ∧ (∀ x, rep x ∈ D) ∧
      ∀ x, ∀ d ∈ D, f (rep x • x) = f (rep (d • x) • d • x) := by
  have := Fintype.ofFinite Y
  let e := Fintype.equivFin Y
  have : Finite D := fin
  have := Fintype.ofFinite D
  have ex (p : D → Y) : ∃ k : D, ∀ l : D, e (p k) ≤ e (p l) := by
    obtain ⟨k,_,h⟩ := Finset.exists_min_image Finset.univ (fun k => e (p k)) ⟨1,Finset.mem_univ _⟩
    exact ⟨k,fun l => h l (Finset.mem_univ _)⟩
  choose pick hp using ex
  let pat (x : X) : D → Y := fun k => f (k.val • x)
  refine ⟨fun x => (pick (pat x)).val,⟨fin.toFinset,?_⟩,fun x => (pick _).property,?_⟩
  · intro x y h
    have q : pat x = pat y := funext fun k => h _ (fin.mem_toFinset.mpr k.property)
    simp only [q]
  · intro x d hd
    apply e.injective
    apply le_antisymm
    · have h := hp (pat x) (pick (pat (d • x)) * ⟨d,hd⟩)
      simpa [pat,mul_smul] using h
    · have h := hp (pat (d • x)) (pick (pat x) * ⟨d,hd⟩⁻¹)
      simpa [pat,mul_smul] using h

end PolycyclicQuotients
