import SparseErrors.Classes
import SparseErrors.Minimize

/-! # §2. Reading each proposed new label at its site -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Experiment

variable {P : Type} [MeasurableSpace P] [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- Transfer the label of each block of affected centers to the site they
share. If the site is read by no center in A any available value suffices. -/
theorem at_sites (R : Finset G) (one : 1 ∈ R) (A : Set X) (ma : MeasurableSet A)
    (u : X → ℕ) (mu : Measurable u)
    (uniq : ∀ x, ∀ a b : ↥R, u (a.val • x) = u (b.val • x) → a.val • x = b.val • x)
    (n : ℕ) (c : X → P) (mc : Measurable c)
    (stable : ∀ x y, (Priority.classes R one A ma u mu uniq n).rel x y → c x = c y) :
    ∃ v : X → P, Measurable v ∧
      ∀ x ∈ A, ∀ g ∈ R, u (g • x) = n → v (g • x) = c x := by
  let ok (i : ↥R) (z : X) := ∀ j : ↥R, j.val⁻¹ • z ∈ A → i.val⁻¹ • z ∈ A
  have test (i) : Measurable (ok i) := Measurable.forall fun j : ↥R =>
    (ma.mem.comp (measurable_const_smul j.val⁻¹)).imp
      (ma.mem.comp (measurable_const_smul i.val⁻¹))
  have ex (z) : ∃ i, ok i z := by
    by_cases e : ∃ i : ↥R, i.val⁻¹ • z ∈ A
    · exact ⟨e.choose,fun _ _ => e.choose_spec⟩
    exact ⟨⟨1,one⟩,fun j h => (e ⟨j,h⟩).elim⟩
  obtain ⟨v,mv,hv⟩ := Priority.first (fun i z => c (i.val⁻¹ • z))
    (fun i => mc.comp (measurable_const_smul _)) ok test ex
  refine ⟨v,mv,?_⟩
  intro x hx g hg col
  obtain ⟨i,h,e⟩ := hv (g • x)
  rw [e]
  exact stable _ _ (.inr ⟨h ⟨g,hg⟩ (by simpa),hx,i,⟨g,hg⟩,
    smul_inv_smul _ _,by rw [smul_inv_smul,col]⟩)

end Experiment
end SparseErrors
