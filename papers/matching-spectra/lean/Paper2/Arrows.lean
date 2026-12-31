import Paper2.Spectra

/-! §8.2. Retain old slots at nonterminal sources. Send all other
source copies on their designated arrows. -/
noncomputable section
open Classical
namespace Paper2.Graph
variable {V I : Type*} [TopologicalSpace V] [Fintype I] {G : Graph V I} {k : ℕ}
  {A : Set V}

structure ArrowData (G : Graph V I) (A : Set V) (k : ℕ) where
  interior : Set V
  inside : interior ⊆ A
  clopen : IsClopen interior
  old : V → I → ℕ
  valid : G.Valid old
  locally : IsLocallyConstant old
  full : ∀ x ∈ interior, ∑ i, old x i = k
  bound : ∀ x, ∑ i, old x i ≤ k
  arrow : V → I → ℕ
  edges : G.Valid arrow
  localArrow : IsLocallyConstant arrow
  outgoing : ∀ x ∈ A, x ∉ interior → ∑ i, arrow x i = 1
  incoming : ∀ x ∉ A, (∑ i, arrow x i) = 0 ∨
    (∑ i, arrow x i) = 1 ∧ (∑ i, old x i) = 0

namespace ArrowData
variable (D : G.ArrowData A k)

def keep (x : V) (i : I) :=
  if x ∈ D.interior ∨ G.turn i x ∈ D.interior then D.old x i else 0

theorem keep_valid : G.Valid D.keep := by
  constructor
  · intro x i hx
    simp [keep,D.valid.off _ _ hx]
  · intro x i hx
    simp [keep,G.invol,D.valid.symm _ _ hx,or_comm]

theorem keep_lc : IsLocallyConstant D.keep := by
  apply locallyConstant_pi
  intro i
  have h := D.clopen.union (D.clopen.preimage (G.turn i).continuous)
  have hl := lc_if h (D.locally.comp fun r => r i) (.const 0)
  convert hl using 1
  funext x
  by_cases h : x ∈ D.interior ∨ G.turn i x ∈ D.interior <;> simp [keep,h]

include D in
theorem offers : ∃ w, G.Offers A w k := by
  let w := fun x i => D.keep x i + k * D.arrow x i
  have he (x : V) : (∑ i, w x i) = (∑ i, D.keep x i) + k * ∑ i, D.arrow x i := by
    simp [w,Finset.sum_add_distrib,Finset.mul_sum]
  refine ⟨w,⟨⟨?_,?_⟩,D.keep_lc.comp₂ D.localArrow (fun u v i => u i + k * v i),?_,?_⟩⟩
  · intro x i hx
    simp [w,D.keep_valid.off _ _ hx,D.edges.off _ _ hx]
  · intro x i hx
    simp [w,D.keep_valid.symm _ _ hx,D.edges.symm _ _ hx]
  · intro x hx
    rw [he]
    by_cases hi : x ∈ D.interior
    · simp [keep,hi,D.full x hi]
    · simp [D.outgoing x hx hi]
  · intro x hx
    have hu : (∑ i, D.keep x i) ≤ ∑ i, D.old x i :=
      Finset.sum_le_sum (fun i _ => by unfold keep; split <;> simp)
    rw [he]
    rcases D.incoming x hx with hz | ⟨h1,h0⟩
    · simpa [hz] using hu.trans (D.bound x)
    · rw [h0] at hu
      simp [h1,Nat.eq_zero_of_le_zero hu]

end ArrowData
end Paper2.Graph
