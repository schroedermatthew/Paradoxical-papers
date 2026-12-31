import FiniteSeries.Words

/-! # §3.1. Collection and polynomial growth for commutative projected groups -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Alphabet
variable {Q : Type} [CommGroup Q]

/-- At weight one, the exponents in the collected word are just
the multiplicities of the letters, all bounded by the length. -/
theorem collect (S : Alphabet G) (π : G →* Q) (n : ℕ) {g : G}
    (hg : g ∈ S.T ^ n) : ∃ f : (↥S.T → ℕ), (∀ i, f i ≤ n) ∧
      π g = ∏ i, π i.val ^ f i := by
  induction n generalizing g with
  | zero =>
    simp only [pow_zero,Finset.mem_one] at hg
    exact ⟨fun _ => 0,by simp [hg]⟩
  | succ n ih =>
    rw [pow_succ] at hg
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨f,hf,eq⟩ := ih hx
    let a : ↥S.T := ⟨y,hy⟩
    refine ⟨fun i => f i + if i = a then 1 else 0,?_,?_⟩
    · intro i
      have := hf i
      dsimp only
      split <;> omega
    rw [map_mul,eq]
    simp only [pow_add,Finset.prod_mul_distrib]
    have d (i : ↥S.T) : π i.val ^ (if i = a then 1 else 0 : ℕ) =
        if i = a then π i.val else 1 := by split <;> simp
    simp_rw [d]
    rw [Finset.prod_ite_eq' _ a (fun i => π i.val)]
    simp [a]

/-- Explicit polynomial constant and exponent for every positive radius. -/
theorem abelian (S : Alphabet G) (π : G →* Q) :
    S.words.Polynomial π S.T.card := by
  refine ⟨2^S.T.card,?_⟩
  intro n hn
  let eval (f : ↥S.T → Fin (n+1)) := ∏ i, π i.val ^ (f i).val
  have inc : S.words.qball π n ⊆ Finset.univ.image eval := by
    intro t ht
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨f,hf,e⟩ := S.collect π n hg
    exact Finset.mem_image.mpr ⟨fun i => ⟨f i,Nat.lt_succ_of_le (hf i)⟩,
      Finset.mem_univ _,e.symm⟩
  apply (Finset.card_le_card inc).trans
  apply Finset.card_image_le.trans
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

end Alphabet
end FiniteSeries
