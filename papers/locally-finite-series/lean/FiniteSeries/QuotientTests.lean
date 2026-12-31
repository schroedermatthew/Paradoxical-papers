import FiniteSeries.MixedTheorems

/-! # §5.1 and §6.2. Reading the alternatives with actual quotient groups -/

noncomputable section
namespace FiniteSeries.Rows
open Set Paint
open scoped Classical Pointwise

variable {P : Type} [Group P]

/-- One generating alphabet with a polynomial word bound suffices. -/
theorem candidate_polynomial (A : Alphabet P) (h : Generates A)
    (growth : Growth.Poly A.T) : Candidate P := by
  left
  intro V
  obtain ⟨c,d,b⟩ := growth
  obtain ⟨k,s⟩ := length h V
  refine ⟨c*(k+1)^d,d,fun n => ?_⟩
  have e : V^n ⊆ A.T^(k*n) := by
    rw [pow_mul];exact Finset.pow_subset_pow_left s
  apply (Finset.card_le_card e).trans
  apply (b _).trans
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

/-- A subnormal step phrased with the usual quotient group. -/
theorem quotient_step {K H : Subgroup P} [(K.subgroupOf H).Normal]
    (s : SeriesStep P K) (i : K ≤ H)
    (cond : Finite (H ⧸ K.subgroupOf H) ∨ IsCyclic (H ⧸ K.subgroupOf H)) :
    SeriesStep P H := by
  apply SeriesStep.extend s i (QuotientGroup.mk' (K.subgroupOf H)) _ cond
  exact fun x => QuotientGroup.eq_one_iff x

/-- Any finite subnormal series of finite and cyclic factors suffices.
This allows cyclic factors below one finite top factor in particular. -/
theorem candidate_series (s : SeriesStep P ⊤) : Candidate P := .inr (identity_over s)

/-- The subgroup below the polycyclic-by-finite quotient need only be torsion-free. -/
theorem candidate_extension (N : Subgroup P) [N.Normal]
    (t : ∀ x : N, IsOfFinOrder x → x = 1)
    (s : SeriesStep (P ⧸ N) ⊤) : Candidate P := by
  right
  refine ⟨P ⧸ N,_,QuotientGroup.mk' N,?_,s⟩
  intro x h e
  have u : x ∈ N := (QuotientGroup.eq_one_iff _).mp h
  exact congrArg Subtype.val (t ⟨x,u⟩ (lift_order _ _ e))

theorem for_kernel {G : Type} [Group G] (ex : ExcludesTests G)
    (N : Subgroup G) [N.Normal]
    (lf : ∀ S : Set G, S.Finite → S ⊆ N → (↑(Subgroup.closure S) : Set G).Finite)
    (c : Candidate (G ⧸ N)) (A : Alphabet G) (h : Generates A) :
    (¬ Ratio (fun n => (↑(short A N n) : Set G).ncard)) ∧
    ∀ H : ℕ → Subgroup G, (∀ i, (↑(H i) : Set G).Finite) → Monotone H →
      (∀ g ∈ N, ∃ a, g ∈ H a) → Stepwise A H →
      ¬ Ratio (fun n => (↑(H n) : Set G).ncard) := by
  have a := ex _ (QuotientGroup.mk' N) (Printed.local_ker lf) c A h
  rwa [QuotientGroup.ker_mk'] at a

#print axioms for_kernel

end FiniteSeries.Rows
