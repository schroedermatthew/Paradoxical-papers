import Paper8.ExampleSamples

/-! A box argument with multiplicities, valid for any commutative group
including groups with torsion. Wrap one exponent in the last position. -/

open Finset
open scoped Classical
noncomputable section
namespace Paper8.Sample

def Approx (G : Type) [Group G] : Prop :=
  ∀ L : Finset G, ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (p : I → G),
      ∀ g ∈ L, ∃ e : Equiv.Perm I, ∑ i, err (g * p i) (p (e i)) < ε * Fintype.card I

theorem rotate_cost {G : Type} {n : ℕ} (u v : Fin (n+1) → G)
    (ok : ∀ i : Fin (n+1), i.val < n → u i = v (finRotate _ i)) :
    ∑ i, err (u i) (v (finRotate _ i)) ≤ 1 := by
  rw [sum_eq_single_of_mem (Fin.last n) (mem_univ _)]
  · unfold err; split <;> norm_num
  · intro i _ hi
    have ht : i.val < n := by
      by_contra! le
      exact hi (Fin.ext (by simp; omega))
    simp [err,ok i ht]

theorem Approx.comm (G : Type) [CommGroup G] : Approx G := by
  intro L ε hε
  induction L using Finset.induction_on with
  | empty => exact ⟨Unit,inferInstance,inferInstance,fun _ => 1,by simp⟩
  | @insert a L _ ih =>
    obtain ⟨I,fi,ne,p,hp⟩ := ih
    obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
    have hn' : 1 < ε * ((n:ℝ)+1) := by
      rw [div_lt_iff₀ hε] at hn
      linarith
    have hi : (0:ℝ) < Fintype.card I := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
    let J := Fin (n+1)
    let f (u : I × J) := p u.1 * a ^ u.2.val
    refine ⟨I × J,inferInstance,inferInstance,f,?_⟩
    intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · refine ⟨Equiv.prodCongr (Equiv.refl _) (finRotate _),?_⟩
      rw [Fintype.sum_prod_type]
      have step (i : I) : ∑ j : J,
          err (g * f (i,j)) (f (i,finRotate _ j)) ≤ 1 := by
        apply rotate_cost (fun j => g * f (i,j)) (fun j => f (i,j))
        rintro ⟨j,hj⟩ hj'
        simp only [f,finRotate_of_lt hj',pow_succ']
        rw [mul_left_comm]
      refine lt_of_le_of_lt (sum_le_sum fun i _ => step i) ?_
      simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,J,Fintype.card_fin,
        Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      simpa only [mul_one,mul_left_comm] using mul_lt_mul_of_pos_left hn' hi
    · obtain ⟨e,he⟩ := hp g hg
      refine ⟨Equiv.prodCongr e (Equiv.refl _),?_⟩
      rw [Fintype.sum_prod_type]
      simp only [Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,f,← mul_assoc,err,mul_left_inj,
        sum_const,card_univ,nsmul_eq_mul,← mul_sum,Fintype.card_prod,Nat.cast_mul]
      rw [mul_comm _ (Fintype.card J : ℝ)]
      exact mul_lt_mul_of_pos_left he (by simp [J]; positivity)

end Paper8.Sample
