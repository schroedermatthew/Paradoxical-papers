import Paper5.ReductionContract

namespace Paper5.Reduction
open Classical Finset
open scoped Pointwise
variable {G : Type} [Group G] {A B : Set G} {S : Finset G}

/-- Every infinite side of a finite cut can hold a translated copy
of the other side. -/
theorem reverse (e : Expands S) (a : Region A) :
    ∃ x : G, ∀ y ∉ A, x*y ∈ A := by
  by_contra no
  obtain ⟨D,hd,d⟩ := contract e a a.1
  have out (z : G) (hz : z ∈ A) (hn : z ∉ D) : z⁻¹ ∉ A := fun h => no ⟨_,d z hn hz h⟩
  obtain ⟨E,he,f⟩ := contract e a a.1.compl
  obtain ⟨x,hx,hne⟩ := a.2.exists_notMem_finite (hd.union he)
  have hi := out x hx fun h => hne (.inl h)
  have st (y : G) (hy : y ∈ A) : x*y ∈ A :=
    f x (fun h => hne (.inr h)) hx hi _ (fun h => h hy)
  have powers (n : ℕ) : x^(n+1) ∈ A := by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ']; exact st _ ih
  have nontorsion (n : ℕ) : x^(n+1) ≠ 1 := by
    intro eq
    have ee : x⁻¹ = x^(n+(n+1)) := by
      rw [pow_add,eq,mul_one]
      exact inv_eq_of_mul_eq_one_right (by rwa [← pow_succ'])
    apply hi
    rw [ee,← add_assoc]
    exact powers (n+n)

  have inj : Function.Injective (fun n : ℕ => x^n) := by
    have ne (n m : ℕ) (lt : n < m) : x^n ≠ x^m := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lt
      rw [show n.succ+k = n+(k+1) by omega,pow_add]
      exact fun h => nontorsion k (mul_left_cancel (h.symm.trans (mul_one _).symm))
    intro n m eq
    exact le_antisymm (le_of_not_gt (fun l => ne _ _ l eq.symm))
      (le_of_not_gt (fun l => ne _ _ l eq))
  obtain ⟨T,ht⟩ := a.1 {x⁻¹}
  apply spread e a inj T
  intro g hg
  have ex : ∃ n : ℕ, g * (x^n)⁻¹ ∉ A := by
    obtain ⟨K,hk⟩ := a.1 {g⁻¹}
    let L := K.finite_toSet.union (hd.preimage (mul_left_injective (g⁻¹)).injOn)
    have hj : Function.Injective (fun n : ℕ => x^(n+1)) :=
      fun _ _ h => Nat.succ.inj (inj h)
    obtain ⟨y,⟨n,rfl⟩,hy⟩ := (Set.infinite_range_of_injective hj).exists_notMem_finite L
    have h := out _ ((hk _ (fun t => hy (.inl t)) g⁻¹ (mem_singleton_self _)).mpr (powers n))
      (fun t => hy (.inr t))
    exact ⟨n+1,by simpa using h⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find ex ≠ 0 by
      intro h
      have bad := Nat.find_spec ex
      rw [h] at bad
      exact bad (by simpa using hg))
  have hg' := not_not.mp (Nat.find_min ex (show n < Nat.find ex by omega))
  refine ⟨n,?_⟩
  by_contra h
  have bad := (ht _ h _ (mem_singleton_self _)).mpr hg'
  apply Nat.find_spec ex
  rw [hn,pow_succ',mul_inv_rev,← mul_assoc]
  exact bad

end Paper5.Reduction
