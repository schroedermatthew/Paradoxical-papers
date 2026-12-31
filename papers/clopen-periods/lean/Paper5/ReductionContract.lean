import Paper5.ReductionEnds

/-! # Translates of the two sides of a cut

If the two finite boundaries face away from one another, one side
fits inside the other by a translation. The obstruction to reversing
the side would be an infinite region covered by finitely many translates
of a single cyclic semigroup. Expansion rules this out.
-/

namespace Paper5.Reduction
open Classical Finset
open scoped Pointwise
variable {G : Type} [Group G] {A B : Set G} {S : Finset G}

theorem contract_cuts (e : Expands S) (b : Cut B) (a : Cut A) :
    ∃ D : Set G, D.Finite ∧ ∀ x ∉ D, x ∈ B → x⁻¹ ∈ A → ∀ y ∉ A, x*y ∈ B := by
  obtain ⟨L,hl⟩ := a S
  obtain ⟨R,hr⟩ := b S
  obtain ⟨M,hm⟩ := b L
  obtain ⟨N,hn⟩ := a R
  refine ⟨(M : Set G) ∪ Inv.inv ⁻¹' (N : Set G),
    M.finite_toSet.union (N.finite_toSet.preimage inv_injective.injOn),?_⟩
  intro x hx hb ha y hy
  by_contra h
  let P (u : G) := u ∉ A ∧ x*u ∉ B
  have step (s : G) (hs : s ∈ S) (u : G) (hu : P u) : P (u*s) := by
    have l : u ∉ L := fun l => hu.2 ((hm x (fun z => hx (.inl z)) u l).mpr hb)
    have r : x*u ∉ R := by
      intro r
      have t := (hn x⁻¹ (fun z => hx (.inr z)) (x*u) r).mpr ha
      rw [inv_mul_cancel_left] at t
      exact hu.1 t
    exact ⟨fun k => hu.1 ((hl _ l _ hs).mp k),fun k =>
      hu.2 ((hr _ r _ hs).mp (by rwa [mul_assoc]))⟩
  have all (s : G) : ∀ u, P (u*s) ↔ P u := by
    have mem : s ∈ Subgroup.closure (S : Set G) := by rw [e.gen]; trivial
    induction mem using Subgroup.closure_induction with
    | mem s hs =>
      exact fun u => ⟨fun hu => by simpa using step _ (e.symm _ hs) _ hu, step s hs u⟩
    | one => simp
    | mul s t _ _ is it => intro u; rw [← mul_assoc,it,is]
    | inv s _ is => intro u; simpa using (is (u*s⁻¹)).symm
  have bad : P (x⁻¹) := by
    simpa using (all (y⁻¹ * x⁻¹) y).mpr (show P y from ⟨hy,h⟩)
  exact bad.1 ha

theorem contract (e : Expands S) (b : Region B) (a : Cut A) :
    ∃ D : Set G, D.Finite ∧ ∀ x ∉ D, x ∈ B → x⁻¹ ∈ A → ∀ y ∉ A, x*y ∈ B :=
  contract_cuts e b.1 a

theorem spread (e : Expands S) (a : Region A) {x : G}
    (hx : Function.Injective (fun n : ℕ => x^n)) (D : Finset G)
    (cov : ∀ g ∈ A, ∃ n : ℕ, g * (x^n)⁻¹ ∈ D) : False := by
  let k := 2*D.card
  let T := S^k
  obtain ⟨z,hz⟩ := deep a.1 a.2 T
  choose p hp using fun t : T => cov _ (hz t t.property)
  obtain ⟨M,hM⟩ := (univ.image p).exists_nat_subset_range
  let m := M+1
  let I (n : ℕ) := (range n).image (fun j : ℕ => x^j)
  have icard (n) : (I n).card = n := by
    rw [show I n = _ from rfl,card_image_of_injective _ hx,card_range]
  have sub : (T * I m).image (z * ·) ⊆ D * I (m+m) := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨t,ht,v,hv,rfl⟩ := mem_mul.mp hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    let r : T := ⟨t,ht⟩
    have bound := mem_range.mp (hM (mem_image.mpr ⟨r,mem_univ _,rfl⟩))
    have lt := mem_range.mp hi
    refine mem_mul.mpr ⟨_,hp r,_,mem_image.mpr ⟨p r + i,mem_range.mpr (by omega),rfl⟩,?_⟩
    rw [pow_add,mul_assoc,inv_mul_cancel_left]
    exact mul_assoc _ _ _
  have low (n : ℕ) : 4^n * m ≤ (S^n * I m).card := by
    induction n with
    | zero => simp [icard]
    | succ n ih =>
      rw [pow_succ',pow_succ' S,mul_assoc,mul_assoc]
      exact (Nat.mul_le_mul_left _ ih).trans (e.left _)
  have high := (card_le_card sub).trans card_mul_le
  rw [card_image_of_injective _ (mul_right_injective z),icard] at high
  have h := (low k).trans high
  have bad := Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self (n := k) (by decide : 1 < 4))
    (show 0 < m by omega)
  exact bad.not_ge (h.trans_eq (by dsimp [k]; ring))

end Paper5.Reduction
