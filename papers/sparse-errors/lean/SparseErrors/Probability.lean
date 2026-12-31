import SparseErrors.Shape

/-! # §3. Counting bad priority assignments without any independence between tests -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Priority
variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}

def wins (u : I → Fin J) (i : I) := ∀ j, j ≠ i → u i < u j

def events (i : I) (J : ℕ) := Finset.univ.filter fun u : I → Fin J => wins u i

/-- Swapping two keys preserves the number of assignments with a given strict winner. -/
theorem exchange (J : ℕ) (i j : I) : (events i J).card = (events j J).card := by
  have le (a b : I) : (events a J).card ≤ (events b J).card := by
    apply Finset.card_le_card_of_injOn (fun u => u ∘ Equiv.swap a b)
    · intro u hu
      have w := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun t h => ?_⟩
      have ne : Equiv.swap a b t ≠ a := fun e =>
        h ((Equiv.swap a b).injective (e.trans (Equiv.swap_apply_right a b).symm))
      simpa [Function.comp] using w _ ne
    · intro u _ v _ eq
      funext t
      simpa using congrFun eq (Equiv.swap a b t)
  exact le_antisymm (le i j) (le j i)

/-- For a fixed pair, free the first tied coordinate and retain its old
value at the second. This counts at most a 1/J fraction. -/
theorem pair_bound (a b : I) (ne : a ≠ b) (J : ℕ) :
    J * (Finset.univ.filter (fun u : I → Fin J => u a = u b)).card ≤
      Fintype.card (I → Fin J) := by
  let E := Finset.univ.filter (fun u : I → Fin J => u a = u b)
  let f (z : Fin J × ↥E) := Function.update z.2.val a z.1
  have inj : Function.Injective f := by
    rintro ⟨k,u⟩ ⟨l,v⟩ he
    have ev (t) : Function.update u.val a k t = Function.update v.val a l t := congrFun he t
    have h (t) (e : t ≠ a) : u.val t = v.val t := by simpa [e] using ev t
    apply Prod.ext (by simpa using ev a)
    apply Subtype.ext
    funext t
    by_cases e : t = a
    · subst t
      exact (Finset.mem_filter.mp u.prop).2.trans ((h b ne.symm).trans
        (Finset.mem_filter.mp v.prop).2.symm)
    exact h t e
  have c := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at c
  exact c

def ties (I : Type) [Fintype I] [DecidableEq I] (J : ℕ) :=
  Finset.univ.filter (fun u : I → Fin J => ∃ a b, a ≠ b ∧ u a = u b)

theorem tie_bound (I : Type) [Fintype I] [DecidableEq I] (J : ℕ) :
    J * (ties I J).card ≤ Fintype.card I * Fintype.card I * Fintype.card (I → Fin J) := by
  let E (z : I × I) := Finset.univ.filter (fun u : I → Fin J => z.1 ≠ z.2 ∧ u z.1 = u z.2)
  have sub : ties I J ⊆ Finset.univ.biUnion E := by
    intro u hu
    obtain ⟨a,b,e,l⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_biUnion.mpr ⟨(a,b),Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,e,l⟩⟩
  have h := Nat.mul_le_mul_left J ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
  rw [Finset.mul_sum] at h
  apply h.trans
  have e : Fintype.card I * Fintype.card I * Fintype.card (I → Fin J) =
      ∑ _ : I × I, Fintype.card (I → Fin J) := by simp
  rw [e]
  apply Finset.sum_le_sum
  rintro ⟨a,b⟩ _
  by_cases ne : a = b
  · simp [E,ne]
  · simpa [E,ne] using pair_bound a b ne J

/-- The common keys occupy more than 1−1/(2h) of the tested keys.
Taking a sufficiently large alphabet makes all ties together cost at most 1/(2h). -/
theorem failure_bound [Nonempty I] (A : Finset I) (h : ℕ)
    (common : 2*h*(Fintype.card I - A.card) < Fintype.card I)
    (big : 2*h*(Fintype.card I*Fintype.card I) ≤ J) :
    h * (Finset.univ.filter (fun u : I → Fin J => ¬ ∃ i ∈ A, wins u i)).card ≤
      Fintype.card (I → Fin J) := by
  let n := Fintype.card I
  let t := Fintype.card (I → Fin J)
  have pos : 0 < n*n := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have budget : 2*h*(ties I J).card ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← Nat.mul_assoc,Nat.mul_comm (n*n)]
    exact (Nat.mul_le_mul_right _ big).trans (tie_bound I J)
  let i : I := Classical.arbitrary I
  have eq (s : Finset I) : (∑ j ∈ s, (events j J).card) = s.card * (events i J).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun j _ => exchange J j i)
  have win : n * (events i J).card ≤ t := by
    have disj : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint (fun j => events j J) := by
      intro a _ b _ ne
      apply Finset.disjoint_left.mpr
      intro u ha hb
      exact lt_asymm ((Finset.mem_filter.mp ha).2 b ne.symm) ((Finset.mem_filter.mp hb).2 a ne)
    have lo := Finset.card_le_univ ((Finset.univ : Finset I).biUnion fun j => events j J)
    rw [Finset.card_biUnion disj,eq,Finset.card_univ] at lo
    exact lo
  let bad := Finset.univ \ A
  have outside : 2*h*(bad.biUnion (fun j => events j J)).card ≤ t := by
    have c := Finset.card_biUnion_le (s := bad) (t := fun j => events j J)
    have num : bad.card = n-A.card := by simp [bad,Finset.card_sdiff,n]
    rw [eq,num] at c
    refine (Nat.mul_le_mul_left _ c).trans ?_
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ common.le).trans win
  have sub : Finset.univ.filter (fun u : I → Fin J => ¬ ∃ i ∈ A, wins u i) ⊆
      ties I J ∪ bad.biUnion (fun j => events j J) := by
    intro u hu
    by_cases tie : u ∈ ties I J
    · exact Finset.mem_union_left _ tie
    obtain ⟨a,ha,lo⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
    have w : wins u a := by
      intro b ne
      exact lt_of_le_of_ne (lo b (Finset.mem_univ _)) fun e =>
        tie (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b,ne.symm,e⟩)
    have na : a ∉ A := fun e => (Finset.mem_filter.mp hu).2 ⟨a,e,w⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨a,Finset.mem_sdiff.mpr ⟨ha,na⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩⟩)
  have z := Nat.mul_le_mul_left h ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
  rw [Nat.mul_add] at z
  rw [Nat.mul_assoc] at budget outside
  change _ ≤ t
  omega

end Priority
end SparseErrors
