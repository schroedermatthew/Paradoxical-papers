import SubexponentialRanks.Centers
import SubexponentialRanks.Marks

/-! # Lemma 2. Mark the last eligible point before a center -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

namespace Orbit
variable {X : Type} {P : X → X} {L K : ℕ} {S A : X → Prop}

def marked (P : X → X) (S A : X → Prop) (K : ℕ) (x : X) :=
  S x ∧ ∃ i, i ≤ K ∧ A (P^[i] x) ∧ ∀ j, 0 < j → j ≤ i → ¬ S (P^[j] x)

theorem find_mark (hit : ∀ x, ∃ i, i ≤ K ∧ A (P^[i] x)) (x : X) (h : S x) :
    ∃ i, i ≤ K ∧ marked P S A K (P^[i] x) := by
  obtain ⟨i,b,c⟩ := hit x
  let T := (Finset.range (i+1)).filter fun j => S (P^[j] x)
  have mem (j) : j ∈ T ↔ j ≤ i ∧ S (P^[j] x) := by simp [T]
  have ne : T.Nonempty := ⟨0,(mem 0).mpr ⟨Nat.zero_le _,h⟩⟩
  let k := T.max' ne
  obtain ⟨l,s⟩ := (mem k).mp (T.max'_mem ne)
  refine ⟨k,l.trans b,s,i-k,by omega,by rwa [add,Nat.add_sub_of_le l],?_⟩
  intro j hj hi e
  rw [add] at e
  have u : k+j ≤ k := T.le_max' _ ((mem _).mpr ⟨by omega,e⟩)
  omega

theorem sparse (l : 0 < L) (sep : ∀ x i j, A (P^[i] x) → A (P^[j] x) → i < j → i+L < j)
    (K : ℕ) (S : X → Prop) (x : X) (n : ℕ) :
    ((Finset.range n).filter fun j => marked P S A K (P^[j] x)).card ≤ n/L+2 := by
  let T := (Finset.range n).filter fun j => marked P S A K (P^[j] x)
  have witness (j) (h : j ∈ T) : ∃ i, j ≤ i ∧ A (P^[i] x) ∧
      ∀ k, j < k → k ≤ i → ¬ S (P^[k] x) := by
    obtain ⟨_,_,t,_,a,b⟩ := Finset.mem_filter.mp h
    rw [add] at a
    refine ⟨j+t,by omega,a,fun k g q => ?_⟩
    have no := b (k-j) (by omega) (by omega)
    rwa [add,Nat.add_sub_of_le g.le] at no
  choose! f hf using witness
  let u (i : ℕ) := min (n/L+1) (f i/L)
  have strict (i) (hi : i ∈ T) (j) (hj : j ∈ T) (a : i < j) : u i < u j := by
    obtain ⟨_,s,g⟩ := hf i hi
    obtain ⟨b,t,_⟩ := hf j hj
    obtain ⟨m,r,_⟩ := Finset.mem_filter.mp hj
    have k : f i < j := lt_of_not_ge (fun q => g j a q r)
    have d := sep x _ _ s t (k.trans_le b)
    have e := Nat.div_le_div_right (k.trans (Finset.mem_range.mp m)).le (c := L)
    have q := Nat.div_le_div_right d.le (c := L)
    rw [Nat.add_div_right _ l] at q
    exact lt_min ((min_le_right _ _).trans_lt (Nat.lt_succ_of_le e))
      ((min_le_right _ _).trans_lt q)
  have bound : T.image u ⊆ Finset.range (n/L+2) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
  have inj : Set.InjOn u T := by
    intro i hi j hj e
    exact le_antisymm (le_of_not_gt fun g => (strict j hj i hi g).ne e.symm)
      (le_of_not_gt fun g => (strict i hi j hj g).ne e)
  simpa only [Finset.card_image_iff.mpr inj,Finset.card_range,T] using Finset.card_le_card bound

theorem lemma2 [MeasurableSpace X] [StandardBorelSpace X] {d : ℕ} (m : Measurable P)
    (h : Fibers P d) (free : ∀ x, Function.Injective fun i : ℕ => P^[i] x)
    (l : 2 ≤ L) (b : Measurable S) :
    ∃ M : X → Prop, Measurable M ∧ (∀ x, M x → S x) ∧
    (∀ x, S x → ∃ i, i ≤ J d L ∧ M (P^[i] x)) ∧
    ∀ x n, Marking.number M (fun j => P^[j] x) n ≤ (n:ℝ)/L + 2 := by
  obtain ⟨A,a,hit,sep⟩ := centers m h free L
  refine ⟨marked P S A (J d L),?_,fun _ e => e.1,find_mark hit,?_⟩
  · exact b.and (Measurable.exists fun i => measurable_const.and
      ((a.comp (m.iterate i)).and (Measurable.forall fun j =>
        measurable_const.imp (measurable_const.imp (b.comp (m.iterate j)).not))))
  intro x n
  have lp : 0 < L := by omega
  have w := sparse lp sep (J d L) S x n
  have le : ((n/L : ℕ) : ℝ) ≤ (n : ℝ)/L := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr lp)]
    exact_mod_cast Nat.div_mul_le_self n L
  unfold Marking.number
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr w).trans (by push_cast; linarith)

#print axioms lemma2

end Orbit
end SubexponentialRanks
