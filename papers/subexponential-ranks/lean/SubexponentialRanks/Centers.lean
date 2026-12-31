import SubexponentialRanks.OrbitBounds
import SubexponentialRanks.Coloring

/-! # Lemma 2. Strict local minima of the colors on a ray -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks

namespace Orbit
variable {X : Type} {P : X → X} {u : X → ℕ} {L : ℕ}

def center (P : X → X) (u : X → ℕ) (L : ℕ) (x : X) :=
  ∀ i : ℕ, i ≤ 2*L → i ≠ L → u (P^[L] x) < u (P^[i] x)

theorem add (P : X → X) (x : X) (a b : ℕ) : P^[a] (P^[b] x) = P^[b+a] x := by
  rw [add_comm,Function.iterate_add_apply]

theorem separated {x : X} {p q : ℕ} (a : center P u L (P^[p] x))
    (b : center P u L (P^[q] x)) (lt : p < q) : p+L < q := by
  by_contra! h
  have m := a (q+L-p) (by omega) (by omega)
  have n := b (p+L-q) (by omega) (by omega)
  rw [add,add,show p + (q+L-p) = q+L by omega] at m
  rw [add,add,show q + (p+L-q) = p+L by omega] at n
  exact m.not_ge n.le

theorem descent (different : ∀ x, ∀ j, 0 < j → j ≤ L → u x ≠ u (P^[j] x))
    (x : X) (k s : ℕ) (g : u (P^[s] x) ≤ k) (l : (k+1)*L ≤ s) :
    ∃ t, t ≤ s + k*L ∧ center P u L (P^[t] x) := by
  induction k generalizing s with
  | _ =>
    rw [Nat.succ_mul] at l
    by_cases c : center P u L (P^[s-L] x)
    · exact ⟨_,by omega,c⟩
    unfold center at c
    push Not at c
    obtain ⟨j,h,ne,z⟩ := c
    rw [add,add,show s-L+L = s by omega] at z
    let i := s-L+j
    have e : u (P^[i] x) ≠ u (P^[s] x) := by
      unfold i
      rcases lt_or_gt_of_ne ne with t|t
      · have a := different (P^[s-L+j] x) (L-j) (by omega) (by omega)
        rwa [add,show s-L+j+(L-j) = s by omega] at a
      · have a := (different (P^[s] x) (j-L) (by omega) (by omega)).symm
        rwa [add,show s+(j-L) = s-L+j by omega] at a
    have lt : u (P^[i] x) < u (P^[s] x) := lt_of_le_of_ne z e
    first
    | omega
    | rename_i k ih
      have t : i ≤ s+L ∧ s ≤ i+L := by unfold i; omega
      obtain ⟨w,hw,p⟩ := ih i (by omega) (by omega)
      exact ⟨w,by rw [Nat.succ_mul]; omega,p⟩

def J (d L : ℕ) := 2*(bound d L+1)*L

theorem centers [MeasurableSpace X] [StandardBorelSpace X] {d : ℕ} (m : Measurable P)
    (h : Fibers P d) (free : ∀ x, Function.Injective fun i : ℕ => P^[i] x) (L : ℕ) :
    ∃ A : X → Prop, Measurable A ∧
    (∀ x, ∃ i, i ≤ J d L ∧ A (P^[i] x)) ∧
    ∀ x i j, A (P^[i] x) → A (P^[j] x) → i < j → i+L < j := by
  obtain ⟨u,mu,b,e⟩ := coloring (locally m h L)
    (fun _ _ ⟨k,l,a⟩ => ⟨k,l,a.symm⟩) _ (fun x => (neighbors h L x).2)
  have diff (x : X) (j) (g : 0 < j) (l : j ≤ L) : u x ≠ u (P^[j] x) := by
    cases j with
    | zero => omega
    | succ j =>
      intro a
      have neq : 0 = j+1 := free x (e x _ ⟨j,by omega,.inl rfl⟩ a)
      omega
  refine ⟨center P u L,?_,?_,fun _ _ _ a k => separated a k⟩
  · exact Measurable.forall fun j => measurable_const.imp (measurable_const.imp
      (measurableSet_lt (mu.comp (m.iterate L)) (mu.comp (m.iterate j))).mem)
  intro x
  obtain ⟨i,l,a⟩ := descent diff x _ ((bound d L+1)*L) (b _) le_rfl
  refine ⟨i,l.trans ?_,a⟩
  unfold J
  rw [mul_assoc,two_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right L (Nat.le_succ _)) _

end Orbit
end SubexponentialRanks
