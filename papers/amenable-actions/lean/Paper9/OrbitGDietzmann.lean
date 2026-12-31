import Paper9.EmbedPoly
import Mathlib.Data.Set.Finite.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Group

/-! Dietzmann's lemma. Move all occurrences of one letter to
the front, conjugating only the other letters. -/

open Set
open scoped Classical
noncomputable section
namespace Paper9.OrbitG

variable {G : Type} [Group G] {S : Set G}

def word (l : List S) : G := (l.map Subtype.val).prod

lemma factor (conj : ∀ g : G, ∀ x ∈ S, g * x * g⁻¹ ∈ S) (a : S) (l : List S) :
    ∃ w : List S, word l = a.val ^ l.count a * word w ∧
      w.length + l.count a = l.length := by
  induction l with
  | nil => exact ⟨[],by simp [word]⟩
  | cons b l ih =>
    obtain ⟨w,e,h⟩ := ih
    have eq : word (b :: l) = b.val * word l := rfl
    by_cases ba : b = a
    · subst b
      refine ⟨w,?_,?_⟩
      · rw [eq,e,List.count_cons_self,pow_succ',mul_assoc]
      · rw [List.count_cons_self,List.length_cons]; omega
    · let z := a.val ^ l.count a
      let c : S := ⟨z⁻¹ * b.val * z,by simpa using conj z⁻¹ b.val b.property⟩
      refine ⟨c :: w,?_,?_⟩
      · rw [eq,e,List.count_cons_of_ne ba]
        change b.val * (z * word w) = z * (z⁻¹ * b.val * z * word w)
        group
      · rw [List.count_cons_of_ne ba,List.length_cons,List.length_cons]; omega

lemma positive_word (tor : ∀ x ∈ S, IsOfFinOrder x) (g : G) (hg : g ∈ Subgroup.closure S) :
    ∃ w : List S, word w = g := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨[],rfl⟩
  | mul_left x hx y _ ih =>
    obtain ⟨w,rfl⟩ := ih
    exact ⟨⟨x,hx⟩ :: w,rfl⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨w,rfl⟩ := ih
    obtain ⟨n,hn,h⟩ := (tor x hx).exists_pow_eq_one
    have e : x ^ (n-1) = x⁻¹ := by
      apply mul_right_cancel (b := x)
      rw [← pow_succ,Nat.sub_add_cancel hn,h,inv_mul_cancel]
    refine ⟨List.replicate (n-1) ⟨x,hx⟩ ++ w,?_⟩
    simp [word,e]

private lemma counts {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (a : α) (l : List α) :
    Multiset.count a (l : Multiset α) = l.count a := by
  rw [Multiset.coe_count]
  have h : (instBEqOfDecidableEq : BEq α) = (inferInstance : BEq α) := by
    have ext : ∀ a b : BEq α, (∀ x y, a.beq x y = b.beq x y) → a = b := by
      rintro ⟨f⟩ ⟨g⟩ h
      exact congrArg BEq.mk (funext fun x => funext (h x))
    apply ext
    intro b c
    exact Bool.eq_iff_iff.mpr ((@beq_iff_eq α instBEqOfDecidableEq _ b c).trans beq_iff_eq.symm)
  rw [h]

theorem dietzmann (fin : S.Finite) (tor : ∀ x ∈ S, IsOfFinOrder x)
    (conj : ∀ g : G, ∀ x ∈ S, g * x * g⁻¹ ∈ S) :
    (Subgroup.closure S : Set G).Finite := by
  let : Fintype S := fin.fintype
  let N := ∑ x : S, orderOf x.val
  apply ((List.finite_length_le S N).image word).subset
  intro g hg
  obtain ⟨u,hu⟩ := positive_word tor g hg
  have exists' : ∃ n, ∃ w : List S, word w = g ∧ w.length = n := ⟨_,u,hu,rfl⟩
  obtain ⟨l,e,h⟩ := Nat.find_spec exists'
  have bound (a : S) : l.count a ≤ orderOf a.val := by
    by_contra! lt
    obtain ⟨w,ew,hw⟩ := factor conj a l
    let k := orderOf a.val
    let r := l.count a - k
    have pos : 0 < k := (tor _ a.property).orderOf_pos
    have less : (List.replicate r a ++ w).length < Nat.find exists' := by
      rw [List.length_append,List.length_replicate]
      dsimp [r,k]
      omega
    apply Nat.find_min exists' less
    refine ⟨_,?_,rfl⟩
    rw [← e,ew]
    have z : a.val ^ l.count a = a.val ^ r := by
      have eq : r + k = l.count a := Nat.sub_add_cancel lt.le
      calc
        _ = a.val ^ (r + k) := congrArg _ eq.symm
        _ = _ := by rw [pow_add,pow_orderOf_eq_one,mul_one]
    simp [word,z]
  refine ⟨l,?_,e⟩
  have total : ∑ a : S, l.count a = l.length := by
    simpa only [counts,Multiset.coe_card] using
      (Multiset.sum_count_eq_card (m := (l : Multiset S))
        (s := Finset.univ) fun x _ => Finset.mem_univ x)
  change l.length ≤ N
  rw [← total]
  exact Finset.sum_le_sum fun a _ => bound a

end Paper9.OrbitG
