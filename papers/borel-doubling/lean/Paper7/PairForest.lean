import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Paper7.AutoComponents
import Paper7.AutoGreedy
import Paper7.Lists

/-! # Paper 7, §§8.2 and 10.2. The parent forest and the two list examples

Deleting the edge to a parent cuts off the finite past. Every infinite
simple path follows parents, and all such paths in one component agree
after discarding finite prefixes.
-/

open Function SimpleGraph Paper7.Pairing
namespace Paper7.Auto.Ranked

variable {I X : Type} (D : Ranked I X) (x : X)

private theorem rise (y : X) : D.r y < D.r (D.f y) := D.hr y

private theorem not_parent : D.f x ∉ past D.g D.a x := by
  rintro ⟨j,h⟩
  have a := rank_iterate D.g D.a D.r D.hr (D.f x) j
  rw [h] at a
  have b := D.rise x
  omega

private theorem inside {y : X} (ne : y ≠ x) :
    y ∈ past D.g D.a x ↔ D.f y ∈ past D.g D.a x := by
  constructor
  · rintro ⟨_|j,h⟩
    · exact (ne h).elim
    exact ⟨j,h⟩
  · rintro ⟨j,h⟩
    exact ⟨j+1,h⟩

/-- §8.2. The component of x after deleting its parent edge is precisely its past. -/
theorem cut_past (y : X) :
    ((Meet.graph D.f).deleteEdges {s(x,D.f x)}).Reachable y x ↔ y ∈ past D.g D.a x := by
  constructor
  · rintro ⟨p⟩
    suffices h : ∀ {v w}, ((Meet.graph D.f).deleteEdges {s(x,D.f x)}).Walk v w →
        w ∈ past D.g D.a x → v ∈ past D.g D.a x from h p ⟨0,rfl⟩
    intro v w q
    induction q with
    | nil => exact id
    | @cons v u w e _ ih =>
      intro hw
      have hu := ih hw
      obtain ⟨adj,ne⟩ := deleteEdges_adj.mp e
      rcases adj.2 with h | h
      · have nv : v ≠ x := by
          rintro rfl
          exact ne (by rw [← h]; rfl)
        exact (D.inside x nv).mpr (h.symm ▸ hu)
      · have nu : u ≠ x := by
          rintro rfl
          exact ne (by rw [← h,Sym2.eq_swap]; rfl)
        rw [← h]
        exact (D.inside x nu).mp hu
  · rintro ⟨j,h⟩
    induction j generalizing y with
    | zero => exact h ▸ Reachable.refl _
    | succ j ih =>
      have hy : D.f y ∈ past D.g D.a x := ⟨j,h⟩
      have a : y ≠ x := fun e => D.not_parent x (e ▸ hy)
      have b : y ≠ D.f x := by
        intro e
        exact D.not_parent x (e ▸ (D.inside x a).mpr hy)
      have c : y ≠ D.f y := fun e => (D.rise y).ne (congrArg D.r e)
      have edge : ((Meet.graph D.f).deleteEdges {s(x,D.f x)}).Adj y (D.f y) :=
        deleteEdges_adj.mpr ⟨⟨c,Or.inl rfl⟩,by simp [a,b]⟩
      exact edge.reachable.trans (ih (D.f y) h)

/-- §8.2. Each edge separates its endpoints, so no cycle occurs. -/
theorem acyclic : (Meet.graph D.f).IsAcyclic := by
  have h (v : X) : (Meet.graph D.f).IsBridge s(v,D.f v) :=
    isBridge_iff.mpr fun p => D.not_parent v ((D.cut_past v _).mp p.symm)
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro y z e
  rcases e.2 with rfl | rfl
  · exact h _
  · rw [Sym2.eq_swap]
    exact h _

/-- A ray cannot go down to a child. It would have to go down forever. -/
theorem follows_parent (p : ℕ → X) (inj : Injective p)
    (adj : ∀ i, (Meet.graph D.f).Adj (p i) (p (i+1))) (i : ℕ) :
    p (i+1) = D.f (p i) := by
  rcases (adj i).2 with e | e
  · exact e.symm
  have down (j : ℕ) : D.f (p (i+j+1)) = p (i+j) := by
    induction j with
    | zero => exact e
    | succ j ih =>
      rcases (adj (i+j+1)).2 with bad | good
      · have := inj (ih.symm.trans bad)
        omega
      exact good
  have h (j : ℕ) : D.r (p (i+j)) + j ≤ D.r (p i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have lt := D.rise (p (i+j+1))
      rw [down] at lt
      rw [← Nat.add_assoc i j 1]
      omega
  have := h (D.r (p i)+1)
  omega

/-- §8.2. From each vertex there is a unique simple ray. The forward
paths from vertices in a common component have a common tail. -/
theorem one_end :
    (∃! p : ℕ → X, p 0 = x ∧ Injective p ∧
      ∀ i, (Meet.graph D.f).Adj (p i) (p (i+1))) ∧
    (∀ y, (Meet.graph D.f).Reachable x y →
      ∃ i j : ℕ, ∀ k : ℕ, D.f^[k+i] x = D.f^[k+j] y) := by
  have inc : StrictMono (fun i : ℕ => D.r (D.f^[i] x)) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [iterate_succ_apply']
    exact D.rise _
  constructor
  · refine ⟨fun i => D.f^[i] x, ⟨rfl,fun _ _ h => inc.injective (congrArg D.r h),?_⟩,?_⟩
    · intro i
      change (Meet.graph D.f).Adj (D.f^[i] x) (D.f^[i+1] x)
      rw [iterate_succ_apply']
      exact ⟨fun e => (D.rise _).ne (congrArg D.r e),Or.inl rfl⟩
    · rintro p ⟨h,inj,adj⟩
      funext i
      induction i with
      | zero => exact h
      | succ i ih => rw [D.follows_parent p inj adj,ih,iterate_succ_apply']
  · intro y h
    obtain ⟨i,j,e⟩ := Meet.iff_reachable.mpr h
    exact ⟨i,j,fun k => by rw [iterate_add_apply,iterate_add_apply,e]⟩

end Paper7.Auto.Ranked

namespace Paper7.Pairing

/-- Figure 4. With three odd children in ascending order, the first two
pair together and the last pairs with their parent (the final slot). -/
theorem figure4 :
    let children := (Finset.univ : Finset (Fin 3))
    children.card + 1 = 4 ∧ (children.card + 1) % 2 = 0 ∧
    exchange children (some 0) = some 1 ∧ exchange children (some 2) = none := by
  let s := (Finset.univ : Finset (Fin 3))
  let c : Finset (WithTop (Fin 3)) := cell s
  let e := c.orderIsoOfFin rfl
  have up (j : Fin 3) (hj : (↑j : WithTop (Fin 3)) ∈ c)
      (he : (e.symm ⟨↑j,hj⟩).val % 2 = 0) :
      exchange s (some j) = (e ⟨(e.symm ⟨↑j,hj⟩).val+1, by
        have h := (e.symm ⟨↑j,hj⟩).isLt
        have g : c.card % 2 = 0 := even_cell s
        omega⟩).val := by
    let i := (e.symm ⟨↑j,hj⟩).val
    let j' : Fin c.card := ⟨if i % 2 = 0 then i+1 else i-1, by
      have h : i < c.card := (e.symm ⟨↑j,hj⟩).isLt
      have g : c.card % 2 = 0 := even_cell s
      split <;> omega⟩
    change (if _h : (↑j : WithTop (Fin 3)) ∈ c then (e j').val else ↑j) = (e _).val
    rw [dite_eq_left hj]
    congr 2
    apply Fin.ext
    exact ite_eq_left he
  have h (j : Fin 3) : (↑j : WithTop (Fin 3)) ∈ c := by exact some_cell.mpr (Finset.mem_univ _)
  have hc : c.sort = [↑(0:Fin 3),↑(1:Fin 3),↑(2:Fin 3),⊤] := by
    refine c.sortedLT_sort.eq_of_mem_iff ?_ ?_
    · rw [List.sortedLT_iff_pairwise]
      decide
    · intro i
      rw [Finset.mem_sort]
      cases i with
      | top => exact iff_of_true (none_cell.mpr (by decide)) (by simp)
      | coe v => exact iff_of_true (h v) (by simp only [List.mem_cons,List.not_mem_nil,
          or_false,WithTop.coe_ne_top,WithTop.coe_eq_coe]; omega)
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [up 0 (h _) (by simp [e,Finset.orderIsoOfFin_symm_apply,hc])]
    simp [e,Finset.orderEmbOfFin_apply,Finset.orderIsoOfFin_symm_apply,hc]
    rfl
  · rw [up 2 (h _) (by simp [e,Finset.orderIsoOfFin_symm_apply,hc])]
    simp [e,Finset.orderEmbOfFin_apply,Finset.orderIsoOfFin_symm_apply,hc]
    rfl

end Paper7.Pairing

namespace Paper7.Lists

/-- Figure 5. Height two is first for length two, last for length three,
then always internal with its ray successor. -/
theorem figure5 {X : Type} [MeasurableSpace X] {R : X → X → Prop}
    (r : Rays R) (x : X) (hx : r.height x = 2) :
    (r.cut 0).pos x = 0 ∧ (r.cut 1).pos x = 2 ∧
    ∀ k ≥ 2, (r.cut k).pos x = 2 ∧ (r.cut k).pos x + 1 < k + 2 ∧
      (r.cut k).next x = r.next x := by
  refine ⟨by simp [Rays.cut,hx],by simp [Rays.cut,hx],?_⟩
  intro k hk
  simp only [Rays.cut,hx,Nat.mod_eq_of_lt (show 2 < k+2 by omega)]
  exact ⟨trivial,by omega,trivial⟩

end Paper7.Lists
