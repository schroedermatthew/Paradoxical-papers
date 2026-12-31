import Paper7.StoneAugmentMark

/-! # Stone comparison. A pass at one depth and one bit -/

noncomputable section
open Function Set Classical
namespace Paper7.Stone.Ports
variable {V : Type} [TopologicalSpace V] (P : Ports V)
    (s : V → Option (Fin 3)) (b : Bool) (d : ℕ)

theorem update_change : P.Change s (P.update s b d) b d := by
  have seen {x : V} (h : s x ≠ P.update s b d x) :
      ∃ k ≤ d, P.Mark s b d k x := by
    by_cases hx : ∃ i, P.selected s b d x i
    · obtain ⟨i,hi⟩ := hx
      exact ⟨i.val,Nat.le_of_lt_succ i.isLt,hi⟩
    · exact (h (show P.update s b d x = s x from ite_eq_right hx).symm).elim
  constructor
  · intro x empty
    by_contra old
    obtain ⟨k,le,m⟩ := seen (show s x ≠ P.update s b d x from by rwa [empty])
    rw [m.chosen le] at empty
    contradiction
  · intro x old h
    have m : P.Mark s b d 0 x := by rw [Mark];exact ⟨old,h⟩
    rw [m.chosen (Nat.zero_le _)]
    exact Option.some_ne_none _
  · intro x i old ne
    obtain ⟨k,le,m⟩ := seen (x := x) fun e => ne (e.symm.trans old)
    cases k with
    | zero => rw [Mark] at m;simp [old] at m
    | succ k =>
      rw [Mark] at m
      obtain ⟨j,e,link,prev,offer⟩ := m
      obtain rfl := Option.some.inj (old.symm.trans e)
      exact ⟨link,(prev.chosen (by omega)).trans (congrArg some offer)⟩
  · intro x i fresh ne _
    obtain ⟨k,le,m⟩ := seen (x := x) fun e => ne (e.trans fresh)
    have eq := Option.some.inj ((m.chosen le).symm.trans fresh)
    have h := P.offer_mem s b _ (m.suffix le)
    rw [eq] at h
    cases e : d-k with
    | zero =>
      rw [e,Menu] at h
      exact .inr h.2
    | succ j =>
      rw [e,Menu] at h
      have used := h.2.1
      have moved := (m.onward eq used).changes (by omega)
      exact .inl ⟨used,fun h => moved (used.2.trans h.symm)⟩

end Paper7.Stone.Ports