import Paper7.RecurrentRay

/-! # Paper 7 §6.1. Cutting the right Cayley tree at a signed edge -/

noncomputable section
open Set Function Classical
namespace Paper7.Recurrent
variable {n : ℕ} {a b : Slot} {v : Γ}

@[simp] theorem edge_word (a : Slot) : (edge a).toWord = [a] := by
  simp [edge,FreeGroup.toWord_mk,FreeGroup.IsReduced.singleton.reduce_eq]

@[simp] theorem away_one (a : Slot) : Away a 1 := by simp [Away]
@[simp] theorem not_away_edge (a : Slot) : ¬Away a (edge a) := by simp [Away]

theorem head_step (a : Slot) (v : Γ) :
    (edge a * v).toWord =
      if v.toWord.head? = some (rev a) then v.toWord.tail else a :: v.toWord := by
  obtain ⟨i,b⟩ := a
  exact FreeGroup.toWord_mk_mul_eq i b v

theorem Away.cross (h : Away a v) :
    ¬Away (rev a) (edge (rev a) * v) := by
  rw [Away,head_step,rev_invol,ite_eq_right h]
  simp

theorem away_opposite (a : Slot) (v : Γ) :
    Away (rev a) (edge (rev a) * v) ↔ ¬Away a v := by
  constructor
  · exact fun k h => h.cross k
  · intro h
    by_contra ne
    have eq : v.toWord.head? = some a := not_ne_iff.mp h
    have fail : (edge (rev a) * v).toWord.head? = some (rev a) := not_ne_iff.mp ne
    rw [head_step,rev_invol,ite_eq_left eq] at fail
    have red := FreeGroup.isReduced_toWord (x := v)
    cases e : v.toWord with
    | nil => simp [e] at eq
    | cons c w =>
      rw [e] at red eq fail
      obtain rfl : c = a := Option.some.inj eq
      cases w with
      | nil => simp at fail
      | cons d w =>
        obtain rfl : d = rev c := Option.some.inj fail
        have bad := (FreeGroup.isReduced_cons_cons.mp red).1 rfl
        cases z : c.2 <;> simp [rev,z] at bad

/-- The only oriented edge leaving this half is the cut itself. -/
theorem Away.exit (h : Away a v) (k : ¬Away a (v * edge b)) : v = 1 ∧ b = a := by
  have e := not_ne_iff.mp k
  rw [reduced_step] at e
  split at e
  · rename_i eq
    have back := List.dropLast_append_getLast? _ eq
    have non : v.toWord.dropLast ≠ [] := by intro z; simp [z] at e
    exfalso
    exact h (by rw [← back,List.head?_append_of_ne_nil];exact e;exact non)
  · by_cases ne : v.toWord = []
    · rw [ne] at e
      exact ⟨FreeGroup.toWord_eq_nil_iff.mp ne,Option.some.inj e⟩
    · rw [List.head?_append_of_ne_nil] at e
      swap
      · exact ne
      exact (h e).elim

theorem Away.cost (h : Away a v) (n : ℕ) :
    lengthAt n (edge (rev a)*v) = (plan n (level n a)).length + lengthAt n v := by
  simp only [lengthAt,head_step,rev_invol a,ite_eq_right h,weight,List.map_cons,
    List.sum_cons,rev_level]

end Paper7.Recurrent