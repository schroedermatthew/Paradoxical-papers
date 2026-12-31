import Paper7.OppositeGrade
import Paper7.MeetingScore

/-! # Paper 7, §15.1. Every bounded routing has opposite crossings

At an unmarked center, follow an input witness past all stationary
steps. If no witness continues, every input must be the last active
letter of the unique word ending there. This is impossible with two
distinct inputs. The argument permits repeated visits and arbitrary
choices of words, with no geodesic assumption.
-/

noncomputable section
open Function Set Classical Paper7.Threshold
namespace Paper7.TreeGame.Fine.Choice

variable {n r : ℕ} {f : X n → X n} (s : Choice n r f)

private def stopped (x : X n) (a : List (Palette n)) := ∀ i ∈ a, turn i x = x

private theorem run_stopped {x : X n} {a : List (Palette n)} (h : stopped x a) :
    run a x = x := by
  induction a with
  | nil => exact run_nil _
  | cons i a ih =>
    rw [run_cons,ih (fun j hj => h j (List.mem_cons_of_mem i hj))]
    exact h _ List.mem_cons_self

private theorem next_step (x : X n) (a : List (Palette n)) :
    stopped x a ∨ ∃ d i b, a = d ++ i :: b ∧ run b x = x ∧ (star x).has i := by
  induction a with
  | nil => exact .inl (by simp [stopped])
  | cons i a ih =>
    rcases ih with h | ⟨d,j,b,e,eq,hj⟩
    · by_cases e : turn i x = x
      · exact .inl (by simp [stopped,e]; exact h)
      exact .inr ⟨[],i,a,rfl,run_stopped h,active.mp e⟩
    · exact .inr ⟨i::d,j,b,by rw [e]; rfl,eq,hj⟩

/-- At the final point read the word backwards through its stationary
suffix, i.e. from the left end of the product. -/
private def lastAt (x : X n) : List (Palette n) → Option (Palette n)
  | [] => none
  | i::w => if turn i x = x then lastAt x w else some i

private theorem last_eq {x : X n} {a : List (Palette n)} (h : stopped x a)
    {i : Palette n} (hi : (star x).has i) (b : List (Palette n)) :
    lastAt x (a ++ i :: b) = some i := by
  induction a with
  | nil => simp [lastAt,active.mpr hi]
  | cons j a ih =>
    rw [List.cons_append,lastAt,ite_eq_left (h _ List.mem_cons_self)]
    exact ih fun l hl => h l (List.mem_cons_of_mem _ hl)

theorem promote (hn : 2 ≤ n) (hi : Injective f) (x : X n) (unmarked : ¬s.Marked x)
    (k : ℕ) (hk : 1 ≤ k)
    (all : ∀ i ∈ (star x).inc, k ≤ s.crossingScore i x) :
    ∃ i ∈ (star x).out, k+1 ≤ s.crossingScore i (turn i x) := by
  have witness (i) (e : i ∈ (star x).inc) : s.Late i (turn i x) k := by
    have h := all i e
    unfold crossingScore at h
    split at h
    · exact (s.grade_ge _ _ hk).mp h
    omega
  by_contra no
  have forbid (i) (ha : (star x).has i) (hl : s.Late i x (k+1)) : False := by
    have use : s.Uses i x := (s.late_one i x).mp (s.late_monotone hl (by omega))
    have back : ¬s.Uses i (turn i x) := fun h => unmarked ⟨i,ha,use,h⟩
    have out : i ∈ (star x).out :=
      ha.resolve_left fun e => back ((s.late_one _ _).mp (s.late_monotone (witness i e) hk))
    have pos : 0 < s.routes.net s.routes.R i (turn i x) :=
      (s.net_pos i _ fun h => back h.1).mpr (by rw [invol]; exact use)
    apply no
    refine ⟨i,out,?_⟩
    rw [crossingScore,ite_eq_left pos,invol]
    exact (s.grade_ge _ _ (by omega)).mpr hl

  have ending (i) (e : i ∈ (star x).inc) :
      ∃ z, f z = x ∧ lastAt x (s.w z).val = some i := by
    obtain ⟨z,a,b,word,at_x,len⟩ := witness i e
    have arr : run (i::b) z = x := by rw [run_cons,at_x,invol]
    rcases next_step x a with h | ⟨d,j,v,eq,hv,hj⟩
    · refine ⟨z,?_,?_⟩
      · rw [← s.move]
        change run (s.w z).val z = x
        rw [word,run_append,arr,run_stopped h]
      · rw [word]
        exact last_eq h (.inl e) b
    · apply (forbid j hj _).elim
      refine ⟨z,d,v ++ i :: b,?_,?_,?_⟩
      · rw [word,eq,List.append_assoc,List.cons_append]
      · rw [run_append,arr,hv]
      · rw [List.length_append,List.length_cons]
        omega
  obtain ⟨i,ei,j,ej,ne⟩ := Finset.one_lt_card.mp (show 1 < (star x).inc.card by
    rw [(star x).sizeIn]; omega)
  obtain ⟨u,fu,lu⟩ := ending i ei
  obtain ⟨v,fv,lv⟩ := ending j ej
  obtain rfl := hi (fu.trans fv.symm)
  exact ne (Option.some.inj (lu.symm.trans lv))

theorem opposition {n r : ℕ} [NeZero n] (hn : 2 ≤ n) {f : X n → X n}
    (s : Choice n r f) (h : Within n r f) :
    ∃ (i : Palette n) (x : X n), (star x).has i ∧ s.Uses i x ∧ s.Uses i (turn i x) := by
  by_contra no
  have unseen (x : X n) : ¬s.Marked x := by
    rintro ⟨i,hi,hu,hv⟩
    exact no ⟨i,x,hi,hu,hv⟩
  exact score_impossible hn h.1 h.2.1 _ h.moves (complete_of_hits h.2.2.1)
    (s.routes.net s.routes.R) (s.routes.measurable_net _) (s.div_indicator h.2.1) r
    s.crossingScore s.measurable_crossingScore (fun x i _ => s.crossingScore_pos i x)
    (fun x i _ => s.crossingScore_le i x)
    (fun x k hk _ => s.promote hn h.2.1 x (unseen x) k hk)

end Paper7.TreeGame.Fine.Choice
