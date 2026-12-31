import Paper7.BinaryWordsClean
import Paper7.BinaryCounts

/-! # Paper 7, §15.5. The actual excursions in Proposition 6

The two arriving paths and the return word are exhibited at the type.
For each lift of the center their suffixes can be reversed to locate
the corresponding starts. The last step on the second path ends at
the starting point of a length-three path whose first step returns.
-/

noncomputable section
open Function Set Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame.Fine.Choice

variable {f : X 2 → X 2} (s : Choice 2 3 f)

/-- A last arrival on i, a middle arrival on j and the excursion on
the output c. Lists are written in product order. -/
def Excursion (x : X 2) (i j c : Palette 2) : Prop :=
  (∃ z b, (s.w z).val = i :: b ∧ run b z = turn i x ∧ f z = x) ∧
  (∃ y d, (s.w y).val = c :: j :: d ∧ run d y = turn j x ∧ f y = turn c x) ∧
  (∃ a, (s.w (turn c x)).val = a ++ [c] ∧ a.length = 2)

def ExcursionMark (hi : Injective f) (x : X 2) : Prop :=
  ∃ i ∈ (star x).inc, ∃ j ∈ (star x).inc, i ≠ j ∧
    0 < (s.binaryData hi).p i x ∧ 0 < (s.binaryData hi).p j x ∧
    ∃ c ∈ (star x).out, (s.binaryData hi).p c (turn c x) = 0 ∧ s.Excursion x i j c

theorem last_word (hi : Injective f) {x : X 2} {i : Palette 2}
    (h : 0 < (s.binaryData hi).L i (turn i x)) :
    ∃ z b, (s.w z).val = i :: b ∧ run b z = turn i x ∧ f z = x := by
  obtain ⟨z,a,b,hz,at_x,len⟩ := s.pos_L hi h
  obtain rfl := List.length_eq_zero_iff.mp len
  change (s.w z).val = i :: b at hz
  refine ⟨z,b,hz,at_x,?_⟩
  rw [← s.move]
  change run (s.w z).val z = x
  rw [hz,run_cons,at_x,invol]

theorem return_word (hi : Injective f) {x : X 2} {c : Palette 2}
    (h : 0 < (s.binaryData hi).F c (turn c x)) :
    ∃ a, (s.w (turn c x)).val = a ++ [c] ∧ a.length = 2 := by
  obtain ⟨z,a,b,hz,at_x,len⟩ := s.pos_F hi h
  have l := (s.w z).property
  rw [hz,List.length_append,List.length_cons] at l
  obtain rfl := List.length_eq_zero_iff.mp (show b.length = 0 by omega)
  rw [run_nil] at at_x
  rw [← at_x]
  exact ⟨a,hz,len⟩

theorem middle_word (hi : Injective f) (hs : s.Normal) {x : X 2} {j : Palette 2}
    (h : 0 < (s.binaryData hi).M j (turn j x)) :
    ∃ c y d, (s.w y).val = c :: j :: d ∧ run d y = turn j x ∧
      f y = turn c x ∧ 0 < (s.binaryData hi).L c x ∧ (star x).has c := by
  obtain ⟨t,m,e⟩ := read_count (k := mid) (u := s.V) h
  obtain ⟨c,y,d,eq,at_x,ht⟩ := s.read_middle m e
  have arr : run (j::d) y = x := by rw [run_cons,at_x,invol]
  change (s.w y).val = c :: j :: d at eq
  have act := hs.1 y [] c (j::d) eq
  rw [arr] at act
  have w : 0 < s.Wt t x := by
    change 0 < s.V t (Short.go (mid t) x)
    rw [e]
    exact m
  refine ⟨c,y,d,eq,at_x,?_,add_count (k := lst) s.nonneg_Wt w ht act,active.mp act⟩
  rw [← s.move]
  change run (s.w y).val y = turn c x
  rw [eq,run_cons,arr]

private theorem either_input {x : X 2} {i j c : Palette 2}
    (ei : i ∈ (star x).inc) (ej : j ∈ (star x).inc) (ne : i ≠ j)
    (ec : c ∈ (star x).inc) : c = i ∨ c = j := by
  have u : ({i,j} : Finset (Palette 2)) = (star x).inc := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl <;> assumption
    · simp [Star.sizeIn,ne]
  rw [← u] at ec
  simpa using ec

theorem marked_excursion (hi : Injective f) (hs : s.Normal) {x : X 2}
    (mark : (s.binaryData hi).BinaryMarked x) : s.ExcursionMark hi x := by
  obtain ⟨i,ei,j,ej,ne,pi,pj,last,mid,noLast⟩ := mark
  obtain ⟨c,y,d,eq,arr,fy,lc,hc⟩ := s.middle_word hi hs mid
  have C := s.clean hi hs
  have out : c ∈ (star x).out := by
    apply hc.resolve_left
    intro ec
    rcases either_input ei ej ne ec with rfl|rfl
    · exact lc.ne' (C.silent ei pi).2
    · exact lc.ne' (C.silent ej pj).2
  have low : ¬ 0 < (s.binaryData hi).p c (turn c x) := fun p => lc.ne' (noLast _ out p)
  have first := lc.trans_le (C.paired out low).2.2
  refine ⟨i,ei,j,ej,ne,pi,pj,c,out,?_,s.last_word hi last,⟨y,d,eq,arr,fy⟩,
    s.return_word hi first⟩
  have n1 := (s.binaryData hi).nonneg c x
  have n2 := (s.binaryData hi).nonneg c (turn c x)
  have p := C.opposed c x hc (by omega) (by omega)
  unfold ShortData.p shortNet
  rw [invol]
  omega

/-- Proposition 6 for the words after exchanges. The same physical tree
works at every depth. The witnesses in each finite set are distinct
rooted types with actual opposed final and first traversals. -/
theorem proposition6 (h : Within 2 3 f) (hs : s.Normal) :
    ∃ x : X 2, ∀ r : ℕ, ∃ (a : Γ 2) (A : Finset (X 2)),
      (2 * 2^r + 4) / 5 ≤ A.card ∧
      ∀ y ∈ A, BinaryBelow r (a • x) y ∧ s.ExcursionMark h.2.1 y := by
  obtain ⟨x,hx⟩ := binary_counts h.1 h.2.1 _ h.moves (complete_of_hits h.2.2.1)
    (s.binaryData h.2.1) (s.clean h.2.1 hs)
  refine ⟨x,fun r => ?_⟩
  obtain ⟨a,A,bound,mem⟩ := hx r
  exact ⟨a,A,bound,fun y hy => ⟨(mem y hy).1,s.marked_excursion _ hs (mem y hy).2⟩⟩

end Paper7.TreeGame.Fine.Choice
