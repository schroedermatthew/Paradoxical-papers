import Paper7.BinaryCountsBounds

/-! # Paper 7, §15.5. The local meeting rule from the normalized counts -/

noncomputable section
open Paper7.Threshold Classical
namespace Paper7.TreeGame.Clean

variable {f : X 2 → X 2} {D : ShortData f False} (C : Clean D)
  {x : X 2} {i j : Palette 2}

theorem occupied_pos (hi : i ∈ (star x).inc) (hj : j ∈ (star x).inc) (ne : i ≠ j)
    (pi : 0 < D.p i x) (pj : 0 < D.p j x) : 1 ≤ (D.occupied x).card := by
  apply Finset.card_pos.mpr
  by_contra h
  have h0 : ∀ c ∈ (star x).out, D.p c (turn c x) ≤ 0 :=
    fun c hc => le_of_not_gt fun e => h ⟨c,Finset.mem_filter.mpr ⟨hc,e⟩⟩
  have h1 := (D.flow_bound x).trans (Finset.sum_nonpos h0)
  rw [pair_sum hi hj ne] at h1
  omega

include C
theorem constraints (hi : i ∈ (star x).inc) (hj : j ∈ (star x).inc) (ne : i ≠ j)
    (pi : 0 < D.p i x) (pj : 0 < D.p j x)
    (noLast : ∀ c ∈ (star x).out, 0 < D.p c (turn c x) → D.L c x = 0) :
    (D.occupied x).card + D.M i (turn i x) + D.M j (turn j x) ≤ (3 : ℤ) ∧
    D.M i (turn i x) + D.M j (turn j x) + D.F i (turn i x) + D.F j (turn j x) ≤
      ∑ c ∈ (star x).out, D.M c x := by
  have h1 := C.first_moves x
  have h2 := C.middle_moves x
  obtain ⟨mi,li⟩ := C.silent hi pi
  obtain ⟨mj,lj⟩ := C.silent hj pj
  simp only [Short.receives,Short.sends,Star.activeSet,Finset.sum_union (star x).sep,
    pair_sum hi hj ne,mi,mj,li,lj] at h1 h2
  have h3 := Finset.sum_nonneg (s := (star x).out) (fun c _ => (D.nonneg c (turn c x)).2.1)
  have h4 := C.slots noLast
  have h5 := C.returning noLast
  omega

theorem meeting (hi : i ∈ (star x).inc) (hj : j ∈ (star x).inc) (ne : i ≠ j)
    (pi : 0 < D.p i x) (pj : 0 < D.p j x)
    (s : Scores.Load) (best : ∀ c ∈ (star x).out, (D.arrival c (turn c x)).score ≤ s.score) :
    Scores.Meeting (D.arrival i x) (D.arrival j x) s (decide (D.BinaryMarked x)) := by
  have ends := D.incoming_last x
  rw [pair_sum hi hj ne] at ends
  obtain ⟨fi,mi,li⟩ := D.nonneg i (turn i x)
  obtain ⟨fj,mj,lj⟩ := D.nonneg j (turn j x)
  rw [ShortData.arrival,ite_eq_left pi,ShortData.arrival,ite_eq_left pj]
  refine ⟨?_,fun hl => ?_⟩
  · simp only
    omega
  have noLast (c) (hc : c ∈ (star x).out) (hp : 0 < D.p c (turn c x)) : D.L c x = 0 := by
    have h := best c hc
    rw [D.arrival_out hp] at h
    have he := (D.nonneg c x).2.2
    unfold Scores.Load.score at h
    simp only at h
    split_ifs at h <;> omega
  obtain ⟨slots,returns⟩ := C.constraints hi hj ne pi pj noLast
  refine ⟨(D.occupied x).card,occupied_pos hi hj ne pi pj,?_,?_,?_⟩
  · simp only
    omega
  · intro hm
    have h := C.middle_bound s.middle (x := x)
      (fun c hc => (Scores.middle_le_of_max (best c hc) hl hm).2)
    simp only
    have h' := returns.trans h
    rw [← Nat.cast_mul] at h'
    omega
  · simp only
    intro hit
    apply decide_eq_true
    rcases hit with h|h
    · exact ⟨i,hi,j,hj,ne,pi,pj,by omega,by omega,noLast⟩
    · exact ⟨j,hj,i,hi,ne.symm,pj,pi,by omega,by omega,noLast⟩

end Paper7.TreeGame.Clean
