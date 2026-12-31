import Paper2.Martin

/-!
# Paper 7, §§3.3–3.4. Simultaneous integer edge games

A move is a natural number coding a legal layer. At a center the remote players
move first on incoming edges and second on outgoing edges. We join both sorts
in one recursion. The actual tree realization of the views is a separate issue.
-/

open Classical Paper2.EdgeGame
namespace Paper7.Games

variable {C : Type*}

/-- Every bounded integer Borel game has a value and strategies on both sides. -/
theorem integerValue (p : Score C ℕ) (hp : ∀ c, Measurable (Function.uncurry (p c)))
    (c : C) (h : ∃ B : ℤ, ∀ x y, -B ≤ p c x y ∧ p c x y ≤ B) :
    ∃ b : ℤ, Lower p c b ∧ Upper p c b := by
  obtain ⟨B, hB⟩ := h
  have hl : Lower p c (-B) := ⟨fun _ _ => 0, fun y => (hB _ y).1⟩
  have hu : Upper p c B := ⟨fun _ _ => 0, fun x => (hB x _).2⟩
  let A := (Finset.Icc (-B) B).filter (Lower p c)
  have hA : A.Nonempty := ⟨-B, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, lower_le_upper p hl hu⟩, hl⟩⟩
  let b := A.max' hA
  obtain ⟨hb, hw⟩ := Finset.mem_filter.mp (A.max'_mem hA)
  refine ⟨b, hw, ?_⟩
  rcases integer_threshold borelDeterminacy hp c (b+1) with hh | hh
  · have hmem : b+1 ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb).1.trans (by change b ≤ b + 1; omega),
        lower_le_upper p hh hu⟩, hh⟩
    have : b + 1 ≤ b := Finset.le_max' A _ hmem
    omega
  · simpa using hh

/-- A fixed payoff gives a fixed value even when the chosen strategies differ. -/
theorem sameValue {p q : Score C ℕ} {c : C} {i j : ℤ} (e : p c = q c)
    (hi : Lower p c i ∧ Upper p c i) (hj : Lower q c j ∧ Upper q c j) : i = j := by
  unfold Lower Upper at hi
  rw [e] at hi
  exact le_antisymm (lower_le_upper q hi.1 hj.2) (lower_le_upper q hj.1 hi.2)

/-- §3.4. A remote second player can see the current center layer. In that
layer every other remote branch has been read only through earlier rounds. -/
theorem joinMixed (I : Finset C) (v : View C ℕ) (σ : C → First ℕ) (τ : C → Second ℕ) :
    ∃ u : Play (C → ℕ),
      (∀ i ∈ I, branch u i = againstSecond (σ i) (center v u i)) ∧
      (∀ i ∉ I, branch u i = againstFirst (τ i) (center v u i)) := by
  let F := fun (r : ℕ) (t : Fin r → C → ℕ) (i : C) =>
    if i ∈ I then σ i r (fun j => v i j.val (fun l => t ⟨l.val, by omega⟩))
    else τ i r (fun j => v i j.val (fun l => t ⟨l.val, by omega⟩))
  obtain ⟨u, hu⟩ := simultaneous F
  refine ⟨u, ?_, ?_⟩
  · intro i hi
    funext r
    exact (congrFun (hu r) i).trans (ite_eq_left hi)
  · intro i hi
    funext r
    exact (congrFun (hu r) i).trans (ite_eq_right hi)

/-- Transfer the cutoff balance at a joined star to two successive game values. -/
theorem jointBound (p q : Score C ℕ) (x y : C → ℤ)
    (lo : ∀ c, Lower p c (x c)) (hi : ∀ c, Upper q c (y c))
    (I O : Finset C) (hd : Disjoint I O) (v : View C ℕ) (k : ℤ)
    (hbal : ∀ u, (∑ i ∈ I, p i (branch u i) (center v u i)) -
      (∑ i ∈ O, q i (center v u i) (branch u i)) ≤ k) :
    (∑ i ∈ I, x i) - (∑ i ∈ O, y i) ≤ k := by
  choose σ hσ using lo
  choose τ hτ using hi
  obtain ⟨u, hu, hv⟩ := joinMixed I v σ τ
  refine le_trans (sub_le_sub (Finset.sum_le_sum ?_) (Finset.sum_le_sum ?_)) (hbal u)
  · intro i h
    rw [hu i h]
    exact hσ i _
  · intro i h
    rw [hv i (fun ha => Finset.disjoint_left.mp hd ha h)]
    exact hτ i _

end Paper7.Games
