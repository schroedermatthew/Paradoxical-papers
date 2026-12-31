import Paper2.Marks

/-! Extension of a partial distance marking. Use the independent classes
of Appendix A.2, leaving the prescribed points fixed at every stage. -/
namespace Paper2.Marks
variable {P I : Type*} {d : ℕ} {τ : I → P → P}

section
variable [MeasurableSpace P] [Countable I] [MeasurableSpace.CountablySeparated P]

theorem greedy_with (hm : ∀ i, Measurable (τ i)) (hi : ∀ i, Function.Involutive (τ i))
    (j m : ℕ) (hf : ∀ x, (near τ j x).Finite) (hb : ∀ x, (near τ j x).ncard ≤ m)
    (B : Set P) (c : P → Fin (m+1)) (hB : MeasurableSet B) (hc : Measurable c)
    (hgood : ∀ x y, y ∈ near τ j x → x ∈ B → y ∈ B → c x ≠ c y) :
    ∃ g : P → Fin (m + 1), Measurable g ∧ (∀ x y, y ∈ near τ j x → g x ≠ g y) ∧
      ∀ x ∈ B, g x = c x := by
  classical
  obtain ⟨r, hr, sep⟩ := prefix_rank hm j hf
  let F (a : P → Fin (m+1)) (x : P) := a '' near τ j x
  have hF (a : P → Fin (m+1)) (ha : Measurable a) : Measurable (F a) := by
    apply measurable_set_iff.mpr
    intro c
    apply measurableSet_setOfPred.mp
    exact measurable_hit hm j (ha (measurableSet_singleton c))
  let pick (S : Set (Fin (m+1))) : Fin (m+1) :=
    if h : ∃ c, c ∉ S then h.choose else 0
  have hp (a : P → Fin (m+1)) (x : P) : pick (F a x) ∉ F a x := by
    have ex : ∃ c, c ∉ F a x := by
      by_contra! h
      have b : (F a x).ncard ≤ m := (Set.ncard_image_le (hf x)).trans (hb x)
      rw [Set.eq_univ_of_forall h, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin] at b
      omega
    unfold pick
    rw [dite_eq_left ex]
    exact ex.choose_spec
  let f : ℕ → P → Fin (m+1) := Nat.rec (motive := fun _ => P → Fin (m+1))
    c fun n a x => if r x = n ∧ x ∉ B then pick (F a x) else a x
  have step (n : ℕ) (x : P) : f (n+1) x =
      if r x = n ∧ x ∉ B then pick (F (f n) x) else f n x := rfl
  have hm' (n) : Measurable (f n) := by
    induction n with
    | zero => exact hc
    | succ n ih => exact Measurable.ite ((hr n).inter hB.compl) ((measurable_of_countable pick).comp (hF _ ih)) ih
  let g (x) := f (r x + 1) x
  have stable (x : P) (n : ℕ) (h : r x < n) : f n x = g x := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : r x = n
      · simp only [g, e]
      · rw [step, ite_eq_right (fun h => e h.1), ih (by omega)]
  have keep (x : P) (hx : x ∈ B) (n : ℕ) : f n x = c x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step,ite_eq_right (fun h => h.2 hx),ih]
  have fixed (x : P) (hx : x ∈ B) : g x = c x := keep x hx (r x + 1)
  have later (x y : P) (h : y ∈ near τ j x) (hx : x ∉ B)
      (lt : r y < r x ∨ y ∈ B) : g x ≠ g y := by
    change f (r x + 1) x ≠ _
    rw [step, ite_eq_left ⟨rfl,hx⟩]
    have he : f (r x) y = g y := lt.elim (stable y _) fun hy =>
      (keep y hy _).trans (fixed y hy).symm
    exact fun e => hp (f (r x)) x ⟨y, h, he.trans e.symm⟩
  refine ⟨g, ?_, (fun x y h => ?_),fixed⟩
  · intro S hS
    have eq : g ⁻¹' S = ⋃ n, {x | r x = n} ∩ (f (n+1) ⁻¹' S) := by
      ext x
      simp [g]
    rw [eq]
    exact MeasurableSet.iUnion fun n => (hr n).inter (hm' (n+1) hS)
  · by_cases hx : x ∈ B
    · by_cases hy : y ∈ B
      · rw [fixed x hx,fixed y hy]
        exact hgood x y h hx hy
      · exact (later y x (near_symm hi h) hy (.inr hx)).symm
    by_cases hy : y ∈ B
    · exact later x y h hx (.inr hy)
    rcases (sep x y h).lt_or_gt with lt | lt
    · exact (later y x (near_symm hi h) hy (.inl lt)).symm
    · exact later x y h hx (.inl lt)

end

theorem mark_with [MeasurableSpace P] [MeasurableSpace.CountablySeparated P]
    [Countable I] (hm : ∀ i, Measurable (τ i)) (hi : ∀ i, Function.Involutive (τ i))
    (hd : ∀ x, (near τ 1 x).Finite ∧ (near τ 1 x).ncard ≤ d)
    (B : ℕ → Set P) (v : P → ∀ j, Palette d j) (hB : ∀ j, MeasurableSet (B j))
    (hv : ∀ j, Measurable fun x => v x j)
    (hp : ∀ j x y, y ∈ near τ j x → x ∈ B j → y ∈ B j → v x j ≠ v y j) :
    ∃ ι : P → Marked τ d, Measurable ι ∧ (∀ x, (ι x).val.1 = x) ∧
      (∀ i x, ι (τ i x) = reroot i (ι x)) ∧
      ∀ x w j, walk τ w x ∈ B j → (ι x).val.2 w j = v (walk τ w x) j := by
  have cols (j : ℕ) : ∃ c : P → Palette d j, Measurable c ∧
      (∀ x y, y ∈ near τ j x → c x ≠ c y) ∧ ∀ x ∈ B j, c x = v x j :=
    greedy_with hm hi j _ (fun x => (degree_bound hi hd x j).1)
      (fun x => (degree_bound hi hd x j).2) (B j) _ (hB j) (hv j) (hp j)
  choose c hc good fixed using cols
  let f (x : P) (w : List I) (j : ℕ) := c j (walk τ w x)
  let ι (x : P) : Marked τ d :=
    ⟨(x,f x), fun w v h => funext fun j => congrArg (c j) h,
      fun _ _ j h => good j _ _ h⟩
  refine ⟨ι, ?_, fun _ => rfl, ?_,fun _ _ j => fixed j _⟩
  · have hf : Measurable f := measurable_pi_iff.mpr fun w =>
      measurable_pi_iff.mpr fun j => (hc j).comp (measurable_walk hm w)
    exact (measurable_id.prodMk hf).subtype_mk
  · intro i x
    apply Subtype.ext
    refine Prod.ext rfl (funext fun w => funext fun j => ?_)
    change c j (walk τ w (τ i x)) = c j (walk τ (w ++ [i]) x)
    rw [walk_append]
    rfl

end Paper2.Marks
