import Paper11.Families

/-!
# Paper 11: adding edges that hang parts of the graph on (Section 7.4)

Suppose a set `L` of vertices is a union of components of a forest. Add new edges, each from `L` to its complement, so that every component inside `L` gets
at most one of them. Then the graph is still a forest. A function `J` that is constant on the components in `L` and separates the new ends expresses the
hypothesis.
-/

namespace Paper11

open Set

namespace Sys

variable {I X T : Type*} {M : Sys I X} {S : Set I} {L : Set X} {J : X → T}

theorem split_first {w : List I} (h : ∃ i ∈ w, i ∈ S) : ∃ u j v, w = u ++ j :: v ∧ (∀ i ∈ u, i ∉ S) ∧ j ∈ S := by
  induction w with
  | nil => obtain ⟨i, hi, -⟩ := h; exact absurd hi (by simp)
  | cons a w ih =>
    by_cases ha : a ∈ S
    · exact ⟨[], a, w, rfl, by simp, ha⟩
    · obtain ⟨i, hi, hiS⟩ := h
      rcases List.mem_cons.1 hi with rfl | hi
      · exact absurd hiS ha
      · obtain ⟨u, j, v, rfl, h1, h2⟩ := ih ⟨i, hi, hiS⟩
        refine ⟨a :: u, j, v, rfl, fun k hk => ?_, h2⟩
        rcases List.mem_cons.1 hk with rfl | hk
        · exact ha
        · exact h1 k hk

/-- A walk along old edges stays inside or outside `L`, and `J` is constant on it. -/
theorem old_walk (hin : ∀ i ∉ S, ∀ x ∈ M.act i, (M.t i x ∈ L ↔ x ∈ L)) (hJ : ∀ i ∉ S, ∀ x ∈ M.act i, x ∈ L → J (M.t i x) = J x) {w : List I}
    (hw : ∀ i ∈ w, i ∉ S) {x : X} (h : M.Ok w x) : (M.go w x ∈ L ↔ x ∈ L) ∧ (x ∈ L → J (M.go w x) = J x) := by
  induction w generalizing x with
  | nil => simp
  | cons i w ih =>
    have hi := hw i List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (fun k hk => hw k (List.mem_cons_of_mem i hk)) h.2
    have h3 := hin i hi x h.1
    exact ⟨h1.trans h3, fun hx => (h2 (h3.2 hx)).trans (hJ i hi x h.1 hx)⟩

/-- **Hanging on.** The new edges have their names in `S`. -/
theorem Forest.attach (J : X → T) (hN : (M.only Sᶜ).Forest) (hin : ∀ i ∉ S, ∀ x ∈ M.act i, (M.t i x ∈ L ↔ x ∈ L))
    (hJ : ∀ i ∉ S, ∀ x ∈ M.act i, x ∈ L → J (M.t i x) = J x) (hcross : ∀ i ∈ S, ∀ x ∈ M.act i, (M.t i x ∈ L ↔ x ∉ L))
    (huniq : ∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ M.act i, ∀ y ∈ M.act j, x ∈ L → y ∈ L → J x = J y → i = j ∧ x = y) : M.Forest := by
  have hold : ∀ {w : List I} {x : X}, w ≠ [] → (∀ i ∈ w, i ∉ S) → Red w → M.Ok w x → M.go w x ≠ x := fun {w x} h0 hw hr hx => by
    have h1 := ok_congr (M := M) (M' := M.only Sᶜ) (w := w) (x := x) fun i hi => ⟨only_act (hw i hi), only_t (hw i hi)⟩
    rw [← h1.2]
    exact hN w h0 hr x (h1.1.2 hx)
  -- a walk that enters `L` by a new edge cannot leave it
  have hcore : ∀ (i : I) (v : List I) (x : X), i ∈ S → x ∉ L → Red (i :: v) → M.Ok (i :: v) x → M.go (i :: v) x ∈ L := fun i v x hi hx hr hok => by
    have h1 : M.t i x ∈ L := (hcross i hi x hok.1).2 hx
    by_cases hv : ∃ j ∈ v, j ∈ S
    · exfalso
      obtain ⟨u, j, v', rfl, hu, hj⟩ := split_first hv
      have hok2 := ok_append.1 hok.2
      obtain ⟨h2, h3⟩ := old_walk hin hJ hu hok2.1
      obtain ⟨rfl, h4⟩ := huniq i hi j hj (M.t i x) (t_mem hok.1) (M.go u (M.t i x)) hok2.2.1 h1 (h2.2 h1) (h3 h1).symm
      by_cases hu0 : u = []
      · subst hu0
        exact (red_cons_cons.1 hr).1 rfl
      · exact hold hu0 hu (Red.left (Red.of_cons hr)) hok2.1 h4.symm
    · push Not at hv
      exact (old_walk hin hJ hv hok.2).1.2 h1
  -- a closed walk from outside that uses a new edge
  have hout : ∀ (w : List I) (x : X), x ∉ L → (∃ i ∈ w, i ∈ S) → Red w → M.Ok w x → M.go w x ≠ x := fun w x hx hw hr hok hcl => by
    obtain ⟨u, j, v, rfl, hu, hj⟩ := split_first hw
    have hok2 := ok_append.1 hok
    have h1 : M.go u x ∉ L := fun h => hx ((old_walk hin hJ hu hok2.1).1.1 h)
    have h2 := hcore j v (M.go u x) hj h1 (Red.right hr) hok2.2
    rw [go_append] at hcl
    exact hx (hcl ▸ h2)
  -- the general case, by induction on the length
  have hmain : ∀ n, ∀ w : List I, w.length = n → w ≠ [] → Red w → ∀ x, M.Ok w x → M.go w x ≠ x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hn h0 hr x hok hcl
      by_cases hw : ∃ i ∈ w, i ∈ S
      · by_cases hx : x ∈ L
        · obtain ⟨a, w', rfl⟩ := List.exists_cons_of_ne_nil h0
          rcases List.eq_nil_or_concat w' with rfl | ⟨w₁, b, rfl⟩
          · -- a single new edge
            obtain ⟨i, hi, hiS⟩ := hw
            rw [List.mem_singleton.1 hi] at hiS
            exact (hcross a hiS x hok.1).1 (by rw [show M.t a x = x from hcl]; exact hx) hx
          · rw [List.concat_eq_append] at hr hok hcl hn hw
            by_cases hab : a = b
            · -- the first and the last step use the same name: drop both
              subst hab
              have hok2 := ok_append.1 hok.2
              have h1 : M.go w₁ (M.t a x) = M.t a x := by
                have h2 : M.t a (M.go w₁ (M.t a x)) = x := by
                  have h3 := hcl
                  rw [go_cons, go_append] at h3
                  exact h3
                have h5 := congrArg (M.t a) h2
                rwa [t_t] at h5
              have h4 : w₁ ≠ [] := fun h => by
                subst h
                exact (red_cons_cons.1 hr).1 rfl
              refine ih w₁.length ?_ w₁ rfl h4 (Red.left (Red.of_cons hr)) _ hok2.1 h1
              rw [← hn]; simp
            · -- go around once more, starting after the first new edge
              obtain ⟨u, j, v, huv, hu, hj⟩ := split_first hw
              have hr2 : Red ((a :: (w₁ ++ [b])) ++ (a :: (w₁ ++ [b]))) := by
                refine List.isChain_append.2 ⟨hr, hr, fun c hc e he => ?_⟩
                have h1 : c = b := by
                  have h2 : (a :: (w₁ ++ [b])).getLast? = some b := by
                    rw [← List.cons_append]; exact List.getLast?_concat
                  rw [h2] at hc
                  exact (Option.some.inj hc).symm
                have h3 : e = a := (Option.some.inj he).symm
                rw [h1, h3]; exact Ne.symm hab
              rw [huv] at hr2 hok hcl
              have hok2 := ok_append.1 hok
              have h1 : M.go u x ∈ L := (old_walk hin hJ hu hok2.1).1.2 hx
              have h2 : M.t j (M.go u x) ∉ L := fun h => (hcross j hj _ hok2.2.1).1 h h1
              have hcl2 : M.go v (M.t j (M.go u x)) = x := by rw [go_append] at hcl; exact hcl
              refine hout (v ++ (u ++ [j])) (M.t j (M.go u x)) h2 ⟨j, by simp, hj⟩ ?_ ?_ ?_
              · have h3 : (u ++ j :: v) ++ (u ++ j :: v) = (u ++ [j]) ++ ((v ++ (u ++ [j])) ++ v) := by simp
                rw [h3] at hr2
                exact Red.left (Red.right hr2)
              · rw [ok_append, hcl2, ok_append]
                exact ⟨hok2.2.2, hok2.1, hok2.2.1, trivial⟩
              · rw [go_append, hcl2, go_append]; rfl
        · exact hout w x hx hw hr hok hcl
      · push Not at hw
        exact hold h0 hw hr hok hcl
  exact fun w h0 hr x hok => hmain w.length w rfl h0 hr x hok

/-! ### Forests on invariant parts -/

/-- No nonempty reduced walk from a point of `O` is closed. -/
def ForestOn (M : Sys I X) (O : Set X) : Prop := ∀ x ∈ O, ∀ w : List I, w ≠ [] → Red w → M.Ok w x → M.go w x ≠ x

theorem forest_of_cover {ι : Type*} (O : ι → Set X) (hO : ∀ x, ∃ a, x ∈ O a) (h : ∀ a, M.ForestOn (O a)) : M.Forest := fun w h0 hr x hok => by
  obtain ⟨a, ha⟩ := hO x
  exact h a x ha w h0 hr hok

/-- A forest pulls back to an invariant part of the space, along a map of that part and a map of names. -/
theorem ForestOn.pullback {K Y : Type*} {N : Sys K Y} (hN : N.Forest) {O : Set X} (hO : ∀ i, ∀ x ∈ M.act i, x ∈ O → M.t i x ∈ O) (f : X → Y) (c : I → K)
    (hc : ∀ i j, ∀ x ∈ O, x ∈ M.act i → x ∈ M.act j → c i = c j → i = j) (h1 : ∀ i, ∀ x ∈ M.act i, x ∈ O → f x ∈ N.act (c i))
    (h2 : ∀ i, ∀ x ∈ M.act i, x ∈ O → f (M.t i x) = N.t (c i) (f x)) : M.ForestOn O := by
  -- follow the walk
  have h3 : ∀ (w : List I) (x : X), x ∈ O → M.Ok w x → N.Ok (w.map c) (f x) ∧ N.go (w.map c) (f x) = f (M.go w x) := by
    intro w
    induction w with
    | nil => intro x _ _; exact ⟨trivial, rfl⟩
    | cons i w ih =>
      intro x hx hok
      obtain ⟨h4, h5⟩ := ih (M.t i x) (hO i x hok.1 hx) hok.2
      rw [List.map_cons, ok_cons, go_cons, go_cons, ← h2 i x hok.1 hx]
      exact ⟨⟨h1 i x hok.1 hx, h4⟩, h5⟩
  have h4 : ∀ (w : List I) (x : X), x ∈ O → M.Ok w x → Red w → Red (w.map c) := by
    intro w
    induction w with
    | nil => intro _ _ _ _; exact red_nil
    | cons i w ih =>
      intro x hx hok hr
      rcases w with _ | ⟨j, w⟩
      · exact red_singleton
      · obtain ⟨h5, h6⟩ := red_cons_cons.1 hr
        rw [List.map_cons, List.map_cons, red_cons_cons]
        exact ⟨fun e => h5 (hc i j (M.t i x) (hO i x hok.1 hx) (t_mem hok.1) hok.2.1 e), ih (M.t i x) (hO i x hok.1 hx) hok.2 h6⟩
  intro x hx w h0 hr hok hcl
  obtain ⟨h5, h6⟩ := h3 w x hx hok
  exact hN (w.map c) (by simpa using h0) (h4 w x hx hok hr) (f x) h5 (by rw [h6, hcl])

/-- A forest on another space shows that there are no cycles in the range of an injective map. -/
theorem forestOn_range {K Y Z : Type*} {N : Sys K Y} (hN : N.Forest) {e : Z → X} (he : Function.Injective e) (g : Z → Y) (c : I → K)
    (hc : ∀ i j z, e z ∈ M.act i → e z ∈ M.act j → c i = c j → i = j)
    (h : ∀ i z, e z ∈ M.act i → g z ∈ N.act (c i) ∧ ∃ z', M.t i (e z) = e z' ∧ g z' = N.t (c i) (g z)) : M.ForestOn (range e) := by
  have h1 : ∀ (w : List I) (z : Z), Red w → M.Ok w (e z) → Red (w.map c) ∧ N.Ok (w.map c) (g z) ∧ ∃ z', M.go w (e z) = e z' ∧ g z' = N.go (w.map c) (g z) := by
    intro w
    induction w with
    | nil => exact fun z _ _ => ⟨red_nil, trivial, z, rfl, rfl⟩
    | cons i w ih =>
      intro z hr hok
      obtain ⟨h2, z', h3, h4⟩ := h i z hok.1
      have hok' : M.Ok w (M.t i (e z)) := hok.2
      rw [h3] at hok'
      obtain ⟨h5, h6, z'', h7, h8⟩ := ih z' (Red.of_cons hr) hok'
      refine ⟨?_, ⟨h2, h4 ▸ h6⟩, z'', ?_, ?_⟩
      · rcases w with _ | ⟨j, w⟩
        · exact red_singleton
        · refine red_cons_cons.2 ⟨fun hij => (red_cons_cons.1 hr).1 (hc i j z' ?_ hok'.1 hij), h5⟩
          rw [← h3]; exact t_mem hok.1
      · rw [go_cons, h3, h7]
      · rw [h8, h4]; rfl
  rintro _ ⟨z, rfl⟩ w h0 hr hok hcl
  obtain ⟨h2, h3, z', h4, h5⟩ := h1 w z hr hok
  obtain rfl : z' = z := he (h4.symm.trans hcl)
  exact hN (w.map c) (by simpa using h0) h2 _ h3 h5.symm

/-- A single edge has no cycles. -/
def flip : Sys Unit Bool := ⟨fun _ => univ, fun _ b => !b, fun _ => ⟨Bool.not_not, fun _ _ => mem_univ _, fun _ h => absurd (mem_univ _) h⟩⟩

theorem forest_flip : flip.Forest := fun w h0 hr x _ hcl => by
  obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil h0
  rcases w with _ | ⟨b, w⟩
  · exact Bool.not_ne_self x hcl
  · exact (red_cons_cons.1 hr).1 rfl

end Sys

end Paper11
