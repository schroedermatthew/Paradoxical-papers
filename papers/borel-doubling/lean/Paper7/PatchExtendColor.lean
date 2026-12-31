import Paper7.GreedyEdges

/-! # Paper 7 §11. Extending a prescribed coloring

The prescribed occurrences need not have distinct colors. Only the new
occurrences must avoid the colors of all their competitors. A loop or
a repeated prescribed exchange therefore causes no extra hypothesis.
-/

noncomputable section

open Set Function Classical Paper7.Ordering Paper7.Arrows Paper7.Threshold
open Paper7.Arrays.Example (Alphabet)

namespace Paper7.Patch

/-- All vertices of F keep the seed color. Every vertex outside F gets
a color distinct from the final colors of its neighbors. -/
theorem extend_color {X I : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [Fintype I] (v : I → X → X) {D : ℕ} (mv : ∀ i, Measurable (v i))
    (sym : ∀ x i, ∃ j, v j (v i x) = x) (ht : ∀ x, (Greedy.near v x).card ≤ D)
    (F : Set X) (mF : MeasurableSet F) (seed : X → Fin (D+1)) (ms : Measurable seed) :
    ∃ a : X → Fin (D+1), Measurable a ∧ (∀ x ∈ F, a x = seed x) ∧
      ∀ x ∉ F, ∀ i, v i x ≠ x → a x ≠ a (v i x) := by
  obtain ⟨t,mt,sep⟩ := Greedy.stages v mv
  let L := {f : X → Fin (D+1) // Measurable f}
  let update (m : ℕ) (u : L) : L :=
    ⟨fun x => if x ∉ F ∧ t x = m then (Greedy.refresh v mv ht u.val u.property).choose x
      else u.val x,
      (Greedy.refresh v mv ht u.val u.property).choose_spec.1.ite
        (mF.compl.inter (mt (measurableSet_singleton m))) u.property⟩
  let C : ℕ → L := Nat.rec (motive := fun _ => L) ⟨seed,ms⟩ update
  have eq (m : ℕ) : C (m+1) = update m (C m) := rfl
  let a (x) := (C (t x + 1)).val x
  have fixed (x) (hx : x ∈ F) (m : ℕ) : (C m).val x = seed x := by
    induction m with
    | zero => rfl
    | succ m ih => rw [eq]; simp [update,hx,ih]
  have stable (x) (m : ℕ) (h : t x < m) : (C m).val x = a x := by
    induction h with
    | refl => rfl
    | step h ih =>
      rw [eq]
      simp [update,Nat.ne_of_lt h,ih]
  have later (x) (hx : x ∉ F) (i)
      (h : v i x ∈ F ∨ t (v i x) < t x) (ne : v i x ≠ x) : a x ≠ a (v i x) := by
    have hv : (C (t x)).val (v i x) = a (v i x) := by
      rcases h with hf|hl
      · exact (fixed _ hf _).trans (fixed _ hf (t (v i x)+1)).symm
      · exact stable _ _ hl
    rw [← hv]
    unfold a
    rw [eq]
    simp only [update, hx,not_false_eq_true,true_and,ite_true]
    exact (Greedy.refresh v mv ht (C (t x)).val (C (t x)).property).choose_spec.2 x i ne
  refine ⟨a,measurable_switch (a := t) (fun m => mt (measurableSet_singleton m))
    (fun m => (C (m+1)).val) (fun m => (C (m+1)).property),fun x hx => fixed x hx (t x + 1),?_⟩
  intro x hx i ne
  by_cases hf : v i x ∈ F
  · exact later x hx i (.inl hf) ne
  rcases lt_or_gt_of_ne (sep x i ne) with h|h
  · obtain ⟨j,hj⟩ := sym x i
    have hn := later (v i x) hf j (.inr (by rw [hj]; exact h)) (by rw [hj]; exact ne.symm)
    rw [hj] at hn
    exact hn.symm
  exact later x hx i (.inr h) ne

variable {n : ℕ} {Y : Type} [MeasurableSpace Y]

def strip (i : Alphabet n) : Palette n := Fin.cases 0 (fun k => k) i

@[simp] theorem strip_succ (i : Palette n) : strip i.succ = i := by simp [strip]

/-- Properness is required at each fresh occurrence, including against
the occurrences of the prescribed subgraph. -/
def Distinct (u : Rule Y n) (F : Set (E Y n)) (d : E Y n → Alphabet n) :=
  ∀ a ∉ F, ∀ b i j, site u i a = site u j b → d a = d b → a = b

theorem extend_edges [StandardBorelSpace Y] (u : Rule Y n) (F : Set (E Y n))
    (mF : MeasurableSet F) (c : E Y n → Alphabet n) (mc : Measurable c) :
    ∃ d : E Y n → Alphabet n, Measurable d ∧ (∀ a ∈ F, d a = c a) ∧
      (∀ a ∉ F, d a ≠ 0) ∧ Distinct u F d := by
  obtain ⟨k,mk,fixed,proper⟩ := extend_color (neighbor u)
    (fun i => (measurable_slot u i.2).comp (measurable_site u i.1)) (symmetric u)
    (degree u) F mF (strip ∘ c) ((measurable_of_finite strip).comp mc)
  let d (a : E Y n) : Alphabet n := if a ∈ F then c a else (k a).succ
  have eq (a) : strip (d a) = k a := by
    by_cases h : a ∈ F
    · exact (congrArg strip (ite_eq_left h : d a = c a)).trans (fixed a h).symm
    · simp [d,h]
  refine ⟨d,mc.ite mF ((measurable_of_finite Fin.succ).comp mk),
    fun a h => ite_eq_left h,fun a h => by simp [d,h],?_⟩
  intro a ha b i j he hc
  obtain ⟨s,hs⟩ := at_site u b j
  have e : neighbor u (i,s) a = b := by
    change atSlot u s (site u i a) = b
    rw [he,hs]
  by_contra ne
  exact proper a ha (i,s) (by rw [e]; exact Ne.symm ne) (by rw [e,← eq a,← eq b,hc])

end Paper7.Patch
