import Paper7.BarrierGame

/-! # Paper 7 §8.3. No one-step Borel perfect matching

The tree space enters through the head of a played edge and the common
central tree obtained from a family of branch plays. No assumptions of
unique connecting colors or uniqueness of rooted types are needed.
-/

open Paper2.EdgeGame Paper7.Threshold Function Classical

namespace Paper7.Barrier

variable {n : ℕ} {X : Type} [MeasurableSpace X] [MeasurableEq X]

/-- The least connecting color is measurable and agrees at both ends. -/
theorem least_color (turn : Palette n → X → X)
    (inv : ∀ c, Involutive (turn c)) (ht : ∀ c, Measurable (turn c))
    (f : X → X) (hf : Measurable f) (hi : Involutive f)
    (one : ∀ x, ∃ c, turn c x = f x) :
    ∃ pick : X → Palette n, (∀ x, turn (pick x) x = f x) ∧
      (∀ x, pick (f x) = pick x) ∧ ∀ c, MeasurableSet {x | pick x = c} := by
  let A (x : X) := Finset.univ.filter fun c => turn c x = f x
  have hn (x : X) : (A x).Nonempty := by
    obtain ⟨c,hc⟩ := one x
    exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  let pick := fun x => (A x).min' (hn x)
  have he (x) : turn (pick x) x = f x :=
    (Finset.mem_filter.mp ((A x).min'_mem (hn x))).2
  have small (x c) (h : turn c x = f x) : pick x ≤ c :=
    Finset.min'_le _ c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  refine ⟨pick,he,?_,?_⟩
  · intro x
    apply le_antisymm
    · apply small
      rw [hi, ← he x, inv]
    · apply small
      have h := he (f x)
      rw [hi] at h
      have k := congrArg (turn (pick (f x))) h
      rw [inv] at k
      exact k.symm
  · intro c
    have eq : {x | pick x = c} = {x | turn c x = f x} ∩
        ⋂ j, ⋂ (_ : j < c), {x | turn j x = f x}ᶜ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
      constructor
      · rintro rfl
        exact ⟨he x,fun j hj h => hj.not_ge (small _ _ h)⟩
      · rintro ⟨hc,h⟩
        exact le_antisymm (small _ _ hc) (le_of_not_gt fun ht => h _ ht (he x))
    rw [eq]
    exact (measurableSet_eq_fun (ht _) hf).inter (MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => (measurableSet_eq_fun (ht _) hf).compl)

/-- §8.3 and Theorem B(b), one-step exclusion. -/
theorem no_one_step (hn : 2 ≤ n) (inc out : X → Finset (Palette n))
    (turn : Palette n → X → X) (inv : ∀ c, Involutive (turn c))
    (ht : ∀ c, Measurable (turn c))
    (live : ∀ c x, turn c x ≠ x → c ∈ inc x ∪ out x)
    (head : Palette n → Play ℕ → Play ℕ → X)
    (hm : ∀ c, Measurable (Function.uncurry (head c)))
    (joint : ∀ I O : Finset (Palette n), I.card = n → O.card = n+1 → Disjoint I O →
      ∃ v : View (Palette n) ℕ, ∀ u, ∃ x : X, inc x = I ∧ out x = O ∧
        (∀ c ∈ I, head c (branch u c) (center v u c) = x) ∧
        (∀ c ∈ O, head c (center v u c) (branch u c) = turn c x))
    (f : X → X) (hf : Measurable f) (hi : Involutive f)
    (free : ∀ x, f x ≠ x) (one : ∀ x, ∃ c, turn c x = f x) : False := by
  obtain ⟨pick,he,hp,hb⟩ := least_color turn inv ht f hf hi one
  let hit : Hit n := fun c a b => pick (head c a b) = c
  apply impossible hn hit (fun c => (hb c).preimage (hm c))
  intro I O hI hO hd
  obtain ⟨v,hv⟩ := joint I O hI hO hd
  refine ⟨v,fun u => ?_⟩
  obtain ⟨x,hx,hy,hin,hout⟩ := hv u
  have h : pick x ∈ I ∪ O := by
    rw [← hx, ← hy]
    exact live _ _ (by rw [he]; exact free x)
  refine ⟨pick x,?_,?_⟩
  · rcases Finset.mem_union.mp h with ha | ha
    · exact .inl ⟨ha,by unfold hit; rw [hin _ ha]⟩
    · exact .inr ⟨ha,by unfold hit; rw [hout _ ha,he,hp]⟩
  · rintro c (⟨hc,h⟩|⟨hc,h⟩)
    · unfold hit at h
      rw [hin _ hc] at h
      exact h.symm
    · unfold hit at h
      rw [hout _ hc] at h
      have eq := he (turn c x)
      rw [h,inv] at eq
      exact h.symm.trans ((hp (turn c x)).symm.trans (congrArg pick eq.symm))

end Paper7.Barrier
