import Paper5.BoundaryEstimate

/-! # Reaching a negative defect or the entire component (Lemma 16) -/

noncomputable section
namespace Paper5.Cayley

open Set Relation
open scoped Classical

variable {Γ : Type*} [Group Γ] (S : Finset Γ) (k : ℤ)

/-- A finite support outside the holes with zero total defect in each component. -/
def Balanced (P : Set Γ) (f : Γ → Γ → ℤ) (T : Finset Γ) : Prop :=
  (∀ x, defect S k f x ≠ 0 → x ∈ T ∧ x ∉ P) ∧
  ∀ v, ∑ x ∈ T.filter (Connected S v), defect S k f x = 0

variable {S k} {C : ℤ} {f : Γ → Γ → ℤ} {P : Set Γ} {T : Finset Γ}

theorem path_outside {v x : Γ} (hv : v ∉ P) (h : FreePath S C P f v x) :
    x ∈ outside S P v := by
  induction h with
  | refl => exact ⟨.refl _, hv⟩
  | tail _ he ih =>
    obtain ⟨_, hy, s, hs, hy', _⟩ := he
    exact ⟨.trans _ _ _ ih.1 (.rel _ _ ⟨s, hs, hy'⟩), hy⟩

/-- If no negative defect can be reached from `v`, the start has zero
defect and every point of the component outside the holes is reachable. -/
theorem all_reached (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hf : Valid S C f)
    {l : ℝ} (hg : Good S (C : ℝ) l P) (hl : (k : ℝ) < l) (hk : 0 ≤ k)
    (hcross : Crosses S C P f) (hbal : Balanced S k P f T)
    {v : Γ} (hv : v ∉ P) (hn : ∀ x, FreePath S C P f v x → 0 ≤ defect S k f x) :
    defect S k f v = 0 ∧ ∀ x ∈ outside S P v, FreePath S C P f v x := by
  let U := {x | FreePath S C P f v x}
  let V := outside S P v \ U
  have hu : U ⊆ outside S P v := fun _ h => path_outside hv h
  have hclosed (x : Γ) (hx : x ∈ U) (y : Γ) (h : FreeStep S C P f x y) :
      y ∈ U := ReflTransGen.tail hx h
  have hinf : U.Infinite := by
    intro hfin
    have h := (closed_cuts_of_estimate hsym hf hg hl hk (U := hfin.toFinset)
      ⟨v, hfin.mem_toFinset.mpr .refl⟩ (fun x hx => (hu (hfin.mem_toFinset.mp hx)).2)).1
      (fun x hx y h => hfin.mem_toFinset.mpr (hclosed x (hfin.mem_toFinset.mp hx) y h))
    exact (not_lt_of_ge (Finset.sum_nonneg fun x hx => hn x (hfin.mem_toFinset.mp hx))) h
  have hfin : V.Finite := by
    by_contra h
    apply hcross v U hu hinf h
    apply (finite_empty (α := Γ × Γ)).subset
    rintro ⟨x, s⟩ ⟨hx, hs, hy, hlt⟩
    exact (hy.2 (hclosed x hx _ ⟨(hu hx).2, hy.1.2, s, hs, rfl, hlt⟩)).elim
  let A := T.filter (Connected S v)
  have ha : ∑ x ∈ A, defect S k f x = 0 := hbal.2 v
  have hnonneg (x : Γ) (hx : x ∈ A) (hnot : x ∉ V) : 0 ≤ defect S k f x := by
    by_contra! h
    have hx' := (hbal.1 x h.ne).2
    exact hnot ⟨⟨(Finset.mem_filter.mp hx).2, hx'⟩, fun h' => (hn x h').not_gt h⟩
  have hem : ¬V.Nonempty := by
    intro hne
    have hpos : 0 < ∑ x ∈ hfin.toFinset, defect S k f x := by
      obtain ⟨x, hx⟩ := hne
      refine (closed_cuts_of_estimate hsym hf hg hl hk (U := hfin.toFinset)
        ⟨x, hfin.mem_toFinset.mpr hx⟩ ?_).2 ?_
      · exact fun _ hx => (hfin.mem_toFinset.mp hx).1.2
      intro x hx y h
      have h' := hfin.mem_toFinset.mp hx
      obtain ⟨hy, _, s, hs, he, _⟩ := id h
      exact hfin.mem_toFinset.mpr ⟨⟨.trans _ _ _ h'.1.1
        (.symm _ _ (.rel _ _ ⟨s, hs, he⟩)), hy⟩, fun hm => h'.2 (hclosed y hm x h)⟩
    have he : (∑ x ∈ A.filter (· ∈ V), defect S k f x) =
        ∑ x ∈ hfin.toFinset, defect S k f x := by
      apply Finset.sum_subset
      · exact fun _ hx => hfin.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
      intro x hx h
      by_contra hn'
      have hv' := hfin.mem_toFinset.mp hx
      exact h (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨(hbal.1 x hn').1, hv'.1.1⟩, hv'⟩)
    have hrest : 0 ≤ ∑ x ∈ A.filter (· ∉ V), defect S k f x :=
      Finset.sum_nonneg fun x hx => hnonneg x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    have h := Finset.sum_filter_add_sum_filter_not A (· ∈ V) (defect S k f)
    rw [he, ha] at h
    omega
  refine ⟨?_, fun x hx => Classical.byContradiction fun h => hem ⟨x, hx, h⟩⟩
  by_contra h
  have hmem : v ∈ A := Finset.mem_filter.mpr ⟨(hbal.1 _ h).1, .refl _⟩
  have hp := Finset.single_le_sum (f := defect S k f)
    (fun x hx => hnonneg x hx (fun hv' => hem ⟨x, hv'⟩)) hmem
  rw [ha] at hp
  exact h (le_antisymm hp (hn v .refl))

end Paper5.Cayley
