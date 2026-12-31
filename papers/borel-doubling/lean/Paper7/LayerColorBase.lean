import Paper7.GreedyColor
import Paper7.LayerShift
import Paper7.ThresholdMedian

/-! # Paper 7, §14.3. Borel edge colors for one pair of layers

The other edges at an edge's source give at most `n` neighbors, those
at its target at most `n-1`. We use two disjoint sets of `2n` colors,
one for each parity of the source level. This leaves one spare color.
-/

noncomputable section
open Function Classical Paper7.Threshold

namespace Paper7.Layer.EdgeColors

abbrev Tint (n : ℕ) := Fin (2*n-1+1)

variable {n : ℕ} [NeZero n]

def stripe (k : ℕ) (a : Tint n) : Palette n :=
  ⟨if k % 2 = 0 then a.val else 2*n+a.val,by split <;> omega⟩

omit [NeZero n] in
theorem stripe_inj (k : ℕ) : Injective (stripe (n := n) k) := by
  intro a b e
  have h := congrArg Fin.val e
  simp only [stripe] at h
  apply Fin.ext
  split at h <;> omega

theorem stripe_ne (k : ℕ) (a b : Tint n) : stripe k a ≠ stripe (k+1) b := by
  intro e
  have h := congrArg Fin.val e
  simp only [stripe] at h
  have := NeZero.ne n
  split at h <;> split at h <;> omega

/-- The bottom boundary receives distinct colors from the stripe
opposite that of the root outputs. -/
def boundary (a : Cyclic n) : Palette n :=
  stripe 1 ⟨a.toAdd.val,by have := ZMod.val_lt a.toAdd; omega⟩

theorem boundary_inj : Injective (boundary (n := n)) := by
  intro a b e
  have h : a.toAdd.val = b.toAdd.val := congrArg Fin.val (stripe_inj 1 e)
  apply Multiplicative.toAdd.injective
  exact ZMod.val_injective n h

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (v : Fin (n+1) → Cyclic n → X → X)

private def neighbor : Fin (n+1) ⊕ Cyclic n → X × Fin (n+1) → X × Fin (n+1)
  | .inl i, (x,_) => (x,i)
  | .inr b, (x,i) => (v i b x,i)

omit [StandardBorelSpace X] [NeZero n] in
private theorem measurable_neighbor (mv : ∀ i b, Measurable (v i b)) (a) :
    Measurable (neighbor v a) := by
  cases a with
  | inl i => exact measurable_fst.prodMk measurable_const
  | inr b =>
    apply Measurable.prodMk _ measurable_snd
    exact Paper7.Ordering.measurable_switch (a := Prod.snd)
      (fun i => measurable_snd (measurableSet_singleton i)) (fun i p => v i b p.1)
      (fun i => (mv i b).comp measurable_fst)

omit [StandardBorelSpace X] [MeasurableSpace X] [NeZero n] in
private theorem symmetric (sym : ∀ i b x, ∃ a, v i a (v i b x) = x)
    (p : X × Fin (n+1)) (a) : ∃ c, neighbor v c (neighbor v a p) = p := by
  rcases p with ⟨x,i⟩
  rcases a with l|b
  · exact ⟨.inl i,rfl⟩
  obtain ⟨a,h⟩ := sym i b x
  exact ⟨.inr a,Prod.ext h rfl⟩

omit [StandardBorelSpace X] [MeasurableSpace X] in
private theorem degree (self : ∀ i x, ∃ b, v i b x = x) (p : X × Fin (n+1)) :
    (Greedy.near (neighbor v) p).card ≤ 2*n-1 := by
  rcases p with ⟨x,i⟩
  let A := Finset.univ.image fun l : Fin (n+1) => (x,l)
  let B := Finset.univ.image fun b => (v i b x,i)
  have a : (x,i) ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨b,hb⟩ := self i x
  have b' : (x,i) ∈ B := Finset.mem_image.mpr ⟨b,Finset.mem_univ _,Prod.ext hb rfl⟩
  have ca : A.card ≤ n+1 := Finset.card_image_le.trans (by simp)
  have cb : B.card ≤ n := Finset.card_image_le.trans (by
    rw [Finset.card_univ,Fintype.card_congr (@Multiplicative.toAdd (ZMod n)),ZMod.card])
  have sub : Greedy.near (neighbor v) (x,i) ⊆ A.erase (x,i) ∪ B.erase (x,i) := by
    intro e he
    simp only [Greedy.near,Finset.mem_erase,Finset.mem_image] at he
    obtain ⟨ne,⟨l|c,_,rfl⟩⟩ := he
    · exact Finset.mem_union.mpr (.inl
        (Finset.mem_erase.mpr ⟨ne,Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩⟩))
    · exact Finset.mem_union.mpr (.inr
        (Finset.mem_erase.mpr ⟨ne,Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩⟩))
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_erase_of_mem a,Finset.card_erase_of_mem b']
  have := NeZero.ne n
  omega

theorem tint (mv : ∀ i b, Measurable (v i b))
    (self : ∀ i x, ∃ b, v i b x = x)
    (sym : ∀ i b x, ∃ a, v i a (v i b x) = x) :
    ∃ c : X → Fin (n+1) → Tint n, (∀ i, Measurable (fun x => c x i)) ∧
      (∀ x, Injective (c x)) ∧
      ∀ i b x, c x i = c (v i b x) i → x = v i b x := by
  obtain ⟨c,mc,h⟩ := Greedy.color (neighbor v) (measurable_neighbor v mv)
    (symmetric v sym) (degree v self)
  refine ⟨fun x i => c (x,i),fun i => mc.comp (measurable_id.prodMk measurable_const),?_,?_⟩
  · intro x i l e
    exact congrArg Prod.snd (show (x,i) = (x,l) from
      byContradiction fun ne => h (x,i) (.inl l) (Ne.symm ne) e)
  · intro i b x e
    exact congrArg Prod.fst (show (x,i) = (v i b x,i) from
      byContradiction fun ne => h (x,i) (.inr b) (Ne.symm ne) e)

end Paper7.Layer.EdgeColors
