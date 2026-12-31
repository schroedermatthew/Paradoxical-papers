import Paper7.StoneClaims

/-! # Paper 7, §2.3. Inversion of a relative rearrangement

Restore the source tag and invert the group element on each image
piece. Testing a candidate inverse label at y only examines y, the
translated point g • y and the original fiber there. No invariance of
the set or measurability of arbitrary Borel images is required.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Stone

variable {G K : Type} [Group G] [MulAction G K] [MeasurableSpace K]
    {A : Set K} {i j : ℕ}

theorem Rearrange.symm (h : Rearrange G A i j) (hi : 1 ≤ i) (ma : MeasurableSet A)
    (hg : ∀ g : G, Measurable (fun x : K => g • x)) : Rearrange G A j i := by
  obtain ⟨l,fin,ml,maps,one,onto⟩ := h
  let d : G × Fin i := (1,⟨0,hi⟩)
  have hits (q : K × Fin j) (hq : q.1 ∈ A) :
      ∃ p ∈ A ×ˢ univ, dispatch l p = q := onto ⟨hq,mem_univ _⟩
  let rev := fun p : K × Fin i => ((l p).1⁻¹,p.2)
  let m : Code G K j i := fun q => if hq : q.1 ∈ A then rev (hits q hq).choose else d
  have on_piece (p : K × Fin i) (hp : p ∈ A ×ˢ univ) :
      m (dispatch l p) = rev p := by
    have ht := (maps hp).1
    have hs := (hits (dispatch l p) ht).choose_spec
    exact (dite_eq_left ht).trans (congrArg rev (one hs.1 hp hs.2))
  have undo (p : K × Fin i) (hp : p ∈ A ×ˢ univ) :
      dispatch m (dispatch l p) = p := by
    change ((m _).1 • (dispatch l p).1,(m _).2) = p
    rw [on_piece p hp]
    exact Prod.ext (inv_smul_smul _ _) rfl
  have back (q : K × Fin j) (hq : q ∈ A ×ˢ univ) :
      dispatch m q ∈ A ×ˢ univ ∧ dispatch l (dispatch m q) = q ∧
      (l (dispatch m q)).1⁻¹ = (m q).1 := by
    obtain ⟨p,hp,rfl⟩ := onto hq
    rw [undo p hp,on_piece p hp]
    exact ⟨hp,rfl,rfl⟩
  refine ⟨m,?_,?_,?_,?_,?_⟩
  · apply (((fin.image fun t => t.1⁻¹).prod (finite_univ (α := Fin i))).insert d).subset
    rintro _ ⟨q,rfl⟩
    unfold m
    split
    · exact Or.inr ⟨⟨_,mem_range_self _,rfl⟩,mem_univ _⟩
    · exact Or.inl rfl
  · rintro b ⟨g,a⟩
    let S := A ∩ {x | l (x,a) = (g⁻¹,b)}
    have e : {y | m (y,b) = (g,a)} =
        (A ∩ (fun y => g • y) ⁻¹' S) ∪ (if d = (g,a) then Aᶜ else ∅) := by
      ext y
      by_cases hy : y ∈ A
      · have spec := back (y,b) ⟨hy,mem_univ _⟩
        have out : y ∉ (if d = (g,a) then Aᶜ else ∅) := by split <;> simp [hy]
        simp only [mem_union,out,or_false,mem_inter_iff,hy,true_and,mem_preimage,mem_ofPred_eq]
        constructor
        · intro hlabel
          have hd : dispatch m (y,b) = (g • y,a) := by simp [dispatch,hlabel]
          rw [hd,hlabel] at spec
          exact ⟨spec.1.1,Prod.ext (inv_eq_iff_eq_inv.mp spec.2.2)
            (congrArg (Prod.snd (α := K)) spec.2.1)⟩
        · rintro ⟨hx,he⟩
          change l (g • y,a) = (g⁻¹,b) at he
          have hd : dispatch l (g • y,a) = (y,b) := by simp [dispatch,he]
          rw [← hd,on_piece _ ⟨hx,mem_univ _⟩]
          simp [rev,he]
      · have md : m (y,b) = d := dite_eq_right hy
        by_cases hd : d = (g,a) <;> simp [md,hy,hd]
    rw [e]
    refine (ma.inter ((ma.inter (ml a _)).preimage (hg g))).union ?_
    split
    · exact ma.compl
    · exact MeasurableSet.empty
  · exact fun q hq => (back q hq).1
  · intro q hq r hr he
    exact (back q hq).2.1.symm.trans ((congrArg (dispatch l) he).trans (back r hr).2.1)
  · exact fun p hp => ⟨_,maps hp,undo p hp⟩

end Paper7.Stone
