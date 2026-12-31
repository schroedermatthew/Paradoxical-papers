import Paper7.TreePeriodEdit

/-! # Paper 7, §13.3. Nonempty reduced returns have nowhere dense fixed sets

If a reduced return w is present, extend it without reversal by a word v.
The observation at v ++ w is then the observation at v. Its position is
strictly farther from the root than v and can be made arbitrarily far.
Change just that boundary star and complete the tree beyond it. The
strictly shorter observation at v is unchanged, contradicting a return.
No avoidance condition on the other end of w is needed.
-/

noncomputable section
open Classical Paper7.Threshold Paper2.Rooted Filter
open Paper2.Marks (walk)
open scoped Topology
namespace Paper7.TreeGame
namespace Period
variable {n : ℕ}

theorem longer (hn : 2 ≤ n) (x : X n) (w : List (Palette n)) (hw : Path turn x w)
    (k : ℕ) : ∃ v : List (Palette n), v.length = k ∧ Path turn x (v ++ w) := by
  induction k with
  | zero => exact ⟨[],rfl,hw⟩
  | succ k ih =>
    obtain ⟨v,hv,h⟩ := ih
    let q := v ++ w
    let s := star (walk turn q x)
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_ne (s := s.inc) (by rw [s.sizeIn]; omega)
      (q.head?.getD 0)
    have hc : (i::q).IsChain (· ≠ ·) := by
      apply List.isChain_cons.mpr
      refine ⟨?_,h.2⟩
      intro j hj
      have eq : q.head? = some j := hj
      simpa only [eq,Option.getD_some] using he
    exact ⟨i::v,by simp [hv],⟨h.1,active.mpr (.inl hi)⟩,hc⟩

theorem lift_path (t : (D n).Tree) (w : List (Palette n)) (hw : Path turn (forget t) w) :
    Path (D n).turn t w := by
  refine ⟨?_,hw.2⟩
  induction w with
  | nil => trivial
  | cons i w ih =>
    refine ⟨ih ⟨hw.1.1,hw.2.tail⟩,fun he => hw.1.2 ?_⟩
    have eq := congrArg forget he
    change forget ((D n).turn i (walk (D n).turn w t)) = _ at eq
    rw [← turn_forget,map_walk (τ := turn) (σ := (D n).turn) (f := forget) turn_forget] at eq
    exact eq

theorem read (x : X n) (w v : List (Palette n)) :
    (walk turn w x).val v = x.val (v ++ w) := by
  induction w generalizing v with
  | nil => simp [walk]
  | cons i w ih =>
    change (walk turn w x).val (v ++ [i]) = _
    rw [ih,List.append_assoc]
    rfl

theorem separate (hn : 2 ≤ n) (w : List (Palette n)) (hne : w ≠ [])
    (x : X n) (r : ℕ) :
    ∃ y : X n, (∀ u : List (Palette n), u.length ≤ r → y.val u = x.val u) ∧
    ¬ (Path turn y w ∧ w.foldr turn y = y) := by
  by_cases h : Path turn x w ∧ w.foldr turn x = x
  · obtain ⟨t,rfl⟩ := onto x
    obtain ⟨v,hv,hp⟩ := longer hn _ _ h.1 r
    have hw := List.length_pos_iff.mpr hne
    have hlen : r < (v ++ w).length := by rw [List.length_append,hv]; omega
    have hz : v ++ w ≠ [] := List.length_pos_iff.mp (by omega)
    obtain ⟨y,hy,hd⟩ := modify t _ hn hz (lift_path _ _ hp)
    have short (u : List (Palette n)) (hu : u.length ≤ r) :
        (forget y).val u = (forget t).val u := congrArg Prod.fst (hy u (hu.trans_lt hlen))
    refine ⟨forget y,short,fun he => hd ?_⟩
    change (forget y).val (v ++ w) = (forget t).val (v ++ w)
    have e : walk turn w (forget y) = forget y := he.2
    have f : walk turn w (forget t) = forget t := h.2
    rw [← read,← read,e,f,short v hv.le]
  · exact ⟨x,fun _ _ => rfl,h⟩

end Period

/-- §13.3. The complement of each specified reduced return is dense. -/
theorem moved_or_inactive {n : ℕ} (hn : 2 ≤ n) (w : List (Palette n)) (hne : w ≠ []) :
    Dense {x : X n | ¬ (Paper2.Rooted.Path turn x w ∧ w.foldr turn x = x)} := by
  intro x
  choose f hf he using Period.separate hn w hne x
  have ht : Tendsto f atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro u
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop u.length] with k hk
    exact (hf k u hk).symm
  exact mem_closure_of_tendsto ht (Eventually.of_forall he)

end Paper7.TreeGame
