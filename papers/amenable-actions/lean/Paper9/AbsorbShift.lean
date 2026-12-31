import Paper9.AbsorbCopies

/-! §6.3. The shift identifies the exceptional relation with the
relation restricted to the new copies. Extend the shift using the
sparse extension theorem. -/

open Set OnePoint
namespace Paper9.Absorb.Copies
variable {X : Type} [TopologicalSpace X] {E R : X → X → Prop} {Y : Set X}

lemma shift (d : Copies R E Y) (hr : Equivalence R)
    (sub : ∀ ⦃x y⦄, R x y → E x y) (supp : Supported E R Y) (x y) :
    E (d.source x) (d.source y) ↔ R (d.target x) (d.target y) := by
  have out (i : Row) (u : Y) (z : X) : E (d.p i u) z ↔ R (d.p i u) z := by
    refine ⟨fun h => ?_,fun h => sub h⟩
    by_contra k
    exact d.miss i u (supp h k).1
  have off' (i : Row) (u v : Y) : ¬ R (d.p (i.map Nat.succ) u) (d.p (OnePoint.some 0) v) :=
    fun h => next_ne_zero i (d.row h)
  rcases x with x|⟨i,x⟩ <;> rcases y with y|⟨j,y⟩
  · exact (d.rel 0 x y).symm
  · apply iff_of_false _ (fun h => off' j y x (hr.symm h))
    intro h
    have n : ¬ R x.val (d.p j y) := fun a => d.miss j y ⟨x,x.property,hr.symm a⟩
    exact d.miss j y (supp h n).2
  · exact iff_of_false (fun h => d.miss i x ⟨y,y.property,(out _ _ _).mp h⟩) (off' i x y)
  · refine (out i x (d.p j y)).trans ?_
    by_cases hij : i = j
    · subst j
      cases i using OnePoint.rec with
      | infty => exact Iff.rfl
      | coe i => exact (d.rel i x y).trans (d.rel (i+1) x y).symm
    · exact iff_of_false (fun h => hij (d.row h)) (fun h => hij (next_inj (d.row h)))

variable [CompactSpace X] [T2Space X] [MeasurableSpace X]

theorem extend (d : Copies R E Y) (ext : SparseExtension X)
    (hr : MinimalAF R) (hy : IsClosed Y) (sy : Sparse R Y)
    (sub : ∀ ⦃x y⦄, R x y → E x y) (supp : Supported E R Y)
    {S : X → X → Prop} (hs : Split R S d.carrier) :
    ∃ H : X ≃ₜ X, (∀ x y, S x y ↔ S (H x) (H y)) ∧
      H '' (Y ∪ d.carrier) = d.carrier ∧
      ∀ x ∈ Y ∪ d.carrier, ∀ y ∈ Y ∪ d.carrier, E x y ↔ R (H x) (H y) := by
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hy.isCompact
  have ha := (isCompact_range d.continuous_source).isClosed
  have hb := (isCompact_range d.continuous_target).isClosed
  have sp : Sparse S (range d.source) := by
    rw [d.range_source]
    rintro x (hx|hx) y (hy'|hy') h
    · exact sy hx hy' (hs.sub h)
    · exact (d.off hy' hx (hr.eqv.symm (hs.sub h))).elim
    · exact (d.off hx hy' (hs.sub h)).elim
    · exact hs.sparse hx hy' h
  have sp' : Sparse S (range d.target) := d.range_target.symm ▸ hs.sparse
  obtain ⟨h,hh⟩ := range_homeo d.continuous_source d.continuous_target (d.ker hr.eqv)
  obtain ⟨H,hH,eqv⟩ := ext hs.af ha hb sp sp' h
  have lift (w) : H (d.source w) = d.target w :=
    (hH ⟨_,mem_range_self w⟩).trans (congrArg Subtype.val (hh w))
  refine ⟨H,eqv,?_,?_⟩
  · rw [← d.range_source,← image_univ,← image_comp,show H ∘ d.source = d.target from funext lift,
      image_univ,d.range_target]
  · rw [← d.range_source]
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    rw [lift,lift]
    exact d.shift hr.eqv sub supp u v

end Paper9.Absorb.Copies
