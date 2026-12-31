import Paper5.Geometry
import Paper5.ChargeSeparation

/-! # Compression into two consecutive stack sizes (§8.1) -/

noncomputable section
namespace Paper5.Arrows
open Classical Filter Topology TopologicalSpace

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X]

/-- A piecewise translation into a stack of copies. -/
structure Packing (Γ X I L : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X] where
  step : I → X → Γ × L
  lc : ∀ i, IsLocallyConstant (step i)
  inj : ∀ i j x y, (step i x).2 = (step j y).2 → (step i x).1 • x = (step j y).1 • y →
    i = j ∧ x = y

theorem packing_of_fits {I : Type} [Fintype I] {n : ℕ} (h : Fits Γ X (Fintype.card I) n) :
    Nonempty (Packing Γ X I (Fin n)) := by
  obtain ⟨d,_,J,_,A,g,ha,hs,ht⟩ := h
  let B (i) := motion (g i) '' A i
  have hb (i) : IsClopen (B i) := clopen_move (ha i) _
  let e := Fintype.equivFin I
  have ex (i : I) (x : X) : ∃! j, x ∈ A j ∧ number A j x = (e i).val := by
    apply (number_props A x _).2
    rw [hs]
    exact lt_of_lt_of_le (e i).isLt (Nat.le_add_right _ _)
  choose j hj using fun i x => (ex i x).exists
  let u := fun (i : I) (x : X) => g (j i x) • x
  have hu (i x) : u i x ∈ B (j i x) := ⟨x,(hj i x).1,rfl⟩
  have bound (i x) : number B (j i x) (u i x) < n := by
    have hs := (number_props B (u i x) 0).1 _ (hu _ _)
    exact hs.trans_eq (ht _)
  let step := fun i x => (g (j i x), (⟨_, bound i x⟩ : Fin n))
  have lc (i : I) : IsLocallyConstant (j i) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(ha (j i x)).isOpen.mem_nhds (hj i x).1,
      (number_lc A ha (j i x)).eventually_eq x] with y hy e'
    exact (ex i y).unique (hj i y) ⟨hy,e'.trans (hj i x).2⟩
  refine ⟨step,fun i => ?_,?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hh := (number_lc B hb (j i x)).comp_continuous (continuous_const_smul (g (j i x)))
    filter_upwards [(lc i).eventually_eq x, hh.eventually_eq x] with y hy e'
    refine Prod.ext (congrArg g hy) (Fin.ext ?_)
    change number B (j i y) (g (j i y) • y) = number B (j i x) (g (j i x) • x)
    rw [hy]
    exact e'
  · intro i l x y hxy eq
    change u i x = u l y at eq
    have he : number B (j i x) (u i x) = number B (j l y) (u l y) := congrArg Fin.val hxy
    rw [eq] at he
    have h₁ := hu i x
    rw [eq] at h₁
    have hj' : j i x = j l y := ((number_props B (u l y) _).2 ((number_props B (u l y) 0).1 _ (hu l y))).unique
      ⟨h₁,he⟩ ⟨hu _ _,rfl⟩
    change g (j i x) • x = g (j l y) • y at eq
    rw [hj'] at eq
    have hxy' := MulAction.injective _ eq
    subst y
    exact ⟨e.injective (Fin.ext ((hj i x).2.symm.trans ((congrArg
      (fun z => number A z x) hj').trans (hj l x).2))),rfl⟩

variable [CompactSpace X]

/-- With no invariant probability, any number of labelled copies
fits into each sufficiently large stack. No comparison theorem enters. -/
theorem large [T2Space X] [ZeroDimensionalSpace X] (h : ¬HasInvariantProbability Γ X) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ (l : ℕ), n ≤ l → ∀ a : ℕ, Fits Γ X a l := by
  obtain ⟨f,hf,hp⟩ := positive_of_no_probability h
  obtain ⟨p,q,hl,hr,h,e⟩ := moves_of_mem hf
  obtain ⟨m,hm⟩ := hl.range_finite.bddAbove
  have hz : IsLocallyConstant (fun x => p x - (q x+1)) :=
    hl.comp₂ hr (fun a b => a - (b+1))
  have pack : Fits Γ X (m+1) m := by
    refine ⟨fun x => p x - (q x+1), hz, ?_⟩
    have eq : height X (m+1) + (fun x => p x - (q x+1)) = p + (fun x => m-q x) := by
      ext x
      have : p x ≤ m := hm (Set.mem_range_self x)
      have := e x
      have := hp x
      simp only [height, Pi.add_apply]
      omega
    rw [eq]
    have ew : height X m = q + (fun x => m-q x) := by
      ext x
      have : p x ≤ m := hm (Set.mem_range_self x)
      have := e x
      have := hp x
      simp only [height, Pi.add_apply]
      omega
    rw [ew]
    exact h.add (Moves.refl Γ (hr.comp fun t => m-t))
  exact ⟨m+1,by omega,fun l hl a => ((Fits.of_le Γ X (Nat.le_add_left a m)).trans
    (pack.grow a)).trans (.of_le _ _ (by omega))⟩

end Paper5.Arrows
