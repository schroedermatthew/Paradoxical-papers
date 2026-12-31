import Paper9.AbsorbSelect
import Paper9.AbsorbInvariant

/-! §§6.1 and 6.3. Sparse closed sets are null. Repeated clopen
selection produces disjoint copies, each with the original measure. -/

open Set Filter Topology MeasureTheory
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [PerfectSpace X] [TotallyDisconnectedSpace X] {R : X → X → Prop}

lemma moves (hr : MinimalAF R) : ∃ f : ℕ → X → X,
    (∀ n, Continuous (f n) ∧ ∀ x, R x (f n x)) ∧
      ∀ ⦃i j⦄, i ≠ j → ∀ x, f i x ≠ f j x := by
  let P (f : X → X) := Continuous f ∧ ∀ x, R x (f x)
  let r (f g : X → X) := ∀ x, f x ≠ g x
  let : Std.Symm r := ⟨fun _ _ h x => (h x).symm⟩
  apply exists_seq_of_forall_finset_exists' P r
  intro t ht
  let Q (x y : X) := ∀ g ∈ t, g x ≠ y
  have hit (x) : ∃ y, R x y ∧ Q x y := by
    let D := (fun g : X → X => g x) '' (t : Set (X → X))
    have fin : D.Finite := t.finite_toSet.image _
    have ne : Dᶜ.Nonempty := by
      by_contra h
      have sub : univ ⊆ D := fun y _ => by by_contra ny; exact h ⟨y,ny⟩
      exact infinite_of_mem_nhds x univ_mem (fin.subset sub)
    obtain ⟨y,hy,ny⟩ := (hr.dense x).exists_mem_open fin.isClosed.isOpen_compl ne
    exact ⟨y,hy,fun g hg e => ny ⟨g,hg,e⟩⟩
  have near (h : X ≃ₜ X) (x : X) (q : Q x (h x)) : ∀ᶠ z in 𝓝 x, Q z (h z) := by
    apply t.finite_toSet.eventually_all.mpr
    intro g hg
    exact (isClosed_eq (ht g hg).1 h.continuous).isOpen_compl.mem_nhds (q g hg)
  obtain ⟨f,cf,m,p⟩ := select hr hit near
  exact ⟨f,⟨cf,m⟩,fun g hg x => p x g hg⟩

variable [MeasurableSpace X] [BorelSpace X] {C : Set X}

lemma sparse_thin (hr : MinimalAF R) (hc : IsClosed C) (sp : Sparse R C) :
    Thin R C := by
  intro μ hp hi
  obtain ⟨f,hf,sep⟩ := moves hr
  have key (i j : ℕ) {x y : X} (hx : x ∈ C) (hy : y ∈ C) (e : f i x = f j y) : x = y := by
    apply sp hx hy
    have r := (hf i).2 x
    rw [e] at r
    exact hr.eqv.trans r (hr.eqv.symm ((hf j).2 y))
  have ms (i) : MeasurableSet (f i '' C) :=
    (hc.isCompact.image (hf i).1).isClosed.measurableSet
  have eq (i) : μ (f i '' C) = μ C := by
    rw [image_eq_range]
    exact hi C hc.measurableSet _ ((hf i).1.measurable.comp measurable_subtypeVal)
      (fun x y e => Subtype.ext (key i i x.property y.property e)) (fun x => (hf i).2 x)
  have dis : Pairwise (Function.onFun Disjoint fun i => f i '' C) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    obtain rfl := key j i hy hx e
    exact sep ne _ e.symm
  by_contra n
  have h := measure_iUnion (μ := μ) dis ms
  simp_rw [eq] at h
  rw [ENNReal.tsum_const_eq_top_of_ne_zero n] at h
  exact measure_ne_top _ _ h

end Paper9.Absorb
