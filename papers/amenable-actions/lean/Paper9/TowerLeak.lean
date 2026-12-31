import Paper9.TowerReseat

/-! §7.2. The mass routed into the good classes is at most the
old height bound times the mass of their slots. -/
open Set Filter Topology MeasureTheory
namespace Paper9.Tower
open Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    {R T : X → X → Prop} {A B C D : Set X}

variable {G : Type} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] {μ : Measure X}

variable {P : Set X} {S : X → X → Prop} [IsProbabilityMeasure μ]
    {N L : ℕ} {e : ℝ}

omit [Nonempty X] in
lemma leak (t : AFTower R) (le : R ≤ S) (b : BaseMap G R)
    (d : IsClopen D) (s : Stable R D) (hi : Invariant S μ)
    (n : ∀ x, (fiber R x).ncard ≤ N) (p : Cut.Packing G Dᶜ P (Fin 1) (Fin 1))
    (seat : ∀ x ∈ Dᶜ, b.r x = x → S x ((p.step 0 x).1 • x)) :
    μ.real Dᶜ ≤ N * μ.real P := by
  let H := {x | x ∈ Dᶜ ∧ b.r x = x}
  have c : IsClopen H := by
    refine d.compl.inter (show IsClopen {x | b.r x = x} from
      ⟨isClosed_eq b.cont continuous_id,isOpen_iff_mem_nhds.mpr ?_⟩)
    exact fun _ hx => stable_eq t b.cont continuous_id (fun z => t.equiv.symm (b.move z)) hx
  have r : Invariant R μ := fun D m f a i h => hi D m f a i (fun x => le _ _ (h x))
  have lim (x : X) : qty R x Dᶜ ≤ N * qty R x H := by
    by_cases hx : x ∈ D
    · have emp : fiber R x ∩ Dᶜ = ∅ := eq_empty_iff_forall_notMem.mpr
        fun _ e => e.2 ((s e.1).mp hx)
      simp [qty,emp]
    have pos : 1 ≤ qty R x H := (ncard_pos ((fin t x).inter_of_left H)).mpr
      ⟨_,b.move x,mt (s (b.move x)).mpr hx,(b.same (b.move x)).symm⟩
    exact (ncard_le_ncard inter_subset_left (fin t x)).trans
      ((n x).trans (Nat.le_mul_of_pos_right _ pos))
  have h := real_counts t r d.compl c isClopen_univ 1 (-(N : ℝ)) 0 (fun x => by
    have q : (qty R x Dᶜ : ℝ) ≤ N * qty R x H := by exact_mod_cast lim x
    linarith only [q])
  have m : μ.real H ≤ μ.real P := by
    let f (x : H) := (p.step 0 x).1 • x.val
    have co : Continuous f := (Cut.move ((p.lc 0).comp Prod.fst)).comp continuous_subtypeVal
    have i : Function.Injective f := fun x y e => Subtype.ext
      (p.inj 0 0 x y x.property.1 y.property.1 (Subsingleton.elim _ _) e).2
    have eq := hi H c.isOpen.measurableSet f co.measurable i
      (fun x => seat _ x.property.1 x.property.2)
    have sub : range f ⊆ P := by
      rintro _ ⟨x,rfl⟩
      exact p.into _ _ x.property.1
    rw [measureReal_def,← eq]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono sub)
  have y := mul_le_mul_of_nonneg_left m (Nat.cast_nonneg N)
  linarith only [h,y]

omit [Nonempty X] [TotallyDisconnectedSpace X] [CompactSpace X] [BorelSpace X] [MetricSpace X] in
lemma full_error (ep : 0 < e) (small : μ.real Dᶜ ≤ e)
    (bal : |μ.real (A ∩ D) - μ.real (B ∩ D)| ≤ e * μ.real D) :
    |μ.real A - μ.real B| ≤ e + e := by
  have q (C : Set X) : μ.real C ≤ μ.real (C ∩ D) + e := by
    have sub : C ⊆ (C ∩ D) ∪ Dᶜ := fun x h => by
      by_cases u : x ∈ D
      · exact Or.inl ⟨h,u⟩
      exact Or.inr u
    exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl small))
  have z := mul_le_mul_of_nonneg_left (measureReal_le_one (μ := μ) (s := D)) ep.le
  obtain ⟨p,r⟩ := abs_le.mp bal
  rw [abs_le]
  constructor
  · have u : μ.real (A ∩ D) ≤ μ.real A := measureReal_mono inter_subset_left
    linarith only [q B,u,z,p]
  have u : μ.real (B ∩ D) ≤ μ.real B := measureReal_mono inter_subset_left
  linarith only [q A,u,z,r]

end Paper9.Tower
