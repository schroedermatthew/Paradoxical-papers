import Paper9.CutAtlas

/-! The compact clopen choice in §3.2, without metrizability. -/
open Set TopologicalSpace Paper8.Fiber.Selection
open scoped Classical
noncomputable section
namespace Paper9.Cut.Atlas
variable {X T : Type} [TopologicalSpace X] [CompactSpace X] [ZeroDimensionalSpace X]

lemma choose_open (U : Port → Set X) (ho : ∀ i, IsOpen (U i)) (h : ∀ x, ∃ i, x ∈ U i) :
    ∃ f : X → Port, IsLocallyConstant f ∧ ∀ x, x ∈ U (f x) := by
  have aux (x : X) : ∃ (i : Port) (V : Set X), IsClopen V ∧ x ∈ V ∧ V ⊆ U i := by
    obtain ⟨i,hi⟩ := h x
    exact ⟨i,isTopologicalBasis_isClopen.mem_nhds_iff.mp ((ho i).mem_nhds hi)⟩
  choose i V hv m c using aux
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover V (fun x => (hv x).2)
    (fun x _ => mem_iUnion.mpr ⟨x,m x⟩)
  have ex (x : X) : ∃ y : F, x ∈ V y.val := by
    obtain ⟨y,hy,k⟩ := mem_iUnion₂.mp (hF (mem_univ x))
    exact ⟨⟨y,hy⟩,k⟩
  let d (x : X) (y : F) := x ∈ V y.val
  let j (p : F → Prop) := if k : ∃ y, p y then i k.choose.val else 0
  refine ⟨j ∘ d,(vector d (fun _ => test (hv _))).comp j,fun x => ?_⟩
  have e : ∃ y, d x y := ex x
  simp only [Function.comp_apply,j,dite_eq_left e]
  exact c _ e.choose_spec

lemma cheap [Fintype T] {w : X → T → ℝ} (hw : ∀ s, Continuous (fun x => w x s))
    (one : ∀ x, ∑ s, w x s = 1) {b : X → T → Port} (hb : IsLocallyConstant b) :
    ∃ f : X → Port, IsLocallyConstant f ∧ ∀ x, wt (w x) (fun s => b x s = f x) < 3/8 := by
  refine choose_open (fun i => {x | wt (w x) (fun s => b x s = i) < 3/8}) ?_
    (fun x => small _ (one x) (b x))
  intro i
  apply isOpen_lt _ continuous_const
  rw [continuous_iff_continuousAt]
  intro x
  have h : Continuous (fun y => wt (w y) (fun s => b x s = i)) := by
    apply continuous_finsetSum
    intro s _
    by_cases h : b x s = i
    · simpa only [h,ite_true] using (hw s)
    simp only [h,ite_false]
    exact continuous_const
  apply h.continuousAt.congr
  filter_upwards [hb.eventually_eq x] with y hy
  simp only [hy]

end Paper9.Cut.Atlas
