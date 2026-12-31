import Mathlib.Topology.Separation.DisjointCover
import Paper7.RecurrentConsequences
import Paper7.Proposition1

/-! # Paper 7 §7.5. Obstructions on the compact extension

The argument about a disjointly translated open cover uses the
compact image of a clopen refinement. Proposition 1, applied to the
whole space as a Borel subset, excludes topological amenability.
-/

noncomputable section
open Function Set Classical TopologicalSpace Topology
namespace Paper7.Recurrent
variable {G X : Type} [Group G] [Countable G] [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {n : ℕ}

/-- The projection recovers the original configuration continuously,
so the equivariant graph map embeds the free part. -/
theorem lift_embedding (A : Paper7.Extension.Data Γ (Y n) (Z n)) :
    IsEmbedding A.lift ∧ A.proj ∘ A.lift = A.j :=
  ⟨IsEmbedding.of_comp A.continuous_lift A.continuous_proj A.emb,rfl⟩

omit [Countable G] in
/-- The one-copy form of §2.1 with arbitrary finite Borel moves. -/
theorem dense_images [MulAction.IsMinimal G X] (no : ¬ Packs G X 2 1) :
    Exceptional.DenseImages G X := by
  let : MetricSpace X := metrizableSpaceMetric X
  let : StandardBorelSpace X := by infer_instance
  have hg (g : G) : Measurable (fun x : X => g • x) := (continuous_const_smul g).measurable
  intro f mf hi S move
  obtain ⟨w,fin,reg,_,he⟩ := Lists.first_move hg mf (S := S) move
  rw [← show (fun x => w x • x) = f from funext he] at hi ⊢
  exact dense_range_of_no_doubling hg (MulAction.dense_orbit G) no w fin reg hi

omit [Countable G] [CompactSpace X] [MetrizableSpace X] [BorelSpace X] [ContinuousConstSMul G X] in
/-- A finite Borel self-injection with image in a closed set fills it densely,
so the closed set must be the whole space. -/
theorem closed_target (h : Exceptional.DenseImages G X) (f : X → X)
    (mf : Measurable f) (hi : Injective f) (S : Finset G)
    (move : ∀ x, ∃ g ∈ S, g • x = f x) (C : Set X) (cl : IsClosed C)
    (sub : range f ⊆ C) : C = univ :=
  eq_univ_of_forall fun x => closure_minimal sub cl (h f mf hi S move x)

omit [Countable G] in
/-- The translated members of an open cover cannot be pairwise disjoint
inside a proper subset. The target itself need not be open. -/
theorem open_cover [ZeroDimensionalSpace X] (h : Exceptional.DenseImages G X)
    {m : ℕ} (U : Fin m → Set X) (op : ∀ i, IsOpen (U i)) (cov : ⋃ i, U i = univ)
    (g : Fin m → G) (dis : Pairwise (Disjoint on fun i => (fun x : X => g i • x) '' U i))
    (V : Set X) (sub : ∀ i, (fun x : X => g i • x) '' U i ⊆ V) : V = univ := by
  obtain ⟨k,W,hW,hw,hd⟩ :=
    (IsOpenCover.of_sets op cov).exists_finite_nonempty_disjoint_clopen_cover
  choose label hlabel using fun i : Fin k => (hW i).2
  choose cell hcell using fun x : X => mem_iUnion.mp (hw (mem_univ x))
  let index := fun x => label (cell x)
  have mem (x) : x ∈ U (index x) := hlabel _ (hcell x)
  let f : X → X := fun x => g (index x) • x
  have cont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (continuous_const_smul (g (index x))).continuousAt.congr
    filter_upwards [(W (cell x)).isOpen.mem_nhds (hcell x)] with y hy
    have e : cell y = cell x := by
      by_contra ne
      exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hd ne)) (hcell y) hy
    simp only [f,index,e]
  have inj : Injective f := by
    intro x y eq
    have e : index x = index y := by
      by_contra ne
      exact Set.disjoint_left.mp (dis ne) ⟨x,mem x,rfl⟩ ⟨y,mem y,eq.symm⟩
    unfold f at eq
    rw [e] at eq
    exact MulAction.injective _ eq
  let S := Finset.univ.image g
  have mv (x) : ∃ a ∈ S, a • x = f x :=
    ⟨_, Finset.mem_image_of_mem g (Finset.mem_univ (index x)),rfl⟩
  have onto := closed_target h f cont.measurable inj S mv (range f)
    (isCompact_range cont).isClosed Subset.rfl
  apply eq_univ_of_forall
  intro y
  obtain ⟨x,rfl⟩ := (show y ∈ range f from onto.symm ▸ mem_univ y)
  exact sub (index x) ⟨x,mem x,rfl⟩

/-- Apply the subset clause of Proposition 1 to the clopen rearrangement. -/
theorem not_amenable (upper : ClopenEquiv G X (n+1) n) (no : ¬ Packs G X 2 1) :
    ¬ Stone.Amenable G X := by
  intro am
  have hg (g : G) : Measurable (fun x : X => g • x) := (continuous_const_smul g).measurable
  have rel : Stone.Rearrange G (univ : Set X) (n+1) n := by
    obtain ⟨l,fin,cl,bij⟩ := upper
    refine ⟨l,fin,fun i t => ?_,by simpa only [univ_prod_univ,bijOn_univ]⟩
    exact ((cl.isClopen_fiber t).1.measurableSet).preimage
      (measurable_id.prodMk (measurable_const (a := i)))
  have rev := rel.symm (by omega) MeasurableSet.univ hg
  have one := Stone.proposition1_subset am MeasurableSet.univ rev (le_refl 2)
  obtain ⟨l,fin,m,b⟩ := one.symm (le_refl 1) MeasurableSet.univ hg
  rw [univ_prod_univ,univ_prod_univ,bijOn_univ] at b
  refine no ⟨l,fin,fun t => ?_,b.1⟩
  have e : {p | l p = t} = ⋃ i, {x | l (x,i) = t} ×ˢ {i} := by
    ext p
    simp
  rw [e]
  exact MeasurableSet.iUnion fun i => (m i t).prod (measurableSet_singleton _)

/-- Both obstructions hold on the very same compact free minimal extension. -/
theorem obstructions (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : Paper7.Extension.Data Γ (Y n) (Z n), A.j = Subtype.val ∧
      letI : MeasurableSpace A.K := borel _
      MulAction.IsMinimal Γ A.K ∧ (∀ g : Γ, g ≠ 1 → ∀ x : A.K, g • x ≠ x) ∧
      ClopenEquiv Γ A.K (n+1) n ∧ (∀ k, 1 ≤ k → k < n → ¬ Packs Γ A.K (k+1) k) ∧
      Exceptional.DenseImages Γ A.K ∧ ¬ Stone.Amenable Γ A.K := by
  obtain ⟨A,e,_,_,_,_,_,_,minimal,free,_,up,low⟩ := free_minimal n hn
  let : MeasurableSpace A.K := borel _
  let : BorelSpace A.K := ⟨rfl⟩
  let : MulAction.IsMinimal Γ A.K := minimal
  have no := low 1 (le_refl 1) (by omega)
  exact ⟨A,e,minimal,free,up,low,dense_images no,not_amenable up no⟩

end Paper7.Recurrent
