import Paper9.GermDefs
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.Compactness.LocallyCompact

/-! Lemma 5(d) and the passage from (T3) to ambient charts.
The compactness test is applied before passing to the subtype.
An open partial map can be swapped with its inverse on two
disjoint compact open sets around a nontrivial pair. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {r : X → X → Prop} {s : Set X}

def T3 (r : X → X → Prop) : Prop :=
  ∀ x y, r x y → ∃ f : OpenPartialHomeomorph X X, x ∈ f.source ∧ f x = y ∧
    ∀ z ∈ f.source, r z (f z)

structure TameInput (r : X → X → Prop) : Prop where
  eqv : Equivalence r
  fin : ∀ x, {y | r x y}.Finite
  bound : ∃ N : ℕ, ∀ x, {y | r x y}.ncard ≤ N
  proper : ∀ K : Set X, IsCompact K → IsCompact {p : X × X | p.1 ∈ K ∧ r p.1 p.2}
  charts : T3 r

theorem T3.of_move (h : ∀ x y, r x y → ∃ f : H X, f x = y ∧ ∀ z, r z (f z)) :
    T3 r := by
  intro x y e
  obtain ⟨f,m,v⟩ := h x y e
  exact ⟨f.toOpenPartialHomeomorph,mem_univ _,m,fun z _ => v z⟩

theorem T3.restrict (h : T3 r) (o : IsOpen s) :
    T3 (fun x y : s => r x.val y.val) := by
  intro x y e
  obtain ⟨f,m,u,a⟩ := h x.val y.val e
  let _ : Nonempty s := ⟨x⟩
  let i := o.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  have all (z : s) : z ∈ i.source := by exact mem_univ _
  refine ⟨(i.trans f).trans i.symm,⟨⟨all x,m⟩,?_⟩,?_,?_⟩
  · change f x.val ∈ i.target
    rw [u]
    exact i.map_source (all y)
  · change i.symm (f x.val) = y
    rw [u]
    exact i.left_inv (all y)
  · intro z hz
    have p : f z.val ∈ i.target := hz.2
    change r z.val (i (i.symm (f z.val)))
    rw [i.right_inv p]
    exact a z.val hz.1.2

theorem TameInput.restrict (h : TameInput r) (o : IsOpen s)
    (k : IsClosed s ∨ ∀ x ∈ s, ∀ y, r x y → y ∈ s) :
    TameInput (fun x y : s => r x.val y.val) := by
  refine ⟨⟨fun x => h.eqv.refl x.val,h.eqv.symm,h.eqv.trans⟩,?_,?_,?_,h.charts.restrict o⟩
  · intro x
    exact (h.fin x.val).preimage Subtype.val_injective.injOn
  · obtain ⟨N,n⟩ := h.bound
    exact ⟨N,fun x => (ncard_le_ncard_of_injOn Subtype.val (fun _ b => b)
      Subtype.val_injective.injOn (h.fin x.val)).trans (n x.val)⟩
  · intro K c
    let T := {p : X × X | p.1 ∈ Subtype.val '' K ∧ r p.1 p.2}
    have t : IsCompact T := h.proper _ (c.image continuous_subtypeVal)
    have m : IsCompact (T ∩ Prod.snd ⁻¹' s) := by
      rcases k with cl|sat
      · exact t.inter_right (cl.preimage continuous_snd)
      rw [inter_eq_self_of_subset_left]
      · exact t
      rintro ⟨x,y⟩ ⟨⟨a,_,ha⟩,e⟩
      change a.val = x at ha
      subst x
      exact sat _ a.property y e
    apply (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).isCompact_iff.mpr
    convert m using 1
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨a,b⟩,⟨ma,e⟩,p⟩
      change (a.val,b.val) = (x,y) at p
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      exact ⟨⟨⟨a,ma,rfl⟩,e⟩,b.property⟩
    · rintro ⟨⟨⟨a,ma,ha⟩,e⟩,b⟩
      change a.val = x at ha
      subst x
      exact ⟨(a,⟨y,b⟩),⟨ma,e⟩,rfl⟩

theorem TameInput.clopen (h : TameInput r) (c : IsClopen s) :
    TameInput (fun x y : s => r x.val y.val) := h.restrict c.2 (.inl c.1)

theorem TameInput.saturated (h : TameInput r) (o : IsOpen s)
    (k : ∀ x ∈ s, ∀ y, r x y → y ∈ s) :
    TameInput (fun x y : s => r x.val y.val) := h.restrict o (.inr k)

theorem T3.swap_germ [T2Space X] [ZeroDimensionalSpace X] [WeaklyLocallyCompactSpace X]
    (e : Equivalence r) {x : X} (f : OpenPartialHomeomorph X X)
    (m : x ∈ f.source) (ne : x ≠ f x) (hf : ∀ z ∈ f.source, r z (f z)) :
    ∃ b : H X, b x = f x ∧ (∀ᶠ z in 𝓝 x, b z = f z) ∧ ∀ w, r w (b w) := by
  classical
  obtain ⟨A,B,a,b,ax,byx,d⟩ := t2_separation ne
  obtain ⟨K,c,k⟩ := exists_compact_mem_nhds x
  obtain ⟨U,o,xu,l⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp (inter_mem k
    (inter_mem (f.open_source.mem_nhds m)
      (inter_mem (a.mem_nhds ax) (f.continuousAt m (b.mem_nhds byx)))))
  have cl : IsClopen U := o
  have us : U ⊆ f.source := fun _ h => (l h).2.1
  have cu : IsCompact U := c.of_isClosed_subset cl.1 (fun _ h => (l h).1)
  let V := f '' U
  have cv : IsClopen V :=
    ⟨(cu.image_of_continuousOn (f.continuousOn.mono us)).isClosed,
      (f.isOpen_image_iff_of_subset_source us).mpr cl.2⟩
  have dis : Disjoint U V := by
    refine Disjoint.mono (fun _ h => (l h).2.2.1) ?_ d
    rintro _ ⟨z,hz,rfl⟩
    exact (l hz).2.2.2
  let g (z : X) := if z ∈ U then f z else if z ∈ V then f.symm z else z
  have left (z) (hz : z ∈ U) : g z = f z := ite_eq_left hz
  have right (z) (hz : z ∈ V) : g z = f.symm z := by
    unfold g
    rw [ite_eq_right (show z ∉ U from fun h => disjoint_left.mp dis h hz),ite_eq_left hz]
  have rest (z) (hz : z ∉ U ∪ V) : g z = z := by
    unfold g
    rw [ite_eq_right (show z ∉ U from fun h => hz (.inl h)),
      ite_eq_right (show z ∉ V from fun h => hz (.inr h))]
  have inv : Function.Involutive g := by
    intro z
    by_cases hz : z ∈ U ∪ V
    · rcases hz with h|⟨w,h,rfl⟩
      · rw [left _ h,right _ (mem_image_of_mem _ h),f.left_inv (us h)]
      · rw [right _ (mem_image_of_mem _ h),f.left_inv (us h),left _ h]
    rw [rest _ hz,rest _ hz]
  have cont : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ U ∪ V
    · rcases hz with h|h
      · apply (f.continuousAt (us h)).congr_of_eventuallyEq
        filter_upwards [cl.2.mem_nhds h] with w hw using left w hw
      · have m' : z ∈ f.target := by
          obtain ⟨u,hu,rfl⟩ := h
          exact f.map_source (us hu)
        apply (f.continuousAt_symm m').congr_of_eventuallyEq
        filter_upwards [cv.2.mem_nhds h] with w hw using right w hw
    apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [(cl.1.union cv.1).isOpen_compl.mem_nhds hz] with w hw using rest w hw
  let σ : H X := ⟨⟨g,g,inv,inv⟩,cont,cont⟩
  refine ⟨σ,left x xu,?_,?_⟩
  · filter_upwards [cl.2.mem_nhds xu] with w hw using left w hw
  intro z
  change r z (g z)
  by_cases hz : z ∈ U ∪ V
  · rcases hz with h|⟨w,h,rfl⟩
    · rw [left _ h]
      exact hf _ (us h)
    · rw [right _ (mem_image_of_mem _ h),f.left_inv (us h)]
      exact e.symm (hf _ (us h))
  rw [rest _ hz]
  exact e.refl z

theorem T3.swap [T2Space X] [ZeroDimensionalSpace X] [WeaklyLocallyCompactSpace X]
    (e : Equivalence r) {x : X} (f : OpenPartialHomeomorph X X)
    (m : x ∈ f.source) (ne : x ≠ f x) (hf : ∀ z ∈ f.source, r z (f z)) :
    ∃ b : H X, b x = f x ∧ ∀ w, r w (b w) := by
  obtain ⟨b,h,_,v⟩ := T3.swap_germ e f m ne hf
  exact ⟨b,h,v⟩

theorem T3.move [T2Space X] [ZeroDimensionalSpace X] [WeaklyLocallyCompactSpace X]
    (h : T3 r) (e : Equivalence r) :
    ∀ x y, r x y → ∃ f : H X, f x = y ∧ ∀ z, r z (f z) := by
  intro x y he
  by_cases a : x = y
  · exact ⟨Homeomorph.refl X,a,e.refl⟩
  obtain ⟨f,m,rfl,hf⟩ := h x y he
  exact T3.swap e f m a hf

theorem TameInput.move [T2Space X] [ZeroDimensionalSpace X] [WeaklyLocallyCompactSpace X]
    (h : TameInput r) :
    ∀ x y, r x y → ∃ f : H X, f x = y ∧ ∀ z, r z (f z) := h.charts.move h.eqv

end Paper9.Germ
