import SparseErrors.ClassSample
import Paper9.CutTheorems

/-! # Borel matching from a common finite window and Paper 9 comparison -/

noncomputable section
namespace SparseErrors.Tiles
open scoped Classical Pointwise
open Set Filter Topology
open Paper9.Cut
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

variable [Countable G] [MeasurableConstSMul G X]

omit [Group G] [Countable G] [MeasurableConstSMul G X] in
theorem double (F : Finset G) (h : F.Nonempty) (S T : Finset G) :
    ∃ p : G × Bool → ↥F, 2*S.card ≤ T.card → T ⊆ F →
      (∀ v, v.1 ∈ S → (p v).val ∈ T) ∧ InjOn p {v | v.1 ∈ S} := by
  let d : ↥F := ⟨h.choose,h.choose_spec⟩
  by_cases ok : 2*S.card ≤ T.card ∧ T ⊆ F
  swap
  · exact ⟨fun _ => d,fun a b => (ok ⟨a,b⟩).elim⟩
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥S × Bool) ≤ Fintype.card ↥T by simpa [mul_comm] using ok.1)
  let p (v : G × Bool) : ↥F :=
    if e : v.1 ∈ S then ⟨(j (⟨v.1,e⟩,v.2)).val,ok.2 (j _).prop⟩ else d
  refine ⟨p,fun _ _ => ⟨?_,?_⟩⟩
  · intro v e
    simp only [p,dite_eq_left e]
    exact (j _).prop
  intro a ha b hb e
  change a.1 ∈ S at ha
  change b.1 ∈ S at hb
  have eq := congrArg Subtype.val e
  simp only [p,dite_eq_left ha,dite_eq_left hb] at eq
  obtain ⟨u,v⟩ := Prod.mk.inj (j.injective (Subtype.ext eq))
  exact Prod.ext (congrArg Subtype.val u) v

def window (F : Finset G) (C : Set X) (x : X) := F.filter fun g => g • x ∈ C

theorem window_test (F : Finset G) {C : Set X} (m : MeasurableSet C) (T : Finset G) :
    Measurable fun x => window F C x = T := by
  simp_rw [Finset.ext_iff,window,Finset.mem_filter]
  exact Measurable.forall fun g =>
    (measurable_const.and (m.mem.comp (measurable_const_smul g))).iff measurable_const

/-- For each center, inject the double set of source indices into the
destination indices. A source point uses each index g at center g⁻¹x.
A received point and its index determine the center uniquely. -/
theorem window_chart (F : Finset G) (ne : F.Nonempty)
    {C R : Set X} (mc : MeasurableSet C) (mr : MeasurableSet R)
    (bound : ∀ x, 2*visits C F (· • x) ≤ visits R F (· • x)) :
    Packs G MeasurableSet C R (F.card+1) F.card := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (F.card+1)) ≤ Fintype.card (↥F × Bool) by
      have := Finset.card_pos.mpr ne
      simp; omega)
  choose p hp using double F ne
  let g (i) := (e i).1.val
  let z (i) (x : X) := (g i)⁻¹ • x
  let j (i) := (g i,(e i).2)
  let out (i) (w : X) := p (window F C w) (window F R w) (j i)
  let take (i) (t : ↥F) := (t.val*(g i)⁻¹,F.equivFin t)
  let f (i) (x) := take i (out i (z i x))
  have move (i) (x) : (f i x).1 • x = (out i (z i x)).val • z i x := mul_smul ..
  have hit (i) (x) (hx : x ∈ C) : (j i).1 ∈ window F C (z i x) := by
    apply Finset.mem_filter.mpr
    exact ⟨(e i).1.prop,by simpa [j,z]⟩
  have rule (w) := hp (window F C w) (window F R w) (bound w) (Finset.filter_subset ..)
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro i
    refine ⟨(Set.finite_range (take i)).subset (fun x h => ?_),?_⟩
    · obtain ⟨x,rfl⟩ := h
      exact ⟨_,rfl⟩
    intro v
    have eq : {x | f i x = v} = {x | ∃ a b : Finset G, window F C (z i x) = a ∧
        window F R (z i x) = b ∧ take i (p a b (j i)) = v} := by
      ext x
      simp [f,out]
    rw [eq]
    exact (Measurable.exists fun a => Measurable.exists fun b =>
      ((window_test F mc a).comp (measurable_const_smul (g i)⁻¹)).and
      (((window_test F mr b).comp (measurable_const_smul (g i)⁻¹)).and measurable_const)).setOf
  · intro i x hx
    rw [move]
    exact (Finset.mem_filter.mp ((rule _).1 _ (hit i x hx))).2
  intro i l x y hx hy eq same
  have t : out i (z i x) = out l (z l y) := F.equivFin.injective eq
  rw [move,move,t] at same
  have center := MulAction.injective _ same
  have a := hit i x hx
  rw [center] at a t
  have je : j i = j l := (rule _).2 a (hit l y hy) t
  have ei : i = l := e.injective (Prod.ext (Subtype.ext (congrArg Prod.fst je))
    (show (j i).2 = (j l).2 from congrArg Prod.snd je))
  subst l
  exact ⟨rfl,MulAction.injective _ center⟩

/-- A finite list of Borel translation instructions, injective on C. -/
theorem window_match (a : Paper9.Amenable G) (F : Finset G) (ne : F.Nonempty)
    {C R : Set X} (mc : MeasurableSet C) (mr : MeasurableSet R)
    (bound : ∀ x, 2*visits C F (· • x) ≤ visits R F (· • x)) :
    ∃ f : X → X, Measurable f ∧ MapsTo f C R ∧ InjOn f C ∧
      ∃ W : Finset G, ∀ x, ∃ w ∈ W, w • x = f x := by
  obtain ⟨p⟩ := comparison a measurable_law C R mc mr F.card (Finset.card_pos.mpr ne)
    (window_chart F ne mc mr bound)
  let f (x) := (p.step 0 x).1 • x
  refine ⟨f,?_,fun _ h => p.into _ _ h,
    fun _ hx _ hy h => (p.inj 0 0 _ _ hx hy (Subsingleton.elim _ _) h).2,
    ((p.read 0).1.image Prod.fst).toFinset,fun x => ⟨_,?_,rfl⟩⟩
  · intro A ma
    have eq : f ⁻¹' A = ⋃ s : G × Fin 1, {x | p.step 0 x = s} ∩ (fun x => s.1 • x) ⁻¹' A := by
      ext x
      simp [f]
    rw [eq]
    exact MeasurableSet.iUnion fun s => ((p.read 0).2 s).inter (measurable_const_smul _ ma)
  simp only [Set.Finite.mem_toFinset]
  exact ⟨_,mem_range_self x,rfl⟩

end SparseErrors.Tiles
