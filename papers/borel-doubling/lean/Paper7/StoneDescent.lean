import Paper7.StoneClaims

/-! # Paper 7 §2.3. Descending the distinguished piece

Equivariance makes the image of e invariant, so the inverse move at
a target in this image recovers a source there as well. For a relative
rearrangement the labels away from the clopen domain need not have
measurable fibers. Assign them the distinguished label before pulling back.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Stone

variable {K X G : Type} [Group G] [MulAction G K] [MulAction G X] {m : ℕ}

/-- Restriction of a piecewise translation to an invariant image, then
pullback to the original action. The domain B need not be invariant. -/
theorem pull_bijOn (e : K → X) (inj : Injective e) (eq : ∀ (g : G) x, e (g • x) = g • e x)
    {B : Set X} (l : X → G × Fin m)
    (h : BijOn (fun x => ((l x).1 • x,(l x).2)) B (B ×ˢ univ)) :
    BijOn (fun x => ((l (e x)).1 • x,(l (e x)).2)) (e ⁻¹' B) ((e ⁻¹' B) ×ˢ univ) := by
  have comm (x : K) : tagMap e ((l (e x)).1 • x,(l (e x)).2) =
      ((l (e x)).1 • e x,(l (e x)).2) := Prod.ext (eq _ _) rfl
  refine ⟨?_,?_,?_⟩
  · intro x hx
    refine ⟨?_,mem_univ _⟩
    change e ((l (e x)).1 • x) ∈ B
    rw [eq]
    exact (h.mapsTo (show e x ∈ B from hx)).1
  · intro x hx y hy a
    apply inj
    apply h.injOn hx hy
    exact (comm x).symm.trans ((congrArg (tagMap e) a).trans (comm y))
  · rintro ⟨x,i⟩ ⟨hx,_⟩
    obtain ⟨y,hy,a⟩ := h.surjOn (show (e x,i) ∈ B ×ˢ univ from ⟨hx,mem_univ _⟩)
    have t : (l y).1 • y = e x := congrArg Prod.fst a
    have p : e ((l y).1⁻¹ • x) = y := by rw [eq,← t,inv_smul_smul]
    refine ⟨(l y).1⁻¹ • x,show e _ ∈ B by rw [p]; exact hy,?_⟩
    dsimp only
    rw [p]
    exact Prod.ext (smul_inv_smul _ _) (congrArg (Prod.snd (α := X)) a)

variable [TopologicalSpace K] [TopologicalSpace X]

theorem fine_of_split (e : K → X) (inj : Injective e) (eq : ∀ (g : G) x, e (g • x) = g • e x)
    (reg : ∀ U : Set X, IsOpen U → IsGδ (e ⁻¹' U)ᶜ)
    (h : Split G (univ : Set X) m) : Fine G K m := by
  obtain ⟨D,u,l,op,_,constant,fin,cl,bij⟩ := h
  refine ⟨e ⁻¹' D,u,l ∘ e,Exceptional.closedUnion_iff.mpr (reg D op),
    fun x hx => constant (e x) hx,fin.subset (range_comp_subset_range _ _),?_,?_⟩
  · intro t
    have h := reg _ (cl t).isOpen_compl
    rw [preimage_compl,compl_compl,← compl_eq_univ_sdiff,preimage_inter,preimage_compl] at h
    exact h
  · have a := pull_bijOn e inj eq l bij
    rw [preimage_univ,univ_prod_univ,bijOn_univ] at a
    exact a

omit [TopologicalSpace K] in
theorem rearrange_of_split [MeasurableSpace K] [MeasurableSpace X] [BorelSpace X]
    (e : K → X) (inj : Injective e) (eq : ∀ (g : G) x, e (g • x) = g • e x)
    (me : Measurable e) {A : Set K} {B : Set X} (pre : e ⁻¹' B = A)
    (h : Split G B m) : Rearrange G A 1 m := by
  obtain ⟨D,u,l,_,_,constant,fin,cl,bij⟩ := h
  have mb : MeasurableSet (B \ D) := by
    have a : B \ D = ⋃ t ∈ range l, ((B \ D) ∩ {y | l y = t}) := by
      ext y
      constructor
      · intro h
        exact mem_iUnion₂.mpr ⟨l y,mem_range_self _,h,rfl⟩
      · intro h
        obtain ⟨_,_,a,_⟩ := mem_iUnion₂.mp h
        exact a
    rw [a]
    exact MeasurableSet.biUnion fin.countable fun t _ => (cl t).measurableSet
  let v := fun y => if y ∈ B \ D then l y else u
  have mv (t) : MeasurableSet {y | v y = t} := by
    have a : {y | v y = t} =
        ((B \ D) ∩ {y | l y = t}) ∪ ((B \ D)ᶜ ∩ {y | u = t}) := by
      ext y
      by_cases hy : y ∈ B \ D <;> simp [v,hy,-mem_sdiff]
    rw [a]
    apply (cl t).measurableSet.union
    by_cases h : u = t <;> simp [h,mb.compl]
  have restrict (x : K) (hx : x ∈ A) : v (e x) = l (e x) := by
    have a : e x ∈ B := by rw [← pre] at hx; exact hx
    by_cases d : e x ∈ D
    · simp [v,d,constant _ d]
    · exact ite_eq_left ⟨a,d⟩
  let w : Code G K 1 m := fun p => v (e p.1)
  refine ⟨w,?_,fun _ t => (mv t).preimage me,?_⟩
  · apply (fin.insert u).subset
    rintro _ ⟨p,rfl⟩
    unfold w v
    split
    · exact .inr (mem_range_self _)
    · exact .inl rfl
  have a := pull_bijOn e inj eq l bij
  rw [pre] at a
  have onA (p : K × Fin 1) (hp : p.1 ∈ A) :
      dispatch w p = ((l (e p.1)).1 • p.1,(l (e p.1)).2) := by
    simp only [dispatch,w,restrict _ hp]
  refine ⟨?_,?_,?_⟩
  · intro p hp
    rw [onA _ hp.1]
    exact a.mapsTo hp.1
  · intro p hp q hq r
    rw [onA _ hp.1,onA _ hq.1] at r
    exact Prod.ext (a.injOn hp.1 hq.1 r) (Subsingleton.elim _ _)
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := a.surjOn hp
    exact ⟨(x,0),⟨hx,mem_univ _⟩,onA _ hx⟩

end Paper7.Stone
