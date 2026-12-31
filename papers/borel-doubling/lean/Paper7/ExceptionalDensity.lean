import Paper7.ExceptionalJoin

/-! # Paper 7 §13.3. Density and category of the exceptional set

The dense-image property is needed only for the injection equal to the
first copy on C and the identity on its complement.
-/

noncomputable section
open Set Function Classical

namespace Paper7.Exceptional

def DenseImages (G Y : Type) [Group G] [MulAction G Y] [TopologicalSpace Y]
    [MeasurableSpace Y] : Prop :=
  ∀ f : Y → Y, Measurable f → Injective f → ∀ S : Finset G,
    (∀ x, ∃ g ∈ S, g • x = f x) → DenseRange f

def ClosedUnion {Y : Type} [TopologicalSpace Y] (A : Set Y) :=
  ∃ K : ℕ → Set Y, (∀ j, IsClosed (K j)) ∧ A = ⋃ j, K j

variable {G I Y : Type} [Group G] [MulAction G Y] [TopologicalSpace Y]
    {gen : I → G} {C : Set Y} {d : Bool → C → I}

theorem closedUnion_iff {A : Set Y} : ClosedUnion A ↔ IsGδ Aᶜ := by
  constructor
  · rintro ⟨K,h,rfl⟩
    rw [compl_iUnion]
    exact IsGδ.iInter_of_isOpen fun j => (h j).isOpen_compl
  · intro h
    obtain ⟨U,ho,e⟩ := h.eq_iInter_nat
    refine ⟨fun j => (U j)ᶜ,fun j => (ho j).isClosed_compl,?_⟩
    simpa only [compl_compl,compl_iInter] using congrArg (fun s : Set Y => sᶜ) e

namespace Core

variable (h : Core gen C d)
include h

theorem closed_complement : ClosedUnion Cᶜ :=
  closedUnion_iff.mpr (by rw [compl_compl]; exact h.gd)

variable [ContinuousConstSMul G Y]

/-- The image of either copy is relatively open, by translating its
open pieces and using invariance for the inverse translate. -/
theorem image_open (b : Bool) :
    ∃ V : Set Y, IsOpen V ∧ range (send gen d b) = C ∩ V := by
  choose U ho hu using fun i => isOpen_induced_iff.mp (h.pieces b i)
  let V := ⋃ i, (fun y : Y => (gen i)⁻¹ • y) ⁻¹' U i
  refine ⟨V,isOpen_iUnion fun i => (ho i).preimage (continuous_const_smul _),?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨h.send_mem b x,mem_iUnion.mpr ⟨d b x,?_⟩⟩
    rw [mem_preimage,send,inv_smul_smul]
    change x ∈ Subtype.val ⁻¹' U (d b x)
    rw [hu]
    exact rfl
  · rintro ⟨hc,hv⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    let x : C := ⟨(gen i)⁻¹ • y,h.inv _ _ hc⟩
    have eq : d b x = i := by
      have hx : x ∈ Subtype.val ⁻¹' U i := hi
      rw [hu] at hx
      exact hx
    exact ⟨x,by rw [send,eq]; exact smul_inv_smul _ _⟩

theorem relatively_clopen (b : Bool) :
    IsClopen {x : C | x.val ∈ range (send gen d b)} := by
  have op (a : Bool) : IsOpen {x : C | x.val ∈ range (send gen d a)} := by
    obtain ⟨V,hV,e⟩ := h.image_open a
    have eq : {x : C | x.val ∈ range (send gen d a)} = Subtype.val ⁻¹' V := by
      ext x
      simp [e]
    rw [eq]
    exact hV.preimage continuous_subtypeVal
  have eq : {x : C | x.val ∈ range (send gen d b)}ᶜ =
      {x : C | x.val ∈ range (send gen d (!b))} := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,y,e⟩ := h.onto x.val x.property
      by_cases he : a = b
      · subst a
        exact (hx ⟨y,e⟩).elim
      have ne : a = !b := by cases a <;> cases b <;> simp_all
      rw [ne] at e
      exact ⟨y,e⟩
    · rintro ⟨y,hy⟩ ⟨z,hz⟩
      have e : (!b,y) = (b,z) := h.inj (hy.trans hz.symm)
      have bad : (!b) = b := congrArg Prod.fst e
      cases b <;> contradiction
  exact ⟨isOpen_compl_iff.mp (by rw [eq]; exact op _),op _⟩

theorem omissions_nonmeagre [Nonempty Y] [BaireSpace Y] :
    ¬ IsMeagre (range (send gen d true)) := by
  have c : C.Nonempty := by
    by_contra hn
    have m := h.small
    rw [Set.not_nonempty_iff_eq_empty.mp hn,compl_empty] at m
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty m
  obtain ⟨x,hx⟩ := c
  obtain ⟨V,hV,e⟩ := h.image_open true
  have mem : send gen d true ⟨x,hx⟩ ∈ C ∩ V := by rw [← e]; exact mem_range_self _
  intro m
  rw [e] at m
  apply not_isMeagre_of_isOpen hV ⟨_,mem.2⟩
  apply (m.union h.small).mono
  intro y hy
  by_cases hc : y ∈ C
  · exact .inl ⟨hc,hy⟩
  exact .inr hc

variable [Fintype I] [MeasurableSpace Y] [BorelSpace Y]

theorem density (all : DenseImages G Y) : Dense (range (join gen d id)) := by
  apply all _ (h.measurable_join measurable_id) (h.join_injective injective_id)
    (insert 1 (Finset.univ.image gen))
  intro x
  by_cases hx : x ∈ C
  · exact ⟨gen (d false ⟨x,hx⟩),Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem gen (Finset.mem_univ _)),by rw [join,dite_eq_left hx]; rfl⟩
  · exact ⟨1,Finset.mem_insert_self _ _,by rw [join,dite_eq_right hx,one_smul]; rfl⟩

theorem dense_complement (all : DenseImages G Y) : Dense Cᶜ := by
  obtain ⟨V,hV,e⟩ := h.image_open true
  have incl : range (send gen d true) ⊆ closure Cᶜ := by
    intro x hx
    rw [e] at hx
    apply mem_closure_iff.mpr
    intro U ho hu
    obtain ⟨y,⟨hy,hy'⟩,hit⟩ := (h.density all).inter_open_nonempty _
      (ho.inter hV) ⟨x,hu,hx.2⟩
    refine ⟨y,hy,fun hc => ?_⟩
    have hmiss : y ∈ (range (join gen d id))ᶜ := by
      rw [h.complement,e]
      exact ⟨hc,hy'⟩
    exact hmiss hit
  intro x
  by_cases hx : x ∈ C
  · let a := gen (d true ⟨x,hx⟩)
    have hc : a • x ∈ closure Cᶜ := incl ⟨⟨x,hx⟩,rfl⟩
    have step : Cᶜ ⊆ (fun y : Y => a⁻¹ • y) ⁻¹' Cᶜ := fun y hy => h.exterior _ y hy
    have hm := (continuous_const_smul a⁻¹).closure_preimage_subset Cᶜ (closure_mono step hc)
    change a⁻¹ • a • x ∈ closure Cᶜ at hm
    simpa using hm
  exact subset_closure hx

theorem omissions [Nonempty Y] [BaireSpace Y] (all : DenseImages G Y) :
    let D := (range (join gen d id))ᶜ
    IsGδ D ∧ ¬ IsMeagre D ∧ interior D = ∅ ∧ ¬ ClosedUnion D := by
  have dens := h.density all
  have nm : ¬ IsMeagre (range (join gen d id))ᶜ := by
    rw [h.complement]
    exact h.omissions_nonmeagre
  refine ⟨?_,nm,dens.interior_compl,?_⟩
  · obtain ⟨V,hV,e⟩ := h.image_open true
    rw [h.complement,e]
    exact h.gd.inter hV.isGδ
  · intro hc
    have hd := closedUnion_iff.mp hc
    rw [compl_compl] at hd
    apply nm
    unfold IsMeagre
    rw [compl_compl]
    exact residual_of_dense_Gδ hd dens

end Core
end Paper7.Exceptional
