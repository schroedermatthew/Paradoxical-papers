import Paper2.Spectra

/-! Section 1.1. One-sided Borel coverage on k copies can be stated with
just a Borel injection along edges. Reverse instructions are recovered
by testing each of the finitely many possible incoming edges. -/

noncomputable section
open Classical TopologicalSpace
namespace Paper2.Graph

variable {V I : Type*} [TopologicalSpace V] [Fintype I] [MeasurableSpace V]
    [BorelSpace V] {G : Graph V I} {A : Set V} {k : ℕ}

/-- The partners in a Borel row of instructions give a Borel injection. -/
theorem Covers.exists_borel_injection {u : V → PartialInstructions I k}
    (h : G.Covers A u) (hA : G.IsSide A)
    (hu : @Measurable V (PartialInstructions I k) _ ⊤ u) :
    ∃ f : A × Fin k → (Aᶜ : Set V) × Fin k, Measurable f ∧ Function.Injective f ∧
      ∀ p, G.graph.Adj p.1.val (f p).1.val := by
  obtain ⟨f,hf,he⟩ := h.exists_injection hA
  refine ⟨f,?_,hf,fun p => ?_⟩
  · let g (p : A × Fin k) := ((f p).1.val, (f p).2)
    have hg : Measurable g := by
      intro S hS
      have e : g ⁻¹' S = ⋃ (a : Fin k) (i : I) (b : Fin k),
          {p | p.2 = a} ∩ {p | u p.1.val a = some (i,b)} ∩
            {p | (G.turn i p.1.val,b) ∈ S} := by
        ext p
        obtain ⟨j,hj,hy⟩ := he p
        simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_preimage]
        constructor
        · intro hp
          exact ⟨p.2,j,_,⟨rfl,hj⟩,by rwa [hy]⟩
        · rintro ⟨a,i,b,⟨ha,hi⟩,hs⟩
          rw [← ha,hj] at hi
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hi)
          rwa [hy] at hs
      rw [e]
      refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun i =>
        MeasurableSet.iUnion fun b => MeasurableSet.inter (MeasurableSet.inter
          (measurable_snd (measurableSet_singleton a)) ?_) ?_
      · exact (hu (show @MeasurableSet (PartialInstructions I k) ⊤
            {v | v a = some (i,b)} from trivial)).preimage
            (measurable_subtypeVal.comp measurable_fst)
      · exact (((G.turn i).continuous.measurable.comp
          (measurable_subtypeVal.comp measurable_fst)).prodMk (measurable_const (a := b))) hS
    exact (hg.fst.subtype_mk (h := fun p => (f p).1.property)).prodMk hg.snd
  · obtain ⟨i,hi,hy⟩ := he p
    exact ⟨i,h.active _ _ _ _ hi,hy⟩

variable [SecondCountableTopology V] [T2Space V]

/-- Test each color in both directions. Injectivity and simplicity give
a unique instruction wherever a partner exists, and leave every other
target copy unused. -/
theorem borelCoverage_of_injection (hA : G.IsSide A) (hm : MeasurableSet A)
    (f : A × Fin k → (Aᶜ : Set V) × Fin k) (hf : Measurable f)
    (inj : Function.Injective f) (edge : ∀ p, G.graph.Adj p.1.val (f p).1.val) :
    k ∈ G.borelCoverage A := by
  let g (p : A × Fin k) := ((f p).1.val, (f p).2)
  have hg : Measurable g := (measurable_subtypeVal.comp hf.fst).prodMk hf.snd
  have gi : Function.Injective g := by
    intro p q h
    exact inj (Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2)
  let P (x : V) (a : Fin k) (i : I) (b : Fin k) :=
    ∃ hx : x ∈ A, g (⟨x,hx⟩,a) = (G.turn i x,b)
  have mp (a i b) : MeasurableSet {x | P x a i b} := by
    have e : {x | P x a i b} =
        Subtype.val '' {x : A | g (x,a) = (G.turn i x.val,b)} := by
      ext x
      exact ⟨by rintro ⟨hx,he⟩; exact ⟨⟨x,hx⟩,he,rfl⟩,
        by rintro ⟨⟨y,hy⟩,he,rfl⟩; exact ⟨hy,he⟩⟩
    rw [e]
    exact hm.subtype_image (measurableSet_eq_fun
      (hg.comp (measurable_id.prodMk measurable_const))
      (((G.turn i).continuous.measurable.comp measurable_subtypeVal).prodMk measurable_const))
  let R (x : V) (a : Fin k) (q : I × Fin k) :=
    x ∈ G.active q.1 ∧ (P x a q.1 q.2 ∨ P (G.turn q.1 x) q.2 q.1 a)
  have mr (a q) : MeasurableSet {x | R x a q} :=
    (G.clopen q.1).2.measurableSet.inter ((mp a q.1 q.2).union
      ((mp q.2 q.1 a).preimage (G.turn q.1).continuous.measurable))
  have uniq (x a q q') (h : R x a q) (h' : R x a q') : q = q' := by
    rcases q with ⟨i,b⟩
    rcases q' with ⟨j,c⟩
    change x ∈ G.active i ∧ (P x a i b ∨ P (G.turn i x) b i a) at h
    change x ∈ G.active j ∧ (P x a j c ∨ P (G.turn j x) c j a) at h'
    rcases h with ⟨hi,⟨hx,hb⟩ | ⟨hy,hb⟩⟩ <;> rcases h' with ⟨hj,⟨hx',hc⟩ | ⟨hy',hc⟩⟩
    · obtain ⟨e,rfl⟩ := Prod.mk.inj (hb.symm.trans hc)
      rw [G.unique x i j hi hj e]
    · exact False.elim ((hA x j hj).mp hy' hx)
    · exact False.elim ((hA x i hi).mp hy hx')
    · rw [G.invol] at hb hc
      obtain ⟨e,rfl⟩ := Prod.mk.inj (gi (hb.trans hc.symm))
      rw [G.unique x i j hi hj (congrArg Subtype.val e)]
  let u : V → PartialInstructions I k :=
    fun x a => if h : ∃ q, R x a q then some h.choose else none
  have spec (x a q) : u x a = some q ↔ R x a q := by
    unfold u
    split
    next h =>
      exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
        fun hq => congrArg some (uniq x a _ _ h.choose_spec hq)⟩
    next h => exact iff_of_false (by simp) (fun hq => h ⟨q,hq⟩)
  apply (borel_coverage_iff hA k).mpr
  refine ⟨u,⟨fun x a i b e => ((spec x a _).mp e).1,?_,?_⟩,?_⟩
  · intro x a i b e
    obtain ⟨hi,h⟩ := (spec x a (i,b)).mp e
    apply (spec _ _ _).mpr
    refine ⟨G.stays _ _ hi,?_⟩
    change P (G.turn i x) b i a ∨ P (G.turn i (G.turn i x)) a i b
    rw [G.invol]
    exact Or.symm h
  · intro x hx a
    let p : A × Fin k := (⟨x,hx⟩,a)
    obtain ⟨i,hi,he⟩ := edge p
    exact ⟨i,(f p).2,(spec _ _ _).mpr ⟨hi,Or.inl ⟨hx,Prod.ext he.symm rfl⟩⟩⟩
  · have mc (a : Fin k) (v : Option (I × Fin k)) : MeasurableSet {x | u x a = v} := by
      cases v with
      | some q => simpa only [spec] using mr a q
      | none =>
        have e : {x | u x a = none} = (⋃ q, {x | R x a q})ᶜ := by
          ext x
          simp only [Set.mem_compl_iff,Set.mem_iUnion,Set.mem_ofPred_eq,← spec]
          cases u x a <;> simp
        rw [e]
        exact (MeasurableSet.iUnion (mr a)).compl
    let : MeasurableSpace (PartialInstructions I k) := ⊤
    apply measurable_to_countable'
    intro v
    have e : u ⁻¹' {v} = ⋂ a, {x | u x a = v a} := by
      ext x
      simp [funext_iff]
    rw [e]
    exact MeasurableSet.iInter fun a => mc a _

/-- Borel coverage of one specified side is equivalent to a bare Borel
injection on its copies, without any reverse map supplied as data. -/
theorem borelCoverage_iff_injection (hA : G.IsSide A) (hm : MeasurableSet A) (k : ℕ) :
    k ∈ G.borelCoverage A ↔
    ∃ f : A × Fin k → (Aᶜ : Set V) × Fin k, Measurable f ∧ Function.Injective f ∧
      ∀ p, G.graph.Adj p.1.val (f p).1.val := by
  constructor
  · intro h
    obtain ⟨u,hu,hb⟩ := (borel_coverage_iff hA k).mp h
    exact hu.exists_borel_injection hA hb
  · rintro ⟨f,hf,hinj,he⟩
    exact borelCoverage_of_injection hA hm f hf hinj he

end Paper2.Graph
