import Paper2.Spectra

/-! Section 1.1. An injection along edges is continuous exactly when
its instructions are locally constant. At each source the finite list
of closed edge tests partitions the clopen side. Thus every test is
also open, and this remains true when read from the other end. -/

noncomputable section
open Classical TopologicalSpace
namespace Paper2.Graph

variable {V I : Type*} [TopologicalSpace V] {G : Graph V I} {A : Set V} {k : ℕ}

/-- The partners in a locally constant row give a continuous injection. -/
theorem Covers.exists_continuous_injection {u : V → PartialInstructions I k}
    (h : G.Covers A u) (hA : G.IsSide A)
    (hu : IsLocallyConstant u) :
    ∃ f : A × Fin k → (Aᶜ : Set V) × Fin k, Continuous f ∧ Function.Injective f ∧
      ∀ p, G.graph.Adj p.1.val (f p).1.val := by
  obtain ⟨f,hf,he⟩ := h.exists_injection hA
  refine ⟨f,?_,hf,fun p => ?_⟩
  · let g (p : A × Fin k) := ((f p).1.val, (f p).2)
    have hg : Continuous g := by
      apply continuous_def.mpr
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
      refine isOpen_iUnion fun a => isOpen_iUnion fun i => isOpen_iUnion fun b =>
        IsOpen.inter (IsOpen.inter ((isOpen_discrete {a}).preimage continuous_snd) ?_) ?_
      · exact (hu {v | v a = some (i,b)}).preimage
          (continuous_subtypeVal.comp continuous_fst)
      · exact hS.preimage (((G.turn i).continuous.comp
          (continuous_subtypeVal.comp continuous_fst)).prodMk (continuous_const (y := b)))
    exact (hg.fst.subtype_mk (fun p => (f p).1.property)).prodMk hg.snd
  · obtain ⟨i,hi,hy⟩ := he p
    exact ⟨i,h.active _ _ _ _ hi,hy⟩

variable [Fintype I] [T2Space V]

/-- Test each color in both directions. Injectivity and simplicity give
a unique instruction wherever a partner exists, and leave every other
target copy unused. -/
theorem clopenCoverage_of_injection (hA : G.IsSide A) (hm : IsClopen A)
    (f : A × Fin k → (Aᶜ : Set V) × Fin k) (hf : Continuous f)
    (inj : Function.Injective f) (edge : ∀ p, G.graph.Adj p.1.val (f p).1.val) :
    k ∈ G.clopenCoverage A := by
  let g (p : A × Fin k) := ((f p).1.val, (f p).2)
  have hg : Continuous g := (continuous_subtypeVal.comp hf.fst).prodMk hf.snd
  have gi : Function.Injective g := by
    intro p q h
    exact inj (Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2)
  let P (x : V) (a : Fin k) (i : I) (b : Fin k) :=
    ∃ hx : x ∈ A, g (⟨x,hx⟩,a) = (G.turn i x,b)
  have mp (a i b) : IsClosed {x | P x a i b} := by
    have e : {x | P x a i b} =
        Subtype.val '' {x : A | g (x,a) = (G.turn i x.val,b)} := by
      ext x
      exact ⟨by rintro ⟨hx,he⟩; exact ⟨⟨x,hx⟩,he,rfl⟩,
        by rintro ⟨⟨y,hy⟩,he,rfl⟩; exact ⟨hy,he⟩⟩
    rw [e]
    exact hm.1.isClosedMap_subtypeVal _ (isClosed_eq
      (hg.comp (continuous_id.prodMk continuous_const))
      (((G.turn i).continuous.comp continuous_subtypeVal).prodMk continuous_const))
  let R (x : V) (a : Fin k) (q : I × Fin k) :=
    x ∈ G.active q.1 ∧ (P x a q.1 q.2 ∨ P (G.turn q.1 x) q.2 q.1 a)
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
  let E (x : V) (a : Fin k) (q : I × Fin k) := x ∈ G.active q.1 ∧ P x a q.1 q.2
  have closed (a q) : IsClosed {x | E x a q} :=
    (G.clopen q.1).1.inter (mp a q.1 q.2)
  have cl (a q) : IsClopen {x | E x a q} := by
    refine ⟨closed a q,?_⟩
    have e : {x | E x a q}ᶜ =
        Aᶜ ∪ ⋃ q' : {q' // q' ≠ q}, {x | E x a q'.val} := by
      ext x
      simp only [Set.mem_compl_iff,Set.mem_union,Set.mem_iUnion,Set.mem_ofPred_eq]
      constructor
      · intro hn
        by_cases hx : x ∈ A
        · let p : A × Fin k := (⟨x,hx⟩,a)
          obtain ⟨i,hi,he⟩ := edge p
          have hs : E x a (i,(f p).2) := ⟨hi,hx,Prod.ext he.symm rfl⟩
          exact Or.inr ⟨⟨_,fun heq => hn (heq ▸ hs)⟩,hs⟩
        · exact Or.inl hx
      · rintro (hx | ⟨q',hq⟩) h
        · exact hx h.2.choose
        · exact q'.property (uniq x a _ _ ⟨hq.1,Or.inl hq.2⟩ ⟨h.1,Or.inl h.2⟩)
    apply isClosed_compl_iff.mp
    rw [e]
    exact hm.compl.1.union (isClosed_iUnion_of_finite fun _ => closed a _)
  have mr (a q) : IsClopen {x | R x a q} := by
    have e : {x | R x a q} = {x | E x a q} ∪
        G.turn q.1 ⁻¹' {x | E x q.2 (q.1,a)} := by
      ext x
      constructor
      · rintro ⟨hi,h | h⟩
        · exact Or.inl ⟨hi,h⟩
        · exact Or.inr ⟨G.stays _ _ hi,h⟩
      · rintro (⟨hi,h⟩ | ⟨hi,h⟩)
        · exact ⟨hi,Or.inl h⟩
        · exact ⟨by simpa only [G.invol] using G.stays q.1 (G.turn q.1 x) hi,Or.inr h⟩
    rw [e]
    exact (cl a q).union ((cl _ _).preimage (G.turn q.1).continuous)
  let u : V → PartialInstructions I k :=
    fun x a => if h : ∃ q, R x a q then some h.choose else none
  have spec (x a q) : u x a = some q ↔ R x a q := by
    unfold u
    split
    next h =>
      exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
        fun hq => congrArg some (uniq x a _ _ h.choose_spec hq)⟩
    next h => exact iff_of_false (by simp) (fun hq => h ⟨q,hq⟩)
  apply (offers_iff_covers hA k).mpr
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
  · apply locallyConstant_pi
    intro a
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro v
    suffices IsClopen {x | u x a = v} from this.2
    cases v with
    | some q => simpa only [spec] using mr a q
    | none =>
      have e : {x | u x a = none} = (⋃ q, {x | R x a q})ᶜ := by
        ext x
        simp only [Set.mem_compl_iff,Set.mem_iUnion,Set.mem_ofPred_eq,← spec]
        cases u x a <;> simp
      rw [e]
      exact (isClopen_iUnion_of_finite (mr a)).compl

/-- Clopen coverage of one specified side is equivalent to a continuous
injection on its copies, without any reverse map supplied as data. -/
theorem clopenCoverage_iff_injection (hA : G.IsSide A) (hm : IsClopen A) (k : ℕ) :
    k ∈ G.clopenCoverage A ↔
    ∃ f : A × Fin k → (Aᶜ : Set V) × Fin k, Continuous f ∧ Function.Injective f ∧
      ∀ p, G.graph.Adj p.1.val (f p).1.val := by
  constructor
  · intro h
    obtain ⟨u,hu,hb⟩ := (offers_iff_covers hA k).mp h
    exact hu.exists_continuous_injection hA hb
  · rintro ⟨f,hf,hinj,he⟩
    exact clopenCoverage_of_injection hA hm f hf hinj he

end Paper2.Graph
