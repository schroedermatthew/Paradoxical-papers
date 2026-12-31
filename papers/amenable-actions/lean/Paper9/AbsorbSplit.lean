import Paper9.AbsorbRelation
import Paper9.AbsorbSparse
import Paper9.AbsorbThin
import Paper9.AFRealization
import Paper9.AbsorbExtension

/-! §§6.1–6.3. Complete the splitting theorem and remove the
splitting and binary-copy inputs from Proposition 14. -/

open Set MeasureTheory
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {R S E : X → X → Prop} {C : Set X}

lemma measurable_sat (hr : MinimalAF R) (hc : IsClosed C) : MeasurableSet (sat R C) := by
  obtain ⟨A⟩ := exhaustion hr.af
  have e : sat R C = ⋃ k, sat (A.T k) C := by
    ext x
    constructor
    · rintro ⟨y,hy,r⟩
      obtain ⟨k,h⟩ := (A.union _ _).mp r
      exact mem_iUnion.mpr ⟨k,y,hy,h⟩
    · intro h
      obtain ⟨k,y,hy,r⟩ := mem_iUnion.mp h
      exact ⟨y,hy,A.sub k r⟩
  rw [e]
  exact MeasurableSet.iUnion fun k => (closed_sat (A.tower k) hc).measurableSet

lemma invariant_from_null (hr : MinimalAF R) (hc : IsClosed C)
    (support : Supported R S C) (e : sat R C = sat S C)
    {μ : Measure X} (null : μ (sat S C) = 0) (hi : Invariant S μ) : Invariant R μ := by
  intro D hd f mf fi mv
  let N := sat R C
  have zn : μ N = 0 := by unfold N; rwa [e]
  have same (x : D) : f x ∈ N ↔ x.val ∈ N :=
    ⟨fun ⟨y,hy,p⟩ => ⟨y,hy,hr.eqv.trans (mv x) p⟩,
      fun ⟨y,hy,p⟩ => ⟨y,hy,hr.eqv.trans (hr.eqv.symm (mv x)) p⟩⟩
  let g : ↥(D \ N) → D := fun x => ⟨x,x.property.1⟩
  have rg : range (f ∘ g) = range f \ N := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨mem_range_self _,fun h => x.property.2 ((same _).mp h)⟩
    · rintro _ ⟨⟨x,rfl⟩,n⟩
      exact ⟨⟨x,x.property,fun h => n ((same x).mpr h)⟩,rfl⟩
  rw [← measure_sdiff_null (s := range f) zn,← rg,← measure_sdiff_null (s := D) zn]
  apply hi _ (hd.diff (measurable_sat hr hc)) _ (mf.comp
    (show Measurable g from measurable_subtypeVal.subtype_mk)) (fi.comp (fun _ _ h => Subtype.ext
      (congrArg (fun z : D => z.val) h)))
  intro x
  by_contra n
  exact x.property.2 (show (g x).val ∈ sat R C by rw [e]; exact (support (mv _) n).1)

variable [Nonempty X] [PerfectSpace X] [TotallyDisconnectedSpace X]

omit [CompactSpace X] [BorelSpace X] [Nonempty X] [PerfectSpace X]
  [TotallyDisconnectedSpace X] in
/-- Lemma 12(b). The original classes outside the saturation are unchanged. -/
theorem Split.outside (h : Split R S C) {x : X} (hx : x ∉ sat R C) (y : X) :
    R x y ↔ S x y := by
  refine ⟨fun r => ?_,fun s => h.sub s⟩
  by_contra n
  exact hx (h.sat_eq.symm ▸ (h.supported r n).1)

omit [CompactSpace X] [BorelSpace X] [Nonempty X] [PerfectSpace X]
  [TotallyDisconnectedSpace X] in
/-- Lemma 12(b). R is the least equivalence containing S and R restricted to C. -/
theorem Split.join (h : Split R S C) (hr : MinimalAF R) (he : Equivalence E)
    (hs : S ≤ E) (hc : ∀ x ∈ C, ∀ y ∈ C, R x y → E x y) : R ≤ E := by
  intro x y r
  by_cases s : S x y
  · exact hs x y s
  obtain ⟨⟨u,hu,p⟩,⟨v,hv,q⟩⟩ := h.supported r s
  have t := hr.eqv.trans (hr.eqv.symm (h.sub p)) (hr.eqv.trans r (h.sub q))
  exact he.trans (hs _ _ p) (he.trans (hc u hu v hv t) (he.symm (hs _ _ q)))

/-- Lemma 12 with the actual tower stages. Each kernel is a subrelation
of a single old tower, which preserves all its germs by local separation. -/
theorem lemma12_full (A : Exhaustion R) (hr : MinimalAF R) (hc : IsClosed C)
    (ht : Thin R C) : ∃ S, Split R S C ∧ ∃ B : Exhaustion S, ∀ i, ∃ k, B.T i ≤ A.T k := by
  obtain ⟨D⟩ := build_labels A hr hc ht
  have hs := D.minimal hr
  refine ⟨D.S,⟨hs,fun _ _ => D.sub,D.sparse,D.sat_eq hc,D.supported hc,?_⟩,?_⟩
  · intro μ hp
    constructor
    · intro hi
      have null := sat_null hs hi hc (sparse_thin hs hc D.sparse μ hp hi)
      exact invariant_from_null hr hc (D.supported hc) (D.sat_eq hc) null hi
    · exact fun hi B hb f m i mv => hi B hb f m i (fun x => D.sub (mv x))
  · let B : Exhaustion D.S := {
      T i x y := D.q i x = D.q i y
      tower i := kernel_tower (A.tower _) (D.cont_q i) (D.move_q i)
      union _ _ := Iff.rfl
      mono := by
        intro i j h x y p
        induction h with
        | refl => exact p
        | step h ih => exact congrArg (D.f _) ih
    }
    refine ⟨B,fun i => ⟨D.k i,?_⟩⟩
    intro x y e
    change D.q i x = D.q i y at e
    have a := D.move_q i x
    rw [e] at a
    have t := (A.tower (D.k i)).equiv
    exact t.trans a (t.symm (D.move_q i y))

/-- Lemma 12. The form used in the two absorption constructions. -/
theorem lemma12 : Splitting X := by
  intro R hr C hc ht
  obtain ⟨A⟩ := exhaustion hr.af
  obtain ⟨S,h,_⟩ := lemma12_full A hr hc ht
  exact ⟨S,h⟩

/-- Lemma 13. A thin copy of eventual equality disjoint from the
saturation of any prescribed closed thin set. -/
theorem lemma13 : ThinCopy X := thin_copy lemma12

/-- Proposition 14. Both the sparse extension theorem and the realization
of the resulting minimal AF relation are proved here. -/
theorem proposition14
    (hr : MinimalAF R) (he : Equivalence E) (sub : ∀ ⦃x y⦄, R x y → E x y)
    (hc : IsClosed C) (ht : Thin R C) (supp : Supported E R C)
    (emb : EmbedsE0 (fun u v : C => E u v)) : SingleHomeomorphism E :=
  absorption lemma12 lemma13 theorem15 (fun {_} h d => theorem9 h d) hr he sub hc ht supp emb

end Paper9.Absorb
