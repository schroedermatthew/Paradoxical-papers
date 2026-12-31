import RandomFinitePartitions.Refinement

/-! # §3. The two finite comparison formulas and the representative bound -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Fixed
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}

variable [StandardBorelSpace X] (B : Geometry E) (r S D : ℕ)

theorem singletons : GlobalParts B r D 1 := by
  let a : Source := { Ω := Unit, μ := Measure.dirac () }
  let J : Random E a.Ω := {
    part := fun _ => OccasionalBounds.discrete X
    sub := fun _ x y h => by change x = y at h; rw [h]
    test := (OccasionalBounds.discrete X).test.comp measurable_snd }
  refine ⟨zero_le_one,a,J,?_,?_⟩
  · intro ω x y eq
    change x = y at eq
    rw [eq]
    exact B.self _ _
  exact fun x y _ => (measureReal_mono (subset_univ _)).trans probReal_univ.le

omit [StandardBorelSpace X] in
theorem restrict_parts (Y : Set X) (t : ℝ) (h : GlobalParts B r D t) : LocalParts B r D Y t := by
  obtain ⟨p,a,J,d,e⟩ := h
  exact ⟨p,a,fun ω => (J.part ω).toSetoid,
    fun x y => J.test.comp (measurable_id.prodMk (measurable_const (a := (x,y)))),
    fun ω x _ y _ => d ω x y,fun x _ y _ => e x y⟩

/-- The first inequality of (8) does not require amenability. -/
theorem proposition3_first : opt (BorelRows B r D) ≤ 2 * opt (GlobalParts B r D) := by
  have t : opt (BorelRows B r D) / 2 ≤ opt (GlobalParts B r D) := by
    refine le_csInf ⟨_,singletons B r D⟩ ?_
    rintro t ⟨p,a,J,d,e⟩
    obtain ⟨q,s,l⟩ := law_kernel_supported B.listed.some J a.μ
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    apply below (A := BorelRows B r D) fun _ w => w.1
    refine ⟨by linarith,q,fun x z no => s x z fun ω h => no (d ω _ _ h),?_⟩
    intro x y w
    linarith [l x y,e x y w]
  linarith

variable [Nonempty X]

/-- Theorem B, second line, using only the auxiliary-partition condition. -/
theorem theoremB_parts (hr : 0 < r) (h : PairEstimates B) :
    opt (GlobalParts B r D) = sSup (values (LocalParts B r D)) := by
  apply comparison (fun _ _ p => p.1) ⟨_,singletons B r D⟩ (restrict_parts B r D)
  · rintro Y t u l ⟨a,b,P,m,diam,e⟩
    exact ⟨a.trans l,b,P,m,diam,fun x i y j w => (e x i y j w).trans l⟩
  intro t pos loc ε ep
  obtain ⟨a,J,sep⟩ := h r hr _ ep
  exact refine_parts pos ep loc a J sep

/-- Theorem B. No bound on the diameters of the auxiliary classes is needed. -/
theorem equation7 (hr : 0 < r) (h : PairEstimates B) :
    opt (BorelRows B r S) = opt (Rows B r S univ) ∧
    opt (Rows B r S univ) = sSup (values (Rows B r S)) ∧
    opt (GlobalParts B r D) = sSup (values (LocalParts B r D)) :=
  ⟨(theoremB_rows B r S hr h).1,(theoremB_rows B r S hr h).2,theoremB_parts B r D hr h⟩

theorem theoremB (hr : 0 < r) (s : Sampling B) (h : UAmenable B) :
    opt (BorelRows B r S) = opt (Rows B r S univ) ∧
    opt (Rows B r S univ) = sSup (values (Rows B r S)) ∧
    opt (GlobalParts B r D) = sSup (values (LocalParts B r D)) :=
  equation7 B r S D hr (theoremA_12 s h)

#print axioms equation7
#print axioms theoremB
#print axioms proposition3_first

end RandomFinitePartitions.Fixed
