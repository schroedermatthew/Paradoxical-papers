import RandomFinitePartitions.Menus

/-! # §3. A jointly Borel refinement and the second line of (7) -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Fixed
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}

theorem product_bound {Λ : Type} [MeasurableSpace Λ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Λ) [IsProbabilityMeasure ν] {A : Set (Ω × Λ)} {C : Set Ω}
    (a : MeasurableSet A) (c : MeasurableSet C) {t : ℝ} (p : 0 ≤ t)
    (w : ∀ ω, ω ∉ C → ν.real (Prod.mk ω ⁻¹' A) ≤ t) :
    (μ.prod ν).real A ≤ t + μ.real C := by
  have e : (μ.prod ν).real A = ∫ ω, ν.real (Prod.mk ω ⁻¹' A) ∂μ := by
    simp_rw [measureReal_def]
    rw [integral_toReal (measurable_measure_prodMk_left a).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _),Measure.prod_apply a]
  let f := C.indicator fun _ => (1:ℝ)
  have int : Integrable f μ := (integrable_const _).indicator c
  have le (ω) : ν.real (Prod.mk ω ⁻¹' A) ≤ t + f ω := by
    by_cases h : ω ∈ C
    · rw [show f ω = 1 from Set.indicator_of_mem h _]
      exact (measureReal_mono (subset_univ _)).trans (probReal_univ.le.trans (le_add_of_nonneg_left p))
    rw [show f ω = 0 from Set.indicator_of_notMem h _,add_zero]
    exact w ω h
  rw [e]
  refine (integral_mono (Measure.integrable_measure_prodMk_left a (measure_ne_top _ _))
    ((integrable_const t).add int) le).trans ?_
  change (∫ ω, t + f ω ∂μ) ≤ _
  rw [integral_add (integrable_const t) int,integral_const]
  unfold f
  rw [integral_indicator c,setIntegral_const,smul_eq_mul,smul_eq_mul,probReal_univ,mul_one,one_mul]

variable [StandardBorelSpace X] {B : Geometry E} {r D : ℕ}

theorem refine_parts {t ε : ℝ} (tp : 0 ≤ t) (ep : 0 < ε)
    (h : ∀ Y : Set X, Y.Finite → Y.Nonempty → LocalParts B r D Y t)
    (a : Source) (J : Random E a.Ω)
    (sep : ∀ x y, y ∈ B.W r x → J.sep a.μ x y ≤ ε) : GlobalParts B r D (t+ε) := by
  let L := B.listed.some
  obtain ⟨b,P,m,menu⟩ := menus L J h
  obtain ⟨u,mu,hit,agree⟩ := representative L J
  let c (ω : a.Ω) (x : X) := code L J B r D (ω,u (ω,x))
  let i (ω : a.Ω) (x : X) := idx L (u (ω,x)) x
  let R (w : a.Ω × b.Ω) (x y : X) := (J.part w.1).r x y ∧
    P (c w.1 x) w.2 (i w.1 x) (i w.1 y)
  have sameC (ω x y) (e : (J.part ω).r x y) : c ω x = c ω y := by
    unfold c
    rw [agree ω x y e]
  have eq (w) : Equivalence (R w) := by
    refine ⟨fun x => ⟨(J.part _).refl _,(P _ _).refl _⟩,?_,?_⟩
    · rintro x y ⟨e,d⟩
      exact ⟨(J.part _).symm e,by rw [← sameC _ _ _ e]; exact (P _ _).symm d⟩
    rintro x y z ⟨e,d⟩ ⟨e',d'⟩
    rw [← sameC _ _ _ e] at d'
    exact ⟨(J.part _).trans e e',(P _ _).trans d d'⟩
  have joint : Measurable fun z : (a.Ω × b.Ω) × X × X => R z.1 z.2.1 z.2.2 := by
    have mc : Measurable fun z : a.Ω × X => c z.1 z.2 :=
      (measurable_code L J B r D).comp (measurable_fst.prodMk mu)
    have mi : Measurable fun z : a.Ω × X => i z.1 z.2 :=
      (measurable_idx L).comp (mu.prodMk measurable_snd)
    have pred : Measurable fun z : (Code × ℕ × ℕ) × b.Ω => P z.1.1 z.2 z.1.2.1 z.1.2.2 :=
      measurable_from_prod_countable_right fun z => m z.1 z.2.1 z.2.2
    have x : Measurable fun z : (a.Ω × b.Ω) × X × X => (z.1.1,z.2.1) :=
      measurable_fst.fst.prodMk measurable_snd.fst
    have y : Measurable fun z : (a.Ω × b.Ω) × X × X => (z.1.1,z.2.2) :=
      measurable_fst.fst.prodMk measurable_snd.snd
    exact (J.test.comp (measurable_fst.fst.prodMk measurable_snd)).and
      (pred.comp (((mc.comp x).prodMk ((mi.comp x).prodMk (mi.comp y))).prodMk measurable_fst.snd))
  let Q : Random E (a.Ω × b.Ω) := {
    part := fun w => {
      r := R w
      iseqv := eq w
      test := joint.comp (measurable_const.prodMk measurable_id)
      fin := fun x => ((J.part w.1).fin x).subset fun _ d => d.1 }
    sub := fun w x y d => J.sub w.1 x y d.1
    test := joint }
  refine ⟨by linarith,a.pair b,Q,?_,?_⟩
  · intro w x y e
    obtain ⟨e,p⟩ := (show R w x y from e)
    have m := (J.part w.1).symm (hit w.1 x)
    have n := (J.part w.1).trans m e
    let s := (w.1,u (w.1,x))
    have g : i w.1 y = idx L s.2 y := by
      unfold i s
      rw [agree w.1 x y e]
    rw [g] at p
    have u1 := same L J s m m (B.self r x)
    have u2 := same L J s n n (B.self r y)
    have k := ((mem_shape L J B D false s _ _).mp ((menu s).1 w.2 _ _ u1 u2 p)).2.2.2.1
    rw [at_idx L (J.sub _ _ _ m),at_idx L (J.sub _ _ _ n)] at k
    exact k
  · intro x y w
    refine (product_bound a.μ b.μ (Q.cut_measurable x y) (J.cut_measurable x y) tp ?_).trans
      (add_le_add le_rfl (sep x y w))
    intro ω no
    have xy : (J.part ω).r x y := not_not.mp no
    let s := (ω,u (ω,x))
    have ax := (J.part ω).symm (hit ω x)
    have ay := (J.part ω).trans ax xy
    refine (measureReal_mono ?_).trans ((menu s).2 _ _ (same L J s ax ay w))
    intro v cut both
    apply cut
    refine ⟨xy,?_⟩
    have g : i ω y = idx L s.2 y := by
      unfold i s
      rw [agree ω x y xy]
    change P (c ω x) v (i ω x) (i ω y)
    rw [g]
    exact both

end RandomFinitePartitions.Fixed
