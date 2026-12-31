import LampDimension.Palette
import LampDimension.Rates

/-! # §2. Measurability of the conditional probabilities at each color

For varying x the evaluation of a random field indexed by X need
not be jointly measurable. Use integer tags, injective on each test.
This gives the same finite law with a countable product. -/

noncomputable section
open scoped Classical
open Set MeasureTheory
namespace LampDimension.Local

variable {X L : Type} [MeasurableSpace X]
variable [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L] [Nonempty L]
  (ν : Measure L) [IsProbabilityMeasure ν] {U V B : X → Finset X}
  {A : X → (X → L) → Prop}

variable (loc : ∀ x f g, EqOn f g ↑(U x) → (A x f ↔ A x g))

include loc in
omit [MeasurableSpace X] in
theorem tagged (tag : X → ℕ) (c : X → ℕ) (n : ℕ) (v : X → L)
    (x : X) (inj : InjOn tag ↑(U x)) :
    rate ν A c n v x =
      ∫ w, bit (A x (before c n v (w ∘ tag))) ∂fresh ℕ ν := by
  let S := U x
  let f (w : ↥S → L) := bit (A x (before c n v (fill S w)))
  have m : Measurable f := measurable_of_finite _
  have eq (w : X → L) : bit (A x (before c n v w)) = f (S.restrict w) := by
    apply congrArg bit
    apply propext
    apply loc
    intro y hy
    have d := fill_agrees S w hy
    change (fill S (S.restrict w)) y = w y at d
    simp only [before,splice]
    split_ifs <;> first | rfl | exact d.symm
  have mr : Measurable (S.restrict (π := fun _ => L)) :=
    Measurable.of_eval fun y => measurable_pi_apply y.val
  have mt : Measurable (fun w : ℕ → L => fun y : ↥S => w (tag y.val)) :=
    Measurable.of_eval fun y => measurable_pi_apply _
  have a := integral_map (μ := fresh X ν) mr.aemeasurable m.aestronglyMeasurable
  have b := integral_map (μ := fresh ℕ ν) mt.aemeasurable m.aestronglyMeasurable
  rw [restrict_law ν S tag inj] at b
  unfold fresh at a
  rw [Measure.infinitePi_map_restrict] at a
  unfold rate
  simp_rw [eq]
  exact a.symm.trans b

variable (hU : Listed U) (ma : ∀ f, Measurable f → Measurable fun x => A x f)
    (p : Palette U B)
include loc hU ma

omit [IsProbabilityMeasure ν] in
theorem varying {Y : Type} [MeasurableSpace Y] (p : Palette U B)
    {x : Y → X} (mx : Measurable x) (w : Y → X → L)
    (mw : ∀ z : Y → X, Measurable z → Measurable fun y => w y (z y)) :
    Measurable fun y => A (x y) (w y) := by
  obtain ⟨v,mv,cover⟩ := vectors (L := L) p.mt
  have eq : (fun y => A (x y) (w y)) =
      fun y => ∃ i, A (x y) (v i) ∧ ∀ z ∈ U (x y), v i z = w y z := by
    funext y
    apply propext
    constructor
    · intro h
      obtain ⟨i,e⟩ := cover _ (p.onSupport (x y)) (w y)
      exact ⟨i,(loc _ _ _ e).mpr h,fun _ a => e a⟩
    rintro ⟨i,h,e⟩
    exact (loc _ _ _ (fun z hz => e z hz)).mp h
  rw [eq]
  exact Measurable.exists fun i => ((ma _ (mv i)).comp mx).and
    (hU.each mx (fun y z => v i z = w y z) (fun z mz => ((mv i).comp mz).eq (mw z mz)))

theorem measurable_rate (n : ℕ) {v : X → L} (mv : Measurable v) :
    Measurable (rate ν A p.hue n v) := by
  let w (z : X × (ℕ → L)) := before p.hue n v (z.2 ∘ p.tag)
  have mw (g : X × (ℕ → L) → X) (mg : Measurable g) : Measurable fun z => w z (g z) := by
    have eval : Measurable fun z : X × (ℕ → L) => z.2 (p.tag (g z)) := by
      have e (z : X × (ℕ → L)) : ∃ i, i = p.tag (g z) := ⟨_,rfl⟩
      have m := Measurable.find (f := fun i (z : X × (ℕ → L)) => z.2 i)
        (p := fun i z => i = p.tag (g z)) (fun i => (measurable_pi_apply i).comp measurable_snd)
        (fun i => (measurable_const.eq (p.mt.comp mg)).setOf) e
      have eq (z) : Nat.find (e z) = p.tag (g z) := Nat.find_spec (e z)
      simpa only [eq] using m
    exact Measurable.ite (measurableSet_lt (p.mh.comp mg) measurable_const) (mv.comp mg) eval
  have mA := varying loc hU ma p measurable_fst w mw
  let H (x : X) (b : ℕ → L) := bit (A x (w (x,b)))
  have mh : Measurable (Function.uncurry H) :=
    Measurable.ite mA.setOf measurable_const measurable_const
  have m := (StronglyMeasurable.integral_prod_right (ν := fresh ℕ ν)
    (f := H) mh.stronglyMeasurable).measurable
  have e : rate ν A p.hue n v = fun x => ∫ b, H x b ∂fresh ℕ ν :=
    funext fun x => tagged ν loc p.tag p.hue n v x (p.onSupport x)
  exact e.symm ▸ m

end LampDimension.Local
