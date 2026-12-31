import LampDimension.ProductLaw

/-! # §2. Finite probabilities before and after a color is assigned -/

noncomputable section
open scoped Classical
open Set MeasureTheory
namespace LampDimension.Local

variable {X L : Type} [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L] [Nonempty L]

variable (ν : Measure L) [IsProbabilityMeasure ν] (U : X → Finset X)
  (A : X → (X → L) → Prop) (c : X → ℕ)

def fill (S : Finset X) (w : ↥S → L) (x : X) : L :=
  if h : x ∈ S then w ⟨x,h⟩ else Classical.arbitrary L

omit [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L] in
theorem fill_agrees (S : Finset X) (w : X → L) :
    EqOn (fill S (fun i => w i.val)) w ↑S := by
  intro x hx
  simp only [fill,dite_eq_left (show x ∈ S from hx)]

/-- The probability in the statement of Lemma 1, on the finite support. -/
def prob (x : X) : ℝ :=
  (Measure.pi (fun _ : ↥(U x) => ν)).real {w | A x (fill (U x) w)}

def bit (P : Prop) : ℝ := if P then 1 else 0

def before (n : ℕ) (v w : X → L) : X → L := splice (fun y => c y < n) v w

def changeOn (n : ℕ) (v a : X → L) : X → L := splice (fun y => c y = n) a v

def rate (n : ℕ) (v : X → L) (x : X) : ℝ :=
  ∫ w, bit (A x (before c n v w)) ∂fresh X ν

def after (n : ℕ) (v : X → L) (x : X) (a : X → L) : ℝ :=
  rate ν A c (n+1) (changeOn c n v a) x

def active (n : ℕ) (x : X) := (U x).filter fun y => c y = n

variable {U A} (loc : ∀ x f g, EqOn f g ↑(U x) → (A x f ↔ A x g))

omit [Fintype L] [Nonempty L] [MeasurableSingletonClass L] [IsProbabilityMeasure ν] in
theorem rate_nn (n : ℕ) (v : X → L) (x) : 0 ≤ rate ν A c n v x :=
  integral_nonneg fun _ => by unfold bit; split <;> simp

include loc

theorem rate_initial (v : X → L) (x : X) :
    rate ν A c 0 v x = prob ν U A x := by
  let S := U x
  let bad : Set (↥S → L) := {w | A x (fill S w)}
  let f := bad.indicator (1 : (↥S → L) → ℝ)
  have m : Measurable f := measurable_of_finite _
  have eq (w : X → L) : bit (A x (before c 0 v w)) = f (S.restrict w) := by
    have e : before c 0 v w = w := by ext; simp [before,splice]
    have h := loc x _ _ (fill_agrees S w)
    simp only [e,bit,f,Set.indicator,bad,mem_ofPred_eq,Pi.one_apply]
    exact if_congr h.symm rfl rfl
  unfold rate
  simp_rw [eq]
  have mr : Measurable (S.restrict (π := fun _ => L)) :=
    Measurable.of_eval fun y => measurable_pi_apply y.val
  have e := integral_map (μ := fresh X ν) mr.aemeasurable
    m.aestronglyMeasurable
  refine e.symm.trans ?_
  unfold fresh
  rw [Measure.infinitePi_map_restrict]
  exact integral_indicator_one (Set.Finite.measurableSet (Set.toFinite _))

omit [Fintype L] [Nonempty L] [MeasurableSingletonClass L] in
theorem rate_last (n : ℕ) (v : X → L) (x : X) (done : ∀ y ∈ U x, c y < n) :
    rate ν A c n v x = bit (A x v) := by
  have e (w) : A x (before c n v w) ↔ A x v :=
    loc x _ _ fun y hy => ite_eq_left (done y hy)
  unfold rate
  simp_rw [e]
  simp

omit [Fintype L] [Nonempty L] [MeasurableSingletonClass L] [IsProbabilityMeasure ν] in
theorem after_local (n : ℕ) (v : X → L) (x : X) (a b : X → L)
    (eq : EqOn a b ↑(active U c n x)) : after ν A c n v x a = after ν A c n v x b := by
  have e (w) : A x (before c (n+1) (changeOn c n v a) w) ↔
      A x (before c (n+1) (changeOn c n v b) w) := by
    apply loc
    intro y hy
    by_cases he : c y = n
    · have d := eq (show y ∈ (↑(active U c n x) : Set X) from Finset.mem_filter.mpr ⟨hy,he⟩)
      simp only [before,changeOn,splice,he,d]
    simp only [before,changeOn,splice,he,ite_false]
  unfold after rate
  simp_rw [e]

omit [Fintype L] [Nonempty L] [MeasurableSingletonClass L] [IsProbabilityMeasure ν] in
theorem after_miss (n : ℕ) (v : X → L) (x : X) (a : X → L)
    (miss : ¬ ∃ y ∈ U x, c y = n) : after ν A c n v x a = rate ν A c n v x := by
  have e (w) : A x (before c (n+1) (changeOn c n v a) w) ↔ A x (before c n v w) := by
    apply loc
    intro y hy
    have ne : c y ≠ n := fun h => miss ⟨y,hy,h⟩
    simp only [before,changeOn,splice]
    split_ifs <;> first | rfl | omega
  unfold after rate
  simp_rw [e]

omit [IsProbabilityMeasure ν] in
theorem measurable_trial (n : ℕ) (v : X → L) (x : X) :
    Measurable fun w => bit (A x (before c n v w)) := by
  let f (w : ↥(U x) → L) := bit (A x (before c n v (fill (U x) w)))
  have e : (fun w => bit (A x (before c n v w))) = f ∘ (U x).restrict := by
    funext w
    apply congrArg bit
    apply propext
    apply loc
    intro y hy
    have d := fill_agrees (U x) w hy
    change (fill (U x) ((U x).restrict w)) y = w y at d
    simp only [before,splice]
    split_ifs <;> first | rfl | exact d.symm
  rw [e]
  exact (measurable_of_finite f).comp (Measurable.of_eval fun y => measurable_pi_apply y.val)

theorem average (n : ℕ) (v : X → L) (x : X) :
    (∫ a, after ν A c n v x a ∂fresh X ν) = rate ν A c n v x := by
  have e (a b : X → L) :
      before c (n+1) (changeOn c n v a) b = before c n v (splice (fun y => c y = n) a b) := by
    funext y
    simp only [before,changeOn,splice]
    split_ifs <;> first | rfl | omega
  unfold after rate
  simp_rw [e]
  exact splice_average ν _ _ (measurable_trial c loc n v x)
    (fun _ => by unfold bit; split <;> simp)

end LampDimension.Local
