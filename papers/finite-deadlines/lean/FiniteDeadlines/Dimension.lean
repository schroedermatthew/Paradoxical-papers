import FiniteDeadlines.Translation
import FiniteDeadlines.Labels
import FiniteDeadlines.Split

/-! # §2.1. From a positive tail bound to dimension

The overlap test is on the subtype Y using the ambient balls. The set Y
need not be invariant. All diameter and overlap witnesses below are uniform
on one such Y, while the available sequences can vary with the point.
-/
namespace FiniteDeadlines
open Filter MulAction
open scoped Classical
noncomputable section

variable {G X : Type*} [Group G] [MulAction G X]

/-- If points with the same label in a test set are equivalent under R,
at most as many classes meet that set as there are possible labels. -/
theorem overlap_of_labels {ι : Type*} (R : Setoid X) (T : Set X)
    (f : X → ι) (L : Set ι) (inside : ∀ x ∈ T, f x ∈ L)
    (same : ∀ x ∈ T, ∀ y ∈ T, f x = f y → R x y) :
    (cell R '' T).encard ≤ L.encard := by
  let C (i : ι) := {z | ∃ x ∈ T, f x = i ∧ R x z}
  have sub : cell R '' T ⊆ C '' L := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨f x,inside _ hx,?_⟩
    ext z
    constructor
    · rintro ⟨y,hy,eq,h⟩
      exact R.trans (same x hx y hy eq.symm) h
    exact fun e => ⟨x,hx,rfl,e⟩
  exact (Set.encard_le_encard sub).trans (Set.encard_image_le _ _)

/-- At one sufficiently invariant sample, all labels near x are heavy at x. -/
theorem heavy_nearby {μ : Sample G} {P : Setoid X} {β : ℝ} {d : ℕ} {x y : X}
    {g : G} (small : μ.small g (β - 1/((d:ℝ)+2))) (e : g • x = y)
    (large : β ≤ μ.M P y) :
    cell P (μ.pick P y) ∈ {C | C ∈ μ.cells P x ∧ 1/((d:ℝ)+2) < μ.mass x C} := by
  subst y
  have low : 1/((d:ℝ)+2) < μ.mass x (cell P (μ.pick P (g • x))) := by
    have h := (abs_lt.mp (Sample.move small x (cell P (μ.pick P (g • x))))).2
    rw [μ.pick_mass] at h
    linarith
  refine ⟨?_,low⟩
  by_contra miss
  rw [μ.mass_off_sample _ _ _ miss] at low
  exact low.not_ge (div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg _) (by norm_num)))

section
variable [MeasurableSpace X]

/-- Admissibility in §1.1 does not impose a diameter bound. -/
structure Admissible (G : Type*) [Group G] [MulAction G X] (R : Setoid X) : Prop where
  test : Measurable fun p : X × X => R p.1 p.2
  inside : ∀ ⦃x y⦄, R x y → orbitRel G X x y
  size : ∃ b : ℕ, ∀ x, (cell R x).encard ≤ ↑b

/-- Section 1.2. Partitions are on Y itself, but displacements may leave Y. -/
def AsdimB (B : Balls G) (Y : Set X) (d : ℕ) :=
  MeasurableSet Y ∧ ∀ r : ℕ, 0 < r → ∃ (R : Setoid Y) (m : ℕ),
    (Measurable fun p : Y × Y => R p.1 p.2) ∧
    (∀ ⦃x y : Y⦄, R x y → B.close m x.val y.val) ∧
    ∀ x : Y, (cell R '' {y : Y | B.close r x.val y.val}).encard ≤ ↑(d+1)

variable [Countable G] [MeasurableConstSMul G X] [StandardBorelSpace X]

/-- A quantitative single-scale form of Lemma 1. Split the fibers of the
chosen label into components for steps of length at most 2r. -/
theorem partition_of_mass (B : Balls G) (Y : Set X) (μ : Sample G) (P : Setoid X)
    (test : Measurable fun p : X × X => P p.1 p.2)
    {b : ℕ} (size : ∀ x, (cell P x).encard ≤ ↑b) (r d : ℕ) {β : ℝ}
    (small : ∀ g ∈ B.K r, μ.small g (β - 1/((d:ℝ)+2)))
    (large : ∀ x ∈ Y, β ≤ μ.M P x) :
    ∃ R : Setoid Y, (Measurable fun p : Y × Y => R p.1 p.2) ∧
      (∀ ⦃x y : Y⦄, R x y → B.close (2*r*b*μ.support.card) x.val y.val) ∧
      ∀ x : Y, (cell R '' {y : Y | B.close r x.val y.val}).encard ≤ ↑(d+1) := by
  let R := P.comap (μ.pick P)
  have borel : Measurable fun p : X × X => R p.1 p.2 :=
    test.comp (((μ.pick_measurable P test).comp measurable_fst).prodMk
      ((μ.pick_measurable P test).comp measurable_snd))
  have maxsize (x) := Set.encard_le_coe_iff_finite_ncard_le.mp
    (show (cell R x).encard ≤ ↑(b*μ.support.card) from μ.pick_count P size (μ.pick P x))
  obtain ⟨S,ms,_,step,diam⟩ := B.split R (fun _ => 2*r) measurable_const
    (fun _ => rfl) borel (fun x => (maxsize x).1)
  refine ⟨S.comap Subtype.val,
    ms.comp ((measurable_subtypeVal.comp measurable_fst).prodMk
      (measurable_subtypeVal.comp measurable_snd)),?_,?_⟩
  · intro x y h
    obtain ⟨g,hg,eq⟩ := diam (show S x.val y.val from h)
    rw [Nat.mul_assoc (2*r)]
    exact ⟨g,B.mono (Nat.mul_le_mul_left _ (maxsize _).2) hg,eq⟩
  intro x
  apply le_trans _ (μ.heavy P x.val d)
  apply overlap_of_labels _ _ (fun y : Y => cell P (μ.pick P y.val))
  · rintro y ⟨g,hg,eq⟩
    exact heavy_nearby (small _ hg) eq (large _ y.property)
  rintro y ⟨g,hg,gy⟩ z ⟨h,hh,hz⟩ eq
  apply step
  · change P (μ.pick P y.val) (μ.pick P z.val)
    change μ.pick P z.val ∈ cell P (μ.pick P y.val)
    rw [eq]
    exact P.refl _
  refine ⟨h*g⁻¹,?_,?_⟩
  · rw [two_mul]
    exact B.mul hh (B.inv hg)
  · rw [mul_smul,← gy,inv_smul_smul,hz]

/-- §2.1, Lemma 1. The tail is uniform only on Y, which can be empty
and need not be invariant. The bound on cell sizes can depend on n. -/
theorem lemma1 (B : Balls G) {μ : ℕ → Sample G} (reiter : Reiter μ)
    {P : ℕ → Setoid X} (admissible : ∀ n, Admissible G (P n))
    {Y : Set X} (borel : MeasurableSet Y) (d : ℕ) {β : ℝ}
    (strict : 1/((d:ℝ)+2) < β) (N : ℕ)
    (large : ∀ y ∈ Y, ∀ n ≥ N, β ≤ (μ n).M (P n) y) :
    AsdimB B Y d := by
  refine ⟨borel,fun r _ => ?_⟩
  have good : ∀ᶠ n in atTop, ∀ g ∈ B.K r, (μ n).small g (β - 1/((d:ℝ)+2)) :=
    (eventually_all_finite (B.K r).finite_toSet).mpr fun g _ =>
      reiter g _ (sub_pos.mpr strict)
  obtain ⟨n,small,hn⟩ := (good.and (eventually_ge_atTop N)).exists
  obtain ⟨b,size⟩ := (admissible n).size
  obtain ⟨R,h⟩ := partition_of_mass B Y (μ n) (P n) (admissible n).test size r d small
    (fun y hy => large y hy n hn)
  exact ⟨R,_,h⟩

end

/-- An entry of the list. The boolean selects Q when true and M when false. -/
def score (q : Bool) (μ : Sample G) (P : Setoid X) (x : X) : ℝ :=
  if q then μ.Q P x else μ.M P x

theorem score_range (q : Bool) (μ : Sample G) (P : Setoid X) (x : X) :
    0 ≤ score q μ P x ∧ score q μ P x ≤ μ.M P x ∧ μ.M P x ≤ 1 := by
  have range := μ.score_bounds P x
  have a := sq_nonneg (μ.M P x)
  have b : μ.M P x ≤ 1 := by nlinarith [range.1,range.2]
  cases q
  · exact ⟨a.trans (range.1.trans range.2),le_rfl,b⟩
  exact ⟨a.trans range.1,range.2,b⟩

def entry (q : Bool) (μ : ℕ → Sample G) (P : ℕ → Setoid X) (x : X) :=
  liminf (fun n => score q (μ n) (P n) x) atTop

theorem entry_range (q : Bool) (μ : ℕ → Sample G) (P : ℕ → Setoid X) (x : X) :
    0 ≤ entry q μ P x ∧ entry q μ P x ≤ 1 := by
  have lo : ∀ᶠ n in atTop, 0 ≤ score q (μ n) (P n) x :=
    Eventually.of_forall fun n => (score_range ..).1
  have hi : ∀ᶠ n in atTop, score q (μ n) (P n) x ≤ 1 :=
    Eventually.of_forall fun n => (score_range q (μ n) (P n) x).2.1.trans (score_range q _ _ _).2.2
  refine ⟨le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hi) lo,
    liminf_le_of_le (isBoundedUnder_of_eventually_ge lo) ?_⟩
  intro b hb
  obtain ⟨_,a,c⟩ := (hb.and hi).exists
  exact a.trans c

theorem entry_tail {q : Bool} {μ : ℕ → Sample G} {P : ℕ → Setoid X} {x : X} {b : ℝ}
    (high : b < entry q μ P x) : ∀ᶠ n in atTop, b < (μ n).M (P n) x := by
  have lo : ∀ᶠ n in atTop, 0 ≤ score q (μ n) (P n) x :=
    Eventually.of_forall fun n => (score_range ..).1
  exact (eventually_lt_of_lt_liminf high (isBoundedUnder_of_eventually_ge lo)).mono
    fun n e => e.trans_le (score_range ..).2.1

/-- Equation (7) makes the fixed-sequence lower limit for M orbit invariant. -/
theorem entry_invariant {μ : ℕ → Sample G} (reiter : Reiter μ) (P : ℕ → Setoid X)
    {x y : X} (orbit : orbitRel G X x y) :
    entry false μ P x = entry false μ P y := by
  have le (u v : X) (e : orbitRel G X u v) : entry false μ P u ≤ entry false μ P v := by
    by_contra! gt
    obtain ⟨b,lo,hi⟩ := exists_between gt
    obtain ⟨c,bc,hc⟩ := exists_between hi
    obtain ⟨g,eq⟩ := e
    apply lo.not_ge
    have hup : ∀ᶠ n in atTop, (μ n).M (P n) v ≤ 1 :=
      Eventually.of_forall fun n => (score_range false _ _ _).2.2
    apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hup)
    filter_upwards [entry_tail hc,reiter g _ (sub_pos.mpr bc)] with n high close
    have a := (abs_lt.mp (Sample.move_M close v (P n))).2
    change g • v = u at eq
    rw [eq] at a
    linarith
  exact le_antisymm (le x y orbit) (le y x ((orbitRel G X).symm orbit))

/-- The infimum and supremum in (4) for one countable list. -/
def value (q : Bool) (μ : ℕ → Sample G) (P : ℕ → ℕ → Setoid X) : ℝ :=
  ⨅ x : X, ⨆ j : ℕ, entry q μ (P j) x

theorem value_nonneg (q : Bool) (μ : ℕ → Sample G) (P : ℕ → ℕ → Setoid X) :
    0 ≤ value q μ P :=
  Real.iInf_nonneg fun x => Real.iSup_nonneg fun j => (entry_range q μ (P j) x).1

theorem above_value {q : Bool} {μ : ℕ → Sample G} {P : ℕ → ℕ → Setoid X} {a : ℝ}
    (high : a < value q μ P) (x : X) : ∃ j, a < entry q μ (P j) x := by
  have upper (y : X) : BddAbove (Set.range fun j => entry q μ (P j) y) := by
    refine ⟨1,?_⟩
    rintro _ ⟨j,rfl⟩
    exact (entry_range ..).2
  have lower : BddBelow (Set.range fun y => ⨆ j : ℕ, entry q μ (P j) y) := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,rfl⟩
    exact Real.iSup_nonneg fun j => (entry_range ..).1
  exact (lt_ciSup_iff (upper x)).mp (high.trans_le (ciInf_le lower x))

variable [MeasurableSpace X]

/-- A countable cover by Borel subspaces of dimension at most d. -/
def DimensionLE (B : Balls G) (X : Type*) [MulAction G X] [MeasurableSpace X] (d : ℕ) :=
  ∃ Y : ℕ → Set X, (∀ i, AsdimB B (Y i) d) ∧ ∀ x : X, ∃ i, x ∈ Y i

/-- The printed reciprocal, equal to zero if no finite d works. -/
def dimensionValue (B : Balls G) (X : Type*) [MulAction G X] [MeasurableSpace X] : ℝ :=
  if h : ∃ d, DimensionLE B X d then 1/((Nat.find h : ℝ)+1) else 0

variable [Countable G] [MeasurableConstSMul G X] [StandardBorelSpace X]

/-- Use the countable tests β = 1/(d+2) + 1/(k+1). Their strict margins
are cofinal down to the threshold in Lemma 1. The parameter a lets the
dimension d vary across the cover. -/
theorem cover_above (B : Balls G) {μ : ℕ → Sample G} (reiter : Reiter μ)
    {P : ℕ → ℕ → Setoid X} (adm : ∀ j n, Admissible G (P j n))
    (q : Bool) (d : ℕ → ℕ)
    (high : ∀ x, ∃ a j, 1/((d a:ℝ)+2) < entry q μ (P j) x) :
    ∃ Y : ℕ → Set X, (∀ i, ∃ a, AsdimB B (Y i) (d a)) ∧ ∀ x : X, ∃ i, x ∈ Y i := by
  let β := fun (a k : ℕ) => 1/((d a:ℝ)+2) + 1/((k:ℝ)+1)
  let T (z : ℕ × ℕ × ℕ × ℕ) := {x | ∀ n ≥ z.2.2.2,
      β z.1 z.2.2.1 ≤ (μ n).M (P z.2.1 n) x}
  obtain ⟨e,onto⟩ := exists_surjective_nat (ℕ × ℕ × ℕ × ℕ)
  refine ⟨fun i => T (e i),?_,?_⟩
  · intro i
    change ∃ a, AsdimB B (T (e i)) (d a)
    obtain ⟨a,j,k,N⟩ := e i
    have borel : MeasurableSet (T (a,j,k,N)) :=
      (Measurable.forall fun n : ℕ => measurable_const.imp
        (measurable_const.le' ((μ n).measurable_scores _ (adm j n).test).1)).setOf
    exact ⟨a,lemma1 B reiter (adm j) borel (d a)
      (show 1/((d a:ℝ)+2) < β a k from lt_add_of_pos_right _
        (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)))
      N fun _ h => h⟩
  intro x
  obtain ⟨a,j,u⟩ := high x
  obtain ⟨k,v⟩ := exists_nat_one_div_lt (sub_pos.mpr u)
  have strict : β a k < entry q μ (P j) x := by unfold β; linarith
  obtain ⟨N,hn⟩ := eventually_atTop.mp (entry_tail strict)
  obtain ⟨i,eq⟩ := onto (a,j,k,N)
  exact ⟨i,by change x ∈ T (e i); rw [eq]; exact fun n h => (hn n h).le⟩

/-- If every point has some successful list entry, finite dimensions
suffice on a countable Borel cover. They can vary with the piece. -/
theorem theoremA_positive_necessary (B : Balls G) {μ : ℕ → Sample G} (reiter : Reiter μ)
    {P : ℕ → ℕ → Setoid X} (adm : ∀ j n, Admissible G (P j n))
    (q : Bool) (positive : ∀ x, ∃ j, 0 < entry q μ (P j) x) :
    ∃ Y : ℕ → Set X, (∀ i, ∃ d, AsdimB B (Y i) d) ∧ ∀ x : X, ∃ i, x ∈ Y i := by
  apply cover_above B reiter adm q id
  intro x
  obtain ⟨j,h⟩ := positive x
  obtain ⟨a,small⟩ := exists_nat_one_div_lt h
  have b : 0 < (a:ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  exact ⟨a,j,(one_div_le_one_div_of_le b (by simp)).trans_lt small⟩

/-- The point where the supremum over entries cannot exceed the next share. -/
theorem no_cover (B : Balls G) {μ : ℕ → Sample G} (reiter : Reiter μ)
    {P : ℕ → ℕ → Setoid X} (adm : ∀ j n, Admissible G (P j n))
    (q : Bool) (d : ℕ) (miss : ¬ DimensionLE B X d) :
    ∃ x : X, ∀ j, entry q μ (P j) x ≤ 1/((d:ℝ)+2) := by
  by_contra! high
  apply miss
  obtain ⟨Y,bounds,cover⟩ := cover_above B reiter adm q (fun _ => d) (fun x => ⟨0,high x⟩)
  exact ⟨Y,fun i => (bounds i).choose_spec,cover⟩

/-- Theorem A, the upper bound in (4), for both M and Q. Covers with
D = 0 and D = ∞ are included. No increasing condition is needed. -/
theorem theoremA_upper [Nonempty X] (B : Balls G) {μ : ℕ → Sample G} (reiter : Reiter μ)
    {P : ℕ → ℕ → Setoid X} (adm : ∀ j n, Admissible G (P j n))
    (q : Bool) : value q μ P ≤ dimensionValue B X := by
  have bound (d : ℕ) (miss : ¬ DimensionLE B X d) : value q μ P ≤ 1/((d:ℝ)+2) := by
    obtain ⟨x,hx⟩ := no_cover B reiter adm q d miss
    by_contra! high
    obtain ⟨j,h⟩ := above_value high x
    exact (hx j).not_gt h
  unfold dimensionValue
  split
  · rename_i ex
    cases e : Nat.find ex with
    | zero =>
      have one : value q μ P ≤ 1 := by
        by_contra! high
        obtain ⟨j,h⟩ := above_value high (Classical.arbitrary X)
        exact (entry_range ..).2.not_gt h
      simpa using one
    | succ d =>
      have miss := Nat.find_min ex (show d < Nat.find ex by omega)
      simpa [Nat.cast_succ,add_assoc,one_add_one_eq_two] using bound d miss
  · rename_i ex
    by_contra! pos
    obtain ⟨a,small⟩ := exists_nat_one_div_lt pos
    have b : 0 < (a:ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
    exact (bound a (fun h => ex ⟨a,h⟩)).not_gt
      ((one_div_le_one_div_of_le b (by linarith)).trans_lt small)

/-- At infinite dimension every admissible list has value zero, so it
also attains that value. -/
theorem theoremA_infinite [Nonempty X] (B : Balls G) {μ : ℕ → Sample G} (reiter : Reiter μ)
    {P : ℕ → ℕ → Setoid X} (adm : ∀ j n, Admissible G (P j n))
    (q : Bool) (inf : ¬ ∃ d, DimensionLE B X d) : value q μ P = 0 := by
  exact le_antisymm (by simpa [dimensionValue,inf] using theoremA_upper B reiter adm q)
    (value_nonneg ..)

end
end FiniteDeadlines
