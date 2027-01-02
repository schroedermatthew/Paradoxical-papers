import Weiss.Vary.Bill
import Weiss.Vary.Heat
import FOne.PatchObs
import FOne.Fejer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Reading the common names after the sweep

Count on the packed chart. For agreement, test the directed edge only
when the name is live at both endpoints. Every passing bit is live there. -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (ind SymmMoves Adj Tests Vec Scale moment Cell hood)

namespace Weiss.Vary
open FOne (FinObs cosine_count)
open FOne.Patch (obs_map obs_pre obs_pair)

namespace Readout

variable {G X : Type*} [Group G] [MulAction G X] {m k : ℕ} {P : ℝ}
  {S : Finset G} {u r : X → Vec m} {a : X → X → Vec m}

private lemma hood_cell (hs : SymmMoves S) (hd : (S.card : ℝ) ≤ exp P) :
    Cell P (hood S : X → Finset X) (fun _ (_ : Fin m) => 0) (fun _ => False) where
  refl x := mem_image.mpr ⟨1, hs.1, one_smul G x⟩
  symm x y hy := by
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨g⁻¹, hs.2 g hg, inv_smul_smul g x⟩
  degree x := by
    apply le_trans _ hd
    exact_mod_cast (show (hood S x).card ≤ S.card from card_image_le)
  nonneg _ _ := le_rfl
  inside _ _ _ := rfl

private def EdgeOK {L : ℕ} (S : Finset G) (A : X → Chart m L)
    (U : X → Vec L) (a : X → X → Vec L) (t : ℝ) (x : X) (i : Fin L) : Prop :=
  ∀ y ∈ hood S x, i ∈ (A x).live → i ∈ (A y).live →
    (U x i - U y i) ^ 2 + a x y i < t ^ 2

private def Pass (A : Bool → Prop) (t z : ℝ) : Prop :=
  (A false ∧ t < -cos z) ∨ (A true ∧ t < cos z)

private def bit (t z : ℝ) : Bool := if t < cos z then true else false

section Measurability

variable [MeasurableSpace X]

private lemma obs_set {Y : Type*} {f : X → Y} (hf : FinObs f) (p : Y → Prop) :
    MeasurableSet {x | p (f x)} := by
  simpa only [eq_iff_iff, iff_true] using (obs_map p hf).2 True

private lemma measurable_edge {L : ℕ} {A : X → Chart m L} {U R : X → Vec L}
    {a : X → X → Vec L} (hm : ∀ g : G, Measurable (fun x : X => g • x))
    (hA : FinObs A) (hf : FOne.Field S U R a) (t : ℝ) (i : Fin L) :
    MeasurableSet {x | EdgeOK S A U a t x i} := by
  have he : {x | EdgeOK S A U a t x i} =
      ⋂ g ∈ S, {x | i ∈ (A x).live → i ∈ (A (g • x)).live →
        (U x i - U (g • x) i) ^ 2 + a x (g • x) i < t ^ 2} := by
    ext x
    simp [EdgeOK, hood]
  rw [he]
  refine S.measurableSet_biInter fun g hg => ?_
  have hu := obs_pair (obs_pair hf.mu (obs_pre hf.mu (hm g))) (hf.ma g hg)
  have hc := obs_pair hA (obs_pre hA (hm g))
  generalize @Chart.live m L = live
  exact obs_set (obs_pair hc hu) (fun p => i ∈ live p.1.1 → i ∈ live p.1.2 →
    (p.2.1.1 i - p.2.1.2 i)^2 + p.2.2 i < t^2)

private lemma measurable_pass {L : ℕ} {A : X → Chart m L} {U : X → Vec L}
    (hA : FinObs A) (hu : FinObs U) (t : ℝ) (i : Fin L) :
    MeasurableSet {x | Pass (A x i) t (U x i)} :=
  obs_set (obs_pair hA hu) (fun p => Pass (p.1 i) t (p.2 i))

private lemma measurable_bit (hu : FinObs u) (t : ℝ) (i : Fin m) :
    Measurable (fun x => bit t (u x i)) :=
  Measurable.ite (obs_set hu (fun v => t < cos (v i))) measurable_const measurable_const

end Measurability

private lemma pass_bit {A : Bool → Prop} {t z : ℝ} (ht : 0 < t) (hp : Pass A t z) :
    A (bit t z) := by
  rcases hp with ⟨ha, hz⟩ | ⟨ha, hz⟩
  · rwa [bit, if_neg (by linarith : ¬t < cos z)]
  · rwa [bit, if_pos hz]

private lemma bit_eq {A B : Bool → Prop} {t z w : ℝ} (ht : 0 < t)
    (hz : Pass A t z) (hw : Pass B t w) (hd : (z - w) ^ 2 < t ^ 2) :
    bit t z = bit t w := by
  have hzw : |z - w| < t := (sq_lt_sq₀ (abs_nonneg _) ht.le).mp (by rwa [sq_abs])
  obtain ⟨h₁, h₂⟩ := abs_lt.mp ((Real.abs_cos_sub_cos_le z w).trans_lt hzw)
  unfold bit
  split <;> split
  · rfl
  · rcases hw with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  · rcases hz with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  · rfl

/-- A single nonnegative summand of the heat already controls its cosine mode. -/
private lemma moment_le {n : ℕ} {A : Tests m} {v : Vec m} {d : ℝ}
    (hm : 0 < (m : ℝ)) (hd : 0 < d) (hP : d ^ 24 ≤ P)
    (hh : FOne.heat n A v ≤ (m : ℝ) / P) (b : Bool)
    (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    |moment A v b j| ≤ (m : ℝ) / d ^ 12 := by
  obtain _ | j := j
  · omega
  have hs : moment A v b (j + 1) ^ 2 / (m : ℝ) ≤ (m : ℝ) / (d ^ 12) ^ 2 := by
    calc
      _ ≤ ∑ l ∈ range n, moment A v b (l + 1) ^ 2 / (m : ℝ) :=
        single_le_sum (f := fun l => moment A v b (l + 1) ^ 2 / (m : ℝ))
          (fun _ _ => div_nonneg (sq_nonneg _) hm.le) (mem_range.mpr hjn)
      _ ≤ FOne.heat n A v := single_le_sum
        (f := fun c => ∑ l ∈ range n, moment A v c (l + 1) ^ 2 / (m : ℝ))
        (fun _ _ => sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) hm.le) (mem_univ b)
      _ ≤ (m : ℝ) / P := hh
      _ ≤ _ := div_le_div_of_nonneg_left hm.le (by positivity) (by rw [← pow_mul]; exact hP)
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, div_pow]
  exact ((div_le_iff₀ hm).mp hs).trans_eq (by ring)

/-- At most one of the two margins can pass. If the edge test then fails,
the bill divided by the squared margin is at least one. -/
private lemma charge {p q e : Prop} {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b)
    (hpq : ¬(p ∧ q)) (he : b < t ^ 2 → e) :
    ind p + ind q ≤ ind ((p ∨ q) ∧ e) + b / t ^ 2 := by
  have h : ind p + ind q = ind (p ∨ q) := by
    by_cases hp : p
    · have hq : ¬q := fun hq => hpq ⟨hp, hq⟩
      simp [ind, hp, hq]
    · simp [ind, hp]
  rw [h]
  by_cases hpass : e
  · simp only [hpass, and_true]
    exact le_add_of_nonneg_right (div_nonneg hb (sq_nonneg _))
  · have h1 : 1 ≤ b / t ^ 2 :=
      (one_le_div (pow_pos ht _)).mpr (le_of_not_gt (mt he hpass))
    have hi : ind (p ∨ q) ≤ 1 := by unfold ind; split <;> norm_num
    simpa [ind, hpass] using hi.trans h1

private lemma bill_budget (m : ℕ) (hk : 1 ≤ k) (hP : (100 * (k : ℝ)) ^ 24 ≤ P) :
    (m : ℝ) / P / (1 / (100 * (k : ℝ))) ^ 2 ≤ (m : ℝ) / (2 * (k : ℝ)) := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have h3 : (100 * (k : ℝ)) ^ 3 ≤ P :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ 100 * (k : ℝ)) (by decide : 3 ≤ 24)).trans hP
  rw [div_div]
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity)
  calc
    2 * (k : ℝ) ≤ 100 * (k : ℝ) := by linarith
    _ = (100 * (k : ℝ)) ^ 3 * (1 / (100 * (k : ℝ))) ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)

private lemma row_count {A : Tests m} {v b : Vec m} {e : Fin m → Prop}
    (hk : 1 ≤ k) (hP : (100 * (k : ℝ)) ^ 24 ≤ P) (hm : 0 < (m : ℝ))
    (hn : ∀ i, 0 ≤ b i)
    (hc : FOne.heat ((100 * k) ^ 6) A v + ∑ i, b i ≤ (m : ℝ) / P)
    (he : ∀ i, b i < (1 / (100 * (k : ℝ))) ^ 2 → e i) :
    (∑ i, (ind (A i false) + ind (A i true))) / 2 ≤
      (∑ i, ind (Pass (A i) (1 / (100 * (k : ℝ))) (v i) ∧ e i)) + (m : ℝ) / k := by
  let t := 1 / (100 * (k : ℝ))
  have ht : 0 < t := by unfold t; positivity
  have hm' : 1 ≤ m := by exact_mod_cast hm
  have hh : FOne.heat ((100 * k) ^ 6) A v ≤ (m : ℝ) / P :=
    (le_add_of_nonneg_right (sum_nonneg fun i _ => hn i)).trans hc
  have hmode := moment_le hm (by positivity : 0 < 100 * (k : ℝ)) hP hh
  have hfalse := cosine_count m k hk hm' (fun i => A i false) v (-1) (Or.inr rfl) (hmode false)
  have htrue := cosine_count m k hk hm' (fun i => A i true) v 1 (Or.inl rfl) (hmode true)
  simp only [neg_one_mul] at hfalse
  simp only [one_mul] at htrue
  have hsum : (∑ i, ind (A i false ∧ t < -cos (v i))) + (∑ i, ind (A i true ∧ t < cos (v i))) ≤
      (∑ i, ind (Pass (A i) t (v i) ∧ e i)) + (∑ i, b i) / t ^ 2 := by
    rw [← sum_add_distrib, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← div_eq_mul_inv]
    exact charge ht (hn i) (fun h => by linarith only [h.1.2, h.2.2, ht]) (he i)
  have hb : (∑ i, b i) ≤ (m : ℝ) / P :=
    (le_add_of_nonneg_left (FOne.heat_nonneg ..)).trans hc
  have hloss := (div_le_div_of_nonneg_right hb (sq_nonneg t)).trans (bill_budget m hk hP)
  have hsplit : (m : ℝ) / k =
      (m : ℝ) / (4 * k) + (m : ℝ) / (4 * k) + (m : ℝ) / (2 * k) := by
    field_simp
    ring
  rw [sum_add_distrib, hsplit]
  linarith only [hfalse, htrue, hsum, hloss]

/-- Dropping bills off the chart preserves an upper bound for the cost.
The tested names and the passing names both lie in the chart. -/
private lemma chart_count {L : ℕ} {A : Chart m L} {v b : Vec L} {e : Fin L → Prop}
    (hk : 1 ≤ k) (hP : (100 * (k : ℝ)) ^ 24 ≤ P) (hm : 0 < (m : ℝ))
    (hn : ∀ i, 0 ≤ b i)
    (hc : heat ((100 * k) ^ 6) A v + ∑ i, b i ≤ (m : ℝ) / P)
    (he : ∀ i, b i < (1 / (100 * (k : ℝ))) ^ 2 → e i) :
    (∑ i, (ind (A i false) + ind (A i true))) / 2 ≤
      (∑ i, ind (Pass (A i) (1 / (100 * (k : ℝ))) (v i) ∧ e i)) + (m : ℝ) / k := by
  rw [A.pack (fun i => ind (A i false) + ind (A i true)) (by
        intro i hi
        simp [ind, hi]),
      A.pack (fun i => ind (Pass (A i) (1 / (100 * (k : ℝ))) (v i) ∧ e i)) (by
        intro i hi
        simp [Pass, ind, hi])]
  refine row_count (A := packed A) (v := v ∘ A.place) (b := b ∘ A.place) (e := e ∘ A.place)
    hk hP hm (fun i => hn (A.place i)) ?_ (fun i => he (A.place i))
  rw [heat_pack] at hc
  refine le_trans (add_le_add le_rfl ?_) hc
  simp only [Function.comp_apply]
  rw [← sum_image (f := b) A.place.injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn i)

end Readout

open Readout in
/-- Read the retained bits using the same global name at both ends of an edge. -/
theorem read_pick {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    {m L k : ℕ} {P : ℝ} (hk : 1 ≤ k) (hP : (100 * (k : ℝ))^24 ≤ P)
    (h : Scale ((100 * k)^6) m P)
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (S : Finset G) (hs : SymmMoves S)
    (hd : (S.card : ℝ) ≤ Real.exp P)
    (A : X → Chart m L) (hA : FinObs A)
    (hsol : ∃ (u r : X → Vec L) (a : X → X → Vec L), FOne.Field S u r a ∧
        ∀ x, total ((100 * k)^6) P S A u r a x ≤ (m : ℝ) / P) :
    ∃ (B : X → Fin L → Prop) (c : X → Fin L → Bool),
      (∀ i, MeasurableSet {x | B x i}) ∧
      (∀ i, Measurable (fun x => c x i)) ∧
      (∀ x i, B x i → A x i (c x i)) ∧
      (∀ x y, Adj S x y → ∀ i, B x i → B y i → c x i = c y i) ∧
      ∀ x, (∑ i, (ind (A x i false) + ind (A x i true))) / 2 ≤
        (∑ i, ind (B x i)) + (m : ℝ) / k := by
  obtain ⟨u, r, a, hf, hc⟩ := hsol
  let t := 1 / (100 * (k : ℝ))
  have ht : 0 < t := by unfold t; positivity
  have cell := hood_cell (X := X) (m := L) hs hd
  refine ⟨fun x i => Pass (A x i) t (u x i) ∧ EdgeOK S A u a t x i,
    fun x i => bit t (u x i), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => (measurable_pass hA hf.mu t i).inter (measurable_edge hm hA hf t i)
  · exact measurable_bit hf.mu t
  · exact fun _ _ hi => pass_bit ht hi.1
  · intro x y hxy i hx hy
    have hyx : y ∈ hood S x := mem_image.mpr hxy
    have ix := Chart.mem_live (pass_bit ht hx.1)
    have iy := Chart.mem_live (pass_bit ht hy.1)
    have h1 := hx.2 y hyx ix iy
    have h2 := hy.2 x (cell.symm x y hyx) iy ix
    rw [sub_sq_comm, hf.skew y x i] at h2
    exact bit_eq ht hx.1 hy.1 (by linarith only [h1, h2])
  · intro x
    refine chart_count (A := A x) (v := u x) (e := EdgeOK S A u a t x)
      hk hP h.mpos (bill_nonneg cell h.pos hf.skew A u r x) (hc x) ?_
    intro i hi y hy ix iy
    exact (bill_ge cell h.pos A u r a ix (mem_filter.mpr ⟨hy, iff_of_true ix iy⟩)).trans_lt hi

end Weiss.Vary
