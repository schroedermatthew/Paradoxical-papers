import Weiss.Local.ScoreBorel

/-! # The score product and the denominator at one variable

Scores are indexed by menu index, center and test. We use the n-th
power of the conditional probability, so all score products are ordinary
finite products, including in the presence of zero scores.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset

namespace Weiss.Local
open Shearer

abbrev Scores (X : Type*) (n : ℕ) := Fin n → X → X → ℝ

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    {T : Finset G} {n d : ℕ}

def BorelScores (s : Scores X n) : Prop :=
  ∀ i, Measurable (fun p : X × X => s i p.1 p.2)

theorem prod_range {I : Type*} {s : Finset I} {f : I → ℝ}
    (hs : s.Nonempty) (h : ∀ i ∈ s, 0 ≤ f i ∧ f i < 1) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i < 1 := by
  refine prod_induction_nonempty f (fun a => 0 ≤ a ∧ a < 1) ?_ hs h
  intro a b ha hb
  exact ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2.le).trans_lt ha.2⟩

theorem prod_bound {f : Fin n → ℝ} (hf : ∀ i, 0 < f i) (h : ∑ i, f i ≤ n) :
    ∏ i, f i ≤ 1 := by
  apply (Real.log_nonpos_iff (prod_nonneg fun i _ => (hf i).le)).mp
  rw [Real.log_prod (fun i _ => (hf i).ne')]
  refine (sum_le_sum (fun i _ => Real.log_le_sub_one_of_pos (hf i))).trans ?_
  simpa [sum_sub_distrib] using (sub_nonpos.mpr h)

theorem sum_denom {Ω : Type} [Fintype Ω] {V : Type*} {R : V → V → Prop}
    {D K : Finset V} {z : V → ℝ} {r : Ω → V → ℝ}
    (hr : ∀ x, ∑ b, r b x = (Fintype.card Ω : ℝ)) :
    ∑ b, denom R D K z (r b) = (Fintype.card Ω : ℝ) := by
  unfold denom
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_comm (s := univ) (t := K)]
  simp_rw [← mul_sum, hr, ← sum_mul]
  ring

namespace Charts
variable (C : Charts T X n d) (s : Scores X n)

def Valid : Prop :=
  ∀ i y, Admissible (FOne.Adj (T * T)) (C.tests i y) (s i y)

def mass (x : X) : ℝ :=
  ∏ i, ∏ y ∈ C.seen x i, s i y x

def charge (r : X → ℝ) (v : X) (i : Fin n) : ℝ :=
  denom (FOne.Adj (T*T)) (C.tests i (C.z v i)) (sites T v) (s i (C.z v i)) r

theorem valid_const {p : ℝ} (hp : 0 ≤ p)
    (htiny : 4 * ((T*T).card : ℝ) * p < 1) :
    C.Valid (fun _ _ _ => p) := by
  intro i y
  have hm : 0 < (T*T).card := card_pos.mpr ⟨_, mem_mul.mpr ⟨1, C.symm.1, 1, C.symm.1, rfl⟩⟩
  refine initial (overlap_symm C.symm) hm ?_ hp htiny
  intro x _
  refine (card_le_card (t := sites (T*T) x) ?_).trans card_image_le
  intro w hw
  rcases (mem_filter.mp hw).2 with rfl | h
  · exact mem_sites.mpr (overlap C.symm (sites_self C.symm _) (sites_self C.symm _))
  · exact mem_sites.mpr h

theorem mass_range (h : C.Valid s) (x : X) :
    0 ≤ C.mass s x ∧ C.mass s x < 1 := by
  refine prod_range ⟨⟨0, C.pos⟩, mem_univ _⟩ fun i _ => ?_
  refine prod_range (C.seen_nonempty x i) fun y hy => ?_
  have hx := C.mem_tests.mpr hy
  exact ⟨(h i y).1 x hx, (h i y).lt_one hx⟩

theorem mass_const {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x : X) :
    (p^2)^n ≤ C.mass (fun _ _ _ => p) x := by
  simp only [mass, prod_const, prod_pow_eq_pow_sum, ← pow_mul]
  exact pow_le_pow_of_le_one hp hp' (C.card_seen x)

theorem charge_pos (h : C.Valid s) {r : X → ℝ} (hr : ∀ x, 0 ≤ r x)
    (v : X) (i : Fin n) : 0 < C.charge s r v i :=
  denom_pos (overlap_symm C.symm) (h _ _) (C.subset_tests v i)
    (fun _ hx _ hy _ => overlap C.symm hx hy) (fun x _ => hr x)

theorem exists_charge {Ω : Type} [Fintype Ω] [Nonempty Ω] {r : Ω → X → ℝ}
    (hr : ∀ x, ∑ b, r b x = (Fintype.card Ω : ℝ)) (v : X) :
    ∃ b, ∑ i, C.charge s (r b) v i ≤ (n : ℝ) := by
  have he : (∑ b, ∑ i, C.charge s (r b) v i) = ∑ _ : Ω, (n : ℝ) := by
    rw [sum_comm]
    simp only [charge, sum_denom hr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_comm _ _
  obtain ⟨b, _, hb⟩ := exists_le_of_sum_le univ_nonempty he.le
  exact ⟨b, hb⟩

variable [StandardBorelSpace X]

theorem measurable_charge (hs : BorelScores s) {r : X → X → ℝ}
    (hr : Measurable (fun p : X × X => r p.1 p.2)) (i : Fin n) :
    Measurable (fun v => C.charge s (r v) v i) := by
  refine measurable_denom (adj_observed C.moves (T*T)) (C.tests_family i (C.centers i))
    (sites_family C.moves T measurable_id) (z := fun v => s i (C.z v i)) (r := r) ?_ ?_
  · exact fun _ ha => (hs i).comp ((C.centers i).prodMk ha)
  · exact fun _ ha => hr.comp (measurable_id.prodMk ha)

end Charts
end Weiss.Local
