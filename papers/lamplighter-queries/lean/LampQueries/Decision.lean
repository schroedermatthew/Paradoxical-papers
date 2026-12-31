import LampQueries.Reveal

/-! # §4. Lemma 6 and the depth obstruction for every finite tree -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries
namespace Walsh.Spectrum

variable {F : Finset W} {f : X → ℂ} (s : Spectrum F f) {d : W → ℝ} {q : ℕ}

theorem size (tree : Tree q F f d) (i : s.S) : i.val.val.card ≤ q := by
  by_contra! e
  exact s.nz i.val i.property ((s.value i.val i.property).symm.trans (degree tree _ e))

theorem missing (tree : Tree q F f d) (unit : ∀ x, ‖f x‖ = 1) (hq : 0 < q) :
    variance f * s.law.prob (fun i => ¬Law.hit Subtype.val (frequent q F d) i) ≤
      1/(2:ℝ)^18 := by
  let J := frequent q F d
  let miss := fun j : Sample => ¬ ∃ v ∈ j.val, v ∈ J
  let S := s.S.filter miss
  let w := fun j : Sample => ‖s.b j‖
  have p : score w S f = variance f * s.law.prob (fun i => ¬Law.hit Subtype.val J i) := by
    have m := s.masses miss
    refine Eq.trans ?_ m.symm
    unfold score S
    rw [sum_filter]
    refine sum_congr rfl fun i hi => ?_
    by_cases a : miss i
    · rw [ite_eq_left a,ite_eq_left a,s.value i hi,sq]
    rw [ite_eq_right a,ite_eq_right a]
  have e : charge w S d ≤ q * threshold q * score w S f := by
    unfold score charge
    rw [Finset.mul_sum]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨inS,no⟩ := mem_filter.mp hi
    have bound : ∑ x ∈ i.val, d x ≤ (q:ℝ)*threshold q := by
      apply le_trans (b := ∑ _x ∈ i.val, threshold q)
      · refine sum_le_sum fun x hx => le_of_not_ge ?_
        exact fun h => no ⟨x,hx,mem_filter.mpr ⟨s.inside i inS hx,h⟩⟩
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (s.size tree ⟨i,inS⟩))
        (by unfold threshold; positivity)
    rw [s.value i inS]
    refine (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans_eq ?_
    unfold w
    ring
  have u := (reveal w (fun _ => norm_nonneg _) tree unit S).trans
    (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))
  have eq : (q:ℝ)*((q:ℝ)*threshold q * score w S f) =
      1/(2:ℝ)^18 * score w S f := by
    unfold threshold
    field_simp
  rw [eq] at u
  rw [← p]
  by_contra! larger
  have a : 0 < score w S f := lt_trans (by norm_num) larger
  nlinarith [mul_lt_mul_of_pos_right larger a]

theorem lemma6 (tree : Tree q F f d) (unit : ∀ x, ‖f x‖ = 1) (pos : 0 < q) :
    (∀ i : s.S, i.val.val.card ≤ q) ∧
    s.law.prob (fun i => ¬Law.hit Subtype.val (frequent q F d) i) < 1/250 := by
  refine ⟨s.size tree,?_⟩
  apply lt_of_mul_lt_mul_left _ s.positive.le
  linarith [s.missing tree unit pos,s.v]

end Walsh.Spectrum

theorem Hard.depth {α : Type} [MeasurableSpace α] {p b : X → α} {n q : ℕ}
    {F : Finset W} {d : W → ℝ} (target : Hard n p) (hn : 2 ≤ n) (hq : 0 < q)
    (err : ν.real {x | b x ≠ p x} ≤ η) (tree : Tree q F b d) :
    ((n:ℝ)/2)^((n:ℝ)/2) ≤ 2^18*(q:ℝ)^4 := by
  obtain ⟨code,h⟩ := target
  have t := tree.map code
  have u := h b tree.localize.measurable err
  obtain ⟨s⟩ := Walsh.spectrum u t.localize
  obtain ⟨degree,miss⟩ := s.lemma6 t u.unit hq
  rw [s.law.complement] at miss
  have c := (s.spectral u).condition (Law.hit Subtype.val (frequent q F d))
    (by linarith) (by linarith)
  apply adaptive_obstruction hn hq c _ (frequent_card hq F d tree.bounds.1 tree.bounds.2.2)
  · exact fun i => (shape_size _).trans_le (degree i.val)
  exact fun i => shape_hits i.property

end LampQueries
