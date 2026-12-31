import LampQueries.Decision

/-! # §§2–4. Half-sum variation and the full decision-tree statement -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries
namespace Law

variable {α : Type} [Fintype α] {p : Law α} {D : α → Sample} {g : W}

def distance (p : Law α) (D : α → Sample) (g : W) (T : Finset Sample) :=
  (∑ j ∈ T, |p.prob (fun i => j = D i) - p.prob (fun i => j = push g (D i))|)/2

theorem Expansion.full (e : Expansion p D g) (j : Sample) (out : j ∉ e.T) :
    p.prob (fun i => j = D i) = 0 ∧ p.prob (fun i => j = push g (D i)) = 0 := by
  have a := e.law_b (fun d => j = d)
  have b := e.law_c (fun d => j = d)
  have miss : ∀ i ∈ e.T, j ≠ i := fun _ hi eq => out (eq.symm ▸ hi)
  have a := a.trans (sum_eq_zero fun i hi => by simp [miss i hi])
  have b := b.trans (sum_eq_zero fun i hi => by simp [miss i hi])
  have v : e.V ≠ 0 := by linarith [e.variance]
  exact ⟨(mul_eq_zero.mp a).resolve_left v,(mul_eq_zero.mp b).resolve_left v⟩

theorem Expansion.distance_lt (e : Expansion p D g) : p.distance D g e.T < 0.236 := by
  have v : 0 < e.V := by linarith [e.variance]
  have eq : e.V*(∑ j ∈ e.T,
      |p.prob (fun i => j = D i) - p.prob (fun i => j = push g (D i))|) =
      ∑ j ∈ e.T, |‖e.b j‖^2 - ‖e.c j‖^2| := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have a := e.law_b (fun d => j = d)
    have b := e.law_c (fun d => j = d)
    rw [sum_eq_single_of_mem j hj,ite_eq_left rfl] at a b
    all_goals try (intro i _ ne; simp [Ne.symm ne])
    rw [← abs_of_pos v,← abs_mul,mul_sub,a,b]
  unfold Law.distance
  apply lt_of_mul_lt_mul_left _ v.le
  linarith [variation e.T e.b e.c e.variance e.mass_b e.mass_c e.distance]

end Law

open Walsh
variable {F : Finset W} {n q : ℕ} {f : X → ℂ} {d : W → ℝ}

/-- The sampled law and the strict total variation bound on every required move. -/
theorem lemma4 (h : Test f n) (loc : Reads F f) :
    ∃ s : Spectrum F f, ∀ j : ℕ, j < n → ∀ r : ℕ, r < n →
      ∃ e : Law.Expansion s.law Subtype.val (lampMove j r),
        s.law.distance Subtype.val (lampMove j r) e.T < 0.236 := by
  obtain ⟨s⟩ := spectrum h loc
  refine ⟨s,fun j hj r hr => ?_⟩
  obtain ⟨e⟩ := s.lemma4 h j hj r hr
  exact ⟨e,e.distance_lt⟩

/-- No translation or reading hypothesis is needed in Lemma 6. -/
theorem lemma6 (tree : Tree q F f d) (unit : ∀ x, ‖f x‖ = 1)
    (v : 0.99 ≤ variance f) (pos : 0 < q) :
    ∃ s : Spectrum F f, (∀ i : s.S, i.val.val.card ≤ q) ∧
      s.law.prob (fun i => ¬Law.hit Subtype.val (frequent q F d) i) < 1/250 := by
  have h : Test f 0 := ⟨tree.localize.measurable,unit,v,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  obtain ⟨s⟩ := spectrum h tree.localize
  exact ⟨s,s.lemma6 tree unit pos⟩

end LampQueries
