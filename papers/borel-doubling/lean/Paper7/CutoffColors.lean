import Paper7.TreeTerminal

/-! # Paper 7, §13.1. At most one exceptional color of either sign

The cutoff counts empty the incoming side below zero. The uncut count is
nonpositive above the support. Between these the budget is one. A median
cannot rise through zero, and reading the same inequality backwards it
cannot be negative. -/

noncomputable section
open Paper7.Threshold Paper2.EdgeGame
namespace Paper7.Barrier
variable {n R : ℕ} {f g : Palette n → ℤ} {k : ℤ}

/-- Prescribe colors of both signs simultaneously. Reserve the required
outgoing colors before filling the incoming list. -/
theorem Balance.parts (h : Balance f g k) (hf : median f = 0) (hg : median g = 0)
    (A B : Finset (Palette n)) (ha : A.card ≤ n) (hb : B.card ≤ n+1)
    (af : ∀ i ∈ A, 0 ≤ f i) (bg : ∀ i ∈ B, g i ≤ 0) (hd : Disjoint A B) :
    (∑ i ∈ A, f i) - (∑ j ∈ B, g j) ≤ k := by
  let U := Finset.univ.filter fun i => 0 ≤ f i
  let V := Finset.univ.filter fun i => g i ≤ 0
  have hu : 2*n+1 ≤ U.card := by
    have t := (isMedian_median f).1
    rw [hf] at t
    exact t
  have hv : 2*n+1 ≤ V.card := by
    have t := (isMedian_median g).2
    rw [hg] at t
    exact t
  have as : A ⊆ U \ B := fun i hi => Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,af i hi⟩,Finset.disjoint_left.mp hd hi⟩
  obtain ⟨I,ai,iu,ci⟩ := extend as ha (by have := Finset.le_card_sdiff B U; omega)
  have bs : B ⊆ V \ I := fun j hj => Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,bg j hj⟩,fun hi => (Finset.mem_sdiff.mp (iu hi)).2 hj⟩
  obtain ⟨O,bo,ov,co⟩ := extend bs hb (by have := Finset.le_card_sdiff I V; omega)
  have d : Disjoint I O := Finset.disjoint_sdiff.mono_right ov
  refine le_trans (sub_le_sub ?_ ?_) (h I O ci co d)
  · exact Finset.sum_le_sum_of_subset_of_nonneg ai fun i hi _ =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (iu hi)).1).2
  · have e : (∑ j ∈ B, -g j) ≤ ∑ j ∈ O, -g j :=
      Finset.sum_le_sum_of_subset_of_nonneg bo fun j hj _ =>
        neg_nonneg.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp (ov hj)).1).2
    simpa only [Finset.sum_neg_distrib,neg_le_neg_iff] using e

structure Signs (f g : Palette n → ℤ) (k : ℤ) : Prop where
  upper : ∀ i, f i ≤ k
  lower : ∀ i, -k ≤ g i
  positive : ∀ i j, 0 < f i → 0 < f j → i = j
  negative : ∀ i j, g i < 0 → g j < 0 → i = j
  adjacent : ∀ i j, 0 < f i → g j < 0 → i = j

theorem Balance.signs (hn : 2 ≤ n) (h : Balance f g k) (hk : 0 ≤ k ∧ k ≤ 1)
    (hf : median f = 0) (hg : median g = 0) : Signs f g k := by
  have p := h.parts hf hg
  constructor
  · intro i
    by_contra! ne
    have t := p {i} ∅ (by simp;omega) (by simp) (by simp;omega) (by simp) (by simp)
    simp at t
    omega
  · intro i
    by_contra! ne
    have t := p ∅ {i} (by simp) (by simp) (by simp) (by simp;omega) (by simp)
    simp at t
    omega
  · intro i j a b
    by_contra ne
    have t := p {i,j} ∅ (by simp [ne];omega) (by simp)
      (by simp only [Finset.mem_insert,Finset.mem_singleton]; rintro _ (rfl|rfl) <;> omega)
      (by simp) (by simp)
    simp [ne] at t
    omega
  · intro i j a b
    by_contra ne
    have t := p ∅ {i,j} (by simp) (by simp [ne];omega) (by simp)
      (by simp only [Finset.mem_insert,Finset.mem_singleton]; rintro _ (rfl|rfl) <;> omega) (by simp)
    simp [ne] at t
    omega
  · intro i j a b
    by_contra ne
    have t := p {i} {j} (by simp;omega) (by simp) (by simp [a.le]) (by simp [b.le]) (by simp [ne])
    simp at t
    omega

def budget (R : ℕ) (t : ℤ) : ℤ := if 0 ≤ t ∧ t < R then 1 else 0

theorem balanced_cutoffs (hn : 2 ≤ n) (b : ℤ → Palette n → ℤ)
    (low : ∀ t < -(R:ℤ), ∀ c, b t c = 0)
    (high : ∀ t ≥ (R:ℤ), ∀ c, b t c = 0)
    (h : ∀ t, Balance (b t) (b (t-1)) (budget R t)) :
    (∀ t, median (b t) = 0) ∧ ∀ t, Signs (b t) (b (t-1)) (budget R t) := by
  have ok (t) : 0 ≤ budget R t ∧ budget R t ≤ 1 := by unfold budget; split <;> omega
  have upper : ∀ t, median (b t) ≤ 0 := by
    refine by_height (P := fun t => median (b t) ≤ 0) (-(R:ℤ)) ?_ ?_
    · intro t ht
      rw [funext (low t ht),median_const]
    · intro t _ ih
      have p := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ n+1 by omega)
        (ih (t-1) (by omega))
      by_contra! hp
      have q := mul_le_mul_of_nonneg_left (show 1 ≤ median (b t) by omega) (Int.natCast_nonneg n)
      linarith only [hn,p,q,(h t).medians,(ok t).2]
  have lower : ∀ t : ℤ, 0 ≤ median (b (-t)) := by
    refine by_height (P := fun t => 0 ≤ median (b (-t))) (-(R:ℤ)) ?_ ?_
    · intro t ht
      rw [funext (high _ (by omega)),median_const]
    · intro t _ ih
      have p := mul_nonneg (Int.natCast_nonneg n) (ih (t-1) (by omega))
      by_contra! hp
      have q := mul_le_mul_of_nonneg_left (show median (b (-t)) ≤ -1 by omega)
        (show (0:ℤ) ≤ n+1 by omega)
      have a := (h (-(t-1))).medians
      rw [show -(t-1)-1 = -t by omega] at a
      linarith only [hn,p,q,a,(ok (-(t-1))).2]
  have eq (t) := le_antisymm (upper t) (by simpa using lower (-t))
  exact ⟨eq,fun t => (h t).signs hn (ok t) (eq _) (eq _)⟩

end Paper7.Barrier

namespace Paper7.TreeGame.Routes
open Paper7.Barrier

variable {n : ℕ} [NeZero n] {A : Type} [Fintype A] (P : Routes n A)

theorem sharp_budget (ha : ∀ x, P.arrivals x ≤ 1) (hd : ∀ x, P.departures x = 1)
    (t : ℤ) : Test (P.game t) (P.game (t-1)) (budget P.R t) := by
  apply P.test
  intro x
  have := ha x
  unfold budget
  by_cases e : (P.R:ℤ) ≤ t
  · rw [P.full e,hd]
    split <;> omega
  by_cases b : 0 ≤ t
  · have q := P.inward t x
    split <;> omega
  have pos : 0 ≤ P.retained t x := by
    apply Finset.sum_nonneg
    intro a _
    unfold starts
    split
    · exact (P.bit _ _).1
    · exact le_rfl
  rw [P.equation,ite_eq_right b]
  split <;> omega

/-- §13.1. From an actual routed self-injection, simultaneously for
all colors and for all integer cutoffs. -/
theorem cutoff_colors (hn : 2 ≤ n) (ha : ∀ x, P.arrivals x ≤ 1) (hd : ∀ x, P.departures x = 1) :
    ∃ b : ℤ → Palette n → ℤ, (∀ t c, Lower (P.game t) c (b t c) ∧ Upper (P.game t) c (b t c)) ∧
      (∀ t, median (b t) = 0) ∧ ∀ t, Signs (b t) (b (t-1)) (budget P.R t) := by
  let B := P.cutGames (j := 1) (m := 0) (by omega) (by simpa using ha) (fun x => by
    rw [hd]; have := ha x; omega)
  choose b hb using fun t c => Games.integerValue (B.p t) (B.meas t) c (B.bound t c)
  refine ⟨b,hb,balanced_cutoffs hn b ?_ ?_ ?_⟩
  · intro t ht c
    obtain ⟨x,y,h⟩ := attained (hb t c).1 (hb t c).2
    exact h.symm.trans (B.low t ht c x y)
  · intro t ht c
    have e : B.p t c = B.p P.R c := funext fun _ => funext fun _ => P.high ht c _
    exact Games.sameValue e (hb _ _) (B.neutral (by omega) c)
  · intro t
    exact (P.sharp_budget ha hd t).transfer (fun c => (hb _ c).1) (fun c => (hb _ c).2)

end Paper7.TreeGame.Routes
