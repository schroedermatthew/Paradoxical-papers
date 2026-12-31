import FiniteDeadlines.Dimension

/-! # §5. A right Reiter sequence on the integers has vanishing atoms -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines.Clockwork


abbrev Z := Multiplicative ℤ
abbrev z := @Multiplicative.ofAdd ℤ

def Light (μ : ℕ → Sample Z) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g, (μ n).weight g ≤ ε

theorem one_atom (μ : Sample Z) (g : Z) : μ.mass 1 {g} = μ.weight g := by
  unfold Sample.mass
  by_cases a : g ∈ μ.support
  · simp [a,smul_eq_mul]
  simp [a,smul_eq_mul,μ.outside g a]

theorem sum_translates (μ : Sample Z) (g : Z) (S : Finset Z) :
    ∑ h ∈ S, μ.mass h {g} ≤ 1 := by
  unfold Sample.mass
  rw [sum_comm,← μ.total]
  apply sum_le_sum
  intro a ha
  have e (h : Z) : a • h ∈ ({g} : Set Z) ↔ h = a⁻¹*g := by
    rw [Set.mem_singleton_iff,smul_eq_mul,eq_inv_mul_iff_mul_eq]
  simp only [e]
  by_cases b : a⁻¹*g ∈ S
  · simp [b]
  simpa [b] using (μ.pos a ha).le

theorem light {μ : ℕ → Sample Z} (h : Reiter μ) : Light μ := by
  intro ε pos
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  let f := fun i : ℕ => z (i : ℤ)
  have inj : Function.Injective f := fun _ _ e => Int.ofNat_inj.mp (Multiplicative.ofAdd.injective e)
  let S := (range k).image f
  have card : S.card = k := by rw [show S = _ from rfl,card_image_of_injective _ inj,card_range]
  have a := (eventually_all_finite S.finite_toSet).mpr
    (fun g _ => h g (ε/2) (by positivity))
  filter_upwards [a] with n all
  intro g
  by_contra! bad
  have t : (∑ _h ∈ S, ε/2) ≤ ∑ u ∈ S, (μ n).mass u {g} := by
    apply sum_le_sum
    intro u hu
    have b := (abs_lt.mp (all u hu {g})).1
    rw [one_atom] at b
    linarith
  have u := t.trans (sum_translates (μ n) g S)
  rw [sum_const,card,nsmul_eq_mul] at u
  linarith [(div_lt_iff₀ pos).mp hk]

variable {X : Type*} [MulAction Z X]

theorem small_set (μ : Sample Z) (x : X) (S : Finset Z) (C : Set X) (ε : ℝ)
    (cap : ∀ i, μ.weight i ≤ ε) (pos : 0 ≤ ε)
    (cover : ∀ i ∈ μ.support, i • x ∈ C → i ∈ S) :
    μ.mass x C ≤ S.card * ε := by
  let D := μ.support.filter fun g => g • x ∈ C
  have sub : D ⊆ S := fun _ hg => cover _ (mem_filter.mp hg).1 (mem_filter.mp hg).2
  rw [Sample.mass,← sum_filter]
  apply le_trans (b := ∑ _i ∈ D, ε)
  · exact sum_le_sum fun i _ => cap i
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) pos

theorem vanishes {μ : ℕ → Sample Z} (h : Light μ) (x : X)
    (free : Function.Injective fun g : Z => g • x) (C : Set X) (fin : C.Finite) :
    Tendsto (fun n => (μ n).mass x C) atTop (nhds 0) := by
  let S := (fin.preimage free.injOn).toFinset
  rw [Metric.tendsto_nhds]
  intro ε pos
  filter_upwards [h (ε/(S.card+1)) (by positivity)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ((μ n).mass_nonneg x C)]
  apply lt_of_le_of_lt (small_set _ _ S C _ hn (by positivity)
    (fun i _ hg => by simpa [S] using hg))
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith

end FiniteDeadlines.Clockwork
