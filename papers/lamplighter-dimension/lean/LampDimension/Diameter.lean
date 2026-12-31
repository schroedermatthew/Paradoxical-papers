import LampDimension.Coincidence

/-! # §5.2. The quadratic lower bound with constant 1/576

Use the representative coupling before taking the Følner limit. The overlap
mass at each lamp is witnessed by the common indices and the inner window.
-/
open Finset LampSpeed.Phase MajorityClock
open scoped Classical
noncomputable section
namespace LampDimension
open Bernoulli
namespace Protected

variable {ι : Type} [Fintype ι] [Nonempty ι]
  {s D l k : ℕ} {ε : ℝ} {R : ι → Setoid W}

/-- An inner and an outer box for the k displacements of interest.
The inverse of an address b changes to its left translate after inverting b g⁻¹. -/
theorem inner (k : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∃ L U : Finset W, L.Nonempty ∧ L ⊆ U ∧ (1-δ)*U.card ≤ (L.card:ℝ) ∧
      ∀ j < k, ∀ b ∈ L, b*(edit j k)⁻¹ ∈ U := by
  let T' : Finset W := insert 1 ((range k).image (fun j => edit j k))
  have comm (x y : W) (hx : x.height = 0) (hy : y.height = 0) : x*y = y*x := by
    apply Lamp.ext <;> simp [mul_lamps,hx,hy,add_comm]
  obtain ⟨L,Q,U,hL,size,step⟩ := boxes Lamp.height mul_height (T 1) rfl comm T' δ pos
  have a := step 1 (mem_insert_self ..)
  have sub : Q ⊆ U := fun b hb => by simpa using a.2 b hb
  refine ⟨L,U,hL,?_,size,?_⟩
  · exact fun b hb => sub (by simpa using a.1 b hb)
  · exact fun j hj b hb => sub ((step _ (mem_insert_of_mem
      (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩))).1 b hb)

/-- Inject the inner addresses twice into the outer box, once on each side
of a paired displacement. -/
theorem window (L U : Finset W) (sub : L ⊆ U) (g : W)
    (into : ∀ b ∈ L, b*g⁻¹ ∈ U)
    (f : W → ℝ) (pos : ∀ x, 0 ≤ f x) {a : ℝ} (pair : ∀ x, a ≤ f x + f (g*x)) :
    L.card*a ≤ 2 * ∑ b ∈ U, f b⁻¹ := by
  have left : ∑ b ∈ L, f b⁻¹ ≤ ∑ b ∈ U, f b⁻¹ :=
    sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => pos _)
  have right : ∑ b ∈ L, f (g*b⁻¹) ≤ ∑ b ∈ U, f b⁻¹ := by
    apply sum_le_sum_of_injOn (fun b => b*g⁻¹) (mul_left_injective _).injOn
    · intro y hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact into b hb
    · intro b _
      simp
    · exact fun _ _ _ => pos _
  have h := sum_le_sum (s := L) (fun b _ => pair b⁻¹)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  linarith

/-- Both the list version and the general probability version use this same
finite-window estimate. For lists the normalization M is the list size. -/
structure Marginals (s D : ℕ) (ε M : ℝ) (m : ℕ → W → ℝ) : Prop where
  positive : 0 < M
  nonneg : ∀ j x, 0 ≤ m j x
  budget : ∀ k x, ∑ j ∈ range k, m j x ≤ M*D
  pair : ∀ {l k : ℕ}, l*ε ≤ 1/2 → 3*k ≤ s*l+2 → ∀ x, ∀ {j : ℕ}, j < k →
    (k:ℝ)*(M/2) ≤ m j x + m j (edit j k * x)

namespace Marginals
variable {M : ℝ} {m : ℕ → W → ℝ} (h : Marginals s D ε M m)
include h

theorem paired_budget (high : l*ε ≤ 1/2) (le : 3*k ≤ s*l+2)
    {δ : ℝ} (hd : 0 < δ) : (1-δ)*(k:ℝ)^2 ≤ 4*D := by
  obtain ⟨L,U,ne,sub,size,into⟩ := inner k hd
  have pair := sum_le_sum (s := range k) (fun j hj =>
    window L U sub _ (into j (mem_range.mp hj)) (m j)
      (h.nonneg j) (fun x => h.pair high le x (mem_range.mp hj)))
  rw [sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum,sum_comm] at pair
  have budget := sum_le_sum (s := U) (fun b _ => h.budget k b⁻¹)
  rw [sum_const,nsmul_eq_mul] at budget
  have pu : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (ne.mono sub))
  have pi := h.positive
  apply le_of_mul_le_mul_left _ (mul_pos pu pi)
  linarith only [pair,budget,mul_le_mul_of_nonneg_right size
    (mul_nonneg (sq_nonneg (k:ℝ)) pi.le)]

theorem averaged (high : l*ε ≤ 1/2) (le : 3*k ≤ s*l+2) : (k:ℝ)^2 ≤ 4*D := by
  apply le_of_forall_pos_le_add
  intro η pos
  obtain ⟨δ,d,small⟩ := exists_pos_mul_lt pos ((k:ℝ)^2)
  linarith [h.paired_budget high le d]

theorem quadratic (pos : 0 < ε) (half : ε ≤ 1/2) :
    (1/576:ℝ)*((s:ℝ)/ε)^2 ≤ D := by
  let l := ⌊1/(2*ε)⌋₊
  have hp : 0 < 2*ε := by positivity
  have hl : 1 ≤ l := (Nat.one_le_floor_iff _).mpr ((le_div_iff₀ hp).mpr (by linarith))
  have f : (l:ℝ) ≤ 1/(2*ε) := Nat.floor_le (by positivity)
  have g : 1/(2*ε) < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have high : l*ε ≤ 1/2 := by linarith [(le_div_iff₀ hp).mp f]
  have low : 1 ≤ 4*(l:ℝ)*ε := by
    have b : (1:ℝ) ≤ l := by exact_mod_cast hl
    linarith [(div_lt_iff₀ hp).mp g,mul_le_mul_of_nonneg_right b pos.le]
  let k := (s*l+2)/3
  have le : 3*k ≤ s*l+2 := by unfold k; omega
  have ge : (s:ℝ)*l ≤ 3*k := by exact_mod_cast (show s*l ≤ 3*k by unfold k; omega)
  have u : (s:ℝ)/ε ≤ 12*k := by
    rw [div_le_iff₀ pos]
    linarith [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) s),
      mul_le_mul_of_nonneg_right ge pos.le]
  nlinarith [sq_le_sq₀ (by positivity) (by positivity) |>.mpr u, h.averaged high le]

end Marginals

theorem quadratic (h : Protected s D ε R) (pos : 0 < ε) (half : ε ≤ 1/2) :
    (1/576:ℝ)*((s:ℝ)/ε)^2 ≤ D := by
  have a : Marginals s D ε (Fintype.card ι) (marginal R) :=
    ⟨by exact_mod_cast Fintype.card_pos, marginal_nonneg R, h.marginal_budget,
      fun high le x _ hj => h.marginal_pair high le x hj⟩
  exact a.quadratic pos half

end Protected
end LampDimension
