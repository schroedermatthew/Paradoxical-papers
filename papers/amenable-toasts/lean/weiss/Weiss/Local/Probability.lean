import FOne.Menu

/-! # Conditional probabilities in a finite Borel coloring

At a given test, each color is used at most once among its distinct
variables. The other tests can use the same random coordinates. The
argument needs only the marginal at each test, including after fixing
an initial segment of the colors.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset

namespace Weiss.Local

variable {G X : Type*} [Group G] [MulAction G X] {Ω : Type} {d : ℕ}

def trial (c : X → Fin d) (k : ℕ) (f : X → Ω) (σ : Fin d → Ω) (v : X) : Ω :=
  if (c v).val < k then f v else σ (c v)

def paint (c : X → Fin d) (k : ℕ) (f w : X → Ω) (v : X) : Ω :=
  if (c v).val = k then w v else f v

variable [Fintype Ω]

def chance (bad : X → (G → Ω) → Prop) (c : X → Fin d) (k : ℕ) (f : X → Ω)
    (x : X) : ℝ :=
  (∑ σ : Fin d → Ω, FOne.ind (bad x (fun g => trial c k f σ (g • x)))) /
    Fintype.card (Fin d → Ω)

def shot (bad : X → (G → Ω) → Prop) (c : X → Fin d) (k : ℕ) (f : X → Ω)
    (b : Ω) (x : X) : ℝ :=
  chance bad c (k+1) (paint c k f (fun _ => b)) x

def ratio (bad : X → (G → Ω) → Prop) (c : X → Fin d) (k : ℕ) (f : X → Ω)
    (b : Ω) (x : X) : ℝ :=
  if chance bad c k f x = 0 then 1 else shot bad c k f b x / chance bad c k f x

variable (bad : X → (G → Ω) → Prop) (c : X → Fin d) (k : ℕ) (f : X → Ω)

theorem chance_nonneg (x : X) : 0 ≤ chance bad c k f x := by
  refine div_nonneg (sum_nonneg fun _ _ => ?_) (Nat.cast_nonneg _)
  unfold FOne.ind
  split <;> simp

theorem ratio_nonneg (b : Ω) (x : X) : 0 ≤ ratio bad c k f b x := by
  unfold ratio
  split
  · exact zero_le_one
  · exact div_nonneg (chance_nonneg ..) (chance_nonneg ..)

private def exchange (i : Fin d) : Equiv.Perm (Ω × (Fin d → Ω)) where
  toFun p := (p.2 i, Function.update p.2 i p.1)
  invFun p := (p.2 i, Function.update p.2 i p.1)
  left_inv := by rintro ⟨b, σ⟩; simp [Function.update_idem]
  right_inv := by rintro ⟨b, σ⟩; simp [Function.update_idem]

omit [Fintype Ω] in
private theorem trial_step (hk : k < d) (b : Ω) (σ : Fin d → Ω) :
    trial c (k+1) (paint c k f (fun _ => b)) σ =
      trial c k f (Function.update σ ⟨k, hk⟩ b) := by
  funext y
  by_cases h : (c y).val = k
  · have e : c y = ⟨k, hk⟩ := Fin.ext h
    simp [trial, paint, e]
  have h' : c y ≠ ⟨k, hk⟩ := fun e => h (congrArg Fin.val e)
  have he : (c y).val < k + 1 ↔ (c y).val < k := by omega
  simp [trial, paint, h, he, Function.update_of_ne h']

theorem sum_shot (hk : k < d) (x : X) :
    ∑ b, shot bad c k f b x = (Fintype.card Ω : ℝ) * chance bad c k f x := by
  let a (p : Ω × (Fin d → Ω)) := FOne.ind (bad x (fun g => trial c k f p.2 (g • x)))
  have e := Equiv.sum_comp (exchange (Ω := Ω) ⟨k,hk⟩) a
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simp only [shot, chance, trial_step c k f hk, div_eq_mul_inv, ← sum_mul, ← mul_assoc]
  apply congrArg (· * (Fintype.card (Fin d → Ω) : ℝ)⁻¹)
  simpa [a, exchange] using e

theorem sum_ratio (hk : k < d) (x : X) :
    ∑ b, ratio bad c k f b x = (Fintype.card Ω : ℝ) := by
  by_cases h : chance bad c k f x = 0
  · simp [ratio, h]
  simp only [ratio, if_neg h, div_eq_mul_inv, ← sum_mul, sum_shot bad c k f hk,
    mul_assoc, mul_inv_cancel₀ h, mul_one]

theorem shot_eq (hk : k < d) (b : Ω) (x : X) :
    shot bad c k f b x = chance bad c k f x * ratio bad c k f b x := by
  by_cases h : chance bad c k f x = 0
  · have hz := sum_shot bad c k f hk x
    rw [h, mul_zero] at hz
    rw [h, zero_mul]
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => chance_nonneg ..)).mp hz b (mem_univ b)
  rw [ratio, if_neg h, ← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ h]

theorem chance_untouched (T : Finset G)
    (hloc : ∀ (x : X) (u v : G → Ω), (∀ g ∈ T, u g = v g) → (bad x u ↔ bad x v))
    (w : X → Ω) (x : X) (h : ∀ g ∈ T, (c (g • x)).val ≠ k) :
    chance bad c (k+1) (paint c k f w) x = chance bad c k f x := by
  unfold chance
  congr 1
  refine sum_congr rfl fun σ _ => congrArg FOne.ind (propext (hloc x _ _ ?_))
  intro g hg
  have hg' := h g hg
  have he : (c (g • x)).val < k + 1 ↔ (c (g • x)).val < k := by omega
  simp only [trial, he, paint, if_neg hg']

theorem chance_touch (T : Finset G)
    (hloc : ∀ (x : X) (u v : G → Ω), (∀ g ∈ T, u g = v g) → (bad x u ↔ bad x v))
    (w : X → Ω) (x v : X) (h : ∀ g ∈ T, (c (g • x)).val = k → g • x = v) :
    chance bad c (k+1) (paint c k f w) x = shot bad c k f (w v) x := by
  unfold shot chance
  congr 1
  refine sum_congr rfl fun σ _ => congrArg FOne.ind (propext (hloc x _ _ ?_))
  intro g hg
  by_cases hc : (c (g • x)).val = k
  · simp only [trial, paint, h g hg hc]
  · simp only [trial, paint, if_neg hc]

theorem chance_end [Nonempty Ω] (x : X) :
    chance bad c d f x = FOne.ind (bad x (fun g => f (g • x))) := by
  simp [chance, trial]

end Weiss.Local
