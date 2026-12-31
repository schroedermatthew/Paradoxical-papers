import Paper5.ProbTarget
import Paper6.BaseDivergence
import Paper5.ColorFlowLimit

/-! # The charged seed and the positive field, §§2.4–3.2

Label the summands of (2) separately, splitting each nonnegative integer
height into its clopen levels. This gives one unit interval per label.
-/

noncomputable section
namespace Paper6.Base
open Set Topology TopologicalSpace Paper5 Paper5.Insert
open scoped Pointwise
variable {Γ I : Type} [Group Γ] [Fintype I]

structure Box (I : Type) where
  val : I → ℝ
  bound : ∀ i, val i ∈ Icc (0 : ℝ) 1

instance : TopologicalSpace (Box I) := ⊥
instance : DiscreteTopology (Box I) := ⟨rfl⟩

abbrev Grid (Γ I : Type) := Field Γ (Box I)

def div (s : I → Γ) (u : Grid Γ I) (v : Γ) :=
  ∑ i, ((u v).val i - (u (v * (s i)⁻¹)).val i)

def Good (s : I → Γ) (r : ℝ) (u : Grid Γ I) : Prop :=
  ∃ b : ℝ, 3/4 - r/2 < b ∧ ∀ v, b ≤ div s u v

theorem Good.shift {s : I → Γ} {r : ℝ} {u : Grid Γ I} (h : Good s r u) (g : Γ) :
    Good s r (g • u) := by
  obtain ⟨b,hb,h⟩ := h
  refine ⟨b,hb,fun v => ?_⟩
  have e := h (g⁻¹ * v)
  simp only [div,mul_assoc] at e
  exact e

/-- Equation (2) on the coinduced charged space, in unit-height coordinates. -/
theorem seed [Countable Γ] (H : Subgroup Γ) (hH : ¬Paper1.IsAmenable H) :
    ∃ (I : Type) (_ : Fintype I) (s : I → H) (A : Type) (_ : TopologicalSpace A)
      (_ : Nonempty A) (_ : CompactSpace A) (_ : MulAction Γ A) (_ : ContinuousConstSMul Γ A)
      (_ : Charge Γ A ℤ) (f : C(A,Grid Γ I)), (∀ (g : Γ) x, f (g • x) = g • f x) ∧
      ∀ x v, 1 ≤ div (fun i => (s i : Γ)) (f x) v := by
  classical
  obtain ⟨X,_,_,_,_,_,_,_,⟨μ⟩,h⟩ := proposition6 H hH
  obtain ⟨J,_,g,a,ha,hp⟩ := levels h
  let v : X → Box J := fun x => ⟨fun i => a i x,fun i => by
    rcases ha i x with e|e <;> simp [e]⟩
  have hv : IsLocallyConstant v := by
    have hl := locallyConstant_pi (fun i => (IsLocallyConstant.iff_continuous _).mpr
      (a i).continuous)
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [hl.eventually_eq x] with y hy
    have e : (fun i => a i y) = fun i => a i x := hy
    exact show v y = v x by simp [v,fun i => congrFun e i]
  let b : C(Coind H X,Box J) := ⟨fun x => v (Coind.eval x),hv.continuous.comp Coind.continuous_eval⟩
  obtain ⟨ν⟩ := Coind.charge μ
  refine ⟨J,inferInstance,g,Coind H X,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,ν,Field.code Γ b,Field.code_eq b,?_⟩
  intro x t
  let y := Coind.eval (t⁻¹ • x)
  have hq (i : J) : (Field.code Γ b x (t * (g i : Γ)⁻¹)).val i =
      (a i (g i • y) : ℝ) := by
    change (a i (Coind.eval ((t * (g i : Γ)⁻¹)⁻¹ • x)) : ℝ) = _
    rw [mul_inv_rev,inv_inv,mul_smul,Coind.eval_smul]
  unfold div
  simp only [hq]
  change 1 ≤ ∑ i, ((a i y : ℝ) - a i (g i • y))
  exact_mod_cast hp y

def mix (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (a b : Box I) : Box I where
  val i := t * a.val i + (1-t) * b.val i
  bound i := by
    have ha := a.bound i
    have hb := b.bound i
    exact ⟨add_nonneg (mul_nonneg ht.1 ha.1) (mul_nonneg (sub_nonneg.mpr ht.2) hb.1),
      by nlinarith [mul_le_mul_of_nonneg_left ha.2 ht.1,
        mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.mpr ht.2)]⟩

/-- Equation (7), with slope at most ε. Only incoming terms incur a loss. -/
theorem estimate (s : I → Γ) (p q w : Grid Γ I) (v z : Γ)
    {t ε : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hε : 0 ≤ ε)
    (here : w v = mix t ht (p z) (q v))
    (there : ∀ i, ∃ a, ∃ ha : a ∈ Icc (0 : ℝ) 1, |a-t| ≤ ε ∧
      w (v * (s i)⁻¹) = mix a ha (p (z * (s i)⁻¹)) (q (v * (s i)⁻¹))) :
    min (div s p z) (div s q v) - Fintype.card I * ε ≤ div s w v := by
  have h : t * div s p z + (1-t) * div s q v - Fintype.card I * ε ≤ div s w v := by
    unfold div
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
      show (Fintype.card I : ℝ) * ε = ∑ _i : I, ε by simp,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨a,ha,he,h⟩ := there i
    rw [here,h]
    let u := p (z * (s i)⁻¹)
    let b := q (v * (s i)⁻¹)
    have hb : |u.val i - b.val i| ≤ 1 := abs_le.mpr
      ⟨by linarith [(u.bound i).1,(b.bound i).2],by linarith [(u.bound i).2,(b.bound i).1]⟩
    have e := mul_le_mul he hb (abs_nonneg _) hε
    rw [← abs_mul,mul_one] at e
    simp only [mix]
    unfold u b at e
    linarith [(abs_le.mp e).2]
  apply le_trans _ h
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (div s p z) (div s q v)) ht.1
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right (div s p z) (div s q v))
    (sub_nonneg.mpr ht.2)
  linarith

end Paper6.Base
