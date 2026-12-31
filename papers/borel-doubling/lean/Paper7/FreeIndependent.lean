import Paper7.FreeDynamics

/-! # §7.6. The auxiliary Hausdorff action in the crossed-product criterion -/

open Function Set Filter Topology
namespace Paper7.Poles

theorem NorthSouth.conjugate {X : Type} [TopologicalSpace X]
    {f : X ≃ₜ X} {a b : X} (h : NorthSouth f a b) (e : X ≃ₜ X) :
    NorthSouth (e*f*e⁻¹) (e a) (e b) := by
  have eq (g : X ≃ₜ X) (x : X) : (e*g*e⁻¹) (e x) = e (g x) := by
    rw [Homeomorph.mul_apply,Homeomorph.mul_apply]
    exact congrArg (fun y => e (g y)) (e.symm_apply_apply x)
  refine ⟨fun H => h.ne (e.injective H),by rw [eq,h.pos],by rw [eq,h.neg],?_⟩
  intro U hu V hv
  filter_upwards [h.powers (e ⁻¹' U) (e.continuous.continuousAt hu)
    (e ⁻¹' V) (e.continuous.continuousAt hv)] with n hw
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  have cp (g : X ≃ₜ X) : (e*g*e⁻¹)^n = e*g^n*e⁻¹ := by
    clear hw
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,ih]; simp only [mul_assoc,inv_mul_cancel_left]
  rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc,cp,cp,eq,eq]
  exact hw x

def Independent (G : Type) [Group G] : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (t : G →* (Y ≃ₜ Y))
    (g h : G) (a b c d : Y), NorthSouth (t g) a b ∧ NorthSouth (t h) c d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

theorem free : Independent (FreeGroup ℕ) := by
  let h := switch * shift * switch⁻¹
  let t (n : ℕ) : Bits ≃ₜ Bits := if n = 0 then shift else h
  refine ⟨Bits,inferInstance,inferInstance,FreeGroup.lift t,FreeGroup.of 0,FreeGroup.of 1,
    point false,point true,switch (point false),switch (point true),?_,?_,?_,?_,?_,?_⟩
  · rw [FreeGroup.lift_apply_of]; exact dynamics
  · rw [FreeGroup.lift_apply_of]; exact dynamics.conjugate switch
  · intro H; exact Bool.false_ne_true (congrFun H 0)
  · intro H; exact Bool.false_ne_true (congrFun H 1)
  · intro H; exact (Ne.symm Bool.false_ne_true) (congrFun H 1)
  · intro H; exact (Ne.symm Bool.false_ne_true) (congrFun H 0)

end Paper7.Poles
