import FiniteDeadlines.Digits

/-! # §5. The Borel action of the integers on coherent digit strings -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines.Clockwork
namespace Plan
variable {B : Plan}


def moved (x : B.X) (a : ℤ) (i : ℕ) := cut (B.q i) (x.val i + a)

theorem safe (x : B.X) (a : ℤ) (i : ℕ) (h : B.good x.val i)
    (le : 2*|a| ≤ B.q (i+1)) : moved x a (i+1) = x.val (i+1)+a := by
  have b := B.margin x i h
  have l := neg_le_abs a
  have u := le_abs_self a
  exact cut_fixed (by omega)

theorem eventually_plain (x : B.X) (a : ℤ) :
    ∀ᶠ i in atTop, moved x a i = x.val i+a := by
  obtain ⟨k,h⟩ := x.property.2.2
  filter_upwards [eventually_ge_atTop (k+1),eventually_ge_atTop (2*a.natAbs)] with i big le
  cases i with
  | zero => omega
  | succ n =>
    have := B.large (n+1)
    exact safe x a n (h n (by omega)) (by rw [← Int.natCast_natAbs];omega)

theorem valid (x : B.X) (a : ℤ) : moved x a ∈ B.space := by
  refine ⟨fun i => cut_bound (B.positive i) _,fun i => ?_,?_⟩
  · have s := cut_dvd (B.q i) (x.val i+a)
    have t := (mul_dvd_mul_left 2 (B.divides i)).trans (cut_dvd (B.q (i+1)) (x.val (i+1)+a))
    have d := x.property.2.1 i
    convert dvd_sub (dvd_add t d) s using 1
    unfold moved
    ring
  obtain ⟨k,tail⟩ := x.property.2.2
  obtain ⟨l,plain⟩ := eventually_atTop.1 (eventually_plain x a)
  refine ⟨k+l,fun i hi => ?_⟩
  obtain ⟨b,e⟩ := tail i (by omega)
  exact ⟨b,by rw [plain _ (by omega),plain _ (by omega),e];ring⟩

instance (B : Plan) : MulAction Z B.X where
  smul g x := ⟨moved x g.toAdd,valid x g.toAdd⟩
  one_smul x := by
    apply Subtype.ext
    funext i
    change cut (B.q i) (x.val i+0) = _
    rw [add_zero]
    exact cut_fixed (x.property.1 i)
  mul_smul g h x := by
    apply Subtype.ext
    funext i
    change cut (B.q i) (x.val i+(g.toAdd+h.toAdd)) =
      cut (B.q i) (cut (B.q i) (x.val i+h.toAdd) + g.toAdd)
    apply cut_same
    convert cut_dvd (B.q i) (x.val i+h.toAdd) using 1
    ring

theorem act (x : B.X) (g : Z) (i : ℕ) :
    (g • x).val i = cut (B.q i) (x.val i + g.toAdd) := rfl

instance (B : Plan) : MeasurableConstSMul Z B.X where
  measurable_const_smul g := by
    apply Measurable.subtype_mk
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_of_countable (fun a : ℤ => cut (B.q i) (a+g.toAdd))).comp
      ((measurable_pi_apply i).comp measurable_subtypeVal)

theorem free (x : B.X) : Function.Injective fun g : Z => g • x := by
  intro g h e
  obtain ⟨i,a,b⟩ := ((eventually_plain x g.toAdd).and (eventually_plain x h.toAdd)).exists
  have v : moved x g.toAdd i = moved x h.toAdd i :=
    congrArg (fun y : B.X => y.val i) e
  rw [a,b] at v
  exact Multiplicative.toAdd.injective (add_left_cancel v)

end Plan
end FiniteDeadlines.Clockwork
