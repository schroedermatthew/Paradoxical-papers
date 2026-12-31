import Paper8.SolenoidDilation

/-! The homomorphisms J from the additive dyadic group to the solenoid.
Intertwining on the integer generator and invertibility give intertwining
for every power, including negative powers. -/

open Paper8.Dyadic
noncomputable section
namespace Paper8.Solenoid

def J (t : ℝ) : D →+ S where
  toFun x := curve ((x.val : ℝ)*t)
  map_zero' := by simp
  map_add' x y := by simp [add_mul]

theorem J_u (t : ℝ) : J t u = curve t := by simp [J,u]

theorem J_inj {t : ℝ} (ht : t ≠ 0) : Function.Injective (J t) := by
  intro a b h
  have e : (a.val:ℝ)*t = (b.val:ℝ)*t := curve_injective h
  exact Subtype.ext (by exact_mod_cast mul_right_cancel₀ ht e)

theorem intertwine {L : Type} [AddCommGroup L]
    (σ : Z →* MulAut (Multiplicative L)) (hd : ∀ x, σ z x = x^2)
    (f : L →+ S) (k : Z) (x : Multiplicative L) :
    f (σ k x).toAdd = dil k (f x.toAdd) := by
  induction k using integer_induction with
  | base => rw [map_one,MulAut.one_apply,dil_one]
  | up k ih =>
    rw [map_mul,MulAut.mul_apply,hd,pow_two]
    change f ((σ k x).toAdd + (σ k x).toAdd) = _
    rw [map_add,ih,dil_mul,dil_z]
  | down k ih =>
    apply (dil z).injective
    rw [← dil_mul,mul_inv_cancel_left,← ih,dil_z,← map_add]
    change f ((σ (z⁻¹ * k) x * σ (z⁻¹ * k) x).toAdd) = _
    rw [← pow_two,← hd,← MulAut.mul_apply,← map_mul,mul_inv_cancel_left]

/-- If an affine map agrees with the identity on a nonempty open
set, its linear part fixes an open subgroup. Connectedness forces
this subgroup to be the whole solenoid. -/
theorem affine_fixed {a : S} {k : Z} {U : Set S} (hu : IsOpen U) (ne : U.Nonempty)
    (h : ∀ x ∈ U, a + dil k x = x) : k = 1 ∧ a = 0 := by
  obtain ⟨x,hx⟩ := ne
  let H : AddSubgroup S := (dil k).toAddMonoidHom.eqLocus (AddMonoidHom.id S)
  have hop : IsOpen (H : Set S) := by
    apply H.isOpen_of_mem_nhds (g := 0)
    have nh := (hu.preimage (continuous_const.add continuous_id : Continuous (fun y : S => x+y))).mem_nhds
      (x := 0) (by simpa using hx)
    apply Filter.mem_of_superset nh
    intro y hy
    have e := h (x+y) hy
    rw [map_add,← add_assoc,h _ hx] at e
    exact add_left_cancel e
  have all := (isClopen_iff.mp ⟨H.isClosed_of_isOpen hop,hop⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨_,H.zero_mem⟩)
  have hk := dil_faithful (k := k) fun y => (show y ∈ (H : Set S) by rw [all]; trivial)
  refine ⟨hk,?_⟩
  have e := h x hx
  rw [hk,dil_one] at e
  exact add_right_cancel (e.trans (zero_add x).symm)

end Paper8.Solenoid
