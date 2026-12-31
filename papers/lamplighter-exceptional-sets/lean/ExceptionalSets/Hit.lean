import ExceptionalSets.Scales

/-! §4.2. A path acting by translation on a single ball acts by that translation everywhere. -/
noncomputable section
open Set
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {u β : ℤ_[p]ˣ} {b : ℤ_[p]}

theorem Path.slope (w : Path (normalized u β b)) (i : ℕ) (le : i ≤ w.len) :
    ∃ q : ℤ_[p], ∀ x y, w.atTime i x - w.atTime i y = q*(x-y) := by
  induction i with
  | zero => exact ⟨1,fun x y => by rw [w.start,w.start,one_mul]⟩
  | succ i ih =>
    obtain ⟨q,hq⟩ := ih (by omega)
    obtain ⟨j,edge⟩ := w.step i le
    let a : ℤ_[p]ˣ := if j then β else 1
    have slope (x y : ℤ_[p]) : normalized u β b j x - normalized u β b j y = a.val*(x-y) := by
      cases j <;> simp [normalized,affine,mul_sub,a]
    rcases edge with f|f
    · exact ⟨a.val*q,fun x y => by rw [f,f,slope,hq,mul_assoc]⟩
    refine ⟨(a⁻¹).val*q,fun x y => ?_⟩
    rw [mul_assoc,← hq,f,f,slope,← mul_assoc,Units.inv_mul,one_mul]

theorem Path.full (w : Path (normalized u β b)) {s : ℕ} {x d : ℤ_[p]}
    (act : ∀ y ∈ ball s x, w.atTime w.len y = y+d) :
    ∀ y, w.atTime w.len y = y+d := by
  obtain ⟨q,hq⟩ := w.slope w.len le_rfl
  have z := act x rfl
  have e := hq (x+(p:ℤ_[p])^s) x
  rw [act _ (by rw [residue,add_sub_cancel_left]),z,add_sub_add_right_eq_sub,
    add_sub_cancel_left] at e
  have one : q = 1 := mul_right_cancel₀ (pow_ne_zero s (NeZero.ne (p:ℤ_[p])))
    (e.symm.trans (one_mul _).symm)
  intro y
  have t := hq y x
  rw [one,one_mul,z] at t
  linear_combination t

theorem Layer.hit {D : ℤ_[p] → ℤ_[p] → Prop} {c i : ℕ} {Y : Set ℤ_[p]}
    (h : Layer (normalized u β b) β c i D) (pos : 1 ≤ stage c i)
    (blocks : Blocks (normalized u β b) Y) (x : ℤ_[p]) :
    ∃ y ∈ Y, ∃ z, D x z ∧ y ∈ ball (stage c i) z := by
  obtain ⟨_,d,_,nz,vd,_,⟨_,_,_,move⟩,_⟩ := h
  obtain ⟨w,_,_,_,act⟩ := move x
  have ret : w.returns (stage c i) d := by
    refine ⟨nz,?_,w.full (fun y hy => (act y hy).1)⟩
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
    exact dvd_prec nz vd.ge
  obtain ⟨y,hy,tr⟩ := blocks _ pos w _ ret x
  obtain ⟨j,hj⟩ := mem_iUnion.mp tr
  exact ⟨y,hy,_,((act x rfl).2 _ (Nat.le_of_lt_succ j.prop)).2.1,hj⟩

end ExceptionalSets
