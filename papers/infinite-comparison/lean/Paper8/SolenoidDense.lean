import Paper8.SolenoidSpace
import Paper8.SolenoidSimultaneous

/-! Finite cylinders can be tested at one common depth k. Restricting
the parameter to multiples of 2^k reduces to the original rotation. -/

open Set
noncomputable section
namespace Paper8.Solenoid

theorem basic {U : Set S} (hu : IsOpen U) {x : S} (hx : x ∈ U) :
    ∃ d : ℕ, ∀ k ≥ d, ∃ W : Set UnitAddCircle, IsOpen W ∧ coord k x ∈ W ∧
      ∀ y, coord k y ∈ W → y ∈ U := by
  obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨F,L,hL,sub⟩ := isOpen_pi_iff.mp hv x.val hx
  refine ⟨F.sup id,fun k hk => ?_⟩
  let W := ⋂ j : F, (fun z : UnitAddCircle => (2^(k-j.val) : ℕ) • z) ⁻¹' L j.val
  have le (j : F) : j.val ≤ k := (Finset.le_sup (f := id) j.property).trans hk
  refine ⟨W,isOpen_iInter_of_finite fun j =>
    (hL _ j.property).1.preimage (continuous_const_smul _),?_,?_⟩
  · apply mem_iInter.mpr
    intro j
    rw [mem_preimage,project (le j)]
    exact (hL j.val j.property).2
  · intro y hy
    apply sub
    intro i hi
    have e := mem_iInter.mp hy (⟨i,hi⟩ : F)
    rw [mem_preimage,project (le ⟨i,hi⟩)] at e
    exact e

theorem at_depth (t : ℝ) (n : ℤ) (k : ℕ) :
    coord k ((n * 2^k : ℤ) • curve t) = n • (t : UnitAddCircle) := by
  rw [map_zsmul]
  change (n * 2^k : ℤ) • (↑(t/2^k) : UnitAddCircle) = _
  rw [← AddCircle.coe_zsmul,← AddCircle.coe_zsmul,zsmul_eq_mul,zsmul_eq_mul]
  congr 1
  push_cast
  field_simp

theorem dense {t : ℝ} (ht : Irrational t) : DenseRange (fun n : ℤ => n • curve t) := by
  intro x
  apply mem_closure_iff.mpr
  intro U hu hx
  obtain ⟨d,h⟩ := basic hu hx
  obtain ⟨W,hw,hx',sub⟩ := h d le_rfl
  obtain ⟨n,hn⟩ := (Rotate.dense t ht).exists_mem_open hw ⟨_,hx'⟩
  exact ⟨(n*2^d : ℤ) • curve t,sub _ (by rw [at_depth]; exact hn),mem_range_self (n*2^d)⟩

instance : PreconnectedSpace S := by
  have h : DenseRange curve := by
    intro y
    apply mem_closure_iff.mpr
    intro U hu hy
    obtain ⟨d,h⟩ := basic hu hy
    obtain ⟨W,hw,hy',sub⟩ := h d le_rfl
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (coord d y)
    refine ⟨curve (x*2^d),sub _ ?_,mem_range_self _⟩
    change (↑(x*2^d/2^d) : UnitAddCircle) ∈ W
    rw [mul_div_cancel_right₀ _ (by positivity)]
    exact hx.symm ▸ hy'
  exact h.preconnectedSpace curve_continuous

theorem dense_product {θ : ℕ → ℝ} (h : Independent θ) :
    DenseRange (fun n : ℤ => fun i => n • curve (θ i)) := by
  intro x
  apply mem_closure_iff.mpr
  intro U hu hx
  obtain ⟨F,L,hL,sub⟩ := isOpen_pi_iff.mp hu x hx
  choose d hd using fun j : F => basic (hL _ j.property).1 (hL _ j.property).2
  let k := Finset.univ.sup d
  choose W hw mem small using fun j : F => hd j k (Finset.le_sup (Finset.mem_univ j))
  let V := ⋂ j : F, (fun y : UnitAddTorus F => y j) ⁻¹' W j
  have hv : IsOpen V := isOpen_iInter_of_finite fun j => (hw j).preimage (continuous_apply j)
  have ne : V.Nonempty := ⟨fun j => coord k (x j.val),mem_iInter.mpr mem⟩
  obtain ⟨n,hn⟩ := (simultaneously h (fun j : F => j.val) Subtype.val_injective).exists_mem_open hv ne
  refine ⟨_,sub ?_,mem_range_self (n*2^k)⟩
  intro i hi
  apply small ⟨i,hi⟩
  rw [at_depth]
  exact mem_iInter.mp hn ⟨i,hi⟩

end Paper8.Solenoid
