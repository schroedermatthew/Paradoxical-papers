import FiniteDeadlines.Shift
import FiniteDeadlines.Separated

/-! §3.1. Compatible finite cylinder prescriptions on the free part. -/
noncomputable section
open Set Filter Topology MulAction
open scoped Classical
namespace FiniteDeadlines.Binary

variable {G : Type*} [Group G] [Countable G] [Infinite G]

/-- Prescribe a finite collection of bits when repeated requests agree. -/
theorem simultaneous {I : Type*} [Finite I] (a : I → G) (b : I → Bool)
    (agree : ∀ i j, a i = a j → b i = b j) :
    ∃ x : part G, ∀ i, x.val (a i) = b i := by
  let f : G → Bool := fun u => if h : ∃ i, a i = u then b h.choose else false
  obtain ⟨x,hx⟩ := prescribe (finite_range a).toFinset f
  refine ⟨x,fun i => ?_⟩
  have e : ∃ j, a j = a i := ⟨i,rfl⟩
  rw [hx _ ((finite_range a).mem_toFinset.mpr (mem_range_self _)),show f (a i) = _ from
    dite_eq_left e]
  exact agree _ _ e.choose_spec

theorem shift_net (B : Balls G) {Y : Set (part G)} (b : MeasurableSet Y)
    (big : ¬ IsMeagre Y) : Net B Y := by
  obtain ⟨V,o,⟨x,hx⟩,come⟩ := open_patch b big
  obtain ⟨D,hd⟩ := sub_cylinder o hx
  obtain ⟨k,sub⟩ := B.finite_radius ((D ×ˢ D).image fun p => p.1*p.2⁻¹)
  obtain ⟨π,near,sep⟩ := separated B k
  refine ⟨k,π,near,fun F => ?_⟩
  let a (p : ↥F × ↥D) := (π p.1.val)⁻¹ * p.2.val
  have agree (i j : ↥F × ↥D) (e : a i = a j) : x.val i.2.val = x.val j.2.val := by
    change (π i.1.val)⁻¹ * i.2.val = (π j.1.val)⁻¹ * j.2.val at e
    have h : B.close k (π i.1.val) (π j.1.val) := by
      refine ⟨_,sub (Finset.mem_image.mpr ⟨(j.2.val,i.2.val),
        Finset.mem_product.mpr ⟨j.2.prop,i.2.prop⟩,rfl⟩),?_⟩
      change j.2.val*i.2.val⁻¹ * π i.1.val = π j.1.val
      have eq := congrArg Inv.inv e
      simp only [mul_inv_rev,inv_inv] at eq
      rw [mul_assoc,eq,mul_inv_cancel_left]
    rw [sep _ _ h] at e
    exact congrArg _ (mul_left_cancel e)
  obtain ⟨z,hz⟩ := simultaneous a (fun p => x.val p.2.val) agree
  let U := ⋂ g : ↥F, {y : part G | π g.val • y ∈ V}
  have openU : IsOpen U := isOpen_iInter_of_finite fun g =>
    o.preimage (continuous_const_smul (π g.val))
  have mem : z ∈ U := mem_iInter.mpr fun g =>
    hd _ (fun i hi => hz (g,⟨i,hi⟩))
  obtain ⟨y,good,hy⟩ := (dense_of_mem_residual
    (good_translates (G := G) come)).exists_mem_open openU ⟨z,mem⟩
  exact ⟨y,fun g hg => good _ (mem_iInter.mp hy ⟨g,hg⟩)⟩

theorem lemma3_shift {B : Balls G} {Y : Set (part G)}
    (b : MeasurableSet Y) (big : ¬ IsMeagre Y) {d} (dim : Asdim B Y d) : AsdimGroup B d :=
  (shift_net B b big).dimension free dim

end FiniteDeadlines.Binary
