import FiniteSeries.Far

/-! # §6.1. Window finiteness, retaining only finitely many sites in the near rows -/

noncomputable section
namespace FiniteSeries.Model
open Set DihedralGroup Lamps
open scoped Classical Pointwise commutatorElement

theorem lamp_support {x : Base} {n} (h : x ∈ window n) :
    x.2 ∈ box (rangeI n) := by
  let H := box (rangeI n)
  induction h using Subgroup.closure_induction with
  | mem x e =>
    rw [gen_mem] at e
    rcases e with ⟨i,_,rfl⟩|⟨i,_,rfl⟩|⟨i,h,g,rfl⟩
    · exact H.one_mem
    · exact H.one_mem
    intro j hj
    have ne : j ≠ i := by rintro rfl;exact hj h
    simp [light,ne]
  | one => exact H.one_mem
  | mul _ _ _ _ a b => exact H.mul_mem a b
  | inv _ _ a => exact H.inv_mem a

theorem head_support {x : Base} {n} (h : x ∈ window n)
    (d : ℕ) (p : d ≤ 2*n) (j : ℤ) (q : j ∉ rangeI (3*n)) : x.1 d j = 1 := by
  simp only [rangeI,Finset.mem_Icc,Nat.cast_mul,Nat.cast_ofNat] at q
  induction h using Subgroup.closure_induction with
  | mem x e =>
    rw [gen_mem] at e
    rcases e with ⟨i,h,rfl⟩|⟨i,h,rfl⟩|⟨i,_,g,rfl⟩
    · simp only [rangeI,Finset.mem_Icc] at h
      simp [A,show j ≠ i by omega]
    · simp only [rangeI,Finset.mem_Icc] at h
      simp [B,show j ≠ i+d by omega]
    exact rfl
  | one => rfl
  | mul _ _ _ _ a b => simp [a,b]
  | inv _ _ a => simp [a]

theorem window_finite (n) : (↑(window n) : Set Base).Finite := by
  let := (far n).fintype
  let := (finite_box (rangeI n)).fintype
  let F (x : window n) :
      ((∀ d : Fin (2*n+1), ↥(rangeI (3*n)) → Row d.val) ×
       ↥((window n).map (tail n)) × ↥(box (rangeI n))) :=
    (fun d i => x.val.1 d.val i.val,⟨tail n x.val,Subgroup.mem_map.mpr
      ⟨_,x.property,rfl⟩⟩,⟨_,lamp_support x.property⟩)
  apply Finite.of_injective F
  intro x y e
  obtain ⟨q,m⟩ := Prod.mk.inj e
  obtain ⟨a,b⟩ := Prod.mk.inj m
  apply Subtype.ext
  apply Prod.ext _ (congrArg Subtype.val b)
  funext d j
  by_cases p : d ≤ 2*n
  · by_cases h : j ∈ rangeI (3*n)
    · exact congrFun (congrFun q ⟨d,by omega⟩) ⟨j,h⟩
    exact (head_support x.property _ p _ h).trans (head_support y.property _ p _ h).symm
  exact congrFun (congrFun (congrArg Subtype.val a) ⟨d,by omega⟩) j

end FiniteSeries.Model
