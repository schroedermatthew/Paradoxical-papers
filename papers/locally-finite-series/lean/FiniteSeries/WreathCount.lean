import FiniteSeries.Wreath

/-! # §5.1. The bound by 60^(2n+1) and condition (7) for A₅ lamps -/

noncomputable section
namespace FiniteSeries.Wreath
open Set SemidirectProduct Model Lamps Paint
open scoped Classical Pointwise

def projection : wreath →* Multiplicative ℤ := rightHom.comp wreath.subtype
def dataMap : (ℤ → Lamp) →* W := inl.comp (MonoidHom.inr _ _)
def supported (n : ℕ) : Subgroup wreath :=
    ((box (rangeI n)).map dataMap).comap wreath.subtype

theorem bound (n : ℕ) : short inside projection.ker n ≤ supported n := by
  apply (Subgroup.closure_le _).mpr
  rintro x ⟨e,h⟩
  obtain ⟨_,p,q⟩ := travel n _ (words _ x h)
  exact ⟨x.val.left.2,q,SemidirectProduct.ext (Prod.ext p.symm rfl)
    (show x.val.right = 1 from e).symm⟩

theorem boxes (n) : (↑(supported n) : Set wreath).Finite :=
  Set.Finite.of_injOn (f := wreath.subtype) (fun _ e => e) wreath.subtype_injective.injOn
    ((finite_box (rangeI n)).image dataMap)

theorem size (n) : (↑(short inside projection.ker n) : Set wreath).ncard ≤ 60^(2*n+1) := by
  have c : (rangeI n).card = 2*n+1 := by rw [rangeI,Int.card_Icc];omega
  have b := card_box (rangeI n)
  rw [c] at b
  apply le_trans _ b
  rw [← Set.ncard_image_of_injective _ wreath.subtype_injective]
  apply le_trans _ (Set.ncard_image_le (f := dataMap) (finite_box (rangeI n)))
  apply Set.ncard_le_ncard _ ((finite_box _).image _)
  rintro _ ⟨x,h,rfl⟩
  exact bound n h

theorem locally_finite : LocallyFinite projection := by
  intro S f k
  obtain ⟨n,g⟩ := length generates f.toFinset
  apply (boxes n).subset
  apply le_trans _ (bound n)
  apply Subgroup.closure_mono
  exact fun _ h => ⟨k h,g (f.mem_toFinset.mpr h)⟩

/-- The single-layer ball test for the explicit shift alphabet. -/
theorem ball_test : Ratio (fun n => (↑(short inside projection.ker n) : Set wreath).ncard) := by
  intro p m
  obtain ⟨n,q,b⟩ := small 60 4 (p+1) m
  refine ⟨(p+1)*n,q.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),?_⟩
  have grow (i : ℕ) : 2*i+1 ≤ 4^i := by
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ];omega
  have z := star_le.mpr ((size ((p+1)*n)).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 60) (grow _)).trans b))
  exact Nat.mul_le_mul (Nat.le_succ _) z

#print axioms ball_test
#print axioms locally_finite

end FiniteSeries.Wreath
