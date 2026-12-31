import ExceptionalSets.Minimal

/-! # §§1–2. The given generators and their first returning translation -/
noncomputable section
open Set
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime]

/-- The affine homeomorphism x ↦ u x + b. -/
def affine (u : ℤ_[p]ˣ) (b : ℤ_[p]) : iso p where
  toFun x := u.val*x+b
  invFun y := (u⁻¹).val * (y-b)
  left_inv x := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]
  continuous_toFun := (continuous_const.mul continuous_id).add continuous_const
  continuous_invFun := continuous_const.mul (continuous_id.sub continuous_const)

theorem affine_iso (u : ℤ_[p]ˣ) (b : ℤ_[p]) : Isometry (affine u b) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (u.val*x+b) (u.val*y+b) = _
  rw [dist_add_right,dist_eq_norm_sub,← mul_sub,norm_mul,PadicInt.norm_units,one_mul,dist_eq_norm_sub]

def generators (a : ℤ_[p]ˣ) : Pair p := fun b =>
  if b then affine a a.val else affine a 0

theorem generators_apply (a : ℤ_[p]ˣ) (x : ℤ_[p]) :
    generators a false x = a.val*x ∧ generators a true x = a.val*(x+1) := by
  simp [generators,affine,mul_add]

/-- n copies of T₀⁻¹ T₁. Both the intermediate and final vertices are retained. -/
def shift (a : ℤ_[p]ˣ) (n : ℕ) : Path (generators a) where
  len := 2*n
  atTime i := if i%2=0 then Homeomorph.addRight (↑(i/2) : ℤ_[p])
    else (Homeomorph.addRight (↑(i/2) : ℤ_[p])).trans (affine a a.val)
  start x := by simp
  step i _ := by
    by_cases e : i%2=0
    · refine ⟨true,Or.inl fun x => ?_⟩
      simp [generators,e,show (i+1)%2 ≠ 0 by omega,show (i+1)/2 = i/2 by omega]
    · refine ⟨false,Or.inr fun x => ?_⟩
      simp [generators,affine,e,show (i+1)%2=0 by omega,show (i+1)/2 = i/2+1 by omega,
        mul_add,add_assoc]
  metric i _ := by
    have h : Isometry (Homeomorph.addRight (↑(i/2) : ℤ_[p])) :=
      Isometry.of_dist_eq fun _ _ => dist_add_right _ _ _
    split
    · exact h
    · exact (affine_iso a _).comp h

theorem shift_returns (a : ℤ_[p]ˣ) : (shift a p).returns 1 p := by
  refine ⟨Nat.cast_ne_zero.mpr hp.out.ne_zero,?_,fun x => ?_⟩
  · rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,pow_one]
  · simp [shift]

theorem compact_core (a : ℤ_[p]ˣ) (H : Stages (generators a)) :
    ∃ K ⊆ H.F, K.Nonempty ∧ IsCompact K ∧ Minimal (generators a) K := by
  obtain ⟨K,sub,cmp,minimal⟩ := minimal_blocker H.lemma2.1 H.blocks
  obtain ⟨x,hx,_⟩ := minimal.1 1 le_rfl _ _ (shift_returns a) 0
  exact ⟨K,sub,⟨x,hx⟩,cmp,minimal⟩
end ExceptionalSets
