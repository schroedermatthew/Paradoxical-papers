import Paper5.BoundaryFamily
import Paper5.Descent

/-!
# Sums along orbits on the compactification

For a clopen marker we sum a defect supported near it over configurations
meeting that marker only finitely often. An alteration of a finite word
in one coset changes any given test on only finitely many translates.
The corresponding change of a coboundary has total sum zero.
-/

noncomputable section
namespace Paper5.Fixed

open Paper4 Filter
variable {Γ Z : Type*} [Group Γ] [TopologicalSpace Z] [MulAction Γ Z]
  [ContinuousConstSMul Γ Z]

def Near (Γ : Type*) [Group Γ] [MulAction Γ Z] (x y : Z) : Prop :=
  ∀ f : C(Z,ℤ), ∀ᶠ g : Γ in cofinite, f (g • x) = f (g • y)

variable {x y : Z}

omit [ContinuousConstSMul Γ Z] in
theorem Near.finite (h : Near Γ x y) (f : C(Z,ℤ)) :
    Function.HasFiniteSupport (fun g : Γ => f (g • x) - f (g • y)) := by
  apply (mem_cofinite.mp (h f)).subset
  exact fun g hg e => hg (sub_eq_zero.mpr e)

theorem Near.zero (h : Near Γ x y) {f : C(Z,ℤ)} (hf : f ∈ differences Γ Z) :
    ∑ᶠ g : Γ, (f (g • x) - f (g • y)) = 0 := by
  induction hf using AddSubgroup.closure_induction with
  | mem _ ht =>
    obtain ⟨a,f,rfl⟩ := ht
    simp only [sub_apply,pull_apply,← mul_smul, sub_sub_sub_comm (f (_ • x)) (f (_ • x))]
    have ha : Function.HasFiniteSupport (fun g : Γ => f ((a * g) • x) - f ((a * g) • y)) :=
      (h.finite f).preimage (Equiv.mulLeft a).injective.injOn
    rw [finsum_sub_distrib (h.finite f) ha]
    exact sub_eq_zero.mpr (finsum_comp_equiv (Equiv.mulLeft a)
      (f := fun g : Γ => f (g • x) - f (g • y))).symm
  | zero => simp
  | add f k _ _ hf hk =>
    simp only [add_apply,add_sub_add_comm (f (_ • x)) (k (_ • x))]
    rw [finsum_add_distrib (h.finite f) (h.finite k), hf, hk, add_zero]
  | neg f _ hf =>
    simp only [neg_apply, ← neg_sub', finsum_neg_distrib, hf, neg_zero]

def total (Γ : Type*) [Group Γ] [MulAction Γ Z] (f : C(Z,ℤ)) (x : Z) :=
  ∑ᶠ g : Γ, f (g • x)

omit [ContinuousConstSMul Γ Z] in
theorem total_shift (f : C(Z,ℤ)) (a : Γ) (x : Z) :
    total Γ f (a • x) = total Γ f x := by
  unfold total
  simp only [← mul_smul]
  exact finsum_comp_equiv (Equiv.mulRight a) (f := fun g : Γ => f (g • x))

theorem Near.total_eq (h : Near Γ x y) {f : C(Z,ℤ)} {m : ℤ}
    (hf : f - m • (1 : C(Z,ℤ)) ∈ differences Γ Z)
    (hx : Function.HasFiniteSupport (fun g : Γ => f (g • x)))
    (hy : Function.HasFiniteSupport (fun g : Γ => f (g • y))) :
    total Γ f x = total Γ f y := by
  have e := h.zero hf
  simp only [sub_apply,smul_apply,one_apply,sub_sub_sub_cancel_right] at e
  rw [finsum_sub_distrib hx hy] at e
  exact sub_eq_zero.mp e

variable [CompactSpace Z]

/-- Every defect is supported on finitely many translates of the marker. -/
theorem markers (P : Set Z) (hp : IsOpen P) (f : C(Z,ℤ))
    (h : ∀ x : Z, (∀ g : Γ, g • x ∉ P) → f x = 0) :
    ∃ D : Finset Γ, ∀ x : Z, f x ≠ 0 → ∃ g ∈ D, g • x ∈ P := by
  have hc := ((isOpen_discrete ({0} : Set ℤ)).preimage f.continuous).isClosed_compl
  obtain ⟨D,hD⟩ := hc.isCompact.elim_finite_subcover
    (fun g : Γ => (g • ·) ⁻¹' P) (fun g => hp.preimage (continuous_const_smul g))
    (fun x hx => Set.mem_iUnion.mpr (by
      by_contra! no
      exact hx (h x no)))
  refine ⟨D, fun x hx => ?_⟩
  obtain ⟨a,ha,e⟩ := Set.mem_iUnion₂.mp (hD hx)
  exact ⟨a,ha,e⟩

omit [CompactSpace Z] [ContinuousConstSMul Γ Z] in
theorem marker_finite {P : Set Z} (f : C(Z,ℤ)) {D : Finset Γ}
    (hD : ∀ x : Z, f x ≠ 0 → ∃ g ∈ D, g • x ∈ P)
    (hx : {g : Γ | g • x ∈ P}.Finite) :
    Function.HasFiniteSupport (fun g : Γ => f (g • x)) := by
  apply ((D.finite_toSet.prod hx).image (fun p => p.1⁻¹ * p.2)).subset
  intro g hg
  obtain ⟨a,ha,he⟩ := hD _ hg
  exact ⟨(a,a*g),⟨ha,by simpa only [Set.mem_ofPred_eq,mul_smul] using he⟩,inv_mul_cancel_left _ _⟩

end Paper5.Fixed
