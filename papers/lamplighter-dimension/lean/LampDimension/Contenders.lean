import LampDimension.Geometric

/-! # §3. Lemma 2, the number and stability of possible winners -/
open Finset
open scoped Classical
noncomputable section
namespace LampDimension.Delays

variable {ι : Type*}

/-- Writing comparisons without truncated subtraction keeps negative
scores. A center is included precisely when its deficit is at most 2s. -/
def contenders [Fintype ι] (s : ℕ) (d D : ι → ℕ) :=
  univ.filter (fun i => ∀ j, D j + d i ≤ D i + d j + 2*s)

theorem mem_iff [Fintype ι] (s : ℕ) (d D : ι → ℕ) (i : ι) :
    i ∈ contenders s d D ↔ ∀ j, (D j:ℤ) - d j ≤ (D i:ℤ) - d i + 2*s := by
  simp only [contenders,mem_filter,mem_univ,true_and]
  exact forall_congr' fun j => by omega

def raise (k : ℕ) (p : Σ _ : ι → ℕ, ι) (i : ι) :=
  if i = p.2 then p.1 i + k else p.1 i

variable [Fintype ι] {β : ℝ}

theorem unique (s : ℕ) (d D : ι → ℕ) {i : ι} (hi : i ∈ contenders s d D)
    (j : ι) (ne : j ≠ i) :
    raise (2*s+1) ⟨D,i⟩ j + d i < raise (2*s+1) ⟨D,i⟩ i + d j := by
  have e := (mem_filter.mp hi).2 j
  simp [raise,ne]
  omega

/-- The raised configuration determines the chosen center and then every
original coordinate. This proves joint injectivity over all centers. -/
theorem injective (s : ℕ) (d : ι → ℕ) (S : Finset (ι → ℕ)) :
    Set.InjOn (raise (ι := ι) (2*s+1)) (S.sigma (contenders s d) : Set (Σ _ : ι → ℕ, ι)) := by
  rintro ⟨D,i⟩ hi ⟨E,j⟩ hj eq
  have a : i ∈ contenders s d D := (mem_sigma.mp hi).2
  have b : j ∈ contenders s d E := (mem_sigma.mp hj).2
  have e : i = j := by
    by_contra ne
    have u := unique s d D a j (Ne.symm ne)
    rw [eq] at u
    exact u.not_ge (unique s d E b i ne).le
  subst j
  have h : D = E := by
    funext z
    have t := congrFun eq z
    by_cases v : z = i <;> simpa [raise,v] using t
  rw [h]

theorem raised_mass (β : ℝ) (k : ℕ) (D : ι → ℕ) (i : ι) :
    mass β (raise k ⟨D,i⟩) * Real.exp (β*k) = mass β D := by
  let a := fun j => if j = i then Real.exp (-(β*k)) else 1
  have eq (j) : atom β (raise k ⟨D,i⟩ j) = atom β (D j) * a j := by
    by_cases e : j = i <;> simp [raise,a,e,atom_add]
  unfold mass
  simp_rw [eq]
  rw [prod_mul_distrib,prod_eq_single_of_mem i (mem_univ i) (f := a)
    (fun j _ ne => ite_eq_right ne),mul_assoc]
  simp [a,Real.exp_neg,(Real.exp_pos _).ne']

theorem count_finite (pos : 0 < β) (s : ℕ) (d : ι → ℕ) (S : Finset (ι → ℕ)) :
    ∑ D ∈ S, mass β D * (contenders s d D).card ≤ Real.exp (β*(2*s+1)) := by
  let k := 2*s+1
  let U := S.sigma (contenders s d)
  have h : ∑ D ∈ S, mass β D * (contenders s d D).card =
      (∑ E ∈ U.image (raise k), mass β E) * Real.exp (β*k) := by
    rw [sum_image (injective s d S),Finset.sum_mul]
    unfold k
    rw [sum_sigma]
    simp only [raised_mass,sum_const,nsmul_eq_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [h,show (2*(s:ℝ)+1) = (k:ℝ) by unfold k; push_cast; rfl]
  exact (mul_le_mul_of_nonneg_right (finite_bound pos _) (Real.exp_pos _).le).trans_eq
    (one_mul _)

/-- The expectation exists as a convergent series, with the exact bound. -/
theorem expectation (pos : 0 < β) (s : ℕ) (d : ι → ℕ) :
    Summable (fun D => mass β D * (contenders s d D).card) ∧
    ∑' D, mass β D * (contenders s d D).card ≤ Real.exp (β*(2*s+1)) :=
  ⟨summable_of_sum_le (fun D => mul_nonneg (mass_nonneg pos D) (Nat.cast_nonneg _))
    (count_finite pos s d),tsum_le_of_sum_le' (Real.exp_pos _).le (count_finite pos s d)⟩

end LampDimension.Delays
