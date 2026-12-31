import FiniteSeries.OrbitGrowth

/-! # §6.2. Finite image of each positive shift orbit without a structure theorem -/

noncomputable section
namespace FiniteSeries.Rows
open Set
open scoped Classical Pointwise
variable {P G : Type} [Group P] [Group G] {L : Subgroup G} [L.Normal]

def orbit (π : G →* P) (t : G) (x : L) (n : ℕ) := π (move t n x).val

theorem early_step (f : ℕ → P) (τ : P ≃* P) (step : ∀ n, τ (f n) = f (n+1))
    (n : ℕ) (h : f n ∈ early f n) : Set.range f ⊆ early f n := by
  have first (i) (l : i ≤ n) : f i ∈ early f n := by
    rcases l.eq_or_lt with e|e
    · exact e.symm ▸ h
    exact Subgroup.subset_closure ⟨i,e,rfl⟩
  have closed : early f n ≤ (early f n).comap τ.toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,hi,rfl⟩
    change τ (f i) ∈ early f n
    rw [step]
    exact first _ hi
  rintro _ ⟨k,rfl⟩
  induction k with
  | zero => exact first 0 (Nat.zero_le _)
  | succ k ih => rw [← step];exact closed ih

theorem orbit_finite (π : G →* P) (t : G) (x : L)
    (lf : ∀ S : Set G, S.Finite → S ⊆ L → (↑(Subgroup.closure S) : Set G).Finite)
    (h : ∀ V : Finset P, Growth.Poly V) : (Set.range (orbit π t x)).Finite := by
  let V : Finset P := {1,π t,(π t)⁻¹,π x.val}
  let f := orbit π t x
  have form (n : ℕ) : f n = π t^n * π x.val * ((π t)⁻¹)^n := by
    simp [f,orbit,move]
  have small (n : ℕ) : f n ∈ V^(2*n+1) := by
    rw [form,show 2*n+1 = n+1+n by omega,pow_add,pow_add,pow_one]
    exact Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr
      ⟨_,Finset.pow_mem_pow (by simp [V]),_,by simp [V],rfl⟩,_,
      Finset.pow_mem_pow (by simp [V]),rfl⟩
  have step (i) : MulAut.conj (π t) (f i) = f (i+1) := by
    rw [form,form,MulAut.conj_apply,pow_succ',pow_succ]
    simp only [mul_assoc]
  obtain ⟨n,p⟩ := poly_step f V (by simp [V]) small (h V)
  let g (i : ℕ) := (move t i x).val
  have fin := (lf (g '' Set.Iio n) ((Set.finite_Iio _).image _)
    (by rintro _ ⟨i,_,rfl⟩;exact (move t i x).property)).image π
  rw [← Subgroup.coe_map,MonoidHom.map_closure,Set.image_image] at fin
  exact fin.subset (early_step f _ step n p)

end FiniteSeries.Rows
