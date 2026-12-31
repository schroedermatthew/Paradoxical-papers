import PadicSeparation.Mahler
import PadicSeparation.Cost

/-! §4.1. Count the centers in (12) by the polynomials in Lemma 2. -/
noncomputable section
open Polynomial
open scoped Classical
namespace PadicSeparation

def bound (a : ℝ) (D : ℕ) := Real.sqrt ((D:ℝ)+1) * (D:ℝ)^a

def candidates (a : ℝ) (D n : ℕ) : Finset ℤ[X] :=
  (finite_mahlerMeasure_le n (Real.toNNReal (bound a D))).toFinset.filter (· ≠ 0)

theorem mem_candidates {F : ℤ[X]} {a : ℝ} {D n : ℕ} :
    F ∈ candidates a D n ↔ F ≠ 0 ∧ F.natDegree ≤ n ∧ M F ≤ bound a D := by
  have pos : 0 ≤ bound a D := by unfold bound; positivity
  simp [candidates,M,Real.coe_toNNReal _ pos,and_comm]

/-- Exactly the inequality (5), with an explicit choice of constant. -/
def FactorCount (a C : ℝ) : Prop :=
  ∀ D n : ℕ, 1 ≤ n → n ≤ D →
    ((candidates a D n).card : ℝ) ≤ (C*(D:ℝ)^(a+1))^evenAbove n

variable (p : ℕ) [hp : Fact p.Prime]

def factors (a : ℝ) (D n : ℕ) := (candidates a D n).filter
  (fun F => F.natDegree = n ∧ 1 ≤ n ∧ F.IsPrimitive ∧ Irreducible F)

def centers (a : ℝ) (D n : ℕ) : Finset ℤ_[p] :=
  (factors a D n).biUnion fun F => (F.aroots ℤ_[p]).toFinset

theorem mem_centers {a : ℝ} {D n : ℕ} {x : ℤ_[p]} :
    x ∈ centers p a D n ↔ ∃ F : ℤ[X], F.natDegree = n ∧ 1 ≤ n ∧
      F.IsPrimitive ∧ Irreducible F ∧ M F ≤ bound a D ∧ aeval x F = 0 := by
  simp only [centers,factors,Finset.mem_biUnion,Finset.mem_filter,mem_candidates,
    Multiset.mem_toFinset,mem_aroots]
  constructor
  · rintro ⟨F,⟨⟨_,_,m⟩,d,h,u,i⟩,_,z⟩
    exact ⟨F,d,h,u,i,m,z⟩
  · rintro ⟨F,d,h,u,i,m,z⟩
    exact ⟨F,⟨⟨i.ne_zero,d.le,m⟩,d,h,u,i⟩,i.ne_zero,z⟩

theorem centers_card {a C : ℝ} (h : FactorCount a C) {D n : ℕ} (hn : n ≤ D) :
    ((centers p a D n).card:ℝ) ≤ (n:ℝ) * (C*(D:ℝ)^(a+1))^evenAbove n := by
  have count : (centers p a D n).card ≤ n * (factors a D n).card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ factors a D n, n := by
        apply Finset.sum_le_sum
        intro F hF
        have eq := (Finset.mem_filter.mp hF).2.1
        exact (F.aroots ℤ_[p]).toFinset_card_le.trans ((card_roots' (F.map (algebraMap ℤ ℤ_[p]))).trans
          (natDegree_map_le.trans eq.le))
      _ = _ := by simp [mul_comm]
  have le : ((centers p a D n).card:ℝ) ≤ (n:ℝ) * (factors a D n).card := by
    exact_mod_cast count
  apply le.trans
  by_cases nz : n = 0
  · simp [nz]
  exact mul_le_mul_of_nonneg_left
    (le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (h D n (by omega) hn))
    (by positivity)

end PadicSeparation
