import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Group
import Paper8.GrowthDefs

/-! §4.2. Collecting one generator at a time. Conjugation by a power
of a letter costs polynomial length in lower commutators. This provides
a uniform elementary growth bound without a structural growth theorem. -/

open Finset Subgroup
open scoped Classical Pointwise commutatorElement
noncomputable section
namespace Paper8.Collect
variable {G : Type} [Group G] {d : ℕ} {Y B : Finset G}

def Level (d : ℕ) (Y : Finset G) : Prop :=
  ∀ y ∈ Y, y ∈ upperCentralSeries G d

lemma tails (a : G) (h : Level (d+1) Y) : Level d (Y.image fun y => ⁅y⁻¹,a⁆) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_upperCentralSeries_succ_iff.mp ((upperCentralSeries G _).inv_mem (h _ hy)) _

lemma append {X : Finset G} (one : (1:G) ∈ X) {x y : G} {m n k : ℕ}
    (hx : x ∈ X^m) (hy : y ∈ X^n) (le : m+n ≤ k) : x*y ∈ X^k := by
  apply pow_subset_pow_right one le
  rw [pow_add]
  exact mem_mul.mpr ⟨_,hx,_,hy,rfl⟩

lemma expand (a : G) (one : (1:G) ∈ B)
    (tail : ∀ y ∈ Y, ∀ j : ℕ, a^j * ⁅y⁻¹,a⁆ * (a^j)⁻¹ ∈ B^((j+1)^d)) :
    ∀ y ∈ Y, ∀ j : ℕ, a^j * y * (a^j)⁻¹ ∈ (Y ∪ B)^((j+1)^(d+1)) := by
  intro y hy j
  induction j with
  | zero => simpa using (mem_union_left B hy : y ∈ Y ∪ B)
  | succ j ih =>
    have eq : a^(j+1)*y*(a^(j+1))⁻¹ =
        (a^j*y*(a^j)⁻¹)*(a^j*⁅y⁻¹,a⁆*(a^j)⁻¹) := by
      rw [commutatorElement_def,pow_succ]
      group
    rw [eq]
    refine append (mem_union_right Y one) ih
      (pow_subset_pow_left (subset_union_right (s₁ := Y)) (tail _ hy j)) ?_
    rw [pow_succ,pow_succ,← Nat.mul_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

lemma alphabet (a : G) (d : ℕ) (Y : Finset G) (h : Level d Y) :
    ∃ B : Finset G, 1 ∈ B ∧ Level d B ∧ B.card ≤ 1 + d * Y.card ∧
      ∀ y ∈ Y, ∀ j : ℕ, a^j * y * (a^j)⁻¹ ∈ B^((j+1)^d) := by
  induction d generalizing Y with
  | zero =>
    refine ⟨{1},by simp,fun y hy => mem_singleton.mp hy,by simp,?_⟩
    intro y hy j
    have e : y = 1 := h y hy
    simp [e]
  | succ d ih =>
    obtain ⟨B,one,low,hB,bound⟩ := ih _ (tails a h)
    refine ⟨Y ∪ B,mem_union_right _ one,?_,?_,
      expand a one (fun y hy => bound _ (mem_image_of_mem _ hy))⟩
    · intro y hy
      rcases mem_union.mp hy with e|e
      · exact h _ e
      exact upperCentralSeries_mono G (Nat.le_succ _) (low _ e)
    · refine (card_union_le _ _).trans ?_
      have b := hB.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d card_image_le) 1)
      rw [Nat.succ_mul]
      omega

end Paper8.Collect
