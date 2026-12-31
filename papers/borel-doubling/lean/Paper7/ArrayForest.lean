import Mathlib.Topology.Baire.LocallyCompactRegular
import Paper7.CayleyForest
import Paper7.ArrayPeriod
import Paper7.ComeagerDoubling

/-! # Paper 7, §13.3. The invariant free part of the array space -/

noncomputable section
open Set Function Classical SimpleGraph Filter
open Paper7.Arrays.Example (Γ T step step_injective)
open Paper7.Threshold
open Paper7.TreeGame (generator)

namespace Paper7.Comeager
variable {n : ℕ} {V : Type} [MulAction (Γ n) V]

def regularNeighbors (free : ∀ x : V, ∀ g : Γ n, g • x = x → g = 1) (x : V) :
    Palette n ≃ (graph n V).neighborSet x := by
  have ne (i : Palette n) : x ≠ generator i • x := by
    intro e
    have h : step n i.succ = step n 0 := (free x _ e.symm).trans (by simp [step])
    exact Fin.succ_ne_zero _ (step_injective _ h)
  let f := fun i : Palette n => (⟨generator i • x,ne i,i,Or.inl rfl⟩ : (graph n V).neighborSet x)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j eq
    have a : generator i • x = generator j • x := congrArg Subtype.val eq
    have b : (generator j)⁻¹ * generator i = 1 :=
      free x _ (by rw [mul_smul,a,inv_smul_smul])
    exact Fin.succ_injective _ (step_injective n (inv_mul_eq_one.mp b).symm)
  · rintro ⟨y,hy⟩
    obtain ⟨i,hi⟩ := read_edge (show (graph n V).Adj x y from hy).symm
    exact ⟨i,Subtype.ext hi⟩

theorem free_regular (free : ∀ x : V, ∀ g : Γ n, g • x = x → g = 1) :
    ∃ _ : (graph n V).LocallyFinite, (graph n V).IsRegularOfDegree (4*n+1) := by
  let : (graph n V).LocallyFinite := fun x => Fintype.ofEquiv _ (regularNeighbors free x)
  refine ⟨inferInstance,fun x => ?_⟩
  rw [← card_neighborSet_eq_degree,← Fintype.card_congr (regularNeighbors free x)]
  exact Fintype.card_fin _

def freeArrays (n : ℕ) := {y : T n | ∀ g : Γ n, g • y = y → g = 1}

theorem freeArrays_inv (g : Γ n) (y : T n) (hy : y ∈ freeArrays n) :
    g • y ∈ freeArrays n := by
  intro k hk
  have e := hy (g⁻¹ * (k*g)) (by rw [mul_smul,mul_smul,hk,inv_smul_smul])
  exact mul_right_cancel ((inv_mul_eq_one.mp e).symm.trans (one_mul g).symm)

theorem freeArrays_large (hn : 2 ≤ n) :
    IsGδ (freeArrays n) ∧ Dense (freeArrays n) ∧ IsMeagre (freeArrays n)ᶜ := by
  let := Arrays.Example.countable n
  let U := fun g : {g : Γ n // g ≠ 1} => {y : T n | g.val • y ≠ y}
  have op (g) : IsOpen (U g) :=
    isOpen_ne_fun (continuous_const_smul g.val) continuous_id
  have den (g) : Dense (U g) := Patch.moved_dense hn _ g.property
  have e : freeArrays n = ⋂ g, U g := by
    ext y
    rw [mem_iInter]
    exact ⟨fun h g hg => g.property (h _ hg),fun h g hg => by
      by_contra ne
      exact h ⟨g,ne⟩ hg⟩
  rw [e]
  have gd := IsGδ.iInter fun g => (op g).isGδ
  have dense := dense_iInter_of_isOpen op den
  exact ⟨gd,dense,by rw [IsMeagre,compl_compl]; exact residual_of_dense_Gδ gd dense⟩

/-- The actual array generator graph on the free part. -/
theorem array_forest (n : ℕ) :
    letI := action (freeArrays n) freeArrays_inv
    (graph n (freeArrays n)).IsAcyclic ∧
      ∃ _ : (graph n (freeArrays n)).LocallyFinite,
        (graph n (freeArrays n)).IsRegularOfDegree (4*n+1) := by
  let := action (freeArrays n) freeArrays_inv
  have free (x : freeArrays n) (g : Γ n) (h : g • x = x) : g = 1 :=
    x.property g (congrArg Subtype.val h)
  exact ⟨free_forest free,free_regular free⟩

end Paper7.Comeager
