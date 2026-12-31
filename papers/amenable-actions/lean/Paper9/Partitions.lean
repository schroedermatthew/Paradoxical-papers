import Mathlib.Topology.Algebra.ConstMulAction
import Paper9.ProductsDefs
import Paper9.Isolation
import Paper9.Detection
import Paper9.Products

/-! §5.4. Build the finite-subgroup exhaustion and the finite clopen
partitions from countability and a clopen basis. Eventual fixation
then follows from the finite tests in condition (I). -/

open Set TopologicalSpace
namespace Paper9

variable {G X : Type} [Group G] [TopologicalSpace X]

private theorem subgroup_exhaustion [Countable G] (hf : LocallyFiniteGroup G) :
    ∃ H : ℕ → Subgroup G, H 0 = ⊥ ∧ (∀ j, (H j : Set G).Finite) ∧ Monotone H ∧
      ∀ g : G, ∃ j, g ∈ H j := by
  classical
  obtain ⟨f,hf'⟩ := (countable_univ (α := G)).exists_eq_range univ_nonempty
  let F (j : ℕ) := (Finset.range j).image f
  refine ⟨fun j => Subgroup.closure (F j : Set G), by simp [F], fun j => hf (F j), ?_, ?_⟩
  · intro j k hj
    apply Subgroup.closure_mono
    exact Finset.image_mono f (Finset.range_mono hj)
  · intro g
    obtain ⟨n,rfl⟩ := (show g ∈ Set.range f by rw [← hf']; exact mem_univ _)
    exact ⟨n+1, Subgroup.subset_closure (Finset.mem_image_of_mem f
      (Finset.mem_range.mpr (Nat.lt_succ_self n)))⟩

variable [ZeroDimensionalSpace X] [SecondCountableTopology X] [T2Space X]

/-- Adjoining the empty set also gives an enumeration when X is empty. -/
theorem separating_clopens (X : Type) [TopologicalSpace X] [ZeroDimensionalSpace X]
    [SecondCountableTopology X] [T2Space X] :
    ∃ U : ℕ → Set X, (∀ i, IsClopen (U i)) ∧ ∀ x y : X, x ≠ y → ∃ i, x ∈ U i ∧ y ∉ U i := by
  obtain ⟨B,hB,hcount,hbasis⟩ := (isTopologicalBasis_isClopen (X := X)).exists_countable
  obtain ⟨U,hU⟩ := (hcount.insert ∅).exists_eq_range (insert_nonempty _ _)
  refine ⟨U, ?_, ?_⟩
  · intro i
    have hm : U i ∈ insert ∅ B := hU.symm ▸ mem_range_self i
    rcases hm with he|hm
    · rw [he]
      exact isClopen_empty
    · exact hB hm
  · intro x y hxy
    have hx : x ∈ ({y} : Set X)ᶜ := hxy
    obtain ⟨V,hv,hx',hsub⟩ := hbasis.mem_nhds_iff.mp (isOpen_compl_singleton.mem_nhds hx)
    have hm : V ∈ Set.range U := hU ▸ (mem_insert_of_mem _ hv)
    obtain ⟨j,rfl⟩ := hm
    exact ⟨j,hx',fun h => (hsub h) rfl⟩

variable [Countable G] [MulAction G X] [ContinuousConstSMul G X]

/-- At level j use the first j clopens and test every translate from
H j. Products on the right permute these tests, since H j is a group. -/
theorem finite_partitions (hf : LocallyFiniteGroup G) :
    ∃ D : ProductData G X, D.H 0 = ⊥ ∧
      (∀ j, (Set.range fun x => {y | D.P j x y}).Finite) ∧
      (∀ j x, IsClopen {y | D.P j x y}) ∧
      ∀ x y, x ≠ y → ∃ j, ¬ D.P j x y := by
  obtain ⟨H,h0,hfin,hmono,hex⟩ := subgroup_exhaustion hf
  obtain ⟨U,hu,hsep⟩ := separating_clopens X
  let P (j : ℕ) (x y : X) := ∀ g : H j, ∀ i : Fin j,
    g.val • x ∈ U i.val ↔ g.val • y ∈ U i.val
  have hc (j : ℕ) (x : X) : IsClopen {y | P j x y} := by
    let : Finite (H j) := (hfin j).to_subtype
    let V (g : H j) (i : Fin j) := {y : X | g.val • x ∈ U i.val ↔ g.val • y ∈ U i.val}
    have he : {y | P j x y} = ⋂ g, ⋂ i, V g i := by
      ext y
      simp only [P, V, mem_iInter, mem_ofPred_eq]
    rw [he]
    apply isClopen_iInter_of_finite
    intro g
    apply isClopen_iInter_of_finite
    intro i
    have hv := (hu i.val).preimage (continuous_const_smul g.val)
    by_cases hm : g.val • x ∈ U i.val
    · simp only [V, hm, true_iff]
      exact hv
    · simp only [V, hm, false_iff]
      exact hv.compl
  let D : ProductData G X :=
    { H := H
      hfin := hfin
      mono := hmono
      exh := hex
      P := P
      equiv := fun _ =>
        ⟨fun _ _ _ => Iff.rfl, fun h g i => (h g i).symm, fun h k g i => (h g i).trans (k g i)⟩
      refineP := fun {_ _} h {_ _} e g i =>
        e ⟨g.val,hmono h g.property⟩ ⟨i.val,i.isLt.trans_le h⟩
      invariant := by
        intro j a ha x y h g i
        rw [← mul_smul, ← mul_smul]
        exact h ⟨g.val*a,(H j).mul_mem g.property ha⟩ i
      opened := fun j x => (hc j x).isOpen }
  refine ⟨D,h0,?_,hc,?_⟩
  · intro j
    let : Finite (H j) := (hfin j).to_subtype
    let cell (b : H j → Fin j → Prop) :=
      {y : X | ∀ g : H j, ∀ i : Fin j, b g i ↔ g.val • y ∈ U i.val}
    apply (finite_range cell).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨fun g i => g.val • x ∈ U i.val,rfl⟩
  · intro x y hxy
    obtain ⟨j,hx,hy⟩ := hsep x y hxy
    refine ⟨j+1,fun h => ?_⟩
    have he := h (1 : H (j+1)) ⟨j,Nat.lt_succ_self _⟩
    change (1:G) • x ∈ U j ↔ (1:G) • y ∈ U j at he
    rw [one_smul, one_smul] at he
    exact hy (he.mp hx)

theorem partitions (hf : LocallyFiniteGroup G) :
    ∃ D : ProductData G X, ∀ x y, x ≠ y → ∃ j, ¬ D.P j x y := by
  obtain ⟨D,_,_,_,sep⟩ := finite_partitions (X := X) hf
  exact ⟨D,sep⟩

/-- The implication to universal continuous hyperfiniteness in Theorem C. -/
theorem universal_exhaustion (hf : LocallyFiniteGroup G) (h : ConditionI G) :
    ∃ R : ℕ → X → X → Prop, (∀ n, Equivalence (R n)) ∧
      (∀ n, FiniteClopen (fun g : G => fun x : X => g • x) (R n)) ∧
      (∀ n x y, R n x y → R (n+1) x y) ∧
      ∀ x y, (∃ n, R n x y) ↔ ∃ g : G, g • x = y := by
  obtain ⟨D,sep⟩ := partitions (X := X) hf
  exact D.exhaustion (D.eventual_fix hf h sep)

end Paper9
