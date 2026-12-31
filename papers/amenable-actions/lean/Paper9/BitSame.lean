import Paper9.BitGamma

/-! §9.6. Equality of the two orbit relations, via clopen
localizations of the single-bit changes. -/

open Set Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Bits
open Embed

variable {I Y H : Type} [TopologicalSpace Y] [Group H] [MulAction H Y] [MulAction H I]
  [ContinuousConstSMul H Y] {U : I → Set Y}
  (hU : ∀ (h : H) i y, h • y ∈ U (h • i) ↔ y ∈ U i)

def localMask (i : I) (D : Set Y) (c : IsClopen D) (sub : D ⊆ U i) : K hU where
  move := 1
  lamp y j := if y ∈ D ∧ j = i then 1 else 0
  lc := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    by_cases h : y ∈ D
    · filter_upwards [c.2.mem_nhds h] with t ht
      simp [ht,h]
    filter_upwards [c.1.isOpen_compl.mem_nhds h] with t ht
    simp [show t ∉ D from ht,h]
  fin := by
    apply (finite_singleton i).subset
    rintro j ⟨y,h⟩
    by_contra e
    exact h (ite_eq_right (fun a => e a.2))
  sub := by
    intro y j h
    by_cases e : y ∈ D ∧ j = i
    · rw [e.2]
      exact sub e.1
    exact (h (ite_eq_right e)).elim

variable [ZeroDimensionalSpace Y]

theorem local_flip (op : ∀ i, IsOpen (U i)) (i : I) (x : Space U) :
    Orbit (K hU) x (flip hU i x) := by
  obtain ⟨⟨y,z⟩,rfl⟩ := mk_surjective U x
  change Orbit (K hU) _ (changeBit hU i (mk U (y,z)))
  rw [changeBit_mk]
  by_cases a : y ∈ U i
  · obtain ⟨D,c,b,sub⟩ := exists_isClopen_mem_of_isOpen (op i) a
    refine ⟨localMask hU i D c sub,?_⟩
    rw [smul_mk]
    refine mk_eq.mpr ⟨one_smul _ _,fun j _ => ?_⟩
    by_cases e : j = i <;> simp [swap,localMask,toggle,b,e]
  refine ⟨1,?_⟩
  rw [one_smul]
  refine mk_eq.mpr ⟨rfl,fun j hj => ?_⟩
  have e : j ≠ i := fun h => a (h ▸ hj)
  simp [toggle,e]

theorem moves (op : ∀ i, IsOpen (U i)) (f : Space U ≃ₜ Space U) (hf : f ∈ Gamma hU) :
    ∀ x, Orbit (K hU) x (f x) := by
  induction hf using Subgroup.closure_induction with
  | one => exact fun x => ⟨1,one_smul _ _⟩
  | mem f h =>
    rcases h with ⟨i,rfl⟩|⟨g,rfl⟩
    · exact local_flip hU op i
    exact fun _ => ⟨shift hU g,rfl⟩
  | mul g f _ _ hg hf => exact fun x => orbit_trans (hf x) (hg (f x))
  | inv f _ hf =>
    intro x
    obtain ⟨k,h⟩ := hf (f.symm x)
    rw [f.apply_symm_apply] at h
    exact ⟨k⁻¹,inv_smul_eq_iff.mpr h.symm⟩

theorem same (op : ∀ i, IsOpen (U i)) :
    Orbit (Gamma hU) (X := Space U) = Orbit (K hU) (X := Space U) := by
  ext x y
  constructor
  · rintro ⟨f,rfl⟩
    exact moves hU op f.val f.property _
  rintro ⟨k,rfl⟩
  exact k_gamma hU _ _

end Paper9.Bits
