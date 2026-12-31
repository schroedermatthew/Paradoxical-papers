import Paper7.Probability
import Paper7.Packing

/-! # Paper 7, §§1.1 and 2.2. Adding the masses of the pieces -/

open Set MeasureTheory Function
open scoped ENNReal
namespace Paper7.Flow

variable {X G : Type} [Group G] [MulAction G X] [MeasurableSpace X] {i j : ℕ}

/-- Each input tag supplies a partition of mass one. For each output tag
the images of the corresponding pieces are disjoint, so their total mass
is at most one. The group need not be countable. -/
theorem mass (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (h : HasProbability G X) (p : Packs G X i j) : i ≤ j := by
  classical
  obtain ⟨μ,hμ,inv⟩ := h
  obtain ⟨l,hf,hm,hi⟩ := p
  let := hf.fintype
  let P := fun a t => {x : X | l (x,a) = (t : range l).val}
  have mp (a : Fin i) (t : range l) : MeasurableSet (P a t) :=
    (hm _).preimage (measurable_id.prodMk measurable_const)
  have row (a : Fin i) : (∑ t, μ (P a t)) = 1 := by
    have d : Pairwise (onFun Disjoint (P a)) := by
      intro t u e
      exact disjoint_left.mpr fun _ ht hu => e (Subtype.ext (ht.symm.trans hu))
    have cover : (⋃ t, P a t) = univ := by
      exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨⟨l (x,a),mem_range_self _⟩,rfl⟩
    have he := measure_iUnion (μ := μ) d (mp a)
    rw [tsum_fintype,cover,measure_univ] at he
    exact he.symm
  let Q := fun (b : Fin j) (z : Fin i × range l) =>
    if z.2.val.2 = b then (fun x : X => z.2.val.1⁻¹ • x) ⁻¹' (P z.1 z.2) else ∅
  have mq (b : Fin j) (z : Fin i × range l) : MeasurableSet (Q b z) := by
    unfold Q
    split
    · exact (mp _ _).preimage (hg _)
    · exact MeasurableSet.empty
  let src := fun (x : X) (z : Fin i × range l) => (z.2.val.1⁻¹ • x,z.1)
  have pre (b : Fin j) (z : Fin i × range l) (x : X) (hx : x ∈ Q b z) :
      l (src x z) = z.2.val ∧ dispatch l (src x z) = (x,b) := by
    unfold Q at hx
    split at hx
    · rename_i e
      have he : l (src x z) = z.2.val := hx
      exact ⟨he,by rw [dispatch,he]; exact Prod.ext (smul_inv_smul _ _) e⟩
    · exact (notMem_empty _ hx).elim
  have col (b : Fin j) : (∑ z, μ (Q b z)) ≤ 1 := by
    have d : Pairwise (onFun Disjoint (Q b)) := by
      intro z w e
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨hz,hf⟩ := pre b z x hx
      obtain ⟨hw,hg⟩ := pre b w x hy
      have he := hi (hf.trans hg.symm)
      exact e (Prod.ext (congrArg (Prod.snd (α := X)) he)
        (Subtype.ext (hz.symm.trans ((congrArg l he).trans hw))))
    have he := measure_iUnion (μ := μ) d (mq b)
    rw [tsum_fintype] at he
    rw [← he]
    exact prob_le_one
  have wt (z : Fin i × range l) : (∑ b, μ (Q b z)) = μ (P z.1 z.2) := by
    rw [Finset.sum_eq_single_of_mem z.2.val.2 (Finset.mem_univ _) ?_]
    · simp only [Q,ite_true]
      rw [← Measure.map_apply (hg _) (mp _ _),inv]
    · intro b _ e
      simp [Q,Ne.symm e]
  have hle : (i : ℝ≥0∞) ≤ j := calc
    (i : ℝ≥0∞) = ∑ z : Fin i × range l, μ (P z.1 z.2) := by
      rw [Fintype.sum_prod_type]
      simp [row]
    _ = ∑ b, ∑ z, μ (Q b z) := by rw [Finset.sum_comm]; simp only [wt]
    _ ≤ ∑ _ : Fin j, (1 : ℝ≥0∞) := Finset.sum_le_sum (fun b _ => col b)
    _ = j := by simp
  exact_mod_cast hle

theorem no_probability (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (h : Packs G X (i+1) i) : ¬ HasProbability G X :=
  fun hμ => Nat.not_succ_le_self i (mass hg hμ h)

end Paper7.Flow
