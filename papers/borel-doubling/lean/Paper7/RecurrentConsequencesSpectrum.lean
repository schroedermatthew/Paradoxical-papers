import Paper7.RecurrentConsequencesDensity
import Paper7.StoneCompare
import Paper7.Mass
import Paper7.Spare

/-! # Paper 7, §1.1. The complete relations on positive counts -/

noncomputable section
open Function Set Classical TopologicalSpace
open scoped Paper7.Auto
namespace Paper7

namespace Copies

/-- The Borel and clopen relations, as well as doubling on actual
amplifications, are fixed by the threshold. -/
structure Spectrum (G X : Type) [Group G] [MulAction G X] [TopologicalSpace X]
    [MeasurableSpace X] (n : ℕ) : Prop where
  no_probability : ¬ Flow.HasProbability G X
  packing : ∀ i j, 1 ≤ j → (Packs G X i j ↔ i ≤ j ∨ n ≤ j)
  clopen_packing : ∀ i j, 1 ≤ j → (Stone.Pack G (univ : Set X) i j ↔ i ≤ j ∨ n ≤ j)
  equivalence : ∀ i j, 1 ≤ i → 1 ≤ j →
    (BorelEquiv G X i j ↔ i = j ∨ (n ≤ i ∧ n ≤ j))
  clopen_equivalence : ∀ i j, 1 ≤ i → 1 ≤ j →
    (ClopenEquiv G X i j ↔ i = j ∨ (n ≤ i ∧ n ≤ j))
  doubling : ∀ m, 1 ≤ m → (Packs G X (2*m) m ↔ n ≤ m)
  amplification : ∀ m, 1 ≤ m → (Packs (G × Equiv.Perm (Fin m)) (X × Fin m) 2 1 ↔ n ≤ m)

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X] {i j n : ℕ}

private theorem reverse [StandardBorelSpace X]
    (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (h : BorelEquiv G X i j) : Packs G X j i := by
  obtain ⟨l,fin,reg,b⟩ := h
  let e := Equiv.ofBijective (dispatch l) b
  have ms : Measurable e.symm := by
    intro s hs
    rw [← e.image_eq_preimage_symm]
    exact ((measurable_dispatch hg fin reg).measurableEmbedding b.1).measurableSet_image' hs
  let c := fun v : X × Fin i => ((l v).1⁻¹,v.2)
  obtain ⟨hf,hm⟩ := reverse_pieces fin reg
  have eq : dispatch (c ∘ e.symm) = e.symm := by
    funext v
    obtain ⟨x,rfl⟩ := e.surjective v
    simp only [dispatch,comp_apply,e.symm_apply_apply]
    exact Prod.ext (inv_smul_smul _ _) rfl
  exact ⟨c ∘ e.symm,hf.subset (range_comp_subset_range _ _),
    fun t => (hm t).preimage ms,by rw [eq]; exact e.symm.injective⟩

variable [Countable G] [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
    [MetrizableSpace X] [ContinuousConstSMul G X]

theorem spectrum (h : ClopenEquiv G X (n+1) n)
    (lower : ∀ k, 1 ≤ k → k < n → ¬ Packs G X (k+1) k) : Spectrum G X n := by
  let : MetricSpace X := metrizableSpaceMetric X
  let : StandardBorelSpace X := by infer_instance
  have hg (g : G) : Measurable (fun x : X => g • x) := (continuous_const_smul g).measurable
  have iff_pack (i j) (hj : 1 ≤ j) : Packs G X i j ↔ i ≤ j ∨ n ≤ j :=
    packing_relation h lower hj
  have forward (i j) (hi : 1 ≤ i) (hj : 1 ≤ j) (e : BorelEquiv G X i j) :
      i = j ∨ (n ≤ i ∧ n ≤ j) := by
    have b := (iff_pack j i hi).mp (reverse hg e)
    obtain ⟨l,fin,reg,eq⟩ := e
    have a := (iff_pack i j hj).mp ⟨l,fin,reg,eq.1⟩
    omega
  have back (i j) : i = j ∨ (n ≤ i ∧ n ≤ j) → ClopenEquiv G X i j := by
    rintro (rfl|⟨hi,hj⟩)
    · exact ClopenEquiv.refl _ _ _
    · exact h.above hi hj
  have borel (i j) (e : ClopenEquiv G X i j) : BorelEquiv G X i j := by
    obtain ⟨l,fin,reg,eq⟩ := e
    exact ⟨l,fin,fun u => (reg.isClopen_fiber u).1.measurableSet,eq⟩
  refine ⟨Flow.no_probability hg h.packs,iff_pack,?_,
    fun i j hi hj => ⟨forward i j hi hj,fun e => borel i j (back _ _ e)⟩,
    fun i j hi hj => ⟨fun e => forward i j hi hj (borel _ _ e),back i j⟩,
    fun _ hm => doubling_threshold h lower hm,fun _ hm => amplified_threshold h lower hm⟩
  intro i j hj
  constructor
  · rintro ⟨l,hl,_,inj⟩
    exact (iff_pack i j hj).mp ⟨l,hl.range_finite,fun u => (hl.isClopen_fiber u).1.measurableSet,
      fun _ _ e => inj ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ e⟩
  · rintro (le|le)
    · exact Stone.Pack.inclusion le
    obtain ⟨l,_,reg,inj,_⟩ := h.above (i := max i n) (le_max_right _ _) le
    have p : Stone.Pack G (univ : Set X) (max i n) j :=
      ⟨l,reg,fun _ _ => ⟨trivial,trivial⟩,inj.injOn⟩
    exact p.restrict (le_max_left _ _)

end Copies
end Paper7
