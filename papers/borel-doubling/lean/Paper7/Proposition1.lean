import Mathlib.Topology.Metrizable.Urysohn
import Paper7.StoneReduction
import Paper7.StoneDescent
import Paper7.StoneInverse
import Paper7.StoneComparison

/-! # Paper 7, §2.3. Proposition 1 including clopen comparison

StoneComparison proves the special case of LMW26 on the compact
zero-dimensional extensions of the original action.
No invariance of the Borel subset is assumed.
-/

noncomputable section
open Set Function Classical TopologicalSpace
namespace Paper7.Stone
variable {G K : Type} [Group G] [Countable G] [TopologicalSpace K] [T2Space K]
    [SecondCountableTopology K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [MulAction G K] [ContinuousConstSMul G K] {n m : ℕ}

/-- The first conclusion with the Fσ piece distinguished from the Gδ pieces. -/
theorem proposition1_whole [Nonempty K] (a : Amenable G K)
    (no : ¬ Flow.HasProbability G K) (hm : 2 ≤ m) : Fine G K m := by
  obtain ⟨base,count,_,hb⟩ := exists_countable_basis K
  let : Countable base := count.to_subtype
  let s := fun i : base => i.val
  have sep : Separates s := separates_of_basis s hb fun V hv => ⟨⟨V,hv⟩,rfl⟩
  have os : ∀ i, IsOpen (s i) := fun i => hb.isOpen i.property
  exact fine_of_split (eval G s) (eval_inj G s) (eval_smul G s)
    (fun _ h => complexity G s sep os h) (whole_model s (comparison G) a no sep hm)

/-- The second conclusion, including the empty set and a zero input count. -/
theorem proposition1_subset (a : Amenable G K)
    {A : Set K} (ma : MeasurableSet A) (given : Rearrange G A n (n+1))
    (hm : 2 ≤ m) : Rearrange G A 1 m := by
  by_cases hn : 1 ≤ n
  · have rev := given.symm hn ma (fun g => (continuous_const_smul g).measurable)
    obtain ⟨D,ct,B,ms,pre,split⟩ := subset_model (comparison G) a ma hn rev hm
    let t := fun i : D => i.val
    exact rearrange_of_split (eval G t) (eval_inj G t) (eval_smul G t)
      (measurable_eval G t ms) pre split
  · obtain ⟨l,_,_,bij⟩ := given
    have em : A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨p,_,_⟩ := bij.2.2 (show (x,0) ∈ A ×ˢ (univ : Set (Fin (n+1))) from ⟨hx,trivial⟩)
      have := p.2.isLt
      omega
    subst A
    let u : G × Fin m := (1,⟨0,by omega⟩)
    exact ⟨fun _ => u,finite_range_const,fun i t => by by_cases h : u = t <;> simp [h],by simp⟩

/-- Both parts of Proposition 1 for a topologically amenable action. -/
theorem proposition1 [Nonempty K] (a : Amenable G K) :
    (¬ Flow.HasProbability G K → ∀ m, 2 ≤ m → Fine G K m) ∧
    ∀ A : Set K, MeasurableSet A → (∃ n, Rearrange G A n (n+1)) →
      ∀ m, 2 ≤ m → Rearrange G A 1 m := by
  refine ⟨fun no _ hm => proposition1_whole a no hm,?_⟩
  rintro A ma ⟨n,h⟩ m hm
  exact proposition1_subset a ma h hm

end Paper7.Stone
