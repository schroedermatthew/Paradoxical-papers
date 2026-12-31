import Paper7.TreePacking
import Paper7.TreeEmbedding
import Paper7.BarrierMatch
import Paper7.SurplusOrbit

/-! # Paper 7, Theorem A for both test actions and Theorem B(b) at radius one -/

open Paper7.Arrays.Example (Γ T step array_upper)
open Paper7.Threshold Function
namespace Paper7.TreeGame

variable {n k : ℕ}

instance arrayMeasurable (n : ℕ) : MeasurableSpace (T n) := borel _
instance arrayBorel (n : ℕ) : BorelSpace (T n) := ⟨rfl⟩

theorem no_array_packing [NeZero n] (hk : k < n) : ¬ Packs (Γ n) (T n) (k+1) k :=
  fun h => no_packing hk (pullback phi phi_equivariant phi_continuous.measurable h)

/-- All topological and packing requirements on the two test actions in §1.1. -/
def Exact (n : ℕ) (Y : Type) [TopologicalSpace Y] [MeasurableSpace Y] [MulAction (Γ n) Y] :=
  Nonempty Y ∧ CompactSpace Y ∧ TopologicalSpace.MetrizableSpace Y ∧ ZeroDimensionalSpace Y ∧
    ContinuousConstSMul (Γ n) Y ∧ ClopenEquiv (Γ n) Y (n+1) n ∧
    ∀ k, 1 ≤ k → k < n → ¬ Packs (Γ n) Y (k+1) k

theorem tree_threshold (n : ℕ) (hn : 1 ≤ n) : Exact n (X n) := by
  let : NeZero n := ⟨by omega⟩
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,tree_upper n,
    fun _ _ hk => no_packing hk⟩

/-- The equivariant map supplies the witness of nonemptiness in §4.1. -/
theorem array_nonempty (n : ℕ) [NeZero n] : Nonempty (T n) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (X n))
  exact ⟨phi x⟩

theorem array_threshold (n : ℕ) (hn : 1 ≤ n) : Exact n (T n) := by
  let : NeZero n := ⟨by omega⟩
  let := Arrays.Example.countable n
  exact ⟨array_nonempty n,inferInstance,inferInstance,inferInstance,inferInstance,array_upper n,
    fun _ _ hk => no_array_packing hk⟩

/-- §1.1, Theorem A, the assertion about Xₙ and Tₙ. -/
theorem theoremA_test_actions (n : ℕ) (hn : 2 ≤ n) : Exact n (X n) ∧ Exact n (T n) :=
  ⟨tree_threshold n (by omega),array_threshold n (by omega)⟩

/-- §1.1. A nonempty compact example in which cancellation of copies fails. -/
theorem cancellation_counterexample : Nonempty (T 2) ∧
    ClopenEquiv (Γ 2) (T 2) 3 2 ∧ ClopenEquiv (Γ 2) (T 2) 4 2 ∧
    ¬ Packs (Γ 2) (T 2) 2 1 :=
  ⟨array_nonempty 2,array_upper 2,(array_upper 2).above (by decide) le_rfl,
    no_array_packing (k := 1) (by decide)⟩

/-- §8.3. A Borel matching on the rooted space cannot always take one step. -/
theorem no_neighbor (hn : 2 ≤ n) (f : X n → X n)
    (hf : Measurable f) (hi : Involutive f) (free : ∀ x, f x ≠ x)
    (one : ∀ x, ∃ c, turn c x = f x) : False := by
  let : NeZero n := ⟨by omega⟩
  exact Barrier.no_one_step hn (fun x => (star x).inc) (fun x => (star x).out)
    turn invol (fun c => (continuous_turn c).measurable)
    (fun _ _ e => Finset.mem_union.mpr (active.mp e)) head measurable_head realize f hf hi free one

/-- The exclusion restricts along the invariant embedding of rooted types. -/
theorem no_array_neighbor (hn : 2 ≤ n) (f : T n → T n)
    (hf : Measurable f) (hi : Involutive f) (free : ∀ x, f x ≠ x)
    (one : ∀ x, ∃ c : Palette n, generator c • x = f x) : False := by
  let : NeZero n := ⟨by omega⟩
  let : Nonempty (X n) := inferInstance
  have emb := (phi_continuous.isClosedEmbedding (phi_injective (n := n))).measurableEmbedding
  let g := emb.invFun ∘ f ∘ phi
  have hg : Measurable g := emb.measurable_invFun.comp (hf.comp phi_continuous.measurable)
  have ht (x : X n) : ∃ c, turn c x = g x ∧ phi (g x) = f (phi x) := by
    obtain ⟨c,hc⟩ := one (phi x)
    rw [← phi_turn] at hc
    have e : g x = turn c x := by
      unfold g
      rw [comp_apply, comp_apply,← hc]
      exact emb.leftInverse_invFun _
    exact ⟨c,e.symm,by rw [e,hc]⟩
  have he x := (ht x).choose_spec.2
  refine no_neighbor hn g hg ?_ ?_ (fun x => ⟨_,(ht x).choose_spec.1⟩)
  · intro x
    apply phi_injective
    rw [he,he,hi]
  · intro x h
    exact free (phi x) ((he x).symm.trans (congrArg phi h))

end Paper7.TreeGame
