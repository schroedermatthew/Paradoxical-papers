import Paper9.SweepSettle

/-! Every pair of finite subsets of F is treated once. -/
open Set TopologicalSpace MeasureTheory Filter
open scoped Classical Pointwise Topology
noncomputable section
namespace Paper9.Tower.Sweep
variable {X G : Type} [Group G] [MetricSpace X] [MulAction G X] [MeasurableSpace X]
    {T S D : Finset G} {η : ℝ}

def Settled (T F : Finset G) (η : ℝ) (P : Set X) (x : X) :=
  ∀ S ⊆ F, ∀ D ⊆ F, Shape T S D x → Thin η S D P x

variable [ContinuousConstSMul G X] [BorelSpace X] [ZeroDimensionalSpace X]

theorem run (a : 0 < η) (one : 1 ∈ T) (symm : ∀ t ∈ T, t⁻¹ ∈ T)
    {K : Set X} {F : Finset G} (k : IsCompact K) (reg : ∀ x ∈ K, Regular T F x) :
    ∃ p : State T η X, ∀ x ∈ K, Settled T F η p.P x := by
  have h (L : Finset (Finset G × Finset G)) (sub : L ⊆ F.powerset ×ˢ F.powerset) :
      ∃ p : State T η X, ∀ i ∈ L, ∀ x ∈ K, Shape T i.1 i.2 x → Thin η i.1 i.2 p.P x := by
    induction L using Finset.induction_on with
    | empty => exact ⟨start T η X,by simp⟩
    | @insert i L _ ih =>
      obtain ⟨p,b⟩ := ih (fun _ h => sub (Finset.mem_insert_of_mem h))
      have s := Finset.mem_powerset.mp (Finset.mem_product.mp
        (sub (Finset.mem_insert_self i L))).1
      obtain ⟨q,c,d⟩ := settle a one symm s i.2 k reg p
      refine ⟨q,fun j hj x hx l => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|m
      · exact d _ hx l
      exact (b _ m _ hx l).mono a c
  obtain ⟨p,b⟩ := h _ (Finset.Subset.refl _)
  exact ⟨p,fun x hx S s D d => b (S,D) (Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr s,Finset.mem_powerset.mpr d⟩) x hx⟩
end Paper9.Tower.Sweep
