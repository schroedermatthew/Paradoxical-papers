import Paper5.AllPeriods
import Paper5.UniformFlow

/-! # A single graph for all the initial flows (§14.1)

Choose the finite set of motions before choosing a period.
The same expanding graph then works in every row of Paper 6.
-/
namespace Paper5.Reduction
open Paper1

variable {G : Type} [Group G] [Countable G]

local instance {Z : Type} [TopologicalSpace Z] [MulAction G Z]
    [ContinuousConstSMul G Z] (H : Subgroup G) : ContinuousConstSMul H Z :=
  ⟨fun g => continuous_const_smul g.val⟩

/-- For every positive k one obtains a free Cantor model of period k
and an equivariant flow with slack on one fixed graph. -/
theorem common_graph (hg : ¬IsAmenable G) (hn : NoFree G) :
    ∃ S : Finset G, Ambient S ∧ ∀ k : ℕ, 0 < k →
      ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : IsCantor Z)
        (_ : MulAction G Z) (_ : ContinuousConstSMul G Z),
        IsFreeAction G Z ∧ period G Z = k ∧
          ∃ (M : ℤ) (p : C(Z,FlowSpace S (k : ℤ) M)), Initial S k M p := by
  obtain ⟨T,_,_,_,_,_,_,_,_,_,_,models⟩ :=
    Arrows.build_supported hg (fun k d => d = k) (fun _ => rfl)
  obtain ⟨S,a,inc⟩ := ambient hg hn T
  refine ⟨S,a,fun k hk => ?_⟩
  obtain ⟨Z,t,c,_,_,b,u,hf,hp,_,eq,_⟩ := models k hk
  refine ⟨Z,t,c,b,u,hf,hp,initial_fixed a (eq _ ?_)⟩
  intro g hmem
  by_cases e : g = 1
  · exact e.symm ▸ (Subgroup.closure (S : Set G)).one_mem
  exact Subgroup.subset_closure (inc _ hmem e)

end Paper5.Reduction
