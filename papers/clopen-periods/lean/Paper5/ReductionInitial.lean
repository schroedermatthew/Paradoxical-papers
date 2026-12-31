import Paper5.ReductionCrossing
import Paper5.ReductionFlow
import Paper5.ColorRoute

/-! # The initial conditions for §14

A free period model supplied by Theorem B gives the first flow, on
a generating set chosen to include every motion in the equation.
At this first stage the forbidden set is empty, the flow has slack,
and every component has one end. We verify the hypotheses of the
repair lemma, including the crossing condition.
-/

namespace Paper5.Reduction
open Cayley Classical

variable {G Z : Type} [Group G] [TopologicalSpace Z] [MulAction G Z]
  [ContinuousConstSMul G Z] {S : Finset G} {k : ℕ} {M : ℤ}

structure Initial (S : Finset G) (k : ℕ) (M : ℤ) (p : C(Z,FlowSpace S (k : ℤ) M)) : Prop where
  graph : Ambient S
  room : (k : ℤ) < M
  eqv : ∀ (g : G) z, p (g • z) = g • p z
  slack : ∀ z x s, |((p z).val x s).val| < M

theorem initial [CompactSpace Z] (hg : ¬Paper1.IsAmenable G) (hn : NoFree G)
    (hp : period G Z = k) :
    ∃ (S : Finset G) (M : ℤ) (p : C(Z,FlowSpace S (k : ℤ) M)), Initial S k M p := by
  obtain ⟨T,hT⟩ := represent ((period_dvd_iff G Z (k : ℤ)).mp (by rw [hp]))
  obtain ⟨U,hu,h⟩ := ambient hg hn T
  obtain ⟨u,sk,eq⟩ := hT U hu.symm h
  have t (z) : ∑ s ∈ U, u s z = (k : ℤ) := by simpa using eq z
  obtain ⟨C,hc,p,he,hl⟩ := flow_map hu.symm u sk t
  exact ⟨U,C,p,hu,hc,he,hl⟩

def value (p : C(Z,FlowSpace S (k : ℤ) M)) (z : Z) (x s : G) := ((p z).val x s).val

variable {p : C(Z,FlowSpace S (k : ℤ) M)}

omit [MulAction G Z] [ContinuousConstSMul G Z] in
theorem continuous_value (p : C(Z,FlowSpace S (k : ℤ) M)) : Continuous (value p) :=
  continuous_pi fun x => continuous_pi fun s =>
    continuous_subtypeVal.comp ((continuous_apply s).comp
      ((FlowSpace.continuous_at_vertex x).comp p.continuous))

omit [ContinuousConstSMul G Z] in
theorem Initial.repair_inputs (i : Initial S k M p) :
    ∃ l : ℝ, (k : ℝ) < l ∧ l < M ∧ Good S (M : ℝ) l ∅ ∧
      ∀ z, Valid S M (value p z) ∧ Crosses S M ∅ (value p z) ∧
        Balanced S (k : ℤ) ∅ (value p z) ∅ ∧ ∀ x, divAt S (value p z) x = (k : ℤ) := by
  have h : (k : ℝ) < M := by exact_mod_cast i.room
  obtain ⟨l,hl,hl'⟩ := exists_between h
  refine ⟨l,hl,hl',?_,fun z => ?_⟩
  · intro U _
    have a : edges S U ∅ = 0 := by simp [edges,arcs]
    rw [spareBoundary,a,mul_zero,sub_zero]
    exact mul_le_mul hl'.le (i.graph.boundary_ge U) (by positivity)
      ((Nat.cast_nonneg k).trans h.le)
  have ok (x) : divAt S (value p z) x = (k : ℤ) := (p z).property.2.2 x
  exact ⟨fun x s hs => ⟨(i.slack z x s).le,(p z).property.2.1 x s hs⟩,
    i.graph.crosses (fun x s _ => (le_abs_self _).trans_lt (i.slack z x s)),
    ⟨fun x hx => (hx (by rw [defect,ok,sub_self])).elim,fun _ => by simp⟩,ok⟩

end Paper5.Reduction
