import Paper8.FiberModels
import Paper8.FiberSelect
import Mathlib.Topology.Metrizable.Urysohn

/-! §8.4. Direct proof of the required clopen comparison implication.
Retaining the chosen original edge in the three-to-two selection lets
the labeled targets be arbitrary subsets of the space. -/

open Set TopologicalSpace
namespace Paper8.Fiber
open Selection

variable {H Z L : Type} [Group H] [MetricSpace Z] [MulAction H Z]
    {B : L → Set Z} {n m : ℕ}

theorem Pack.triple (h : Pack H B (3*n) (2*m)) :
    ∃ p : Triple H Z (Fin n) (L × Fin m),
      ∀ i x, (p.step i x).1 • x ∈ B (p.step i x).2.1.1 := by
  classical
  obtain ⟨I,fi,U,a,g,b,c,op,cov,dis,into,sep⟩ := h
  let e : Fin n × Port ≃ Fin (3*n) := Fintype.equivOfCardEq (by simp [Port,Nat.mul_comm])
  let r : Fin (2*m) ≃ Fin m × Bool := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  choose j src mem using fun i x => cov (e i) x
  have lc (i) : IsLocallyConstant (j i) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(op (j i x)).2.mem_nhds (mem i x)] with y hy
    exact dis _ _ y ((src i y).trans (src i x).symm) (mem i y) hy
  let l (t : I) := (g t, (b t, (r (c t)).1), (r (c t)).2)
  refine ⟨⟨fun i x => l (j i x),fun i => (lc i).comp l,?_⟩,fun _ _ => into _ _ (mem _ _)⟩
  intro i k x y lab eq
  have hc : c (j i x) = c (j k y) :=
    r.injective (Prod.ext (congrArg (fun z => z.1.2) lab) (congrArg (fun z : (L × Fin m) × Bool => z.2) lab))
  have hj := sep _ _ x y (congrArg (fun z => z.1.1) lab) hc (mem i x) (mem k y) eq
  change g (j i x) • x = g (j k y) • y at eq
  rw [hj] at eq
  exact ⟨e.injective ((src i x).symm.trans ((congrArg a hj).trans (src k y))),
    smul_left_cancel _ eq⟩

theorem pack_of_steps [CompactSpace Z] (q : Packing H Z (Fin n) (L × Fin m))
    (hit : ∀ i x, (q.step i x).1 • x ∈ B (q.step i x).2.1) : Pack H B n m := by
  classical
  let T := ⋃ i, range (q.step i)
  let : Fintype T := (finite_iUnion fun i => (q.lc i).range_finite).fintype
  let U (j : Fin n × T) := {x | q.step j.1 x = j.2.val}
  refine ⟨Fin n × T,inferInstance,U,Prod.fst,fun j => j.2.val.1,
    fun j => j.2.val.2.1,fun j => j.2.val.2.2,
    fun j => (q.lc _).isClopen_fiber _,?_,?_,?_,?_⟩
  · intro i x
    exact ⟨(i,⟨_,mem_iUnion.mpr ⟨i,mem_range_self x⟩⟩),rfl,rfl⟩
  · intro i j x eq hi hj
    change q.step i.1 x = i.2.val at hi
    change q.step j.1 x = j.2.val at hj
    rw [eq] at hi
    exact Prod.ext eq (Subtype.ext (hi.symm.trans hj))
  · intro j x hx
    have h := hit j.1 x
    rw [show q.step j.1 x = j.2.val from hx] at h
    exact h
  · intro i j x y eq₁ eq₂ hi hj eq
    change q.step i.1 x = i.2.val at hi
    change q.step j.1 y = j.2.val at hj
    have h := q.inj i.1 j.1 x y (by rw [hi,hj]; exact Prod.ext eq₁ eq₂)
      (by rw [hi,hj]; exact eq)
    rw [h.1,h.2] at hi
    exact Prod.ext h.1 (Subtype.ext (hi.symm.trans hj))

/-- The §8.4 statement from [LMW26] in the precise form used in this
paper, obtained directly by a clopen matching. -/
theorem clopen_comparison (H : Type) [Group H] : LMWClopen H := by
  intro Z met compact zero act cont ha L fl B _ n m h
  obtain ⟨p,hp⟩ := h.triple
  let : MetricSpace (Fin n) := metrizableSpaceMetric (Fin n)
  obtain ⟨q,hq⟩ := Triple.select p ha
  apply pack_of_steps q
  intro i x
  obtain ⟨t,ht⟩ := hq i x
  rw [ht]
  exact hp (i,t) x

end Paper8.Fiber
