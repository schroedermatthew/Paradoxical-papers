import Paper8.FiberAnchor
import Paper8.FiberWeights
import Paper8.FiberFill

/-! §8.4. Conclude the three-to-two argument. Each source takes an
original port, so deleting the copy bit preserves the labeled target. -/

open Set TopologicalSpace Paper8.Tower
namespace Paper8.Fiber.Selection.Triple
variable {H Z I L : Type} [Group H] [MetricSpace Z] [CompactSpace Z]
    [ZeroDimensionalSpace Z] [MulAction H Z] [ContinuousConstSMul H Z]
    [Fintype I] [MetricSpace I] [DiscreteTopology I] (p : Triple H Z I L)

lemma assignment (ha : TopologicallyAmenable H Z) :
    ∃ f : I × Z → Port, IsLocallyConstant f ∧ ∀ x y, ¬p.rival x (f x) y (f y) := by
  classical
  obtain ⟨F,hF⟩ := p.finite_deltas
  obtain ⟨w,hw,pos,one,almost⟩ := ha F (1/8) (by norm_num)
  obtain ⟨S,hs⟩ := finite_capture w hw pos one
  let T := S ∪ F.biUnion (fun g => S.image (g * ·))
  have hu (s) (h : s ∈ S) : s ∈ T := Finset.mem_union_left _ h
  have hv (g) (hg : g ∈ F) (s) (h : s ∈ S) : g*s ∈ T :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_image_of_mem _ h⟩)
  obtain ⟨a,hl,small⟩ := low (hw.comp (show Continuous (Prod.snd : I × Z → Z) from continuous_snd))
    (fun x => pos x.2) (fun x => one x.2) (p.bills_lc T) (p.distinct T)
  apply p.graph.fill (Fintype.card (I × T) + 1) a hl
  intro M hc x hx y e
  let g := p.delta x (a x) y (a y)
  have hg : g ∈ F := hF _ _ _ _
  have diff := almost g hg x.2
  rw [show g • x.2 = y.2 from p.send e] at diff
  have h := high S g (w x.2) (w y.2) (pos x.2) (hs x.2) diff
    (A := p.bills T x (a x)) (B := p.bills T y (a y))
    (fun s h => p.payment T M hc hx e (hu _ h) (hv _ hg s h) rfl)
  exact (not_lt_of_ge h.le) ((add_lt_add (small x) (small y)).trans_eq (by norm_num))

theorem select (ha : TopologicallyAmenable H Z) :
    ∃ q : Packing H Z I L, ∀ a x, ∃ t : Port,
      q.step a x = ((p.step (a,t) x).1,(p.step (a,t) x).2.1) := by
  obtain ⟨f,hl,free⟩ := p.assignment ha
  let label (v : I × Z) := p.data v (f v)
  have lc : IsLocallyConstant label :=
    (vector_lc _ p.fixed).comp₂ hl (fun r k => r k)
  let q (a : I) (x : Z) := ((label (a,x)).1,(label (a,x)).2.1)
  have hq (a) : IsLocallyConstant (q a) :=
    (lc.comp_continuous (continuous_const.prodMk continuous_id)).comp (fun r => (r.1,r.2.1))
  refine ⟨⟨q,hq,?_⟩,fun a x => ⟨f (a,x),rfl⟩⟩
  intro a b x y h eq
  have he : (label (a,x)).2 = (label (b,y)).2 := by
    refine Prod.ext h ?_
    by_contra bad
    exact free (a,x) (b,y) ⟨h,bad,eq⟩
  have ij := p.inj (a,f (a,x)) (b,f (b,y)) x y he eq
  exact ⟨congrArg (Prod.fst : I × Port → I) ij.1,ij.2⟩

end Paper8.Fiber.Selection.Triple
