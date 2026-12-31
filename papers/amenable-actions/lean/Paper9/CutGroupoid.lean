import Paper9.CutCheap
import Paper9.CutBoard

/-! §3.2. Theorem B(b) in full bisection coordinates. Unit spaces may
already include the finite set of sheets. The weights need only be
approximately invariant on the finitely many differences in the packing. -/
open Set TopologicalSpace Paper8.Fiber.Selection
open scoped Classical
noncomputable section
namespace Paper9.Cut.Atlas
variable {G X D I L : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X] [ContinuousConstSMul G X]
    {E : Atlas G X D}

theorem choose [TopologicalSpace I] [DiscreteTopology I] [Fintype I]
    (h : E.Reiter) (p : Triple G X I L) :
    ∃ f : I × X → Port, IsLocallyConstant f ∧ ∀ x y, ¬p.rival x (f x) y (f y) := by
  obtain ⟨F,m⟩ := p.finite_deltas
  obtain ⟨T,w,c,b,l,q⟩ := h F (1/8) (by norm_num)
  obtain ⟨f,j,cost⟩ := cheap (w := fun x : I × X => w x.2)
    (fun s => (c s).comp continuous_snd) (fun x => l x.2) (E.charge_lc p T)
  apply p.graph.fill (Fintype.card (I × T) + 1) f j
  intro M hc x hx y e
  have est := q _ (m x (f x) y (f y)) x.2
  rw [p.send e] at est
  obtain ⟨s,t,link,left,right⟩ := overlap (w x.2) (w y.2)
    (fun s t => E.arrow (s.val⁻¹ • x.2) (p.delta x (f x) y (f y) * s.val) =
      E.arrow (s.val⁻¹ • x.2) t.val) _ _ (b y.2) (l x.2) est (cost x) (cost y)
  exact (E.pay p T M hc hx e s t link).elim left right

theorem test (h : E.Reiter) : ThreeTwo G X := by
  intro A B ha _ a b fit
  let u : Fin a × Port ≃ Fin (3*a) := Fintype.equivOfCardEq (by simp [Port,Nat.mul_comm])
  let v : Fin (2*b) ≃ Fin b × Bool := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let p := fit.some.relabel u.toEmbedding v.toEmbedding
  obtain ⟨f,hl,hf⟩ := choose h (padded p ha)
  let z (i : Fin a) (x : X) := (i,f (i,x))
  have lc (i) : IsLocallyConstant (z i) :=
    (hl.comp_continuous (continuous_const.prodMk continuous_id)).comp (fun k => (i,k))
  refine ⟨⟨fun i x => ((p.step (z i x) x).1,(p.step (z i x) x).2.1),?_,
    fun _ _ hx => p.into _ _ hx,?_⟩⟩
  · exact fun i => (branch (lc i) p.lc).comp fun r => (r.1,r.2.1)
  intro i j x y hx hy lab eq
  have same : (p.step (z i x) x).2.2 = (p.step (z j y) y).2.2 := by
    by_contra bad
    apply hf (i,x) (j,y)
    simp only [Triple.rival,Triple.data,padded,hx,hy,ite_true]
    exact ⟨congrArg Sum.inl lab,bad,eq⟩
  obtain ⟨r,t⟩ := p.inj _ _ x y hx hy (Prod.ext lab same) eq
  exact ⟨congrArg (fun k : Fin a × Port => k.1) r,t⟩

end Paper9.Cut.Atlas

namespace Paper9
open Cut
theorem theoremBb {G X D : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X] [ContinuousConstSMul G X]
    {E : Atlas G X D} (h : E.Reiter) : Unperforated G X :=
  proposition3 (Atlas.test h)
end Paper9
