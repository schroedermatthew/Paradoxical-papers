import Paper9.OrbitGApprox
import Paper9.TowerDefs

/-! Full inverse images of quotient towers. We use a projection
with the finite-orbit fibers and the indicated action of D/N. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.OrbitG
open Tower

variable {G X Q Y : Type} [Group G] [Group Q] [MetricSpace X] [MetricSpace Y]
  [MulAction G X] [MulAction Q Y] {D N : Subgroup G} {R : Y → Y → Prop}


structure Projection (D N : Subgroup G) (X Q Y : Type) [MetricSpace X] [Group Q] [MetricSpace Y]
    [MulAction G X] [MulAction Q Y] where
  π : X → Y
  cont : Continuous π
  fiber : ∀ x y, π x = π y ↔ Orb N x y
  q : G → Q
  onto : ∀ a, ∃ g ∈ D, q g = a
  action : ∀ g ∈ D, ∀ x, π (g • x) = q g • π x

theorem uniform_moves [CompactSpace Y] [ContinuousConstSMul Q Y] (h : GTower Q R) :
    ∃ J : Finset Q, ∀ x y, R x y → ∃ g ∈ J, g • x = y := by
  classical
  let K := {p : Y × Y | R p.1 p.2}
  choose g e near using fun p : K => h.local_move p.2
  choose V o yv sep using h.tower.separated
  choose U sub uo xu using fun p : K => mem_nhds_iff.mp (near p)
  let W (p : K) := (U p ∩ (fun x => g p • x) ⁻¹' V p.val.2) ×ˢ V p.val.2
  have open' (p) : IsOpen (W p) :=
    ((uo p).inter ((o _).preimage (continuous_const_smul _))).prod (o _)
  have cov : K ⊆ ⋃ p, W p := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,⟨xu _,show g ⟨p,hp⟩ • p.1 ∈ V p.2 from
      (e ⟨p,hp⟩).symm ▸ yv p.2⟩,yv _⟩
  obtain ⟨L,hL⟩ := h.tower.closed.isCompact.elim_finite_subcover W open' cov
  refine ⟨L.image g,?_⟩
  intro x y r
  obtain ⟨p,hp,⟨hx,hv⟩,hy⟩ := mem_iUnion₂.mp (hL (show (x,y) ∈ K from r))
  exact ⟨g p,Finset.mem_image_of_mem _ hp,sep _ _ hv _ hy
    (h.tower.equiv.trans (h.tower.equiv.symm (sub p hx)) r)⟩

namespace Projection
variable (P : Projection D N X Q Y)

def lift (P : Projection D N X Q Y) (R : Y → Y → Prop) (x y : X) := R (P.π x) (P.π y)

theorem covers (e : Equivalence R) (x y) (h : Orb N x y) : P.lift R x y := by
  unfold lift; rw [(P.fiber x y).mpr h]; exact e.refl _

theorem adjust {x y} {g} (hg : g ∈ D) (e : P.q g • P.π x = P.π y) :
    ∃ u ∈ N, (u * g) • x = y := by
  obtain ⟨u,hu,r⟩ := (P.fiber (g • x) y).mp ((P.action _ hg _).trans e)
  exact ⟨u,hu,(mul_smul _ _ _).trans r⟩

theorem control [CompactSpace Y] [ContinuousConstSMul Q Y]
    (fin : (N : Set G).Finite) (le : N ≤ D) (h : GTower Q R) : Control D N (P.lift R) := by
  classical
  let e := h.tower.equiv
  refine ⟨⟨fun _ => e.refl _,fun r => e.symm r,fun a b => e.trans a b⟩,
    h.tower.closed.preimage ((P.cont.comp continuous_fst).prodMk (P.cont.comp continuous_snd)),
    ?_,?_,?_,?_⟩
  · obtain ⟨J,gj⟩ := uniform_moves h
    choose k hk qk using P.onto
    let L := image2 (fun u : G => fun a : Q => u * k a) (N : Set G) J
    have lf : L.Finite := fin.image2 _ (Finset.finite_toSet _)
    refine ⟨lf.toFinset,?_,?_⟩
    · intro g hg
      obtain ⟨u,hu,a,_,rfl⟩ := lf.mem_toFinset.mp hg
      exact D.mul_mem (le hu) (hk a)
    · intro x y r
      obtain ⟨a,ha,eq⟩ := gj _ _ r
      obtain ⟨u,hu,w⟩ := P.adjust (x := x) (y := y) (hk a) (by rwa [qk])
      exact ⟨_,lf.mem_toFinset.mpr ⟨u,hu,a,ha,rfl⟩,w⟩
  · intro x y r
    obtain ⟨a,eq,near⟩ := h.local_move r
    obtain ⟨g,hg,rfl⟩ := P.onto a
    obtain ⟨u,hu,w⟩ := P.adjust hg eq
    refine ⟨_,D.mul_mem (le hu) hg,w,?_⟩
    filter_upwards [P.cont.continuousAt.eventually near] with z hz
    unfold lift
    rw [mul_smul,← (P.fiber _ _).mpr (show Orb N (g • z) (u • g • z) from ⟨u,hu,rfl⟩),
      P.action _ hg]
    exact hz
  · intro x
    obtain ⟨V,o,hv,sep⟩ := h.tower.separated (P.π x)
    exact ⟨_,P.cont.continuousAt (o.mem_nhds hv),
      fun z hz w hw r => (P.fiber z w).mp (sep _ hz _ hw r)⟩
  · intro u hu x _
    exact Eventually.of_forall fun z => P.covers e _ _ ⟨u,hu,rfl⟩

end Projection
end Paper9.OrbitG
