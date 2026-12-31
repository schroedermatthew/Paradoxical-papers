import Paper9.TowerDefs
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! §7.1. Pull back a later tower along the map to the old bases.
The local formula for a move is the old descent, the new move,
and the inverse of the old descent on the target side. -/

open Set Filter Topology
namespace Paper9.Tower
open Absorb
variable {X G : Type} [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    [Group G] [MulAction G X] [ContinuousConstSMul G X] {R T : X → X → Prop}

structure BaseMap (G : Type) [Group G] [MulAction G X] (R : X → X → Prop) where
  r : X → X
  cont : Continuous r
  move : ∀ x, R x (r x)
  same : ∀ ⦃x y⦄, R x y → r x = r y
  loc : ∀ x, ∃ g : G, ∀ᶠ z in 𝓝 x, r z = g • z

lemma base_map [Nonempty X] (hr : GTower G R) : Nonempty (BaseMap G R) := by
  have t := hr.tower
  have v (x) : ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, R a b → a = b := by
    obtain ⟨U,o,h,s⟩ := t.separated x
    obtain ⟨V,c,hv,sub⟩ := exists_isClopen_mem_of_isOpen o h
    exact ⟨V,c,hv,fun _ p _ q => s _ (sub p) _ (sub q)⟩
  choose V c h s using v
  have stable (i x y) (r : R x y) : x ∈ sat R (V i) ↔ y ∈ sat R (V i) :=
    ⟨fun ⟨z,a,b⟩ => ⟨z,a,t.equiv.trans (t.equiv.symm r) b⟩,
      fun ⟨z,a,b⟩ => ⟨z,a,t.equiv.trans r b⟩⟩
  obtain ⟨k,hk,eq,ev⟩ := choose_cover (fun i => sat R (V i)) (fun i => sat_clopen t (c i))
    stable (fun x => ⟨x,x,h x,t.equiv.refl x⟩)
  choose r hv m using hk
  have same (x y) (a : R x y) : r x = r y :=
    s (k y) _ ((eq x y a) ▸ hv x) _ (hv y)
      (t.equiv.trans (t.equiv.symm (m x)) (t.equiv.trans a (m y)))
  have loc (x) : ∃ g : G, ∀ᶠ z in 𝓝 x, r z = g • z := by
    obtain ⟨g,hg,near⟩ := hr.local_move (m x)
    have u : g • x ∈ V (k x) := hg.symm ▸ hv x
    refine ⟨g,?_⟩
    filter_upwards [ev x,near,(continuous_const_smul g).continuousAt
      ((c _).isOpen.mem_nhds u)] with z a b d
    exact s (k x) _ (a ▸ hv z) _ d (t.equiv.trans (t.equiv.symm (m z)) b)
  refine ⟨r,continuous_iff_continuousAt.mpr ?_,m,fun x y => same x y,loc⟩
  intro x
  obtain ⟨g,hg⟩ := loc x
  exact (continuous_const_smul g).continuousAt.congr_of_eventuallyEq hg

namespace BaseMap
variable (b : BaseMap G R)

omit [TotallyDisconnectedSpace X] [ContinuousConstSMul G X] in
lemma bound : ∃ P : Finset G, ∀ x, ∃ p ∈ P, b.r x = p • x := by
  classical
  choose g hg using b.loc
  choose U hsub o m using fun x => mem_nhds_iff.mp (hg x)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U o
    (fun x _ => mem_iUnion.mpr ⟨x,m x⟩)
  refine ⟨s.image g,fun x => ?_⟩
  obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨_,Finset.mem_image.mpr ⟨z,hz,rfl⟩,hsub z hx⟩

def pull (T : X → X → Prop) (x y : X) := T (b.r x) (b.r y)

omit [CompactSpace X] [TotallyDisconnectedSpace X] in
lemma pull_move (ht : GTower G T) {x y} (p : b.pull T x y) :
    ∃ g : G, g • x = y ∧ ∀ᶠ z in 𝓝 x, b.pull T z (g • z) := by
  obtain ⟨a,ha⟩ := b.loc x
  obtain ⟨c,hc⟩ := b.loc y
  obtain ⟨d,hd,ev⟩ := ht.local_move p
  let g := c⁻¹ * (d*a)
  have e : g • x = y := by
    rw [show g = _ from rfl,mul_smul,mul_smul,← ha.self_of_nhds,hd,hc.self_of_nhds,
      inv_smul_smul]
  have near : ∀ᶠ z in 𝓝 (g • x), b.r z = c • z := by rwa [e]
  have back : ∀ᶠ z in 𝓝 x, b.r (g • z) = c • g • z :=
    (continuous_const_smul g).continuousAt.eventually near
  refine ⟨g,e,?_⟩
  filter_upwards [ha,b.cont.continuousAt.eventually ev,back] with z az dz cz
  unfold pull
  rw [cz,show g = c⁻¹ * (d*a) from rfl,mul_smul,smul_inv_smul,mul_smul,← az]
  exact dz

lemma pull_tower (hr : GTower G R) (ht : GTower G T) : GTower G (b.pull T) := by
  let t := ht.tower
  have eq : Equivalence (b.pull T) := ⟨fun _ => t.equiv.refl _,fun h => t.equiv.symm h,
    fun u v => t.equiv.trans u v⟩
  refine ⟨⟨eq,t.closed.preimage ((b.cont.comp continuous_fst).prodMk
    (b.cont.comp continuous_snd)),?_,?_⟩,fun _ _ => b.pull_move ht⟩
  · intro x y h
    obtain ⟨g,rfl,ev⟩ := b.pull_move ht h
    exact Absorb.local_move eq (Homeomorph.smul g) ev
  · intro x
    obtain ⟨U,o,u,s⟩ := hr.tower.separated x
    obtain ⟨V,p,v,z⟩ := t.separated (b.r x)
    refine ⟨_,o.inter (p.preimage b.cont),⟨u,v⟩,?_⟩
    intro a ha d hd r
    have e := z _ ha.2 _ hd.2 r
    have m := b.move a
    rw [e] at m
    exact s _ ha.1 _ hd.1 (hr.tower.equiv.trans m (hr.tower.equiv.symm (b.move d)))

end BaseMap
end Paper9.Tower
