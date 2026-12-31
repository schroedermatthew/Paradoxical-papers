import Paper9.TowerGood
import Paper9.CutDefs

/-! §7.2. Pull back the good classes after routing one base
of each bad old class to a distinct slot. -/
open Set Filter Topology MeasureTheory
namespace Paper9.Tower
open Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    {R T : X → X → Prop} {A B C D : Set X}

variable {G : Type} [Group G] [MulAction G X] [ContinuousConstSMul G X]

lemma pull_local (ht : GTower G T) (b : BaseMap G R) : GTower G (b.pull T) := by
  let t := ht.tower
  have eq : Equivalence (b.pull T) := ⟨fun _ => t.equiv.refl _,fun h => t.equiv.symm h,
    fun u v => t.equiv.trans u v⟩
  refine ⟨⟨eq,t.closed.preimage ((b.cont.comp continuous_fst).prodMk
    (b.cont.comp continuous_snd)),?_,?_⟩,fun _ _ => b.pull_move ht⟩
  · intro x y h
    obtain ⟨g,rfl,ev⟩ := b.pull_move ht h
    exact Absorb.local_move eq (Homeomorph.smul g) ev
  · intro x
    obtain ⟨g,ev⟩ := b.loc x
    obtain ⟨U,h,o,u⟩ := mem_nhds_iff.mp ev
    obtain ⟨V,p,v,z⟩ := t.separated (b.r x)
    refine ⟨_,o.inter (p.preimage b.cont),⟨u,v⟩,?_⟩
    intro a ha d hd r
    have e := z _ ha.2 _ hd.2 r
    rw [show b.r a = g • a from h ha.1,show b.r d = g • d from h hd.1] at e
    exact (MulAction.injective g) e

variable {P : Set X}

lemma reseat (ht : GTower G T) (le : R ≤ T) (b : BaseMap G R)
    (d : IsClopen D) (s : Stable T D) (sub : P ⊆ D)
    (p : Cut.Packing G Dᶜ P (Fin 1) (Fin 1)) :
    ∃ S, GTower G S ∧ R ≤ S ∧ (∀ ⦃x y⦄, x ∈ D → T x y → S x y) ∧
      ∀ x ∈ Dᶜ, b.r x = x → S x ((p.step 0 x).1 • x) := by
  classical
  let a (x : X) := if x ∈ D then x else (p.step 0 (b.r x)).1 • b.r x
  have fixed (x) (hx : x ∈ D) : a x = x := ite_eq_left hx
  have all (x) : a x ∈ D := by
    by_cases h : x ∈ D
    · rwa [fixed _ h]
    rw [show a x = _ from ite_eq_right h]
    exact sub (p.into 0 _ (mt (s (le _ _ (b.move x))).mpr h))
  have loc (x) : ∃ g : G, ∀ᶠ z in 𝓝 x, a z = g • z := by
    by_cases hx : x ∈ D
    · refine ⟨1,?_⟩
      filter_upwards [d.isOpen.mem_nhds hx] with z hz using
        (fixed _ hz).trans (one_smul _ _).symm
    obtain ⟨g,hg⟩ := b.loc x
    refine ⟨(p.step 0 (b.r x)).1 * g,?_⟩
    filter_upwards [d.isClosed.isOpen_compl.mem_nhds hx,hg,
      b.cont.continuousAt.eventually ((p.lc 0).eventually_eq (b.r x))] with z hz gz pz
    unfold a
    rw [ite_eq_right (show z ∉ D from hz),pz,gz,mul_smul]
  have ca : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨g,hg⟩ := loc x
    exact (continuous_const_smul g).continuousAt.congr_of_eventuallyEq hg
  let k : BaseMap G (fun x y => a x = a y) :=
    ⟨a,ca,fun x => (fixed _ (all x)).symm,fun _ _ h => h,loc⟩
  refine ⟨k.pull T,pull_local ht k,?_,?_,?_⟩
  · intro x y r
    change T (a x) (a y)
    have h := le _ _ r
    by_cases m : x ∈ D
    · rwa [fixed _ m,fixed _ ((s h).mp m)]
    simp only [a,ite_eq_right m,ite_eq_right (mt (s h).mpr m),b.same r]
    exact ht.tower.equiv.refl _
  · intro x y hx h
    change T (a x) (a y)
    rwa [fixed _ hx,fixed _ ((s h).mp hx)]
  intro x hx e
  change T (a x) (a _)
  rw [fixed _ (sub (p.into 0 _ hx))]
  simp only [a,ite_eq_right (show x ∉ D from hx),e]
  exact ht.tower.equiv.refl _

end Paper9.Tower
