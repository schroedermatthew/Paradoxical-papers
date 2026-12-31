import Paper9.TowerColumns

/-! A simultaneous merger sends old source representatives into
slots of surviving classes. It preserves charts and gives exact
formulas for the finite lists of attached classes. -/
open Set MeasureTheory Topology Filter
open scoped Classical
namespace Paper9.Tower
open Absorb
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] {A B D P E : Set X}

namespace Columns
variable (d : Columns G X)

structure Merge (E P : Set X) where
  result : Columns G X
  le : d.T ≤ result.T
  base : result.base = d.base \ E
  parts : X → Finset X
  src : ∀ z ∈ result.base, ∀ x ∈ parts z, x ∈ E
  cap : ∀ z ∈ result.base, (parts z).card ≤ qty d.T z P
  qty_eq : ∀ z ∈ result.base, ∀ D, qty result.T z D =
    qty d.T z D + ∑ x ∈ parts z, qty d.T x D
  slotMap : X → X
  slot : ∀ z ∈ result.base, ∀ x ∈ parts z, z = d.b.r (slotMap x)
  into : MapsTo slotMap E P
  inj : Set.InjOn slotMap E
  cont : Continuous slotMap
  moves : ∀ x ∈ E, result.T x (slotMap x)

lemma count_old [CompactSpace X] (s : Finset X) (h : ∀ x ∈ s, x ∈ d.base)
    (D : Set X) :
    (⋃ x ∈ s, fiber d.T x ∩ D).ncard = ∑ x ∈ s, qty d.T x D := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have a : ∀ x ∈ s, x ∈ d.base := fun x hx => h _ (Finset.mem_insert_of_mem hx)
    have dis : Disjoint (fiber d.T i ∩ D) (⋃ x ∈ s, fiber d.T x ∩ D) := by
      apply Set.disjoint_left.mpr
      rintro z hz h'
      obtain ⟨x,hx,r,_⟩ := mem_iUnion₂.mp h'
      have e : i = x := (show d.b.r i = i from h _ (Finset.mem_insert_self _ _)).symm.trans
        ((d.b.same hz.1).trans ((d.b.same r).symm.trans (show d.b.r x = x from a x hx)))
      exact hi (e.symm ▸ hx)
    rw [Finset.sum_insert hi,Finset.set_biUnion_insert,
      ncard_union_eq dis ((fin d.t.tower _).inter_of_left _)
        (s.finite_toSet.biUnion fun x _ => (fin d.t.tower x).inter_of_left D),ih a]
    rfl

variable [CompactSpace X] [TotallyDisconnectedSpace X] [ContinuousConstSMul G X]
    [Nonempty X]

omit [Nonempty X] in
lemma merge (e : IsClopen E) (sub : E ⊆ d.base) (safe : ∀ z ∈ P, d.b.r z ∉ E)
    (p : Cut.Packing G E P (Fin 1) (Fin 1)) : Nonempty (d.Merge E P) := by
  let f (x : X) := (p.step 0 x).1 • x
  have cf : Continuous f := Cut.move ((p.lc 0).comp Prod.fst)
  have inj : InjOn f E := fun x hx y hy h => (p.inj 0 0 x y hx hy (Subsingleton.elim _ _) h).2
  let r (x : X) := if d.b.r x ∈ E then d.b.r (f (d.b.r x)) else d.b.r x
  have out (x : X) : r x ∈ d.base \ E := by
    unfold r
    split
    · exact ⟨d.root _,safe _ (p.into _ _ ‹_›)⟩
    exact ⟨d.root _,‹_›⟩
  have fixed (z : X) (h : z ∈ d.base \ E) : r z = z := by
    unfold r
    rw [show d.b.r z = z from h.1,ite_eq_right h.2]
  have same (z : X) (h : z ∈ E) : r z = d.b.r (f z) := by
    unfold r
    rw [show d.b.r z = z from sub h,ite_eq_left h]
  have loc (x : X) : ∃ g : G, ∀ᶠ z in 𝓝 x, r z = g • z := by
    obtain ⟨g,hg⟩ := d.b.loc x
    by_cases m : d.b.r x ∈ E
    · obtain ⟨h,hh⟩ := d.b.loc (f (d.b.r x))
      refine ⟨h * ((p.step 0 (d.b.r x)).1 * g),?_⟩
      filter_upwards [d.b.cont.continuousAt (e.isOpen.mem_nhds m),
        d.b.cont.continuousAt.eventually ((p.lc 0).eventually_eq (d.b.r x)),
        (cf.comp d.b.cont).continuousAt.eventually hh,hg] with z a b c k
      unfold r
      simp only [Function.comp_apply] at c
      rw [ite_eq_left (show d.b.r z ∈ E from a),c]
      unfold f
      rw [b,k,mul_smul,mul_smul]
    refine ⟨g,?_⟩
    filter_upwards [d.b.cont.continuousAt (e.isClosed.isOpen_compl.mem_nhds m),hg] with z a b
    exact (ite_eq_right (show d.b.r z ∉ E from a)).trans b
  have cr : Continuous r := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨g,hg⟩ := loc x
    exact (continuous_const_smul g).continuousAt.congr_of_eventuallyEq hg
  let k : BaseMap G (fun x y => r x = r y) :=
    ⟨r,cr,fun x => (fixed _ (out x)).symm,fun _ _ h => h,loc⟩
  let w : Columns G X := ⟨_,pull_local diagonal k,k⟩
  have le : d.T ≤ w.T := by
    intro x y h
    change r x = r y
    simp only [r,d.b.same h]
  have base : w.base = d.base \ E := by
    ext x
    exact ⟨fun h => (show r x = x from h) ▸ out x,fixed _⟩
  let part (z : X) := ((fin w.t.tower z).inter_of_left E).toFinset
  have spec (z x : X) : x ∈ part z ↔ w.T z x ∧ x ∈ E :=
    Set.Finite.mem_toFinset _
  have hit (z) (hz : z ∈ w.base) (x) (hx : x ∈ part z) : z = d.b.r (f x) := by
    obtain ⟨q,h⟩ := (spec _ _).mp hx
    exact (show r z = z from hz).symm.trans ((show r z = r x from q).trans (same _ h))
  refine ⟨w,le,base,part,fun z _ x h => ((spec z x).mp h).2,?_,?_,f,hit,
    fun _ h => p.into 0 _ h,inj,cf,?_⟩
  · intro z hz
    rw [← Set.ncard_coe_finset]
    refine ncard_le_ncard_of_injOn f ?_ (inj.mono (fun x h => ((spec z x).mp h).2))
      ((fin d.t.tower _).inter_of_left _)
    intro x hx
    have root := ((base ▸ hz) : z ∈ d.base \ E).1
    exact ⟨d.same.mpr ((show d.b.r z = z from root).trans (hit _ hz _ hx)),
      p.into 0 _ ((spec z x).mp hx).2⟩
  · intro z hz D
    have u : z ∈ d.base \ E := base ▸ hz
    have ne : z ∉ part z := fun h => u.2 ((spec _ _).mp h).2
    have eq : fiber w.T z ∩ D = ⋃ j ∈ insert z (part z), fiber d.T j ∩ D := by
      ext y
      rw [mem_iUnion₂]
      constructor
      · rintro ⟨h,m⟩
        refine ⟨d.b.r y,?_,d.t.tower.equiv.symm (d.b.move y),m⟩
        by_cases a : d.b.r y ∈ E
        · exact Finset.mem_insert_of_mem ((spec _ _).mpr
            ⟨w.t.tower.equiv.trans h (le _ _ (d.b.move y)),a⟩)
        apply Finset.mem_insert.mpr
        left
        calc
          _ = r y := (ite_eq_right a).symm
          _ = r z := (show r z = r y from h).symm
          _ = z := fixed _ u
      rintro ⟨j,h,r,q⟩
      rcases Finset.mem_insert.mp h with rfl|v
      · exact ⟨le _ _ r,q⟩
      exact ⟨w.t.tower.equiv.trans ((spec _ _).mp v).1 (le _ _ r),q⟩
    have all : ∀ x ∈ insert z (part z), x ∈ d.base := by
      intro x h
      rcases Finset.mem_insert.mp h with rfl|v
      · exact u.1
      exact sub ((spec _ _).mp v).2
    rw [qty,eq,d.count_old _ all,Finset.sum_insert ne]
  intro x hx
  change r x = r (f x)
  rw [same _ hx]
  exact (ite_eq_right (safe _ (p.into 0 _ hx))).symm

end Columns
end Paper9.Tower
