import Paper9.TowerMeasures

/-! §7.2. Local frames for finite classes, preserving clopen tests.
The rows are indexed by the points of a reference class. -/
open Set Filter Topology MeasureTheory
namespace Paper9.Tower
open Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    {R T : X → X → Prop} {A B C D : Set X}

def Stable (T : X → X → Prop) (D : Set X) :=
  ∀ ⦃x y⦄, T x y → (x ∈ D ↔ y ∈ D)

noncomputable def qty (T : X → X → Prop) (x : X) (A : Set X) :=
  (fiber T x ∩ A).ncard

omit [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X] in
lemma Stable.sat (eq : Equivalence T) (A : Set X) : Stable T (Absorb.sat T A) :=
  fun _ _ r => ⟨fun ⟨z,a,b⟩ => ⟨z,a,eq.trans (eq.symm r) b⟩,
    fun ⟨z,a,b⟩ => ⟨z,a,eq.trans r b⟩⟩

omit [CompactSpace X] [TotallyDisconnectedSpace X] in
lemma near_mem (h : IsClopen A) (x : X) : ∀ᶠ z in 𝓝 x, z ∈ A ↔ x ∈ A := by
  by_cases e : x ∈ A
  · filter_upwards [h.isOpen.mem_nhds e] with z hz using iff_of_true hz e
  · filter_upwards [h.isClosed.isOpen_compl.mem_nhds e] with z hz using iff_of_false hz e

omit [CompactSpace X] [TotallyDisconnectedSpace X] in
lemma clopen_of_near (e : ∀ x, ∀ᶠ z in 𝓝 x, z ∈ A ↔ x ∈ A) : IsClopen A := by
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_),
    isOpen_iff_mem_nhds.mpr fun x hx => ?_⟩
  · exact (e x).mono fun _ a => mt a.mp hx
  · exact (e x).mono fun _ a => a.mpr hx

structure Frame (T : X → X → Prop) (x : X) where
  h : X → X ≃ₜ X
  U : Set X
  cl : IsClopen U
  mem : x ∈ U
  sep : ∀ a ∈ U, ∀ b ∈ U, T a b → a = b
  mv : ∀ i ∈ fiber T x, ∀ z, T z (h i z)
  coords : ∀ z ∈ U, BijOn (fun i => h i z) (fiber T x) (fiber T z)

def Frame.respects {x : X} (w : Frame T x) (A : Set X) :=
  ∀ z ∈ w.U, ∀ i ∈ fiber T x, w.h i z ∈ A ↔ i ∈ A

lemma frames (t : AFTower T) (x : X) (a : IsClopen A) (b : IsClopen B) (c : IsClopen C) :
    ∃ w : Frame T x, w.respects A ∧ w.respects B ∧ w.respects C := by
  classical
  have moves (y : X) : ∃ h : X ≃ₜ X, y ∈ fiber T x → h x = y ∧ ∀ z, T z (h z) := by
    by_cases e : y ∈ fiber T x
    · obtain ⟨h,eq,m⟩ := t.moves _ _ e
      exact ⟨h,fun _ => ⟨eq,m⟩⟩
    exact ⟨Homeomorph.refl _,fun a => (e a).elim⟩
  choose h m using moves
  have on (D) (d : IsClopen D) :
      ∀ᶠ z in 𝓝 x, ∀ i ∈ fiber T x, h i z ∈ D ↔ i ∈ D := by
    apply (fin t x).eventually_all.mpr
    intro i hi
    have l := (h i).continuous.continuousAt.eventually (near_mem d (h i x))
    simpa only [(m i hi).1] using l
  have inj : ∀ᶠ z in 𝓝 x, InjOn (fun i => h i z) (fiber T x) := by
    have q : ∀ᶠ z in 𝓝 x, ∀ i ∈ fiber T x, ∀ j ∈ fiber T x, h i z = h j z → i = j := by
      apply (fin t x).eventually_all.mpr
      intro i hi
      apply (fin t x).eventually_all.mpr
      intro j hj
      by_cases e : i = j
      · exact Eventually.of_forall (fun _ _ => e)
      have n : h i x ≠ h j x := by rwa [(m i hi).1,(m j hj).1]
      filter_upwards [(isClosed_eq (h i).continuous (h j).continuous).isOpen_compl.mem_nhds n]
        with z hz using fun a => (hz a).elim
    exact q.mono fun _ hz _ i _ j => hz _ i _ j
  have sur : ∀ᶠ z in 𝓝 x, ∀ w, T z w → ∃ i ∈ fiber T x, h i z = w := by
    apply all_charts t
    intro g hg
    have ev := stable_eq t (h (g x)).continuous g.continuous
      (fun z => t.equiv.trans (t.equiv.symm ((m _ (hg x)).2 z)) (hg z)) (m _ (hg x)).1
    exact ev.mono fun _ p => ⟨_,hg x,p⟩
  obtain ⟨V,o,v,sep⟩ := t.separated x
  obtain ⟨U,⟨cu,u⟩,sub⟩ := (nhds_basis_isClopen x).mem_iff.mp
    (show ∀ᶠ z in 𝓝 x, z ∈ V ∧ _ from (eventually_mem_set.mpr (o.mem_nhds v)).and
      (inj.and (sur.and ((on A a).and ((on B b).and (on C c))))))
  refine ⟨⟨h,U,cu,u,fun _ e _ f => sep _ (sub e).1 _ (sub f).1,
    fun i hi => (m i hi).2,fun z hz => ⟨fun i hi => (m i hi).2 z,
      (sub hz).2.1,(sub hz).2.2.1⟩⟩,fun _ e => (sub e).2.2.2.1,
      fun _ e => (sub e).2.2.2.2.1,fun _ e => (sub e).2.2.2.2.2⟩

lemma near_qty (t : AFTower T) (x : X) (a : IsClopen A) :
    ∀ᶠ z in 𝓝 x, qty T z A = qty T x A := by
  obtain ⟨w,d,_⟩ := frames t x a a a
  filter_upwards [w.cl.isOpen.mem_nhds w.mem] with z hz
  have q := w.coords z hz
  apply Eq.symm
  apply Set.BijOn.ncard_eq (f := fun i => w.h i z)
  refine ⟨fun i hi => ⟨q.1 hi.1,(d z hz i hi.1).mpr hi.2⟩,q.2.1.mono inter_subset_left,?_⟩
  rintro _ ⟨r,m⟩
  obtain ⟨i,hi,rfl⟩ := q.2.2 r
  exact ⟨_,⟨hi,(d _ hz i hi).mp m⟩,rfl⟩

end Paper9.Tower
