import Paper9.AbsorbStable
import Paper9.AbsorbSelect

/-! §6.1. Extend a finite assignment to a continuous map on the
space and glue such maps on a partition by saturated clopen sets. -/

open Set Filter Topology
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [TotallyDisconnectedSpace X] {R : X → X → Prop}

lemma extend_finite {B : Set X} (fb : B.Finite) (t : AFTower R) (f : X → X)
    (m : ∀ z ∈ B, R z (f z)) :
    ∃ g : X → X, Continuous g ∧ (∀ z, R z (g z)) ∧ EqOn g f B := by
  have step (x : X) : ∃ (U : Set X) (h : X ≃ₜ X), IsClopen U ∧ x ∈ U ∧
      (∀ z, R z (h z)) ∧ ∀ z ∈ U, z ∈ B → h z = f z := by
    by_cases a : x ∈ B
    · obtain ⟨h,he,hm⟩ := t.moves _ _ (m _ a)
      obtain ⟨U,c,hx,sub⟩ := exists_isClopen_mem_of_isOpen
        (show IsOpen (B \ {x})ᶜ from fb.sdiff.isClosed.isOpen_compl)
        (show x ∈ _ from fun e => e.2 rfl)
      refine ⟨U,h,c,hx,hm,fun z hz b => ?_⟩
      have e : z = x := by by_contra n; exact sub hz ⟨b,n⟩
      exact e.symm ▸ he
    · obtain ⟨U,c,hx,sub⟩ := exists_isClopen_mem_of_isOpen fb.isClosed.isOpen_compl a
      exact ⟨U,Homeomorph.refl _,c,hx,t.equiv.refl,fun _ hz b => (sub hz b).elim⟩
  choose U h c u mv e using step
  obtain ⟨k,hk,_,ev⟩ := choose_cover (T := Eq) U c (by rintro i x _ rfl; rfl)
    (fun x => ⟨x,u x⟩)
  refine ⟨fun x => h (k x) x,continuous_iff_continuousAt.mpr (fun x => ?_),
    fun x => mv _ _,fun x => e _ _ (hk x)⟩
  apply (h (k x)).continuous.continuousAt.congr
  filter_upwards [ev x] with z hz
  simp [hz]

variable {A : Exhaustion R} {C W : Set X} {n k : ℕ} {x : X}

omit [Nonempty X] [TotallyDisconnectedSpace X] [CompactSpace X] [MetricSpace X] in
lemma fiber_eq (e : Equivalence R) {x y : X} (h : R x y) : fiber R x = fiber R y := by
  ext z
  exact ⟨fun a => e.trans (e.symm h) a,fun a => e.trans h a⟩

omit [Nonempty X] [TotallyDisconnectedSpace X] [CompactSpace X] in
lemma Rule.copy {f g : X → X} {B : Set X} (r : Rule A C W n B f) (e : EqOn g f B) :
    Rule A C W n B g := by
  refine ⟨fun z hz => ?_,fun z hz c => (e hz).trans (r.fixed z hz c),?_,?_⟩
  · rw [e hz]
    exact r.into hz
  · intro z hz
    obtain ⟨w,hw,hw'⟩ := r.large z hz
    exact ⟨w,hw,fun b hb h => (e hb).trans ((hw' b hb h).trans (e hz).symm)⟩
  · intro i hi z hz y hy p q
    rw [e hz]
    exact r.track i hi z hz y hy p (by rwa [e hz,e hy] at q)

omit [Nonempty X] [TotallyDisconnectedSpace X] in
lemma sat_clopen (t : AFTower R) (hc : IsClopen C) : IsClopen (sat R C) := by
  refine ⟨closed_sat t hc.isClosed,isOpen_iff_mem_nhds.mpr ?_⟩
  rintro z ⟨y,hy,h⟩
  obtain ⟨g,rfl,m⟩ := t.moves _ _ h
  exact mem_of_superset (g.continuous.continuousAt (hc.isOpen.mem_nhds hy))
    (fun z hz => ⟨_,hz,m z⟩)

lemma local_rule (le : n ≤ k) (hc : IsClosed C) (ow : IsOpen W) (cw : C ⊆ W)
    (r : ∃ f, Rule A C C n (fiber (A.T k) x) f) :
    ∃ (D : Set X) (g : X → X), IsClopen D ∧ x ∈ D ∧
      (∀ z y, A.T k z y → (z ∈ D ↔ y ∈ D)) ∧
      Continuous g ∧ (∀ z, A.T k z (g z)) ∧
      ∀ z ∈ D, Rule A C W n (fiber (A.T k) z) g := by
  obtain ⟨f,h⟩ := r
  have e := (A.tower k).equiv
  obtain ⟨g,c,m,q⟩ := extend_finite (fin (A.tower k) x) (A.tower k) f
    (fun z hz => e.trans (e.symm hz) (h.into hz))
  have near := stable_rule le hc ow cw c m (h.copy q)
  obtain ⟨U,⟨u,xu⟩,sub⟩ := (nhds_basis_isClopen x).mem_iff.mp near
  refine ⟨sat (A.T k) U,g,sat_clopen (A.tower k) u,⟨x,xu,e.refl x⟩,?_,c,m,?_⟩
  · intro z y r
    exact ⟨fun ⟨a,aU,h⟩ => ⟨a,aU,e.trans (e.symm r) h⟩,
      fun ⟨a,aU,h⟩ => ⟨a,aU,e.trans r h⟩⟩
  · rintro z ⟨y,yu,a⟩
    rw [fiber_eq e a]
    exact sub yu

lemma paste_rule (le : n ≤ k) (hc : IsClosed C) (ow : IsOpen W) (cw : C ⊆ W)
    (r : ∀ x, ∃ f, Rule A C C n (fiber (A.T k) x) f) :
    ∃ g : X → X, Continuous g ∧ (∀ z, A.T k z (g z)) ∧
      ∀ x, Rule A C W n (fiber (A.T k) x) g := by
  choose U f c mem satU cf m rule using fun x => local_rule le hc ow cw (r x)
  obtain ⟨j,hj,h,e⟩ := choose_cover U c satU (fun z => ⟨z,mem z⟩)
  refine ⟨fun z => f (j z) z,continuous_iff_continuousAt.mpr (fun z => ?_),
    fun z => m _ _,fun z => (rule _ _ (hj z)).copy ?_⟩
  · apply (cf (j z)).continuousAt.congr
    filter_upwards [e z] with y hy
    simp [hy]
  · intro y hy
    exact congrArg (fun i => f i y) (h z y hy).symm

end Paper9.Absorb
