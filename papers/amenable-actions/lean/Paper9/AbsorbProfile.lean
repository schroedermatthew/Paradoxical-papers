import Paper9.AbsorbPasting
import Paper9.AbsorbKernel
import Mathlib.Topology.ClopenBox

/-! §6.3, Theorem 15. Finite profiles record the earlier
equivalence relations and clopen membership throughout a class.
Equal profiles allow the two classes to be interchanged. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] {R : X → X → Prop}
    (A : Exhaustion R)

structure Pattern (X : Type) [MetricSpace X] where
  r : X → X → Prop
  e : Equivalence r
  near : ∀ x, ∀ᶠ y in 𝓝 x, r x y

lemma Pattern.open_class (P : Pattern X) (x) : IsOpen {y | P.r x y} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y h
  exact (P.near y).mono fun _ => P.e.trans h

def Exhaustion.Bounded (h : X ≃ₜ X) : Prop := ∃ n, ∀ x, A.T n x (h x)

lemma Exhaustion.Bounded.trans {A : Exhaustion R} {a b : X ≃ₜ X}
    (ha : A.Bounded a) (hb : A.Bounded b) : A.Bounded (a.trans b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact ⟨max i j,fun x => (A.tower _).equiv.trans (A.mono (le_max_left _ _) (hi x))
    (A.mono (le_max_right _ _) (hj _))⟩

structure Profile (A : Exhaustion R) (k : ℕ) (P : Finset (Clopens X)) where
  F : Set (X ≃ₜ X)
  fin : F.Finite
  move : ∀ g ∈ F, ∀ x, A.T k x (g x)
  cover : ∀ x y, A.T k x y → ∃ g ∈ F, g x = y
  id : Homeomorph.refl X ∈ F

variable [CompactSpace X]

def profile (k : ℕ) (P : Finset (Clopens X)) : Profile A k P := by
  classical
  apply Classical.choice
  obtain ⟨F,fin,m,cov⟩ := charts (A.tower k)
  exact ⟨⟨insert (Homeomorph.refl X) F,fin.insert _,by
    rintro g (e|h)
    · rw [e]; exact (A.tower k).equiv.refl
    · exact m g h,
    fun x y h => by
      obtain ⟨g,hg,e⟩ := cov x y h
      exact ⟨g,Or.inr hg,e⟩,Or.inl rfl⟩⟩

namespace Profile
variable {A : Exhaustion R} {k : ℕ} {P : Finset (Clopens X)} (p : Profile A k P)

def Same (x y : X) : Prop :=
  (∀ g ∈ p.F, ∀ U ∈ P, (g x ∈ U ↔ g y ∈ U)) ∧
  (∀ g ∈ p.F, ∀ h ∈ p.F, (g x = h x ↔ g y = h y) ∧
    ∀ i ≤ k, A.T i (g x) (h x) ↔ A.T i (g y) (h y))

omit [CompactSpace X] in
lemma same_eqv : Equivalence p.Same := by
  constructor
  · intro x
    exact ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => ⟨Iff.rfl,fun _ _ => Iff.rfl⟩⟩
  · intro x y e
    exact ⟨fun _ a _ b => (e.1 _ a _ b).symm,fun _ a _ b =>
      ⟨(e.2 _ a _ b).1.symm,fun _ c => ((e.2 _ a _ b).2 _ c).symm⟩⟩
  · intro x y z e f
    exact ⟨fun _ a _ b => (e.1 _ a _ b).trans (f.1 _ a _ b),fun _ a _ b =>
      ⟨(e.2 _ a _ b).1.trans (f.2 _ a _ b).1,
        fun _ c => ((e.2 _ a _ b).2 _ c).trans ((f.2 _ a _ b).2 _ c)⟩⟩

omit [CompactSpace X] in
lemma rel_near {g h : X ≃ₜ X} (mg : ∀ x, A.T k x (g x)) (mh : ∀ x, A.T k x (h x))
    (x : X) {i} (hi : i ≤ k) :
    ∀ᶠ z in 𝓝 x, A.T i (g x) (h x) ↔ A.T i (g z) (h z) := by
  by_cases r : A.T i (g x) (h x)
  · obtain ⟨f,e,m⟩ := (A.tower i).moves _ _ r
    let t := (A.tower k).equiv
    have loc := stable_eq (A.tower k) (f.continuous.comp g.continuous) h.continuous
      (fun z => t.trans (t.symm (t.trans (mg z) (A.mono hi (m _)))) (mh z)) e
    filter_upwards [loc] with z hz
    exact iff_of_true r ((show f (g z) = h z from hz) ▸ m (g z))
  · have o := ((A.tower i).closed.preimage (g.continuous.prodMk h.continuous)).isOpen_compl
    exact (eventually_mem_set.mpr (o.mem_nhds r)).mono fun _ n => iff_of_false r n

omit [CompactSpace X] in
lemma near (x) : ∀ᶠ y in 𝓝 x, p.Same x y := by
  unfold Same
  apply Eventually.and
  · refine p.fin.eventually_all.mpr fun g _ => P.finite_toSet.eventually_all.mpr fun U _ => ?_
    by_cases b : g x ∈ U
    · filter_upwards [g.continuous.continuousAt (U.isClopen.isOpen.mem_nhds b)] with y a
      exact iff_of_true b a
    · filter_upwards [g.continuous.continuousAt (U.isClopen.isClosed.isOpen_compl.mem_nhds b)]
        with y a
      exact iff_of_false b a
  · refine p.fin.eventually_all.mpr fun g hg => p.fin.eventually_all.mpr fun h hh => ?_
    apply Eventually.and
    · by_cases e : g x = h x
      · let t := (A.tower k).equiv
        exact (stable_eq (A.tower k) g.continuous h.continuous
          (fun z => t.trans (t.symm (p.move g hg z)) (p.move h hh z)) e).mono
          fun _ b => iff_of_true e b
      · have o := (isClosed_eq g.continuous h.continuous).isOpen_compl
        exact (eventually_mem_set.mpr (o.mem_nhds e)).mono fun _ n => iff_of_false e n
    · exact (Set.finite_Iic k).eventually_all.mpr fun i hi =>
        rel_near (p.move g hg) (p.move h hh) x hi

omit [CompactSpace X] in
def pattern : Pattern X := ⟨p.Same,p.same_eqv,p.near⟩

end Profile
end Paper9.Absorb
