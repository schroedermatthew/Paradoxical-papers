import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Tactic.Choose

/-! Paper 2, §§1–2. A color acts by a homeomorphism swapping its two ends.
Loads at the two ends must agree, and absent colors carry zero. -/

noncomputable section
open Classical Filter Topology

namespace Paper2

variable {V I : Type*} [TopologicalSpace V]

theorem locallyConstant_pi {α : Type*} [Finite I] {f : V → I → α}
    (h : ∀ i, IsLocallyConstant fun x => f x i) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  filter_upwards [eventually_all.mpr (fun i => (h i).eventually_eq x)] with y hy
  exact funext hy

theorem lc_if {U : Set V} (hU : IsClopen U) {α : Type*} {f g : V → α}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    IsLocallyConstant fun x => if x ∈ U then f x else g x := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  by_cases hx : x ∈ U
  · filter_upwards [hU.2.mem_nhds hx, hf.eventually_eq x] with y hy h
    simp only [ite_eq_left hy, ite_eq_left hx, h]
  · filter_upwards [hU.1.isOpen_compl.mem_nhds hx, hg.eventually_eq x] with y hy h
    simp only [ite_eq_right (show y ∉ U from hy), ite_eq_right hx, h]

/-- Baire class one with a discrete target, expressed by eventual equality. -/
def BaireOne {α : Type*} (f : V → α) : Prop :=
  ∃ a : ℕ → V → α, (∀ n, IsLocallyConstant (a n)) ∧ ∀ x, ∀ᶠ n in atTop, a n x = f x

theorem BaireOne.of_lc {α : Type*} {f : V → α} (hf : IsLocallyConstant f) : BaireOne f :=
  ⟨fun _ => f, fun _ => hf, fun _ => Eventually.of_forall fun _ => rfl⟩

theorem BaireOne.measurable [MeasurableSpace V] [BorelSpace V] {α : Type*}
    [MeasurableSpace α] {f : V → α} (h : BaireOne f) : Measurable f := by
  obtain ⟨a,ha,hlim⟩ := h
  intro s _
  have he : f ⁻¹' s = ⋃ N : ℕ, ⋂ n ≥ N, a n ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter]
    obtain ⟨m,hm⟩ := eventually_atTop.1 (hlim x)
    constructor
    · exact fun hx => ⟨m, fun n hn => (hm n hn).symm ▸ hx⟩
    · rintro ⟨N,hN⟩
      rw [← hm (max m N) (le_max_left _ _)]
      exact hN _ (le_max_right _ _)
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => (ha n s).measurableSet

structure Graph (V I : Type*) [TopologicalSpace V] where
  left : Set V
  left_clopen : IsClopen left
  active : I → Set V
  clopen : ∀ i, IsClopen (active i)
  turn : I → V ≃ₜ V
  invol : ∀ i x, turn i (turn i x) = x
  stays : ∀ i x, x ∈ active i → turn i x ∈ active i
  changes : ∀ i x, x ∈ active i → (turn i x ∈ left ↔ x ∉ left)
  unique : ∀ x i j, x ∈ active i → x ∈ active j → turn i x = turn j x → i = j

namespace Graph
variable (G : Graph V I)

def adj (x y : V) : Prop := ∃ i, x ∈ G.active i ∧ G.turn i x = y

def graph : SimpleGraph V where
  Adj := G.adj
  symm := by
    constructor
    rintro _ _ ⟨i,hi,rfl⟩
    exact ⟨i, G.stays _ _ hi, G.invol _ _⟩
  loopless := by
    constructor
    rintro x ⟨i,hi,he⟩
    have h := G.changes _ _ hi
    rw [he] at h
    exact iff_not_self h

def Minimal : Prop := ∀ x, Dense {y | G.graph.Reachable x y}

def pairs : Set (Set V × Set V) :=
  {r | ∃ i, IsClopen r.1 ∧ r.1 ⊆ G.active i ∩ G.left ∧ r.2 = G.turn i '' r.1}

theorem pairs_clopen (r : Set V × Set V) (hr : r ∈ G.pairs) : IsClopen r.1 ∧ IsClopen r.2 := by
  obtain ⟨i,h,_,he⟩ := hr
  rw [he]
  exact ⟨h, ⟨(G.turn i).isClosedMap _ h.1, (G.turn i).isOpenMap _ h.2⟩⟩

structure Valid {α : Type*} [Zero α] (w : V → I → α) : Prop where
  off : ∀ x i, x ∉ G.active i → w x i = 0
  symm : ∀ x i, x ∈ G.active i → w (G.turn i x) i = w x i

def unitLoad (x : V) (i : I) : ℕ := if x ∈ G.active i then 1 else 0

theorem valid_unit : G.Valid G.unitLoad := by
  constructor
  · exact fun _ _ h => ite_eq_right h
  · intro x i h
    simp [unitLoad,h,G.stays _ _ h]

variable [Fintype I]

theorem lc_unit : IsLocallyConstant G.unitLoad :=
  locallyConstant_pi fun i => lc_if (G.clopen i) (.const 1) (.const 0)

def Regular (d : ℕ) : Prop := ∀ x, ∑ i, G.unitLoad x i = d

structure Perfect (w : V → I → ℕ) (k : ℕ) : Prop extends G.Valid w where
  total : ∀ x, ∑ i, w x i = k

def clopenSpectrum : AddSubmonoid ℕ where
  carrier := {k | ∃ w, G.Perfect w k ∧ IsLocallyConstant w}
  zero_mem' := ⟨0, ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, by simp⟩, .const 0⟩
  add_mem' := by
    rintro a b ⟨f,hf,lf⟩ ⟨g,hg,lg⟩
    refine ⟨f + g, ⟨⟨?_,?_⟩,?_⟩,lf.add lg⟩
    · intro x i h
      simp [hf.off _ _ h,hg.off _ _ h]
    · intro x i h
      simp [hf.symm _ _ h,hg.symm _ _ h]
    · intro x
      simp [Finset.sum_add_distrib,hf.total,hg.total]

def baireSpectrum : Set ℕ := {k | ∃ w, G.Perfect w k ∧ BaireOne w}

theorem degree_mem {d : ℕ} (h : G.Regular d) : d ∈ G.clopenSpectrum :=
  ⟨G.unitLoad, ⟨G.valid_unit,h⟩,G.lc_unit⟩

theorem clopen_le_baire : (G.clopenSpectrum : Set ℕ) ⊆ G.baireSpectrum := by
  rintro k ⟨w,hw,hl⟩
  exact ⟨w,hw,.of_lc hl⟩

variable [MeasurableSpace V] [BorelSpace V]

def borelSpectrum : AddSubmonoid ℕ where
  carrier := {k | ∃ w, G.Perfect w k ∧ Measurable w}
  zero_mem' := ⟨0, ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, by simp⟩, measurable_const⟩
  add_mem' := by
    rintro a b ⟨f,hf,lf⟩ ⟨g,hg,lg⟩
    refine ⟨f + g, ⟨⟨?_,?_⟩,?_⟩,lf.add lg⟩
    · intro x i h
      simp [hf.off _ _ h,hg.off _ _ h]
    · intro x i h
      simp [hf.symm _ _ h,hg.symm _ _ h]
    · intro x
      simp [Finset.sum_add_distrib,hf.total,hg.total]

theorem baire_le_borel : G.baireSpectrum ⊆ (G.borelSpectrum : Set ℕ) := by
  rintro k ⟨w,hw,hl⟩
  exact ⟨w,hw,hl.measurable⟩

theorem clopen_le_borel : G.clopenSpectrum ≤ G.borelSpectrum :=
  Set.Subset.trans G.clopen_le_baire G.baire_le_borel

end Graph
end Paper2
