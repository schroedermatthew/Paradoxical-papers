import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Paper 3, §1.1: Cantor spaces, regularity helpers, and colored bipartite graphs

Core definitions matching §1.1–§1.2 of
*Borel Perfect Matchings Without Clopen Coverage of Either Side* (Paper 3):
- `IsCantor`: nonempty compact metrizable space with a clopen base and no isolated points.
- `ColorGraph`: simple bipartite graph on a topological space with clopen sides `V₀, V₁`
  and finitely many edge colors, each forming the graph of a homeomorphism between clopen
  subsets of opposite sides.
- `IsMatching`, `CoversSide`, `IsPerfect`: `k`-copy instructions with agreement at both ends.
- Clopen, Borel, and Baire class one matchings, and the six spectra `C, B, C₀, C₁, B₀, B₁`.
- `InvariantProb`, `HasInvariantProb`, `HasFullSupportInvariantProb`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3

/-! ### Cantor spaces (§1.1) -/

/-- A Cantor space: nonempty, compact, metrizable, with a base of clopen sets and
no isolated points (§1.1). -/
structure IsCantor (V : Type*) [TopologicalSpace V] : Prop where
  nonempty : Nonempty V
  compact : CompactSpace V
  metrizable : TopologicalSpace.MetrizableSpace V
  clopenBasis : TopologicalSpace.IsTopologicalBasis {U : Set V | IsClopen U}
  noIsolated : ∀ x : V, ¬ IsOpen ({x} : Set V)

/-! ### Locally constant, Borel, and Baire class one maps (§1.1–§1.2) -/

theorem locallyConstant_pi {V I α : Type*} [TopologicalSpace V] [Finite I] {f : V → I → α}
    (h : ∀ i, IsLocallyConstant (fun x => f x i)) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [eventually_all.mpr (fun i => (h i).eventually_eq x)] with y hy
  exact funext hy

theorem locallyConstant_if {V α : Type*} [TopologicalSpace V] {U : Set V} (hU : IsClopen U)
    {f g : V → α} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    IsLocallyConstant (fun x => if x ∈ U then f x else g x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ U
  · filter_upwards [hU.isOpen.mem_nhds hx, hf.eventually_eq x] with y hy h
    simp [hy, hx, h]
  · filter_upwards [hU.isClosed.isOpen_compl.mem_nhds hx, hg.eventually_eq x] with y hy h
    simp [show y ∉ U from hy, hx, h]

/-- A map to a discrete target has Borel fibers (equivalently, for a countable
discrete codomain, the map is Borel measurable). -/
def IsBorelMap {V α : Type*} [MeasurableSpace V] (f : V → α) : Prop :=
  ∀ a : α, MeasurableSet (f ⁻¹' {a})

theorem isBorelMap_iff_measurable {V α : Type*} [MeasurableSpace V] [Countable α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {f : V → α} :
    IsBorelMap f ↔ Measurable f := by
  constructor
  · intro hf s _
    have hpre : f ⁻¹' s = ⋃ a ∈ s, f ⁻¹' {a} := by
      ext x; simp
    rw [hpre]
    exact MeasurableSet.biUnion (Set.to_countable s) fun a _ => hf a
  · intro hf a
    exact hf (MeasurableSet.singleton a)

theorem IsBorelMap.comp_of_lc {V α β : Type*} [MeasurableSpace V] {f : V → α}
    (hf : IsBorelMap f) [Countable α] (g : α → β) : IsBorelMap (g ∘ f) := by
  intro b
  have hpre : (g ∘ f) ⁻¹' {b} = ⋃ a ∈ g ⁻¹' {b}, f ⁻¹' {a} := by
    ext x; simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable _) fun a _ => hf a

theorem IsBorelMap.of_lc {V α : Type*} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    {f : V → α} (hf : IsLocallyConstant f) : IsBorelMap f :=
  fun a => (hf.isClopen_fiber a).isOpen.measurableSet

theorem isBorelMap_pi {V I α : Type*} [MeasurableSpace V] [Finite I] [Countable α]
    {f : V → I → α} (h : ∀ i, IsBorelMap (fun x => f x i)) : IsBorelMap f := by
  intro g
  have hpre : f ⁻¹' {g} = ⋂ i : I, (fun x => f x i) ⁻¹' {g i} := by
    ext x; simp [funext_iff]
  rw [hpre]
  exact MeasurableSet.iInter fun i => h i (g i)

theorem IsBorelMap.eval {V I α : Type*} [MeasurableSpace V] [Finite I] [Countable α]
    {f : V → I → α} (hf : IsBorelMap f) (i : I) : IsBorelMap (fun x => f x i) :=
  hf.comp_of_lc (fun g => g i)

/-- Baire class one with a discrete target: pointwise limit of locally constant (continuous)
maps (§1.2). -/
def BaireOne {V α : Type*} [TopologicalSpace V] (f : V → α) : Prop :=
  ∃ a : ℕ → V → α, (∀ n, IsLocallyConstant (a n)) ∧ ∀ x, ∀ᶠ n in atTop, a n x = f x

theorem BaireOne.of_lc {V α : Type*} [TopologicalSpace V] {f : V → α}
    (hf : IsLocallyConstant f) : BaireOne f :=
  ⟨fun _ => f, fun _ => hf, fun _ => Eventually.of_forall fun _ => rfl⟩

theorem BaireOne.comp {V α β : Type*} [TopologicalSpace V] {f : V → α}
    (hf : BaireOne f) (g : α → β) : BaireOne (g ∘ f) := by
  obtain ⟨a, ha, hlim⟩ := hf
  refine ⟨fun n => g ∘ a n, fun n => (ha n).comp g, fun x => ?_⟩
  filter_upwards [hlim x] with n hn
  exact congrArg g hn

theorem BaireOne.pi {V I α : Type*} [TopologicalSpace V] [Finite I] {f : V → I → α}
    (h : ∀ i, BaireOne (fun x => f x i)) : BaireOne f := by
  choose a ha hlim using h
  refine ⟨fun n x i => a i n x, fun n => locallyConstant_pi (fun i => ha i n), fun x => ?_⟩
  filter_upwards [eventually_all.mpr (fun i => hlim i x)] with n hn
  exact funext hn

theorem BaireOne.eval {V I α : Type*} [TopologicalSpace V] {f : V → I → α}
    (hf : BaireOne f) (i : I) : BaireOne (fun x => f x i) :=
  hf.comp (fun g => g i)

theorem BaireOne.isBorelMap {V α : Type*} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    {f : V → α} (hf : BaireOne f) : IsBorelMap f := by
  obtain ⟨a, ha, hlim⟩ := hf
  intro y
  have hpre : f ⁻¹' {y} = ⋃ N : ℕ, ⋂ n ≥ N, (a n) ⁻¹' {y} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_iInter]
    obtain ⟨m, hm⟩ := eventually_atTop.mp (hlim x)
    constructor
    · intro hx
      exact ⟨m, fun n hn => (hm n hn).trans hx⟩
    · rintro ⟨N, hN⟩
      rw [← hm (max m N) (le_max_left _ _)]
      exact hN (max m N) (le_max_right _ _)
  rw [hpre]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => ((ha n).isClopen_fiber y).isOpen.measurableSet

/-! ### Colored bipartite graphs (§1.1) -/

/-- A simple bipartite graph on a topological space `V` with clopen sides (`false` = side 0,
`true` = side 1) and edge colors `I`, where each color forms a homeomorphism between clopen
subsets of opposite sides (§1.1). -/
structure ColorGraph (V I : Type*) [TopologicalSpace V] where
  side : V → Bool
  side_lc : IsLocallyConstant side
  active : I → Set V
  active_clopen : ∀ i, IsClopen (active i)
  turn : I → V ≃ₜ V
  invol : ∀ i x, turn i (turn i x) = x
  stays : ∀ i x, x ∈ active i → turn i x ∈ active i
  changes : ∀ i x, x ∈ active i → side (turn i x) = !side x
  unique : ∀ x i j, x ∈ active i → x ∈ active j → turn i x = turn j x → i = j

namespace ColorGraph

variable {V I : Type*} [TopologicalSpace V] (G : ColorGraph V I)

/-- The set of vertices on side `s` (`false` = `V₀`, `true` = `V₁`). -/
def sideSet (s : Bool) : Set V := {x | G.side x = s}

theorem isClopen_sideSet (s : Bool) : IsClopen (G.sideSet s) :=
  G.side_lc.isClopen_fiber s

theorem sideSet_compl (s : Bool) : (G.sideSet s)ᶜ = G.sideSet (!s) := by
  ext x; simp only [Set.mem_compl_iff, sideSet, Set.mem_ofPred_eq]
  cases G.side x <;> cases s <;> decide

theorem sideSet_disjoint (s : Bool) : Disjoint (G.sideSet s) (G.sideSet (!s)) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  simp [sideSet] at h1 h2
  rw [h1] at h2
  cases s <;> cases h2

theorem turn_mem_active_iff (i : I) (x : V) : G.turn i x ∈ G.active i ↔ x ∈ G.active i :=
  ⟨fun h => by simpa [G.invol i x] using G.stays i _ h, G.stays i x⟩

theorem turn_image_active_side (i : I) (s : Bool) :
    G.turn i '' (G.active i ∩ G.sideSet s) = G.active i ∩ G.sideSet (!s) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
    exact ⟨G.stays i x hx, by simp [sideSet, G.changes i x hx, show G.side x = s from hs]⟩
  · rintro ⟨hy, hs⟩
    refine ⟨G.turn i y, ⟨G.stays i y hy, ?_⟩, G.invol i y⟩
    have := G.changes i y hy
    simp [sideSet] at hs ⊢
    rw [this, hs, Bool.not_not]

/-- Adjacency in the underlying simple graph. -/
def adj (x y : V) : Prop := ∃ i, x ∈ G.active i ∧ G.turn i x = y

/-- Underlying simple graph (§1.1). -/
def toSimpleGraph : SimpleGraph V where
  Adj := G.adj
  symm := by
    constructor
    rintro x y ⟨i, hi, rfl⟩
    exact ⟨i, G.stays i x hi, G.invol i x⟩
  loopless := by
    constructor
    intro x ⟨i, hi, he⟩
    have hc := G.changes i x hi
    rw [he] at hc
    cases h : G.side x <;> simp [h] at hc

/-- `G` is a forest if its underlying simple graph is acyclic. -/
def IsForest : Prop := G.toSimpleGraph.IsAcyclic

/-- `G` is minimal if every connected component is dense in `V` (§1.1). -/
def Minimal : Prop := ∀ x : V, Dense {y | G.toSimpleGraph.Reachable x y}

/-- `G` is `d`-regular if every vertex is incident to exactly `d` colors. -/
def Regular [Fintype I] (d : ℕ) : Prop :=
  ∀ x : V, (Finset.univ.filter fun i => x ∈ G.active i).card = d

/-- Construct a `ColorGraph` from clopen subsets `A i ⊆ V₀`, `B i ⊆ V₁` and homeomorphisms
`f i : A i ≃ₜ B i`, matching the wording of §1.1 directly. -/
def ofClopenEquivs (side : V → Bool) (side_lc : IsLocallyConstant side)
    (A B : I → Set V) (hA : ∀ i, IsClopen (A i)) (hB : ∀ i, IsClopen (B i))
    (hA0 : ∀ i, A i ⊆ {x | side x = false}) (hB1 : ∀ i, B i ⊆ {x | side x = true})
    (f : ∀ i, A i ≃ₜ B i)
    (huniq : ∀ i j (x : V) (hxA : x ∈ A i) (hxA' : x ∈ A j),
      ((f i ⟨x, hxA⟩ : B i) : V) = (f j ⟨x, hxA'⟩ : V) → i = j) :
    ColorGraph V I := by
  have hdisj : ∀ i, Disjoint (A i) (B i) := fun i => Set.disjoint_left.mpr fun x h1 h2 => by
    have := hA0 i h1; have := hB1 i h2; simp_all
  let turnFun (i : I) (x : V) : V :=
    if h1 : x ∈ A i then (f i ⟨x, h1⟩).val
    else if h2 : x ∈ B i then ((f i).symm ⟨x, h2⟩).val
    else x
  have hinvol : ∀ i x, turnFun i (turnFun i x) = x := fun i x => by
    by_cases h1 : x ∈ A i
    · have hmem : (f i ⟨x, h1⟩).val ∈ B i := (f i ⟨x, h1⟩).2
      have hnot : (f i ⟨x, h1⟩).val ∉ A i := Set.disjoint_right.mp (hdisj i) hmem
      simp [turnFun, h1, hnot, hmem]
    · by_cases h2 : x ∈ B i
      · have hmem : ((f i).symm ⟨x, h2⟩).val ∈ A i := ((f i).symm ⟨x, h2⟩).2
        simp [turnFun, h1, h2, hmem]
      · simp [turnFun, h1, h2]
  have hcont : ∀ i, Continuous (turnFun i) := fun i => by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h1 : x ∈ A i
    · have hEq : turnFun i =ᶠ[nhds x] fun y =>
          if hy : y ∈ A i then (f i ⟨y, hy⟩).val else x := by
        filter_upwards [(hA i).isOpen.mem_nhds h1] with y hy
        simp [turnFun, hy]
      have hc0 : ContinuousOn (fun y : V => if hy : y ∈ A i then (f i ⟨y, hy⟩).val else x) (A i) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_subtypeVal.comp (f i).continuous).congr fun ⟨y, hy⟩ => by
          simp [Set.domRestrict, hy]
      exact (hc0.continuousAt ((hA i).isOpen.mem_nhds h1)).congr hEq.symm
    · by_cases h2 : x ∈ B i
      · have hEq : turnFun i =ᶠ[nhds x] fun y =>
            if hy : y ∈ B i then ((f i).symm ⟨y, hy⟩).val else x := by
          filter_upwards [(hB i).isOpen.mem_nhds h2] with y hy
          have hnot : y ∉ A i := Set.disjoint_right.mp (hdisj i) hy
          simp [turnFun, hnot, hy]
        have hc0 : ContinuousOn (fun y : V => if hy : y ∈ B i then ((f i).symm ⟨y, hy⟩).val else x) (B i) := by
          rw [continuousOn_iff_continuous_domRestrict]
          exact (continuous_subtypeVal.comp (f i).symm.continuous).congr fun ⟨y, hy⟩ => by
            simp [Set.domRestrict, hy]
        exact (hc0.continuousAt ((hB i).isOpen.mem_nhds h2)).congr hEq.symm
      · have hopen : IsOpen (A i ∪ B i)ᶜ := ((hA i).union (hB i)).isClosed.isOpen_compl
        have hEq : turnFun i =ᶠ[nhds x] id := by
          filter_upwards [hopen.mem_nhds (by simp [h1, h2])] with y hy
          simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hy
          simp [turnFun, hy.1, hy.2]
        exact continuousAt_id.congr hEq.symm
  refine
    { side := side
      side_lc := side_lc
      active := fun i => A i ∪ B i
      active_clopen := fun i => (hA i).union (hB i)
      turn := fun i =>
        { toFun := turnFun i
          invFun := turnFun i
          left_inv := hinvol i
          right_inv := hinvol i
          continuous_toFun := hcont i
          continuous_invFun := hcont i }
      invol := hinvol
      stays := fun i x hx => by
        rcases hx with h1 | h2
        · exact Or.inr (by simp [turnFun, h1])
        · have hnot : x ∉ A i := Set.disjoint_right.mp (hdisj i) h2
          exact Or.inl (by simp [turnFun, hnot, h2])
      changes := fun i x hx => by
        rcases hx with h1 | h2
        · have hs0 : side x = false := hA0 i h1
          have hs1 : side (f i ⟨x, h1⟩).val = true := hB1 i (f i ⟨x, h1⟩).2
          simp [turnFun, h1, hs0, hs1]
        · have hnot : x ∉ A i := Set.disjoint_right.mp (hdisj i) h2
          have hs1 : side x = true := hB1 i h2
          have hs0 : side ((f i).symm ⟨x, h2⟩).val = false := hA0 i ((f i).symm ⟨x, h2⟩).2
          simp [turnFun, hnot, h2, hs0, hs1]
      unique := fun x i j hxi hxj heq => by
        change turnFun i x = turnFun j x at heq
        rcases hxi with h1 | h2
        · have hs0 : side x = false := hA0 i h1
          have h1' : x ∈ A j := hxj.resolve_right fun h => by
            have := hB1 j h; simp [hs0] at this
          simp only [turnFun, dite_eq_left h1, dite_eq_left h1'] at heq
          exact huniq i j x h1 h1' heq
        · have hs1 : side x = true := hB1 i h2
          have h2' : x ∈ B j := hxj.resolve_left fun h => by
            have := hA0 j h; simp [hs1] at this
          have hnoti : x ∉ A i := Set.disjoint_right.mp (hdisj i) h2
          have hnotj : x ∉ A j := Set.disjoint_right.mp (hdisj j) h2'
          simp only [turnFun, dite_eq_right hnoti, dite_eq_left h2,
            dite_eq_right hnotj, dite_eq_left h2'] at heq
          set y := ((f i).symm ⟨x, h2⟩).val
          have hyi : y ∈ A i := ((f i).symm ⟨x, h2⟩).2
          have hyj : y ∈ A j := heq ▸ ((f j).symm ⟨x, h2'⟩).2
          apply huniq i j y hyi hyj
          have hfi : (f i ⟨y, hyi⟩).val = x :=
            congrArg Subtype.val ((f i).apply_symm_apply ⟨x, h2⟩)
          have hfj : (f j ⟨y, hyj⟩).val = x := by
            have hsub : (⟨y, hyj⟩ : A j) = (f j).symm ⟨x, h2'⟩ := Subtype.ext heq
            rw [hsub]
            exact congrArg Subtype.val ((f j).apply_symm_apply ⟨x, h2'⟩)
          rw [hfi, hfj] }

/-- Converse to `ofClopenEquivs` (§1.1): every `ColorGraph` restricts each color `i` to a
homeomorphism between clopen subsets `A i ⊆ V₀` and `B i ⊆ V₁` whose graphs induce the exact
same adjacency relation as `G`. -/
def toClopenEquivs (G : ColorGraph V I) (i : I) :
    (G.active i ∩ G.sideSet false : Set V) ≃ₜ (G.active i ∩ G.sideSet true : Set V) where
  toFun x := ⟨G.turn i x.1, G.stays i x.1 x.2.1, by
    change G.side (G.turn i x.1) = true
    rw [G.changes i x.1 x.2.1, show G.side x.1 = false from x.2.2]; rfl⟩
  invFun y := ⟨G.turn i y.1, G.stays i y.1 y.2.1, by
    change G.side (G.turn i y.1) = false
    rw [G.changes i y.1 y.2.1, show G.side y.1 = true from y.2.2]; rfl⟩
  left_inv x := Subtype.ext (G.invol i x.1)
  right_inv y := Subtype.ext (G.invol i y.1)
  continuous_toFun := ((G.turn i).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((G.turn i).continuous.comp continuous_subtypeVal).subtype_mk _

/-- Rebuilding a `ColorGraph` from its restricted color homeomorphisms `toClopenEquivs` recovers
the exact same active domains, sides, and edge actions on active vertices (§1.1). -/
theorem ofClopenEquivs_toClopenEquivs (G : ColorGraph V I) :
    let G' := ofClopenEquivs G.side G.side_lc
      (fun i => G.active i ∩ G.sideSet false) (fun i => G.active i ∩ G.sideSet true)
      (fun i => (G.active_clopen i).inter (G.isClopen_sideSet false))
      (fun i => (G.active_clopen i).inter (G.isClopen_sideSet true))
      (fun _ _ h => h.2) (fun _ _ h => h.2) G.toClopenEquivs
      (fun i j x h1 h2 heq => G.unique x i j h1.1 h2.1 heq)
    (∀ i, G'.active i = G.active i) ∧
    (∀ i x, x ∈ G.active i → G'.turn i x = G.turn i x) ∧
    G'.toSimpleGraph = G.toSimpleGraph := by
  intro G'
  have hact : ∀ i, G'.active i = G.active i := by
    intro i; ext x
    simp only [G', ofClopenEquivs, Set.mem_union, Set.mem_inter_iff, sideSet, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; cases hs : G.side x <;> simp [h]
  have hturn : ∀ i x, x ∈ G.active i → G'.turn i x = G.turn i x := by
    intro i x hx
    dsimp only [G', ofClopenEquivs]
    rw [Homeomorph.homeomorph_mk_coe]
    dsimp only [Equiv.coe_fn_mk]
    split_ifs with h1 h2
    · rfl
    · rfl
    · cases hs : G.side x
      · exact (h1 ⟨hx, hs⟩).elim
      · exact (h2 ⟨hx, hs⟩).elim
  refine ⟨hact, hturn, ?_⟩
  ext x y
  simp only [toSimpleGraph, adj, hact]
  exact ⟨fun ⟨i, hx, hy⟩ => ⟨i, hx, by rwa [hturn i x hx] at hy⟩,
         fun ⟨i, hx, hy⟩ => ⟨i, hx, by rw [hturn i x hx]; exact hy⟩⟩

end ColorGraph
end Paper3
