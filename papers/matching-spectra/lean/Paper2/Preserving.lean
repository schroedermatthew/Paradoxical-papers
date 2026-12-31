import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Compact
import Paper2.Splitting
import Paper2.Category

/-!
# The space of preserving maps in Lemmas 4 and 8

Use the product of the compact-open topologies on a homeomorphism and its
inverse. The two inverse equations are closed. For every fixed clopen, the
image is locally constant by compactness, so imposing its value is also a
closed condition. This needs no algebraic or topological structure on Q.

We then prove that fixing finitely many paired cells suffices to make a
change arbitrarily small. Finally we put the category argument on this
map space and reduce extension to the single-cell avoidance problem.
-/

noncomputable section
open Classical TopologicalSpace Topology Filter

namespace Paper2
variable {X Y Q : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphisms preserving every clopen value. -/
structure Preserving (μ : Set X → Q) (ν : Set Y → Q) where
  map : X ≃ₜ Y
  preserves : ∀ U, IsClopen U → μ U = ν (map '' U)

namespace Preserving
variable {μ : Set X → Q} {ν : Set Y → Q}

/-- Both directions are recorded, so metric convergence on compact spaces
means uniform convergence of both maps. -/
def pair (f : Preserving μ ν) : C(X,Y) × C(Y,X) :=
  (f.map.toContinuousMap,f.map.symm.toContinuousMap)

instance : TopologicalSpace (Preserving μ ν) :=
  TopologicalSpace.induced pair inferInstance

theorem embedding : IsEmbedding (pair (μ := μ) (ν := ν)) := by
  apply IsEmbedding.induced
  rintro ⟨f,hf⟩ ⟨g,hg⟩ he
  have h : f = g := Homeomorph.ext fun x => congrArg (fun p : C(X,Y) × C(Y,X) => p.1 x) he
  subst g
  rfl

/-- The forward and inverse maps can both be evaluated continuously. -/
theorem continuous_pair : Continuous (pair (μ := μ) (ν := ν)) := embedding.continuous

/-- Two compact-open conditions freeze a clopen preimage and its complement. -/
theorem preimage_lc [CompactSpace Y] {U : Set X} (hu : IsClopen U) :
    IsLocallyConstant (fun g : C(Y,X) => g ⁻¹' U) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have hp := hu.preimage g.continuous
  have pos : Set.MapsTo g (g ⁻¹' U) U := fun _ h => h
  have neg : Set.MapsTo g (g ⁻¹' U)ᶜ Uᶜ := fun _ h => h
  filter_upwards [ContinuousMap.eventually_mapsTo hp.1.isCompact hu.2 pos,
    ContinuousMap.eventually_mapsTo hp.compl.1.isCompact hu.compl.2 neg] with f h₁ h₂
  ext y
  exact ⟨fun hy => by_contra fun hn => h₂ hn hy,fun hy => h₁ hy⟩

theorem image_lc [CompactSpace Y] {U : Set X} (hu : IsClopen U) :
    IsLocallyConstant (fun f : Preserving μ ν => f.map '' U) := by
  simp_rw [Homeomorph.image_eq_preimage_symm]
  exact (preimage_lc hu).comp_continuous continuous_pair.snd

theorem pair_range :
    Set.range (pair (μ := μ) (ν := ν)) =
      {p : C(X,Y) × C(Y,X) | p.2.comp p.1 = ContinuousMap.id X ∧
        p.1.comp p.2 = ContinuousMap.id Y ∧ ∀ U, IsClopen U → μ U = ν (p.2 ⁻¹' U)} := by
  ext p
  constructor
  · rintro ⟨f,rfl⟩
    refine ⟨ContinuousMap.ext f.map.symm_apply_apply,
      ContinuousMap.ext f.map.apply_symm_apply,fun U hu => ?_⟩
    exact (f.preserves U hu).trans (congrArg ν (Homeomorph.image_eq_preimage_symm f.map U))
  · rcases p with ⟨f,g⟩
    rintro ⟨h₁,h₂,h⟩
    let e : X ≃ₜ Y :=
      ⟨⟨f,g,fun x => DFunLike.congr_fun h₁ x,fun y => DFunLike.congr_fun h₂ y⟩,
        f.continuous,g.continuous⟩
    have he : ∀ U, IsClopen U → μ U = ν (e '' U) := by
      intro U hu
      rw [Homeomorph.image_eq_preimage_symm]
      exact h U hu
    exact ⟨⟨e,he⟩,rfl⟩

variable [CompactSpace X] [CompactSpace Y]

theorem closedEmbedding [T2Space X] [T2Space Y] :
    IsClosedEmbedding (pair (μ := μ) (ν := ν)) := by
  refine ⟨embedding,?_⟩
  rw [pair_range,Set.ofPred_and,Set.ofPred_and]
  refine (isClosed_eq (continuous_snd.compCM continuous_fst) continuous_const).inter
    ((isClosed_eq (continuous_fst.compCM continuous_snd) continuous_const).inter ?_)
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun U => isClosed_iInter fun hu => ?_
  have h : IsLocallyConstant (fun p : C(X,Y) × C(Y,X) => ν (p.2 ⁻¹' U)) :=
    ((preimage_lc hu).comp ν).comp_continuous continuous_snd
  simpa only [eq_comm] using h.isClosed_fiber (μ U)

variable [MetrizableSpace X] [MetrizableSpace Y]

instance : IsCompletelyMetrizableSpace (Preserving μ ν) := by
  let := metrizableSpaceMetric X
  let := metrizableSpaceMetric Y
  exact closedEmbedding.IsCompletelyMetrizableSpace

theorem baire : BaireSpace (Preserving μ ν) := inferInstance

omit [CompactSpace Y] [MetrizableSpace X] in
/-- The new edge relation is closed jointly in the map and both endpoints. -/
theorem closed_edges :
    IsClosed {p : Preserving μ ν × (X × Y) | p.1.map p.2.1 = p.2.2} := by
  have h : Continuous (fun p : Preserving μ ν × (X × Y) => p.1.map p.2.1) :=
    continuous_eval.comp ((continuous_pair.fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))
  exact isClosed_eq h (continuous_snd.comp continuous_snd)

/-- Fix the images of the cells, leaving the bijection within each pair free. -/
def paired (f : Preserving μ ν) {n : ℕ} (W : Fin n → Clopens X) : Set (Preserving μ ν) :=
  {g | ∀ i, g.map '' (W i : Set X) = f.map '' (W i : Set X)}

omit [CompactSpace X] [MetrizableSpace X] [MetrizableSpace Y] in
theorem paired_clopen (f : Preserving μ ν) {n : ℕ} (W : Fin n → Clopens X) :
    IsClopen (paired f W) := by
  unfold paired
  rw [Set.ofPred_forall]
  exact isClopen_iInter_of_finite fun i =>
    (image_lc (W i).isClopen).isClopen_fiber _

private theorem same_ball {A : Type*} [MetricSpace A] {x y z : A} {ε : ℝ}
    (hx : x ∈ Metric.ball z (ε/2)) (hy : y ∈ Metric.ball z (ε/2)) :
    dist x y < ε := by
  rw [Metric.mem_ball] at hx hy
  have h := dist_triangle x z y
  rw [dist_comm z y] at h
  linarith

/-- Finite paired clopen partitions give a neighborhood basis. Reconnecting
inside the paired cells controls the forward map and its inverse together. -/
theorem exists_paired [ZeroDimensionalSpace X] (f : Preserving μ ν)
    {N : Set (Preserving μ ν)} (hn : N ∈ 𝓝 f) :
    ∃ (n : ℕ) (W : Fin n → Clopens X), (∀ i, W i ≠ ⊥) ∧
      (∀ x, ∃ i, x ∈ W i) ∧ Pairwise (fun i j => Disjoint (W i) (W j)) ∧
      paired f W ⊆ N := by
  let := metrizableSpaceMetric X
  let := metrizableSpaceMetric Y
  obtain ⟨O,hsub,ho,hf⟩ := mem_nhds_iff.mp hn
  obtain ⟨P,hp,rfl⟩ := embedding.isInducing.isOpen_iff.mp ho
  obtain ⟨ε,he,hball⟩ := Metric.mem_nhds_iff.mp (hp.mem_nhds (show pair f ∈ P from hf))
  let B (x : X) := Metric.ball x (ε/2) ∩ f.map ⁻¹' Metric.ball (f.map x) (ε/2)
  have hb (x : X) : IsOpen (B x) :=
    Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage f.map.continuous)
  have cov := IsOpenCover.of_sets hb (Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos he),
      Metric.mem_ball_self (half_pos he)⟩)
  obtain ⟨n,W,hw,hcover,hd⟩ := cov.exists_finite_nonempty_disjoint_clopen_cover
  have cover (x : X) : ∃ i, x ∈ W i := Set.mem_iUnion.mp (hcover (Set.mem_univ x))
  refine ⟨n,W,fun i => (hw i).1,cover,hd,fun g hg => hsub ?_⟩
  apply hball
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  constructor
  · apply (ContinuousMap.dist_lt_iff he).mpr
    intro x
    change dist (g.map x) (f.map x) < ε
    obtain ⟨i,hi⟩ := cover x
    obtain ⟨z,hz⟩ := (hw i).2
    have hm : g.map x ∈ f.map '' (W i : Set X) := (hg i) ▸ Set.mem_image_of_mem g.map hi
    obtain ⟨y,hy,heq⟩ := hm
    rw [← heq]
    exact same_ball (hz hy).2 (hz hi).2
  · apply (ContinuousMap.dist_lt_iff he).mpr
    intro y
    change dist (g.map.symm y) (f.map.symm y) < ε
    obtain ⟨i,hi⟩ := cover (f.map.symm y)
    obtain ⟨z,hz⟩ := (hw i).2
    have hm : y ∈ g.map '' (W i : Set X) := by
      rw [hg i,Homeomorph.image_eq_preimage_symm]
      exact hi
    rw [Homeomorph.image_eq_preimage_symm] at hm
    exact same_ball (hz hm).1 (hz hi).1

section Existence
variable [ZeroDimensionalSpace X] [ZeroDimensionalSpace Y] [Nonempty X] [Nonempty Y]

theorem nonempty_of_splitting [AddCommMonoid Q] (h : Pairing.Splitting μ)
    (g : Pairing.Splitting ν) (he : μ Set.univ = ν Set.univ) :
    Nonempty (Preserving μ ν) := by
  obtain ⟨f,hf⟩ := Pairing.splitting_homeomorph h g he
  exact ⟨⟨f,hf⟩⟩

open Filling in
theorem nonempty_of_filling {J : Type*} {a : J → Set X → ℚ} {b : J → Set Y → ℚ}
    (h : ∀ i, ClopenCharge (a i)) (g : ∀ i, ClopenCharge (b i))
    (ha : Fills a) (hb : Fills b) (he : ∀ i, a i Set.univ = b i Set.univ) :
    Nonempty (Preserving (vector a) (vector b)) := by
  obtain ⟨f,hf⟩ := filling_homeomorph h g ha hb he
  exact ⟨⟨f,fun U hu => funext (hf U hu)⟩⟩
end Existence

namespace Extension
open CycleAvoidance
variable {K : Type*} [TopologicalSpace K]

/-- K consists of the old directed edges. A possible new edge records
both endpoints in source-target order and one of the two directions. -/
abbrev Edge (K X Y : Type*) := K ⊕ (Bool × X × Y)

variable (μ ν) (step : Edge K X Y → Edge K X Y → Prop)

/-- The relation 'step' is the fixed test of concatenation without immediate
reversal. Only the presence of the new edges varies with f. -/
def family : CycleAvoidance.Family (Preserving μ ν) (Edge K X Y) where
  present f := Sum.elim (fun _ => True) (fun p => f.map p.2.1 = p.2.2)
  step := step
  fresh := Set.range Sum.inr

variable {μ ν step}

omit [CompactSpace Y] [MetrizableSpace X] in
theorem closed (hs : IsClosed {p : Edge K X Y × Edge K X Y | step p.1 p.2}) :
    (family μ ν step).ClosedTests := by
  refine ⟨hs,?_⟩
  let e : (Preserving μ ν × Edge K X Y) ≃ₜ
      (Preserving μ ν × K) ⊕ (Preserving μ ν × Bool × X × Y) :=
    Homeomorph.prodSumDistrib
  let T := {p : Preserving μ ν × Edge K X Y | (family μ ν step).present p.1 p.2}
  have h : IsClosed (e.symm ⁻¹' T) := by
    apply isClosed_sum_iff.mpr
    constructor
    · change IsClosed {p : Preserving μ ν × K | True}
      simp
    · have hc : Continuous (fun p : Preserving μ ν × Bool × X × Y => (p.1,p.2.2)) :=
        continuous_fst.prodMk (continuous_snd.comp continuous_snd)
      exact closed_edges.preimage hc
  have he : e ⁻¹' (e.symm ⁻¹' T) = T := by ext p; simp
  have hr := h.preimage e.continuous
  rw [he] at hr
  exact hr

/-- All possible new edges of one source cell, in both directions. -/
def cell (U : Set X) : Set (Edge K X Y) := Sum.inr '' {p : Bool × X × Y | p.2.1 ∈ U}

omit [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y] in
theorem cell_clopen {U : Set X} (hu : IsClopen U) :
    IsClopen (cell (K := K) (Y := Y) U) := by
  have h : IsClopen {p : Bool × X × Y | p.2.1 ∈ U} :=
    hu.preimage (continuous_fst.comp continuous_snd)
  exact ⟨isClosedMap_inr _ h.1,isOpenMap_inr _ h.2⟩

/-- The forbidden relation after deleting a cell's edges. The test (x,y)
need not be a current edge. The intervening steps must all lie outside the
cell and must be present in the graph before the change. -/
def shortReturn (step : Edge K X Y → Edge K X Y → Prop) (f : Preserving μ ν)
    (n : ℕ) (U : Set X) (x : X) (y : Y) : Prop :=
  ∃ (b : Bool) (a : List (Edge K X Y)), 0 < a.length ∧ a.length ≤ n-1 ∧
    (family μ ν step).Gap f (cell U) (.inr (b,x,y)) (.inr (b,x,y)) a

omit [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
  [TopologicalSpace K] in
/-- Changing the matching only on U and avoiding the previously computed
forbidden relation gives one move of the category argument. -/
theorem move {f g : Preserving μ ν} {n : ℕ} {U : Set X}
    (fixed : ∀ x ∉ U, g.map x = f.map x)
    (avoid : ∀ x ∈ U, ¬shortReturn step f n U x (g.map x)) :
    (family μ ν step).Move n (cell U) f g := by
  let D := family μ ν step
  have off : ∀ e ∉ cell U, D.present g e → D.present f e := by
    rintro (e | ⟨b,x,y⟩) ho hp
    · exact hp
    · have hx : x ∉ U := fun hx => ho ⟨(b,x,y),hx,rfl⟩
      exact (fixed x hx).symm.trans hp
  refine ⟨off,?_⟩
  rintro _ ⟨⟨b,x,y⟩,hx,rfl⟩ (hp : g.map x = y) a ⟨hchain,huse,hout⟩ hpos
  subst y
  by_contra! hle
  exact avoid x hx ⟨b,a,hpos,hle,hchain,fun e he => off e (hout e he) (huse e he),hout⟩

/-- The remaining local avoidance problem. One may ask the reconnection
to respect any finite paired partition, with no metric estimates needed. -/
def CanAvoid (μ : Set X → Q) (ν : Set Y → Q) (step : Edge K X Y → Edge K X Y → Prop) : Prop :=
  ∀ (f : Preserving μ ν) (n : ℕ), 2 ≤ n → ∀ U : Set X, IsClopen U →
    ∀ m (W : Fin m → Clopens X), (∀ i, W i ≠ ⊥) → (∀ x, ∃ i, x ∈ W i) →
    Pairwise (fun i j => Disjoint (W i) (W j)) →
    ∃ g ∈ paired f W, (∀ x ∉ U, g.map x = f.map x) ∧
      ∀ x ∈ U, ¬shortReturn step f n U x (g.map x)

/-- The separation problem at the initial map for length n. Only the
initial cells need to be supplied. Their stability is proved in Category. -/
def CanSeparate (μ : Set X → Q) (ν : Set Y → Q)
    (step : Edge K X Y → Edge K X Y → Prop) : Prop :=
  ∀ n, 2 ≤ n → ∀ f ∈ (family μ ν step).Clear (n-1),
    ∃ (m : ℕ) (W : Fin m → Clopens X), (∀ x, ∃ i, x ∈ W i) ∧
      ∀ i, f ∈ (family μ ν step).Separated n (cell (W i : Set X))

/-- The common conclusion for signed and monoid values. Both directions
of the new matching use the same fresh name, so two new edges never
follow one another in a reduced word. -/
theorem dense [CompactSpace K] [ZeroDimensionalSpace X]
    (hs : IsClosed {p : Edge K X Y × Edge K X Y | step p.1 p.2})
    (matching : ∀ a b, ¬step (.inr a) (.inr b))
    (old : (family μ ν step).OldForest)
    (sep : CanSeparate μ ν step) (avoid : CanAvoid μ ν step) :
    Dense (family μ ν step).Forest := by
  apply Family.dense_forest_of_partitions (closed hs) old
  intro n hn f hf
  obtain ⟨m,W,hc,hsep⟩ := sep n hn f hf
  let cells := (List.finRange m).map (fun i => cell (K := K) (Y := Y) (W i : Set X))
  refine ⟨paired f W, (paired_clopen f W).2, fun i => rfl, cells, ?_,?_,?_,?_,?_⟩
  · rintro e ⟨⟨b,x,y⟩,rfl⟩
    obtain ⟨i,hi⟩ := hc x
    exact ⟨cell (W i : Set X),List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,
      (b,x,y),hi,rfl⟩
  · intro c h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact cell_clopen (W i).isClopen
  · intro c h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact hsep i
  · intro g _ c h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩ _ _
    exact matching a b
  · intro U ho _ g hg c h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨k,T,ht,htc,htd,sub⟩ := exists_paired g (ho.mem_nhds hg)
    obtain ⟨p,hp,hoff,havoid⟩ := avoid g n hn _ (W i).isClopen k T ht htc htd
    exact ⟨p,sub hp,move hoff havoid⟩

section Segments
variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E] [CompactSpace E]
  {D : Family M E} {A : Set E}

private def gaps (D : Family M E) (f : M) (A : Set E) (m : ℕ) : Set (E × E) :=
  {p | ∃ a : List E, a.length = m ∧ D.Gap f A p.1 p.2 a}

private theorem gaps_closed (ht : D.ClosedTests) (f : M) (ha : IsClopen A) (m : ℕ) :
    IsClosed (gaps D f A m) := by
  induction m with
  | zero =>
    have eq : gaps D f A 0 = {p : E × E | D.step p.1 p.2} := by
      ext p
      simp [gaps,Family.Gap,Family.Uses]
    exact eq ▸ ht.step
  | succ m ih =>
    let S := {p : (E × E) × E | D.step p.1.1 p.2 ∧ D.present f p.2 ∧
      p.2 ∉ A ∧ (p.2,p.1.2) ∈ gaps D f A m}
    have eq : gaps D f A (m+1) = Prod.fst '' S := by
      ext p
      constructor
      · rintro ⟨_ | ⟨e,a⟩,hl,h⟩
        · simp at hl
        · obtain ⟨hstep,huse,hout⟩ := h
          obtain ⟨hs,hrest⟩ := List.isChain_cons_cons.mp hstep
          exact ⟨(p,e),⟨hs,huse e List.mem_cons_self,hout e List.mem_cons_self,a,
            Nat.succ.inj hl,hrest,fun d hd => huse _ (List.mem_cons_of_mem _ hd),
            fun d hd => hout _ (List.mem_cons_of_mem _ hd)⟩,rfl⟩
      · rintro ⟨⟨p,e⟩,⟨he,hfe,ho,a,hl,hs,hu,hout⟩,rfl⟩
        refine ⟨e :: a,by simp [hl],List.isChain_cons_cons.mpr ⟨he,hs⟩,?_,?_⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | h
          · exact hfe
          · exact hu d h
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | h
          · exact ho
          · exact hout d h
    have hS : IsClosed S := by
      have h₁ : Continuous (fun p : (E × E) × E => (p.1.1,p.2)) := by fun_prop
      have h₂ : Continuous (fun p : (E × E) × E => (f,p.2)) := by fun_prop
      have h₃ : Continuous (fun p : (E × E) × E => (p.2,p.1.2)) := by fun_prop
      exact (ht.step.preimage h₁).inter ((ht.present.preimage h₂).inter
        ((ha.compl.1.preimage continuous_snd).inter (ih.preimage h₃)))
    rw [eq]
    exact isClosedMap_fst_of_compactSpace _ hS

/-- A positive segment of bounded length through edges outside A. -/
def shortGap (D : Family M E) (f : M) (A : Set E) (k : ℕ) : Set (E × E) :=
  {p | ∃ a : List E, 0 < a.length ∧ a.length ≤ k ∧ D.Gap f A p.1 p.2 a}

theorem shortGap_closed (ht : D.ClosedTests) (f : M) (ha : IsClopen A) (k : ℕ) :
    IsClosed (shortGap D f A k) := by
  have eq : shortGap D f A k = ⋃ j : Fin k, gaps D f A (j.val+1) := by
    ext p
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨a,hp,hl,h⟩
      exact ⟨⟨a.length-1,by omega⟩,a,by simp; omega,h⟩
    · rintro ⟨j,a,hj,h⟩
      exact ⟨a,by omega,by omega,h⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun _ => gaps_closed ht f ha _
end Segments

variable [CompactSpace K]

omit [MetrizableSpace X] in
theorem shortReturn_closed (hs : IsClosed {p : Edge K X Y × Edge K X Y | step p.1 p.2})
    (f : Preserving μ ν) (n : ℕ) {U : Set X} (hu : IsClopen U) :
    IsClosed {p : X × Y | shortReturn step f n U p.1 p.2} := by
  have hc := shortGap_closed (closed (μ := μ) (ν := ν) hs) f (cell_clopen hu) (n-1)
  unfold shortReturn
  rw [Set.ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro b
  have h : Continuous (fun p : X × Y => (Sum.inr (b,p) : Edge K X Y)) :=
    continuous_inr.comp (continuous_const.prodMk continuous_id)
  exact hc.preimage (h.prodMk h)

/-- It suffices to rule out short segments at a *single* new edge whose
two directed incidences are opposite. Equal orientations would already
make a shorter cyclically reduced word. -/
def NoTurnaround (μ : Set X → Q) (ν : Set Y → Q)
    (step : Edge K X Y → Edge K X Y → Prop) : Prop :=
  ∀ n, 2 ≤ n → ∀ f ∈ (family μ ν step).Clear (n-1), ∀ (x : X) (b c : Bool), b ≠ c →
    (Sum.inr (b,x,f.map x),Sum.inr (c,x,f.map x)) ∉
      shortGap (family μ ν step) f ∅ (n-2)

omit [MetrizableSpace X] in
/-- Compactness upgrades pointwise separation to a finite clopen partition. -/
theorem separate [ZeroDimensionalSpace X]
    (hs : IsClosed {p : Edge K X Y × Edge K X Y | step p.1 p.2})
    (ht : NoTurnaround μ ν step) : CanSeparate μ ν step := by
  intro n hn f hf
  let D := family μ ν step
  let incid (b : Bool) (x : X) : Edge K X Y := .inr (b,x,f.map x)
  have hc (b : Bool) : Continuous (incid b) :=
    continuous_inr.comp (continuous_const.prodMk (continuous_id.prodMk f.map.continuous))
  let R := shortGap D f ∅ (n-2)
  have hr : IsClosed R := shortGap_closed (closed hs) f isClopen_empty _
  let good := {p : X × X | ∀ b c, (incid b p.1,incid c p.2) ∉ R}
  have ho : IsOpen good := by
    unfold good
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun c =>
      hr.isOpen_compl.preimage (((hc b).comp continuous_fst).prodMk ((hc c).comp continuous_snd))
  have diag (x : X) : (x,x) ∈ good := by
    intro b c
    by_cases he : b = c
    · subst c
      rintro ⟨a,hp,hl,hs',hu,_⟩
      have cyc : D.Cycle (incid b x :: a) :=
        (Family.cycle_cons _ _).mpr ⟨by simp only [List.length_cons]; omega,hs'⟩
      have used : D.Uses f (incid b x :: a) := by
        intro e h
        rcases List.mem_cons.mp h with rfl | h'
        · exact (rfl : f.map x = f.map x)
        · exact hu e h'
      have hlt := hf _ cyc used
      rw [List.length_cons] at hlt
      omega
    · exact ht n hn f hf x b c he
  have near (x : X) : ∃ A : Set X, IsOpen A ∧ x ∈ A ∧ A ×ˢ A ⊆ good := by
    obtain ⟨u,v,hu,hv,hux,hvx,h⟩ := isOpen_prod_iff.mp ho x x (diag x)
    exact ⟨u ∩ v,hu.inter hv,⟨hux,hvx⟩,fun p hp => h ⟨hp.1.1,hp.2.2⟩⟩
  choose A ha hx hgood using near
  have cov := IsOpenCover.of_sets ha (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  obtain ⟨m,W,hw,hcover,_⟩ := cov.exists_finite_nonempty_disjoint_clopen_cover
  refine ⟨m,W,fun x => Set.mem_iUnion.mp (hcover (Set.mem_univ x)),fun i => ?_⟩
  rintro _ ⟨⟨b,x,y⟩,h₁,rfl⟩ _ ⟨⟨c,z,t⟩,h₂,rfl⟩
    (rfl : f.map x = y) (rfl : f.map z = t) a ⟨hs',hu,_⟩ hp
  obtain ⟨w,hsub⟩ := (hw i).2
  have hgz : (x,z) ∈ good := hgood w ⟨hsub h₁,hsub h₂⟩
  by_contra! hle
  exact hgz b c ⟨a,hp,hle,hs',hu,fun _ _ => Set.notMem_empty _⟩

/-- A preserving extension avoiding every finite cycle, given the pointwise
path condition and the local operation on an individual clopen cell. -/
theorem exists_forest [ZeroDimensionalSpace X] (h : Nonempty (Preserving μ ν))
    (hs : IsClosed {p : Edge K X Y × Edge K X Y | step p.1 p.2})
    (matching : ∀ a b, ¬step (.inr a) (.inr b))
    (old : (family μ ν step).OldForest)
    (ht : NoTurnaround μ ν step) (avoid : CanAvoid μ ν step) :
    ∃ f : Preserving μ ν, ∀ w, (family μ ν step).Cycle w →
      (family μ ν step).Uses f w → False :=
  (dense hs matching old (separate hs ht) avoid).nonempty

/-- Endpoint conditions on the named directed edges. The converse direction
of the step test is required only for edges actually present together.
Different potential new edges may have the same source. -/
structure WalkLaw (V : Type*) (μ : Set X → Q) (ν : Set Y → Q)
    (step : Edge K X Y → Edge K X Y → Prop) where
  src : Edge K X Y → V
  dst : Edge K X Y → V
  rev : Edge K X Y → Edge K X Y
  invol : Function.Involutive rev
  reverse : ∀ e, src (rev e) = dst e
  fresh : ∀ b x y, rev (.inr (b,x,y)) = .inr (!b,x,y)
  loopless : ∀ e, src e ≠ dst e
  follow : ∀ e d, step e d → dst e = src d ∧ d ≠ rev e
  join : ∀ f e d, (family μ ν step).present f e → (family μ ν step).present f d →
    dst e = src d → d ≠ rev e → step e d

variable {V : Type*}

omit [CompactSpace X] [CompactSpace Y] [CompactSpace K] [TopologicalSpace K]
  [MetrizableSpace X] [MetrizableSpace Y] in
/-- Strip inverse end pairs from a nonempty reduced closed walk. It either
closes cyclically at the first cut, or a strictly shorter middle would
contradict the induction hypothesis. This includes parallel edges. -/
theorem WalkLaw.noTurnaround (L : WalkLaw V μ ν step) : NoTurnaround μ ν step := by
  intro n hn f hf x b c hbc
  let D := family μ ν step
  have noReturn (a : List (Edge K X Y)) (e : Edge K X Y) (hl : a.length ≤ n - 2)
      (hs : (e :: (a ++ [L.rev e])).IsChain step) (hu : D.Uses f a) : False := by
    induction a using List.bidirectionalRec generalizing e with
    | nil =>
      exact (L.follow _ _ (List.isChain_pair.mp hs)).2 rfl
    | singleton i =>
      obtain ⟨hei,hir⟩ := List.isChain_cons_cons.mp hs
      have h₁ := (L.follow _ _ hei).1
      have h₂ := (L.follow _ _ (List.isChain_pair.mp hir)).1
      exact L.loopless i (h₁.symm.trans ((L.reverse e).symm.trans h₂.symm))
    | cons_append i a j ih =>
      rw [List.cons_append,List.append_assoc,List.cons_append,List.nil_append] at hs
      obtain ⟨hei,h⟩ := List.isChain_cons_cons.mp hs
      obtain ⟨hmid,hjr,_⟩ := List.isChain_cons_append_cons_cons.mp h
      have h₁ := (L.follow _ _ hei).1
      have h₂ := (L.follow _ _ hjr).1
      have close : L.dst j = L.src i := h₂.trans ((L.reverse e).trans h₁)
      have hlen := hl
      simp only [List.length_cons,List.length_append,List.length_nil] at hlen
      by_cases hr : i = L.rev j
      · have hrev := (congrArg L.rev hr).trans (L.invol j)
        refine ih i (by omega) (by rw [hrev]; exact hmid) ?_
        exact fun d hd => hu d (List.mem_cons_of_mem _ (List.mem_append_left _ hd))
      · have hji := L.join f j i (hu j (by simp)) (hu i (by simp)) close hr
        have cyc : D.Cycle (i :: (a ++ [j])) := by
          apply (Family.cycle_cons _ _).mpr
          refine ⟨by simp,?_⟩
          rw [List.append_assoc,List.cons_append,List.nil_append]
          exact List.isChain_cons_append_cons_cons.mpr ⟨hmid,hji,.singleton _⟩
        exact (hf _ cyc hu).not_ge (hl.trans (by omega))
  rintro ⟨a,_,hl,hs,hu,_⟩
  have he : (!b) = c := by
    cases b <;> cases c <;> first | rfl | exact (hbc rfl).elim
  exact noReturn a (.inr (b,x,f.map x)) hl (by rw [L.fresh,he]; exact hs) hu

/-- Lemmas 4 and 8 after the local avoidance construction. Nonemptiness
comes from 'nonempty_of_filling' or 'nonempty_of_splitting'. The remaining
'CanAvoid' input concerns a single cell and a finite paired partition.
The old forest, the named step tests and the endpoint laws are all explicit. -/
theorem WalkLaw.extension [ZeroDimensionalSpace X] (L : WalkLaw V μ ν step)
    (h : Nonempty (Preserving μ ν))
    (hs : IsClosed {p : Edge K X Y × Edge K X Y | step p.1 p.2})
    (matching : ∀ a b, ¬step (.inr a) (.inr b))
    (old : (family μ ν step).OldForest) (avoid : CanAvoid μ ν step) :
    ∃ f : Preserving μ ν, ∀ w, (family μ ν step).Cycle w →
      (family μ ν step).Uses f w → False :=
  exists_forest h hs matching old L.noTurnaround avoid

end Extension
end Preserving
end Paper2
