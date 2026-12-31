import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Paper2.Spectra
import Paper2.Completion

/-!
# Proper recoloring by clopen tests (§7.3)

An old name may have different colors on different pieces of its domain.
The two ends of each edge agree on its new color. Distinct incident edges
must receive distinct colors. We glue the pieces with each new color and
prove that the resulting graph has the same underlying simple graph.

The clopen pieces give a reversible change of labels. The transfer results
work in either direction, including pulling a Borel load on the recolored
graph back to the original named edges.
-/

noncomputable section
open Classical Filter

namespace Paper2.Graph

variable {V I J : Type*} [TopologicalSpace V] {G : Graph V I} {H : Graph V J}

/-- A clopen correspondence between two presentations of the same edges.
The cell (i,j) consists of all endpoints where name i becomes name j. -/
structure Relabel (G : Graph V I) (H : Graph V J) where
  cell : I → J → Set V
  clopen : ∀ i j, IsClopen (cell i j)
  left : G.left = H.left
  source : ∀ i x, x ∈ G.active i ↔ ∃ j, x ∈ cell i j
  target : ∀ j x, x ∈ H.active j ↔ ∃ i, x ∈ cell i j
  turn : ∀ i j x, x ∈ cell i j → G.turn i x = H.turn j x

namespace Relabel

variable (R : Relabel G H)

def symm : Relabel H G where
  cell j i := R.cell i j
  clopen j i := R.clopen i j
  left := R.left.symm
  source := R.target
  target := R.source
  turn j i x hx := (R.turn i j x hx).symm

theorem old {i j x} (hx : x ∈ R.cell i j) : x ∈ G.active i :=
  (R.source _ _).mpr ⟨j, hx⟩

theorem new {i j x} (hx : x ∈ R.cell i j) : x ∈ H.active j :=
  (R.target _ _).mpr ⟨i, hx⟩

theorem unique {i k j x} (hi : x ∈ R.cell i j) (hk : x ∈ R.cell k j) : i = k :=
  G.unique x i k (R.old hi) (R.old hk) ((R.turn _ _ _ hi).trans (R.turn _ _ _ hk).symm)

theorem stays {i j x} (hx : x ∈ R.cell i j) : H.turn j x ∈ R.cell i j := by
  obtain ⟨k, hk⟩ := (R.target j _).mp (H.stays _ _ (R.new hx))
  have he : k = i := by
    apply G.unique _ _ _ (R.old hk)
    · rw [← R.turn _ _ _ hx]
      exact G.stays _ _ (R.old hx)
    · rw [R.turn _ _ _ hk, H.invol, ← R.turn _ _ _ hx, G.invol]
  exact he ▸ hk

include R

theorem le_graph : G.graph ≤ H.graph := by
  rintro x y ⟨i, hi, rfl⟩
  obtain ⟨j, hj⟩ := (R.source i x).mp hi
  exact ⟨j, R.new hj, (R.turn _ _ _ hj).symm⟩

theorem graph_eq : H.graph = G.graph := le_antisymm R.symm.le_graph R.le_graph

theorem acyclic (ha : G.graph.IsAcyclic) : H.graph.IsAcyclic := by
  rw [R.graph_eq]
  exact ha

theorem minimal (hm : G.Minimal) : H.Minimal := by
  unfold Minimal at *
  rwa [R.graph_eq]

end Relabel

/-- A palette assignment need only be locally constant on the active
domain of each name. Its values elsewhere are ignored. -/
structure Recoloring (G : Graph V I) (J : Type*) where
  color : V → I → J
  locally : ∀ i, IsLocallyConstant (fun x : G.active i => color x.val i)
  same : ∀ x i, x ∈ G.active i → color (G.turn i x) i = color x i
  proper : ∀ x i k, x ∈ G.active i → x ∈ G.active k → color x i = color x k → i = k

namespace Recoloring

variable (C : Recoloring G J)

def part (i : I) (j : J) : Set V := {x | x ∈ G.active i ∧ C.color x i = j}

theorem clopen_part (i : I) (j : J) : IsClopen (C.part i j) := by
  let U : Set (G.active i) := {x | C.color x.val i = j}
  have hU : IsClopen U := (C.locally i).isClopen_fiber j
  have he : C.part i j = Subtype.val '' U := by
    ext x
    exact ⟨fun ⟨h, e⟩ => ⟨⟨x,h⟩, e, rfl⟩, fun ⟨y,hy,he⟩ => he ▸ ⟨y.property,hy⟩⟩
  rw [he]
  exact ⟨(G.clopen i).1.isClosedMap_subtypeVal _ hU.1,
    (G.clopen i).2.isOpenMap_subtypeVal _ hU.2⟩

def domain (j : J) : Set V := {x | ∃ i, x ∈ C.part i j}

theorem clopen_domain [Finite I] (j : J) : IsClopen (C.domain j) := by
  have e : C.domain j = ⋃ i, C.part i j := by ext; simp [domain]
  rw [e]
  exact isClopen_iUnion_of_finite fun i => C.clopen_part i j

private def move (j : J) (x : V) : V :=
  if h : ∃ i, x ∈ C.part i j then G.turn h.choose x else x

private theorem move_on {i j x} (h : x ∈ C.part i j) : C.move j x = G.turn i x := by
  have hx : ∃ k, x ∈ C.part k j := ⟨i, h⟩
  have hy := hx.choose_spec
  rw [move, dite_eq_left hx, C.proper x _ _ hy.1 h.1 (hy.2.trans h.2.symm)]

private theorem moves_to {i j x} (h : x ∈ C.part i j) : C.move j x ∈ C.part i j := by
  rw [C.move_on h]
  exact ⟨G.stays i x h.1, (C.same x i h.1).trans h.2⟩

private theorem invol (j : J) : Function.Involutive (C.move j) := by
  intro x
  by_cases hx : x ∈ C.domain j
  · obtain ⟨i, hi⟩ := hx
    rw [C.move_on (C.moves_to hi), C.move_on hi, G.invol]
  · have ho : C.move j x = x := dite_eq_right hx
    rw [ho, ho]

variable [Finite I]

private theorem continuous_move (j : J) : Continuous (C.move j) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ C.domain j
  · obtain ⟨i, hi⟩ := hx
    have hc : ContinuousOn (C.move j) (C.part i j) :=
      (G.turn i).continuous.continuousOn.congr fun _ h => C.move_on h
    exact hc.continuousAt ((C.clopen_part i j).2.mem_nhds hi)
  · have hc : ContinuousOn (C.move j) (C.domain j)ᶜ :=
      continuousOn_id.congr fun _ h => dite_eq_right h
    exact hc.continuousAt ((C.clopen_domain j).compl.2.mem_nhds hx)

/-- Unite the old matching pieces with a common color and fix the
complement of the resulting clopen domain. -/
def graph : Graph V J where
  left := G.left
  left_clopen := G.left_clopen
  active := C.domain
  clopen := C.clopen_domain
  turn j := {
    toFun := C.move j
    invFun := C.move j
    left_inv := C.invol j
    right_inv := C.invol j
    continuous_toFun := C.continuous_move j
    continuous_invFun := C.continuous_move j
  }
  invol j := C.invol j
  stays j _ h := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, C.moves_to hi⟩
  changes j x h := by
    obtain ⟨i, hi⟩ := h
    change C.move j x ∈ G.left ↔ _
    rw [C.move_on hi]
    exact G.changes _ _ hi.1
  unique x j k hj hk he := by
    obtain ⟨i, hi⟩ := hj
    obtain ⟨l, hl⟩ := hk
    change C.move j x = C.move k x at he
    rw [C.move_on hi, C.move_on hl] at he
    obtain rfl := G.unique _ _ _ hi.1 hl.1 he
    exact hi.2.symm.trans hl.2

def relabel : Relabel G C.graph where
  cell := C.part
  clopen := C.clopen_part
  left := rfl
  source _ _ := ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h⟩ => h.1⟩
  target _ _ := Iff.rfl
  turn _ _ _ h := (C.move_on h).symm

@[simp] theorem left : C.graph.left = G.left := rfl

theorem active_iff (x : V) (j : J) :
    x ∈ C.graph.active j ↔ ∃ i, x ∈ G.active i ∧ C.color x i = j := Iff.rfl

theorem turn_eq {x i} (h : x ∈ G.active i) :
    C.graph.turn (C.color x i) x = G.turn i x := C.move_on ⟨h, rfl⟩

end Recoloring

namespace Relabel

variable (R : Relabel G H) {α : Type*} [Zero α] {w : V → I → α}

/-- Move arbitrary edge marks to the corresponding names, with zero
on inactive names. No operation on the marks is needed. -/
def push (w : V → I → α) (x : V) (j : J) : α :=
  if h : ∃ i, x ∈ R.cell i j then w x h.choose else 0

theorem push_on {i j x} (hx : x ∈ R.cell i j) (w : V → I → α) :
    R.push w x j = w x i := by
  have h : ∃ i, x ∈ R.cell i j := ⟨i, hx⟩
  rw [push, dite_eq_left h, R.unique h.choose_spec hx]

theorem push_off {j x} (hx : x ∉ H.active j) (w : V → I → α) : R.push w x j = 0 :=
  dite_eq_right (mt (R.target j x).mpr hx)

theorem valid (h : G.Valid w) : H.Valid (R.push w) := by
  refine ⟨fun _ _ hx => R.push_off hx w, ?_⟩
  intro x j hx
  obtain ⟨i, hi⟩ := (R.target j x).mp hx
  rw [R.push_on (R.stays hi), R.push_on hi, ← R.turn _ _ _ hi]
  exact h.symm _ _ (R.old hi)

theorem recover (h : G.Valid w) : R.symm.push (R.push w) = w := by
  funext x i
  by_cases hx : x ∈ G.active i
  · obtain ⟨j, hj⟩ := (R.source i x).mp hx
    have hc : x ∈ R.symm.cell j i := hj
    rw [R.symm.push_on hc, R.push_on hj]
  · rw [R.symm.push_off hx, h.off _ _ hx]

theorem locally [Finite J] (h : IsLocallyConstant w) : IsLocallyConstant (R.push w) := by
  apply locallyConstant_pi
  intro j
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  by_cases hx : x ∈ H.active j
  · obtain ⟨i, hi⟩ := (R.target j x).mp hx
    filter_upwards [(R.clopen i j).2.mem_nhds hi, h.eventually_eq x] with y hy he
    exact (R.push_on hy w).trans ((congrFun he i).trans (R.push_on hi w).symm)
  · filter_upwards [(H.clopen j).compl.2.mem_nhds hx] with y hy
    exact (R.push_off hy w).trans (R.push_off hx w).symm

theorem baire [Finite J] (h : BaireOne w) : BaireOne (R.push w) := by
  obtain ⟨a, ha, hh⟩ := h
  refine ⟨fun n => R.push (a n), fun n => R.locally (ha n), fun x => ?_⟩
  filter_upwards [hh x] with n hn
  funext j
  simp only [push, hn]

/-- Measurability follows from a finite decomposition into clopen cells.
Applied to R.symm this pulls back any Borel load on the recolored graph. -/
theorem measurable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace α]
    [Finite I] (h : Measurable w) : Measurable (R.push w) := by
  apply Measurable.of_eval
  intro j S hS
  have he : (fun x => R.push w x j) ⁻¹' S =
      (⋃ i, R.cell i j ∩ ((fun x => w x i) ⁻¹' S)) ∪
        (H.active j)ᶜ ∩ ((fun _ : V => (0 : α)) ⁻¹' S) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff]
    constructor
    · intro hx
      by_cases hj : x ∈ H.active j
      · obtain ⟨i, hi⟩ := (R.target j x).mp hj
        exact Or.inl ⟨i, hi, by rwa [R.push_on hi] at hx⟩
      · exact Or.inr ⟨hj, by rwa [R.push_off hj] at hx⟩
    · rintro (⟨i, hi, hw⟩ | ⟨hj, hz⟩)
      · rwa [R.push_on hi]
      · rwa [R.push_off hj]
  rw [he]
  exact (MeasurableSet.iUnion fun i => (R.clopen i j).2.measurableSet.inter
    (((measurable_pi_apply i).comp h) hS)).union
      ((H.clopen j).compl.2.measurableSet.inter (measurable_const hS))

end Relabel

namespace Relabel

variable (R : Relabel G H) [Fintype I]

include R

/-- A clopen set of one new color is a disjoint union of its old color
pieces. Hence each invariant clopen value survives recoloring. -/
theorem invariant {Q : Type*} [AddCommMonoid Q] {μ : Set V → Q}
    (hμ : Avoidance.ClopenValue μ) (h : ∀ r ∈ G.pairs, μ r.1 = μ r.2) :
    ∀ r ∈ H.pairs, μ r.1 = μ r.2 := by
  rintro ⟨U, W⟩ ⟨j, hu, hs, he⟩
  change W = H.turn j '' U at he
  subst W
  let D (i : I) := U ∩ R.cell i j
  have hd (i) : IsClopen (D i) := hu.inter (R.clopen i j)
  have dis : Pairwise fun i k => Disjoint (D i) (D k) :=
    fun _ _ hne => Set.disjoint_left.mpr fun _ hi hk => hne (R.unique hi.2 hk.2)
  have cover : (⋃ i, D i) = U := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · exact fun ⟨_, hx⟩ => hx.1
    · intro hx
      obtain ⟨i, hi⟩ := (R.target j x).mp (hs hx).1
      exact ⟨i, hx, hi⟩
  have him (i) : IsClopen (H.turn j '' D i) :=
    ⟨(H.turn j).isClosedMap _ (hd i).1, (H.turn j).isOpenMap _ (hd i).2⟩
  have dim : Pairwise fun i k => Disjoint (H.turn j '' D i) (H.turn j '' D k) := by
    intro i k hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact Set.disjoint_left.mp (dis hne) hx ((H.turn j).injective he ▸ hy)
  change μ U = μ (H.turn j '' U)
  rw [← cover, Set.image_iUnion, hμ.sum _ hd dis, hμ.sum _ him dim]
  apply Finset.sum_congr rfl
  intro i _
  apply h (D i, H.turn j '' D i)
  refine ⟨i, hd i, ?_, ?_⟩
  · intro x hx
    exact ⟨R.old hx.2, R.left.symm ▸ (hs hx.1).2⟩
  · exact Set.image_congr fun _ hx => (R.turn _ _ _ hx.2).symm

theorem probability [Fintype J] : HasInvariantProb H.pairs ↔ HasInvariantProb G.pairs := by
  constructor
  · rintro ⟨μ, hv, hi⟩
    exact ⟨μ, hv, R.symm.invariant (prob_value hv) hi⟩
  · rintro ⟨μ, hv, hi⟩
    exact ⟨μ, hv, R.invariant (prob_value hv) hi⟩

end Relabel

namespace Relabel

variable (R : Relabel G H) [Fintype I] [Fintype J]

omit [Fintype J] in
private theorem as_sum {α : Type*} [AddCommMonoid α] (w : V → I → α) (x : V) (j : J) :
    R.push w x j = ∑ i, if x ∈ R.cell i j then w x i else 0 := by
  by_cases hj : x ∈ H.active j
  · obtain ⟨i, hi⟩ := (R.target j x).mp hj
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), R.push_on hi, ite_eq_left hi]
    exact fun k _ hn => ite_eq_right fun hk => hn (R.unique hk hi)
  · rw [R.push_off hj]
    exact (Finset.sum_eq_zero fun _ _ => ite_eq_right fun hi => hj (R.new hi)).symm

/-- The star has the same total after relabeling, also for vector marks
and signed weights. -/
theorem total {α : Type*} [AddCommMonoid α] {w : V → I → α} (h : G.Valid w) (x : V) :
    ∑ j, R.push w x j = ∑ i, w x i := by
  simp_rw [R.as_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x ∈ G.active i
  · obtain ⟨j, hj⟩ := (R.source i x).mp hx
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j), ite_eq_left hj]
    exact fun k _ hn => ite_eq_right fun hk =>
      hn (R.symm.unique (i := k) (k := j) (j := i) (x := x) hk hj)
  · rw [h.off _ _ hx]
    simp

omit [Fintype I] [Fintype J] in
theorem unit : R.push G.unitLoad = H.unitLoad := by
  funext x j
  by_cases hx : x ∈ H.active j
  · obtain ⟨i, hi⟩ := (R.target j x).mp hx
    rw [R.push_on hi]
    simp [unitLoad, R.old hi, hx]
  · rw [R.push_off hx]
    simp [unitLoad, hx]

include R in
theorem regular {d : ℕ} (hr : G.Regular d) : H.Regular d := by
  intro x
  rw [← R.unit, R.total G.valid_unit, hr x]

variable {k : ℕ} {A : Set V} {w : V → I → ℕ}

theorem perfect (h : G.Perfect w k) : H.Perfect (R.push w) k :=
  ⟨R.valid h.toValid, fun x => (R.total h.toValid x).trans (h.total x)⟩

theorem capacity (h : G.Capacity A w k) : H.Capacity A (R.push w) k :=
  ⟨R.valid h.toValid, fun x hx => by rw [R.total h.toValid]; exact h.source x hx,
    fun x hx => by rw [R.total h.toValid]; exact h.target x hx⟩

theorem offers (h : G.Offers A w k) : H.Offers A (R.push w) k :=
  ⟨R.valid h.toValid, R.locally h.lc,
    fun x hx => by rw [R.total h.toValid]; exact h.source x hx,
    fun x hx => by rw [R.total h.toValid]; exact h.target x hx⟩

include R

theorem clopen_eq : H.clopenSpectrum = G.clopenSpectrum := by
  ext k
  constructor
  · rintro ⟨w, hw, hl⟩
    exact ⟨_, R.symm.perfect hw, R.symm.locally hl⟩
  · rintro ⟨w, hw, hl⟩
    exact ⟨_, R.perfect hw, R.locally hl⟩

theorem baire_eq : H.baireSpectrum = G.baireSpectrum := by
  ext k
  constructor
  · rintro ⟨w, hw, hl⟩
    exact ⟨_, R.symm.perfect hw, R.symm.baire hl⟩
  · rintro ⟨w, hw, hl⟩
    exact ⟨_, R.perfect hw, R.baire hl⟩

theorem clopen_coverage (A : Set V) : H.clopenCoverage A = G.clopenCoverage A := by
  ext k
  exact ⟨fun ⟨_, hw⟩ => ⟨_, R.symm.offers hw⟩, fun ⟨_, hw⟩ => ⟨_, R.offers hw⟩⟩

/-- Clopen routes also transfer, since each one-edge move is specified
by its incident totals on the two sides of the graph. -/
theorem route {p q : V → ℕ} (r : G.Route p q) : H.Route p q := by
  induction r with
  | refl h => exact .refl h
  | edge hw hl =>
    simpa only [R.total hw, R.left] using Route.edge (R.valid hw) (R.locally hl)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij
  | add _ _ ih ij => exact ih.add ij

theorem word_eq : H.wordSpectrum = G.wordSpectrum := by
  ext k
  change H.Route (stack H.left k) (stack H.leftᶜ k) ↔ G.Route (stack G.left k) (stack G.leftᶜ k)
  rw [R.left]
  exact ⟨R.symm.route, R.route⟩

variable [MeasurableSpace V] [BorelSpace V]

theorem borel_eq : H.borelSpectrum = G.borelSpectrum := by
  ext k
  constructor
  · rintro ⟨w, hw, hm⟩
    exact ⟨_, R.symm.perfect hw, R.symm.measurable hm⟩
  · rintro ⟨w, hw, hm⟩
    exact ⟨_, R.perfect hw, R.measurable hm⟩

theorem borel_coverage (A : Set V) : H.borelCoverage A = G.borelCoverage A := by
  ext k
  constructor
  · rintro ⟨w, hw, hm⟩
    exact ⟨_, R.symm.capacity hw, R.symm.measurable hm⟩
  · rintro ⟨w, hw, hm⟩
    exact ⟨_, R.capacity hw, R.measurable hm⟩

theorem lists {S : AddSubmonoid ℕ} (h : G.EdgeLists S) : H.EdgeLists S := by
  refine ⟨R.borel_eq.trans h.perfect, R.baire_eq.trans h.baire, ?_, ?_⟩
  · intro U hu
    exact (R.clopen_coverage U).trans (h.clopen U (by rwa [R.left]))
  · intro U hu
    exact (R.borel_coverage U).trans (h.borel U (by rwa [R.left]))

end Relabel

namespace Recoloring

/-- Constructor from the literal clopen tests for the entries of the
color table. Only the tests restricted to active names need to be clopen. -/
def of_tests (G : Graph V I) (c : V → I → J)
    (hc : ∀ i j, IsClopen {x | x ∈ G.active i ∧ c x i = j})
    (he : ∀ x i, x ∈ G.active i → c (G.turn i x) i = c x i)
    (hp : ∀ x i k, x ∈ G.active i → x ∈ G.active k → c x i = c x k → i = k) :
    Recoloring G J where
  color := c
  locally i := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have hs := (hc i (c x.val i)).preimage (continuous_subtypeVal (p := (· ∈ G.active i)))
    filter_upwards [hs.2.mem_nhds (show x ∈ _ from ⟨x.property, rfl⟩)] with y hy
    exact hy.2
  same := he
  proper := hp

variable (C : Recoloring G J) [Finite I]

theorem turn_off {x : V} {j : J} (h : x ∉ C.graph.active j) : C.graph.turn j x = x :=
  dite_eq_right h

/-- On each old edge, pushing its mark really does put that mark at
the prescribed new color. -/
theorem push_at {α : Type*} [Zero α] {x : V} {i : I} (hx : x ∈ G.active i)
    (w : V → I → α) : C.relabel.push w x (C.color x i) = w x i :=
  C.relabel.push_on (i := i) ⟨hx, rfl⟩ w

theorem pull_at {α : Type*} [Zero α] {x : V} {i : I} (hx : x ∈ G.active i)
    (w : V → J → α) : C.relabel.symm.push w x i = w x (C.color x i) :=
  C.relabel.symm.push_on (i := C.color x i) ⟨hx, rfl⟩ w

end Recoloring

namespace Recoloring

variable (C : Recoloring G J) [Fintype I] [Fintype J]

/-- The local vector markings used to realize generators in §8.1
retain all incident sums in the new palette. -/
theorem marks {α : Type*} [AddCommMonoid α] {w : V → I → α}
    (hw : G.Valid w) (hl : IsLocallyConstant w) {g : V → α}
    (hg : ∀ x, ∑ i, w x i = g x) :
    ∃ u : V → J → α, C.graph.Valid u ∧ IsLocallyConstant u ∧ (∀ x, ∑ j, u x j = g x) ∧
      ∀ x i, x ∈ G.active i → u x (C.color x i) = w x i :=
  ⟨C.relabel.push w, C.relabel.valid hw, C.relabel.locally hl,
    fun x => (C.relabel.total hw x).trans (hg x), fun _ _ hx => C.push_at hx w⟩

/-- The old-tree bound may be applied before recoloring. Every Borel
capacity function on the final graph gives one in the original names
with the identical load on each edge. -/
theorem pull_capacity [MeasurableSpace V] [BorelSpace V] {A : Set V} {k : ℕ} {u : V → J → ℕ}
    (hu : C.graph.Capacity A u k) (hm : Measurable u) :
    ∃ w : V → I → ℕ, G.Capacity A w k ∧ Measurable w ∧
      ∀ x i, x ∈ G.active i → w x i = u x (C.color x i) :=
  ⟨C.relabel.symm.push u, C.relabel.symm.capacity hu, C.relabel.symm.measurable hm,
    fun _ _ hx => C.pull_at hx u⟩

end Recoloring

end Paper2.Graph

