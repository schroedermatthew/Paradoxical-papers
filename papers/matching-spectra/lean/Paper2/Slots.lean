import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Paper2.Graph

/-!
# Paper 2, Section 1.1. Counting instead of pairing

A row of instructions records one color and one partner copy for each copy of
the vertex. A fixed numbering of the slots of each possible load row lets the
two endpoints match slots of equal rank. Conversely the copies using a given
color form a fiber, in bijection with the opposite fiber.
-/

noncomputable section

open Classical Filter Topology

namespace Paper2

variable {V I : Type*} [TopologicalSpace V] {k : ℕ}

namespace Graph

/-- The actual instructions at a vertex, one per copy. -/
abbrev Instructions (I : Type*) (k : ℕ) := Fin k → I × Fin k

/-- A perfect matching on the copies uses present colors and reverses every
instruction at the partner copy. -/
structure IsMatching (G : Graph V I) (u : V → Instructions I k) : Prop where
  active : ∀ x a, x ∈ G.active (u x a).1
  back : ∀ x a, u (G.turn (u x a).1 x) (u x a).2 = ((u x a).1, a)

variable {G : Graph V I} {u : V → Instructions I k}

/-- An instruction row determines the partner of each vertex of the copied graph. -/
def partner (G : Graph V I) (u : V → Instructions I k) (p : V × Fin k) : V × Fin k :=
  (G.turn (u p.1 p.2).1 p.1, (u p.1 p.2).2)

theorem IsMatching.involutive (h : G.IsMatching u) : Function.Involutive (G.partner u) := by
  rintro ⟨x,a⟩
  simp only [partner, h.back, G.invol]

theorem IsMatching.adj (h : G.IsMatching u) (p : V × Fin k) :
    G.graph.Adj p.1 (G.partner u p).1 :=
  ⟨(u p.1 p.2).1, h.active _ _, rfl⟩

theorem IsMatching.undo (h : G.IsMatching u) {x : V} {a : Fin k} {i : I}
    (he : (u x a).1 = i) : u (G.turn i x) (u x a).2 = (i, a) := by
  rw [← he]
  exact h.back x a

/-- The load on color `i` counts the copies using that color. -/
def counts (v : Instructions I k) (i : I) : ℕ :=
  Fintype.card {a : Fin k // (v a).1 = i}

theorem IsMatching.counts_eq (h : G.IsMatching u) (x : V) (i : I) :
    counts (u (G.turn i x)) i = counts (u x) i := by
  let f : {a : Fin k // (u x a).1 = i} → {b : Fin k // (u (G.turn i x) b).1 = i} :=
    fun a => ⟨(u x a.val).2, congrArg Prod.fst (h.undo a.property)⟩
  have hinj : Function.Injective f := by
    intro a b he
    have h1 : (u x a.val).2 = (u x b.val).2 := congrArg Subtype.val he
    have h2 := h.undo a.property
    rw [h1, h.undo b.property] at h2
    exact Subtype.ext (congrArg Prod.snd h2.symm)
  have hsurj : Function.Surjective f := by
    intro b
    have hb := h.undo b.property
    rw [G.invol] at hb
    refine ⟨⟨(u (G.turn i x) b.val).2, congrArg Prod.fst hb⟩, ?_⟩
    exact Subtype.ext (congrArg Prod.snd hb)
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm

variable [Fintype I]

/-- Counting the instructions gives symmetric loads of total `k`. -/
theorem IsMatching.perfect (h : G.IsMatching u) : G.Perfect (counts ∘ u) k := by
  refine ⟨⟨fun x i hi => ?_, fun x i _ => h.counts_eq x i⟩, fun x => ?_⟩
  · change Fintype.card {a : Fin k // (u x a).1 = i} = 0
    exact Fintype.card_eq_zero_iff.2 ⟨fun a => hi (a.property ▸ h.active x a.val)⟩
  · simpa only [Fintype.card_sigma, Fintype.card_fin, counts, Function.comp_apply] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv fun a => (u x a).1)

namespace Perfect

/-- Numbering the slots of a load row. A slot consists of a color and a rank
strictly below that color's load. The numbering depends only on the row. -/
def numbering (r : I → ℕ) (hr : ∑ i, r i = k) :
    Fin k ≃ {q : I × ℕ // q.2 < r q.1} :=
  let e : Fin k ≃ Σ i, Fin (r i) :=
    Fintype.equivOfCardEq (by simp [hr])
  e.trans
    { toFun := fun z => ⟨(z.1, z.2.val), z.2.isLt⟩
      invFun := fun z => ⟨z.val.1, z.val.2, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {w : V → I → ℕ} (h : G.Perfect w k)

/-- The slot occupied by copy `a` at `x`. -/
def slot (x : V) (a : Fin k) : I × ℕ := (numbering (w x) (h.total x) a).val

theorem slot_injective (x : V) : Function.Injective (h.slot x) :=
  fun _ _ he => (numbering (w x) (h.total x)).injective (Subtype.ext he)

theorem slot_congr {x y : V} (he : w x = w y) : h.slot x = h.slot y := by
  have aux : ∀ (r s : I → ℕ) (hr : ∑ i, r i = k) (hs : ∑ i, s i = k), r = s →
      (fun a => (numbering r hr a).val) = (fun a => (numbering s hs a).val) := by
    rintro r _ hr hs rfl
    rfl
  exact aux _ _ (h.total x) (h.total y) he

theorem slot_active (x : V) (a : Fin k) : x ∈ G.active (h.slot x a).1 := by
  have hlt : (h.slot x a).2 < w x (h.slot x a).1 := (numbering _ (h.total x) a).property
  by_contra hno
  rw [h.off _ _ hno] at hlt
  exact Nat.not_lt_zero _ hlt

/-- The two endpoints of a matched edge use the same color and rank. -/
def Paired (x : V) (a : Fin k) (q : I × Fin k) : Prop :=
  ∃ j, h.slot x a = (q.1, j) ∧ h.slot (G.turn q.1 x) q.2 = (q.1, j)

theorem exists_pair (x : V) (a : Fin k) : ∃ q, h.Paired x a q := by
  let z := h.slot x a
  have hlt : z.2 < w (G.turn z.1 x) z.1 := by
    rw [h.symm _ _ (h.slot_active x a)]
    exact (numbering _ (h.total x) a).property
  let e := numbering _ (h.total (G.turn z.1 x))
  refine ⟨(z.1, e.symm ⟨z, hlt⟩), z.2, rfl, ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hlt⟩)

theorem pair_unique {x : V} {a : Fin k} {q q' : I × Fin k}
    (hq : h.Paired x a q) (hq' : h.Paired x a q') : q = q' := by
  obtain ⟨i,b⟩ := q
  obtain ⟨i',b'⟩ := q'
  obtain ⟨j,hx,hy⟩ := hq
  obtain ⟨j',hx',hy'⟩ := hq'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hx.symm.trans hx')
  exact congrArg (Prod.mk i) (h.slot_injective _ (hy.trans hy'.symm))

/-- Match each copy to the unique copy in its slot at the other endpoint. -/
def instructions (x : V) (a : Fin k) : I × Fin k := (h.exists_pair x a).choose

theorem paired (x : V) (a : Fin k) : h.Paired x a (h.instructions x a) :=
  (h.exists_pair x a).choose_spec

theorem matching : G.IsMatching h.instructions := by
  constructor
  · intro x a
    obtain ⟨j,hx,_⟩ := h.paired x a
    have h1 := h.slot_active x a
    rwa [hx] at h1
  · intro x a
    obtain ⟨j,hx,hy⟩ := h.paired x a
    refine h.pair_unique (h.paired _ _) ⟨j, hy, ?_⟩
    rw [G.invol]
    exact hx

end Perfect

variable {w : V → I → ℕ}

/-- All rows needed at a vertex. Reading a color that is absent is harmless,
since that color never receives a slot. -/
def nearRows (G : Graph V I) (w : V → I → ℕ) (x : V) : (I → ℕ) × (I → I → ℕ) :=
  (w x, fun i => w (G.turn i x))

theorem nearRows_lc (G : Graph V I) (hw : IsLocallyConstant w) :
    IsLocallyConstant (G.nearRows w) :=
  hw.prodMk (locallyConstant_pi fun i => hw.comp_continuous (G.turn i).continuous)

theorem nearRows_baire (G : Graph V I) (hw : BaireOne w) : BaireOne (G.nearRows w) := by
  obtain ⟨a,ha,hlim⟩ := hw
  refine ⟨fun n => G.nearRows (a n), fun n => G.nearRows_lc (ha n), fun x => ?_⟩
  filter_upwards [hlim x, eventually_all.mpr (fun i => hlim (G.turn i x))] with n hx hn
  exact Prod.ext hx (funext hn)

omit [Fintype I] in
theorem nearRows_measurable [MeasurableSpace V] [BorelSpace V] (G : Graph V I)
    (hw : Measurable w) : Measurable (G.nearRows w) :=
  hw.prodMk (measurable_pi_iff.2 fun i => hw.comp (G.turn i).continuous.measurable)

namespace Perfect

variable (h : G.Perfect w k)

/-- Counting the resulting instructions recovers exactly the original load. -/
theorem counts_instructions (x : V) (i : I) : counts (h.instructions x) i = w x i := by
  let e := numbering _ (h.total x)
  have hc (a : Fin k) : (h.instructions x a).1 = (e a).val.1 := by
    obtain ⟨j,hx,_⟩ := h.paired x a
    exact (congrArg Prod.fst hx).symm
  let rank : {a : Fin k // (h.instructions x a).1 = i} → Fin (w x i) := fun a =>
    ⟨(e a.val).val.2, by
      have ha := (e a.val).property
      rw [← hc, a.property] at ha
      exact ha⟩
  have hinj : Function.Injective rank := by
    intro a b he
    refine Subtype.ext (e.injective (Subtype.ext (Prod.ext ?_ (congrArg Fin.val he))))
    rw [← hc, ← hc, a.property, b.property]
  have hsurj : Function.Surjective rank := by
    intro j
    let q : {q : I × ℕ // q.2 < w x q.1} := ⟨(i,j.val), j.isLt⟩
    have he := e.apply_symm_apply q
    refine ⟨⟨e.symm q, by rw [hc, he]⟩, Fin.ext ?_⟩
    exact congrArg (fun z => z.val.2) he
  exact (Fintype.card_congr (Equiv.ofBijective rank ⟨hinj, hsurj⟩)).trans (Fintype.card_fin _)

/-- Making the same decision whenever the local data agree is what allows
arbitrary numberings of the slots for each possible row. -/
theorem instructions_congr {x y : V} (he : G.nearRows w x = G.nearRows w y) :
    h.instructions x = h.instructions y := by
  have h0 := h.slot_congr (x := x) (y := y) (congrArg Prod.fst he)
  have h1 : ∀ i, h.slot (G.turn i x) = h.slot (G.turn i y) :=
    fun i => h.slot_congr (congrFun (congrArg Prod.snd he) i)
  funext a
  obtain ⟨j,hx,hy⟩ := h.paired x a
  rw [h0] at hx
  rw [h1] at hy
  exact h.pair_unique ⟨j,hx,hy⟩ (h.paired y a)

theorem instructions_lc (hw : IsLocallyConstant w) : IsLocallyConstant h.instructions := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  exact ((G.nearRows_lc hw).eventually_eq x).mono fun _ he => h.instructions_congr he

/-- Extend the rule to arbitrary rows so that approximations can use rows
that do not themselves satisfy any matching condition. -/
theorem decode [Nonempty V] :
    ∃ d : (I → ℕ) × (I → I → ℕ) → Instructions I k,
      h.instructions = d ∘ G.nearRows w := by
  let d : (I → ℕ) × (I → I → ℕ) → Instructions I k := fun z =>
    if hz : ∃ x, G.nearRows w x = z then h.instructions hz.choose
    else h.instructions (Classical.arbitrary V)
  refine ⟨d, funext fun x => ?_⟩
  have hx : ∃ y, G.nearRows w y = G.nearRows w x := ⟨x,rfl⟩
  simp only [Function.comp_apply, d, dite_eq_left hx]
  exact h.instructions_congr hx.choose_spec.symm

theorem instructions_baire (hw : BaireOne w) : BaireOne h.instructions := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact .of_lc ((IsLocallyConstant.iff_eventually_eq _).2 fun x => (hV.false x).elim)
  obtain ⟨d,hd⟩ := h.decode
  obtain ⟨a,ha,hl⟩ := G.nearRows_baire hw
  rw [hd]
  exact ⟨fun n => d ∘ a n, fun n => (ha n).comp d, fun x =>
    (hl x).mono fun _ he => congrArg d he⟩

theorem instructions_measurable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace I]
    (hw : Measurable w) : Measurable h.instructions := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact measurable_of_countable _
  obtain ⟨d,hd⟩ := h.decode
  rw [hd]
  exact (measurable_of_countable d).comp (G.nearRows_measurable hw)

end Perfect

/-- **Section 1.1.** Clopen perfect loads and locally constant perfect matching
instructions give precisely the same copy counts. -/
theorem clopenSpectrum_iff (G : Graph V I) (k : ℕ) :
    k ∈ G.clopenSpectrum ↔ ∃ u : V → Instructions I k, G.IsMatching u ∧ IsLocallyConstant u := by
  constructor
  · rintro ⟨w,h,hw⟩
    exact ⟨h.instructions, h.matching, h.instructions_lc hw⟩
  · rintro ⟨u,h,hu⟩
    exact ⟨_, h.perfect, hu.comp counts⟩

/-- The same equivalence for Baire class one instructions. -/
theorem baireSpectrum_iff (G : Graph V I) (k : ℕ) :
    k ∈ G.baireSpectrum ↔ ∃ u : V → Instructions I k, G.IsMatching u ∧ BaireOne u := by
  constructor
  · rintro ⟨w,h,hw⟩
    exact ⟨h.instructions, h.matching, h.instructions_baire hw⟩
  · rintro ⟨u,h,a,ha,hl⟩
    exact ⟨_, h.perfect, (fun n => counts ∘ a n), fun n => (ha n).comp counts, fun x =>
      (hl x).mono fun _ he => congrArg counts he⟩

/-- The same equivalence for Borel instructions, with discrete measurable colors. -/
theorem borelSpectrum_iff [MeasurableSpace V] [BorelSpace V] [MeasurableSpace I]
    [MeasurableSingletonClass I] (G : Graph V I) (k : ℕ) :
    k ∈ G.borelSpectrum ↔ ∃ u : V → Instructions I k, G.IsMatching u ∧ Measurable u := by
  constructor
  · rintro ⟨w,h,hw⟩
    exact ⟨h.instructions, h.matching, h.instructions_measurable hw⟩
  · rintro ⟨u,h,hu⟩
    exact ⟨_, h.perfect, (measurable_of_countable counts).comp hu⟩

end Graph
end Paper2
