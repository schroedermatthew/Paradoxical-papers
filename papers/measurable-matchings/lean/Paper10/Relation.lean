import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Paper 10: relations given by countably many measure-preserving maps, and mass transport (Lemma 1)

The connectedness relation of the graphs in the paper is given by countably many Borel isomorphisms between Borel subsets that
preserve the measure. `MPRel μ` is an equivalence relation with such a list of maps. All graphs, matchings and choices below live
inside a relation of this kind.

The first part shows that a condition with quantifiers over the points of a class is measurable. This replaces the remark in Section 5
that finite sets and paths can be enumerated by the words in the given maps. The second part proves Lemma 1.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- A Borel isomorphism between Borel subsets of `X` that preserves `μ`. -/
structure IsPartialIso (μ : Measure X) (e : PartialEquiv X X) : Prop where
  source : MeasurableSet e.source
  preimage : ∀ B, MeasurableSet B → MeasurableSet (e.source ∩ e ⁻¹' B)
  image : ∀ B ⊆ e.source, MeasurableSet B → MeasurableSet (e '' B)
  measure_image : ∀ B ⊆ e.source, MeasurableSet B → μ (e '' B) = μ B

namespace IsPartialIso

variable {μ : Measure X} {e e' : PartialEquiv X X} {D : Set X}

theorem target (he : IsPartialIso μ e) : MeasurableSet e.target := by
  rw [← e.image_source_eq_target]; exact he.image _ subset_rfl he.source

theorem refl (μ : Measure X) : IsPartialIso μ (PartialEquiv.refl X) where
  source := by simp
  preimage B hB := by simpa using hB
  image B _ hB := by simpa using hB
  measure_image B _ _ := by simp

theorem symm (he : IsPartialIso μ e) : IsPartialIso μ e.symm where
  source := he.target
  preimage B hB := by
    have h : e.symm.source ∩ e.symm ⁻¹' B = e '' (e.source ∩ B) := by
      rw [PartialEquiv.symm_source, e.image_source_inter_eq']
    rw [h]
    exact he.image _ inter_subset_left (he.source.inter hB)
  image B hB hBm := by
    rw [e.symm_image_eq_source_inter_preimage hB]; exact he.preimage B hBm
  measure_image B hB hBm := by
    have h1 : e.symm '' B ⊆ e.source := e.symm_image_eq_source_inter_preimage hB ▸ inter_subset_left
    have h2 : MeasurableSet (e.symm '' B) := by rw [e.symm_image_eq_source_inter_preimage hB]; exact he.preimage B hBm
    rw [← he.measure_image _ h1 h2, e.image_symm_image_of_subset_target hB]

theorem trans (he : IsPartialIso μ e) (he' : IsPartialIso μ e') : IsPartialIso μ (e.trans e') where
  source := by rw [PartialEquiv.trans_source]; exact he.preimage _ he'.source
  preimage B hB := by
    have h : (e.trans e').source ∩ (e.trans e') ⁻¹' B = e.source ∩ e ⁻¹' (e'.source ∩ e' ⁻¹' B) := by
      rw [PartialEquiv.trans_source, PartialEquiv.coe_trans]
      ext x; simp only [mem_inter_iff, mem_preimage, Function.comp_apply]; tauto
    rw [h]
    exact he.preimage _ (he'.preimage B hB)
  image B hB hBm := by
    have h1 : B ⊆ e.source := fun x hx => (hB hx).1
    have h2 : e '' B ⊆ e'.source := by rintro _ ⟨x, hx, rfl⟩; exact (hB hx).2
    rw [PartialEquiv.coe_trans, image_comp]
    exact he'.image _ h2 (he.image _ h1 hBm)
  measure_image B hB hBm := by
    have h1 : B ⊆ e.source := fun x hx => (hB hx).1
    have h2 : e '' B ⊆ e'.source := by rintro _ ⟨x, hx, rfl⟩; exact (hB hx).2
    rw [PartialEquiv.coe_trans, image_comp, he'.measure_image _ h2 (he.image _ h1 hBm), he.measure_image _ h1 hBm]

theorem restr (he : IsPartialIso μ e) (hD : MeasurableSet D) : IsPartialIso μ (e.restr D) where
  source := by rw [PartialEquiv.restr_source]; exact he.source.inter hD
  preimage B hB := by
    rw [PartialEquiv.restr_source, PartialEquiv.restr_coe, inter_right_comm]; exact (he.preimage B hB).inter hD
  image B hB hBm := by
    rw [PartialEquiv.restr_coe]; exact he.image B (fun x hx => (hB hx).1) hBm
  measure_image B hB hBm := by
    rw [PartialEquiv.restr_coe]; exact he.measure_image B (fun x hx => (hB hx).1) hBm

open Classical in
/-- The map extended by the identity is measurable. -/
theorem measurable_piecewise (he : IsPartialIso μ e) (hD : D ⊆ e.source) (hDm : MeasurableSet D) :
    Measurable (D.piecewise e id) := by
  intro B hB
  rw [piecewise_preimage, Set.ite]
  refine MeasurableSet.union ?_ ((measurable_id hB).diff hDm)
  have h : e ⁻¹' B ∩ D = (e.source ∩ e ⁻¹' B) ∩ D := by
    ext x; exact ⟨fun h => ⟨⟨hD h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [h]
  exact (he.preimage B hB).inter hDm

/-- Changing variables with a map that preserves the measure. -/
theorem setLIntegral_image (he : IsPartialIso μ e) (hD : D ⊆ e.source) (hDm : MeasurableSet D) {g : X → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ y in e '' D, g y ∂μ = ∫⁻ x in D, g (e x) ∂μ := by
  classical
  have hm := he.measurable_piecewise hD hDm
  have h1 : (μ.restrict D).map (D.piecewise e id) = μ.restrict (e '' D) := by
    ext B hB
    rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB), Measure.restrict_apply hB]
    have h2 : D.piecewise e id ⁻¹' B ∩ D = D ∩ e ⁻¹' B := by
      ext x
      simp only [mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨h3, h4⟩; rw [piecewise_eq_of_mem _ _ _ h4] at h3; exact ⟨h4, h3⟩
      · rintro ⟨h3, h4⟩; exact ⟨by rwa [piecewise_eq_of_mem _ _ _ h3], h3⟩
    have h3 : MeasurableSet (D ∩ e ⁻¹' B) := h2 ▸ (hm hB).inter hDm
    rw [h2, ← he.measure_image _ (inter_subset_left.trans hD) h3, image_inter_preimage, inter_comm]
  rw [← h1, lintegral_map hg hm]
  exact setLIntegral_congr_fun hDm fun x hx => by rw [piecewise_eq_of_mem _ _ _ hx]

end IsPartialIso

/-- An equivalence relation whose pairs are given by countably many Borel isomorphisms between Borel subsets that preserve `μ`. -/
structure MPRel (μ : Measure X) where
  /-- the relation -/
  r : X → X → Prop
  equiv : Equivalence r
  /-- the maps -/
  map : ℕ → PartialEquiv X X
  iso : ∀ n, IsPartialIso μ (map n)
  iff : ∀ {x y}, r x y ↔ ∃ n, x ∈ (map n).source ∧ map n x = y

namespace MPRel

variable {μ : Measure X} (R : MPRel μ) {α : Type*} [MeasurableSpace α]

theorem refl (x : X) : R.r x x := R.equiv.refl x

variable {R}

theorem symm {x y : X} (h : R.r x y) : R.r y x := R.equiv.symm h

theorem trans {x y z : X} (h : R.r x y) (h' : R.r y z) : R.r x z := R.equiv.trans h h'

variable (R)

open Classical in
/-- The `n`-th map, extended by the identity. -/
noncomputable def tot (n : ℕ) : X → X := (R.map n).source.piecewise (R.map n) id

theorem measurable_tot (n : ℕ) : Measurable (R.tot n) := (R.iso n).measurable_piecewise subset_rfl (R.iso n).source

theorem tot_eq {n : ℕ} {x : X} (hx : x ∈ (R.map n).source) : R.tot n x = R.map n x := by
  classical
  exact piecewise_eq_of_mem _ _ _ hx

theorem rel_iff {x y : X} : R.r x y ↔ ∃ n, x ∈ (R.map n).source ∧ R.tot n x = y := by
  rw [R.iff]
  exact exists_congr fun n => and_congr_right fun h => by rw [R.tot_eq h]

theorem rel_tot (n : ℕ) (x : X) : R.r x (R.tot n x) := by
  classical
  by_cases h : x ∈ (R.map n).source
  · exact R.rel_iff.2 ⟨n, h, rfl⟩
  · rw [tot, piecewise_eq_of_notMem _ _ _ h]; exact R.refl x

/-- Every class is countable. -/
theorem countable_class (x : X) : {y | R.r x y}.Countable :=
  (countable_range fun n => R.tot n x).mono fun _ hy => by
    obtain ⟨n, -, h⟩ := R.rel_iff.1 hy
    exact ⟨n, h⟩

/-- A condition with a quantifier over the class of a point is measurable. -/
theorem measurable_exists {f : α → X} (hf : Measurable f) {Q : α → X → Prop} (hQ : Measurable fun q : α × X => Q q.1 q.2) :
    Measurable fun a => ∃ y, R.r (f a) y ∧ Q a y := by
  have h : (fun a => ∃ y, R.r (f a) y ∧ Q a y) = fun a => ∃ n, Q a (R.tot n (f a)) := by
    funext a
    refine propext ⟨?_, fun ⟨n, hn⟩ => ⟨_, R.rel_tot n _, hn⟩⟩
    rintro ⟨y, h1, h2⟩
    obtain ⟨n, -, rfl⟩ := R.rel_iff.1 h1
    exact ⟨n, h2⟩
  rw [h]
  exact Measurable.exists fun n => hQ.comp (measurable_id.prodMk ((R.measurable_tot n).comp hf))

theorem measurable_forall {f : α → X} (hf : Measurable f) {Q : α → X → Prop} (hQ : Measurable fun q : α × X => Q q.1 q.2) :
    Measurable fun a => ∀ y, R.r (f a) y → Q a y := by
  have h : (fun a => ∀ y, R.r (f a) y → Q a y) = fun a => ¬∃ y, R.r (f a) y ∧ ¬Q a y := by
    funext a; exact propext (by push Not; rfl)
  rw [h]
  exact (R.measurable_exists hf hQ.not).not

/-- A condition with a quantifier over the sequences `p 0, …, p l` in the class of a point is measurable. -/
theorem measurable_exists_path (l : ℕ) {f : α → X} (hf : Measurable f) {Q : α → (ℕ → X) → Prop}
    (hQ : Measurable fun q : α × (ℕ → X) => Q q.1 q.2) (hloc : ∀ a p p', (∀ i ≤ l, p i = p' i) → Q a p → Q a p') :
    Measurable fun a => ∃ p : ℕ → X, (∀ i ≤ l, R.r (f a) (p i)) ∧ Q a p := by
  have h : (fun a => ∃ p : ℕ → X, (∀ i ≤ l, R.r (f a) (p i)) ∧ Q a p) =
      fun a => ∃ c : Fin (l + 1) → ℕ, Q a fun i => R.tot (c (Fin.ofNat (l + 1) i)) (f a) := by
    funext a
    refine propext ⟨?_, fun ⟨c, hc⟩ => ⟨_, fun i _ => R.rel_tot _ _, hc⟩⟩
    rintro ⟨p, h1, h2⟩
    choose c hc using fun i : Fin (l + 1) => R.rel_iff.1 (h1 i (Nat.lt_succ_iff.1 i.2))
    refine ⟨c, hloc a p _ (fun i hi => ?_) h2⟩
    rw [(hc _).2, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_iff.2 hi)]
  rw [h]
  refine Measurable.exists fun c => hQ.comp (measurable_id.prodMk (measurable_pi_iff.2 fun i => ?_))
  exact (R.measurable_tot _).comp hf

/-- A map that moves points inside their classes is measurable if its graph is a Borel set. -/
theorem measurable_of_graph {f : X → X} (hf : ∀ x, R.r x (f x)) (hg : Measurable fun q : X × X => f q.1 = q.2) : Measurable f := by
  intro B hB
  have h : f ⁻¹' B = {x | ∃ y, R.r x y ∧ (f x = y ∧ y ∈ B)} := by
    ext x
    exact ⟨fun h => ⟨f x, hf x, rfl, h⟩, fun ⟨y, _, h1, h2⟩ => by rw [mem_preimage, h1]; exact h2⟩
  rw [h, measurableSet_setOfPred]
  exact R.measurable_exists measurable_id (hg.and (hB.mem.comp measurable_snd))

/-- The points at which the `n`-th map is the first one that leads to its value. The restrictions of the maps to these sets partition
the relation. -/
def dom (n : ℕ) : Set X := {x | x ∈ (R.map n).source ∧ ∀ k < n, ¬(x ∈ (R.map k).source ∧ R.tot k x = R.tot n x)}

theorem dom_subset (n : ℕ) : R.dom n ⊆ (R.map n).source := fun _ h => h.1

theorem dom_unique {x : X} {n k : ℕ} (hn : x ∈ R.dom n) (hk : x ∈ R.dom k) (h : R.tot n x = R.tot k x) : n = k := by
  rcases lt_trichotomy n k with h1 | h1 | h1
  · exact absurd ⟨hn.1, h⟩ (hk.2 n h1)
  · exact h1
  · exact absurd ⟨hk.1, h.symm⟩ (hn.2 k h1)

theorem rel_iff_dom {x y : X} : R.r x y ↔ ∃ n, x ∈ R.dom n ∧ R.tot n x = y := by
  classical
  refine ⟨fun h => ?_, fun ⟨n, h1, h2⟩ => R.rel_iff.2 ⟨n, h1.1, h2⟩⟩
  have h1 := R.rel_iff.1 h
  obtain ⟨h2, h3⟩ := Nat.find_spec h1
  exact ⟨Nat.find h1, ⟨h2, fun k hk h4 => Nat.find_min h1 hk ⟨h4.1, h4.2.trans h3⟩⟩, h3⟩

open Classical in
/-- A sum over a class, written as a sum over the maps. -/
theorem tsum_eq (x : X) (f : X → ℝ≥0∞) (hf : ∀ y, ¬R.r x y → f y = 0) :
    ∑' y, f y = ∑' n, if x ∈ R.dom n then f (R.tot n x) else 0 := by
  have hinj : Injective fun n : {n | x ∈ R.dom n} => R.tot n x := fun n k h => Subtype.ext (R.dom_unique n.2 k.2 h)
  rw [← hinj.tsum_eq (f := f), ← tsum_subtype_eq_of_support_subset (s := {n | x ∈ R.dom n})]
  · exact tsum_congr fun n => (ite_eq_left n.2).symm
  · intro n hn
    by_contra h
    exact hn (ite_eq_right h)
  · intro y hy
    obtain ⟨n, h1, h2⟩ := R.rel_iff_dom.1 (by_contra fun h => hy (hf y h))
    exact ⟨⟨n, h1⟩, h2⟩

section Eq

variable [MeasurableEq X]

/-- The relation is a Borel set of pairs. -/
theorem measurable_rel : Measurable fun q : X × X => R.r q.1 q.2 := by
  simp only [R.rel_iff]
  refine Measurable.exists fun n => ?_
  exact ((R.iso n).source.mem.comp measurable_fst).and (((R.measurable_tot n).comp measurable_fst).eq measurable_snd)

/-- The union of a Borel family of subsets of the classes is a Borel set. -/
theorem measurableSet_exists {F : X → Set X} (hF : Measurable fun q : X × X => q.2 ∈ F q.1) (hr : ∀ x v, v ∈ F x → R.r x v) :
    MeasurableSet {v | ∃ x, v ∈ F x} := by
  have h : {v | ∃ x, v ∈ F x} = {v | ∃ x, R.r v x ∧ v ∈ F x} := by
    ext v; exact ⟨fun ⟨x, h⟩ => ⟨x, R.equiv.symm (hr x v h), h⟩, fun ⟨x, _, h⟩ => ⟨x, h⟩⟩
  rw [h]
  exact (R.measurable_exists (Q := fun v x => v ∈ F x) measurable_id (hF.comp measurable_swap)).setOf

theorem measurableSet_dom (n : ℕ) : MeasurableSet (R.dom n) := by
  have h : ∀ k, Measurable fun x => k < n → ¬(x ∈ (R.map k).source ∧ R.tot k x = R.tot n x) := fun k => by
    have h1 := (R.iso k).source.mem.and ((R.measurable_tot k).eq (R.measurable_tot n))
    exact measurable_const.imp h1.not
  exact ((R.iso n).source.mem.and (Measurable.forall h)).setOf

/-- A sum over a class depends measurably on the parameters. -/
theorem measurable_tsum {g : α → X} (hg : Measurable g) {f : α → X → ℝ≥0∞} (hf : Measurable fun q : α × X => f q.1 q.2)
    (h0 : ∀ a y, ¬R.r (g a) y → f a y = 0) : Measurable fun a => ∑' y, f a y := by
  classical
  simp only [fun a => R.tsum_eq (g a) (f a) (h0 a)]
  exact Measurable.tsum fun n => Measurable.ite (hg (R.measurableSet_dom n))
    (hf.comp (measurable_id.prodMk ((R.measurable_tot n).comp hg))) measurable_const

/-- **Lemma 1 (mass transport).** If `x` sends the mass `f x y` to `y`, then all points together send as much as they receive. -/
theorem lemma1 (f : X → X → ℝ≥0∞) (hf : Measurable fun q : X × X => f q.1 q.2) (h0 : ∀ x y, ¬R.r x y → f x y = 0) :
    ∫⁻ x, ∑' y, f x y ∂μ = ∫⁻ x, ∑' y, f y x ∂μ := by
  classical
  -- the inverse of the `n`-th map, extended by the identity
  let inv : ℕ → X → X := fun n => (R.map n).target.piecewise (R.map n).symm id
  have hinv : ∀ n, Measurable (inv n) := fun n => (R.iso n).symm.measurable_piecewise subset_rfl (R.iso n).target
  have hinv' : ∀ n x, x ∈ R.dom n → inv n (R.map n x) = x := fun n x hx => by
    change (R.map n).target.piecewise (R.map n).symm id (R.map n x) = x
    rw [piecewise_eq_of_mem _ _ _ ((R.map n).map_source hx.1), (R.map n).left_inv hx.1]
  have him : ∀ n, MeasurableSet (R.map n '' R.dom n) := fun n => (R.iso n).image _ (R.dom_subset n) (R.measurableSet_dom n)
  -- the sum over the points that send mass to a given point
  have hsum : ∀ x, ∑' y, f y x = ∑' n, if x ∈ R.map n '' R.dom n then f (inv n x) x else 0 := by
    intro x
    have hinj : Injective fun n : {n | x ∈ R.map n '' R.dom n} => inv n x := by
      rintro ⟨n, y, hy, hyx⟩ ⟨k, z, hz, hzx⟩ h
      have h1 : y = z := by
        have : inv n x = inv k x := h
        rwa [← hyx, hinv' n y hy, hyx, ← hzx, hinv' k z hz] at this
      subst h1
      exact Subtype.ext (R.dom_unique hy hz (by rw [R.tot_eq hy.1, R.tot_eq hz.1, hyx, hzx]))
    rw [← hinj.tsum_eq (f := fun y => f y x), ← tsum_subtype_eq_of_support_subset (s := {n | x ∈ R.map n '' R.dom n})]
    · exact tsum_congr fun n => (ite_eq_left n.2).symm
    · intro n hn
      by_contra h
      exact hn (ite_eq_right h)
    · intro y hy
      obtain ⟨n, h1, h2⟩ := R.rel_iff_dom.1 (by_contra fun h => hy (h0 y x h))
      rw [R.tot_eq h1.1] at h2
      exact ⟨⟨n, y, h1, h2⟩, by simp only [← h2]; exact hinv' n y h1⟩
  simp only [fun x => R.tsum_eq x (f x) (h0 x), hsum]
  have hm1 : ∀ n, Measurable fun x => f x (R.tot n x) := fun n => hf.comp (measurable_id.prodMk (R.measurable_tot n))
  have hm2 : ∀ n, Measurable fun x => f (inv n x) x := fun n => hf.comp ((hinv n).prodMk measurable_id)
  rw [lintegral_tsum (f := fun n x => if x ∈ R.dom n then f x (R.tot n x) else 0)
      fun n => (Measurable.ite (R.measurableSet_dom n) (hm1 n) measurable_const).aemeasurable,
    lintegral_tsum (f := fun n x => if x ∈ R.map n '' R.dom n then f (inv n x) x else 0)
      fun n => (Measurable.ite (him n) (hm2 n) measurable_const).aemeasurable]
  refine tsum_congr fun n => ?_
  have h1 : ∀ (D : Set X) (g : X → ℝ≥0∞), MeasurableSet D → ∫⁻ x, (if x ∈ D then g x else 0) ∂μ = ∫⁻ x in D, g x ∂μ :=
    fun D g hD => by rw [← lintegral_indicator hD]; rfl
  rw [h1 _ _ (R.measurableSet_dom n), h1 _ _ (him n), (R.iso n).setLIntegral_image (R.dom_subset n) (R.measurableSet_dom n) (hm2 n)]
  exact setLIntegral_congr_fun (R.measurableSet_dom n) fun x hx => by simp only [R.tot_eq hx.1, hinv' n x hx]

end Eq

end MPRel

end Paper10
