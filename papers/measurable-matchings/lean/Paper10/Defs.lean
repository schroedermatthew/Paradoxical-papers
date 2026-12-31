import Paper10.Components
import Paper10.Transport
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Data.List.Basic

/-!
# Paper 10: graphs, cuts and odd components (Section 1.1)

`IsGivenBy G μ h` says that the edges of `G` are the pairs `{x, h i x}` for countably many Borel isomorphisms `h i` between Borel
subsets that preserve `μ`. The connectedness relation of `G` is then an `MPRel`. For the proofs it is convenient to fix a relation `R`
and to consider all locally finite Borel graphs inside `R`. This is `R.IsGraph G`.

The other definitions are the edge measure `cut`, edge expansion (1), the graph `del G A` that is left after deleting `A`, its
finite odd components and their number `omega`, and the conditions (2) and (3).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The edges of `G` are the pairs `{x, h i x}` for the countably many maps `h i`. -/
structure IsGivenBy (G : SimpleGraph X) (μ : Measure X) (h : ℕ → PartialEquiv X X) : Prop where
  iso : ∀ i, IsPartialIso μ (h i)
  adj_iff : ∀ x y, G.Adj x y ↔ ∃ i, (x ∈ (h i).source ∧ h i x = y) ∨ (y ∈ (h i).source ∧ h i y = x)

/-- The number of neighbors of `x`. -/
noncomputable def deg (G : SimpleGraph X) (x : X) : ℕ := (G.neighborSet x).ncard

/-- The edge measure `m(A, B)`, the integral over `A` of the number of neighbors in `B`. -/
noncomputable def cut (μ : Measure X) (G : SimpleGraph X) (A B : Set X) : ℝ≥0∞ :=
  ∫⁻ x in A, ((G.neighborSet x ∩ B).encard : ℝ≥0∞) ∂μ

/-- Edge expansion (1) with the constant `c₀`. -/
def Expands (μ : Measure X) (G : SimpleGraph X) (c₀ : ℝ) : Prop :=
  ∀ A, MeasurableSet A → ENNReal.ofReal c₀ * μ A * μ Aᶜ ≤ cut μ G A Aᶜ

/-- The number `ω(A)` of the finite odd components of `G - A`. -/
noncomputable def omega (μ : Measure X) (G : SimpleGraph X) (A : Set X) : ℝ≥0∞ := count μ (oddComps G A)

/-- Condition (2) with the constant `c`. -/
def StrictTutte (μ : Measure X) (G : SimpleGraph X) (c : ℝ) : Prop :=
  ∀ A, MeasurableSet A → (omega μ G A).toReal ≤ c * μ.real A

/-- Condition (3) with the constant `η`. Here `(A ∪ ⋃₀ 𝒦)ᶜ` is the set `R` of the paper. A set `𝒦` of components of `G - A` is Borel
if and only if its union is. -/
def TutteGap (μ : Measure X) (G : SimpleGraph X) (η : ℝ) : Prop :=
  ∀ A, MeasurableSet A → ∀ 𝒦 ⊆ oddComps G A, MeasurableSet (⋃₀ 𝒦) →
    (count μ 𝒦).toReal ≤ μ.real A - η * μ.real (A ∪ ⋃₀ 𝒦)ᶜ * μ.real (A ∪ ⋃₀ 𝒦)

/-- A locally finite Borel graph inside the relation `R`. -/
structure MPRel.IsGraph (R : MPRel μ) (G : SimpleGraph X) : Prop where
  measurable : Measurable fun q : X × X => G.Adj q.1 q.2
  rel : ∀ {x y}, G.Adj x y → R.r x y
  finite : ∀ x, (G.neighborSet x).Finite

section Words

variable (h : ℕ → PartialEquiv X X)

/-- A map or its inverse. -/
def letter (a : ℕ × Bool) : PartialEquiv X X := if a.2 then h a.1 else (h a.1).symm

/-- The composition of a finite list of maps and inverses. -/
def word : List (ℕ × Bool) → PartialEquiv X X
  | [] => PartialEquiv.refl X
  | a :: w => (letter h a).trans (word w)

variable {h} {G : SimpleGraph X}

theorem IsGivenBy.letter (hG : IsGivenBy G μ h) (a : ℕ × Bool) : IsPartialIso μ (letter h a) := by
  unfold Paper10.letter; split_ifs
  · exact hG.iso _
  · exact (hG.iso _).symm

theorem IsGivenBy.word (hG : IsGivenBy G μ h) (w : List (ℕ × Bool)) : IsPartialIso μ (word h w) := by
  induction w with
  | nil => exact IsPartialIso.refl μ
  | cons a w ih => exact (hG.letter a).trans ih

theorem IsGivenBy.adj_iff_letter (hG : IsGivenBy G μ h) {x y : X} :
    G.Adj x y ↔ ∃ a, x ∈ (Paper10.letter h a).source ∧ Paper10.letter h a x = y := by
  rw [hG.adj_iff]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨(i, true), by simpa [Paper10.letter] using ⟨h1, h2⟩⟩
    · refine ⟨(i, false), ?_, ?_⟩
      · simpa [Paper10.letter] using h2 ▸ (h i).map_source h1
      · simpa [Paper10.letter] using h2 ▸ (h i).left_inv h1
  · rintro ⟨⟨i, b⟩, h1, h2⟩
    cases b
    · simp only [Paper10.letter, Bool.false_eq_true, ite_false, PartialEquiv.symm_source] at h1 h2
      exact ⟨i, .inr ⟨h2 ▸ (h i).map_target h1, h2 ▸ (h i).right_inv h1⟩⟩
    · simp only [Paper10.letter, ite_true] at h1 h2
      exact ⟨i, .inl ⟨h1, h2⟩⟩

theorem IsGivenBy.reachable_iff (hG : IsGivenBy G μ h) {x y : X} :
    G.Reachable x y ↔ ∃ w, x ∈ (Paper10.word h w).source ∧ Paper10.word h w x = y := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact ⟨[], by simp [Paper10.word]⟩
    | cons e p ih =>
      obtain ⟨a, h1, h2⟩ := hG.adj_iff_letter.1 e
      obtain ⟨w, h3, h4⟩ := ih
      refine ⟨a :: w, ?_, ?_⟩
      · rw [Paper10.word, PartialEquiv.trans_source]
        exact ⟨h1, by rw [mem_preimage, h2]; exact h3⟩
      · rw [Paper10.word, PartialEquiv.coe_trans, Function.comp_apply, h2, h4]
  · rintro ⟨w, h1, h2⟩
    induction w generalizing x with
    | nil => exact (show x = y by simpa [Paper10.word] using h2) ▸ SimpleGraph.Reachable.refl x
    | cons a w ih =>
      rw [Paper10.word, PartialEquiv.trans_source] at h1
      rw [Paper10.word, PartialEquiv.coe_trans, Function.comp_apply] at h2
      exact (hG.adj_iff_letter.2 ⟨a, h1.1, rfl⟩).reachable.trans (ih h1.2 h2)

/-- The connectedness relation of `G`. It is given by the finite compositions of the maps and their inverses. -/
noncomputable def IsGivenBy.toRel (hG : IsGivenBy G μ h) : MPRel μ where
  r := G.Reachable
  equiv := ⟨fun x => SimpleGraph.Reachable.refl x, fun h => h.symm, fun h h' => h.trans h'⟩
  map n := Paper10.word h ((Encodable.decode n).getD [])
  iso n := hG.word _
  iff := by
    intro x y
    rw [hG.reachable_iff]
    exact ⟨fun ⟨w, hw⟩ => ⟨Encodable.encode w, by rwa [Encodable.encodek]⟩, fun ⟨n, hn⟩ => ⟨_, hn⟩⟩

/-- **Lemma 1 (mass transport)** for the pairs of vertices in a common component of `G`. The general form is `MPRel.lemma1`. -/
theorem lemma1 [MeasurableEq X] (hG : IsGivenBy G μ h) (f : X → X → ℝ≥0∞) (hf : Measurable fun q : X × X => f q.1 q.2) :
    ∫⁻ x, ∑' y : {y | G.Reachable x y}, f x y ∂μ = ∫⁻ x, ∑' y : {y | G.Reachable x y}, f y x ∂μ := by
  classical
  let g : X → X → ℝ≥0∞ := fun x y => if G.Reachable x y then f x y else 0
  have hg : Measurable fun q : X × X => g q.1 q.2 := Measurable.ite hG.toRel.measurable_rel.setOf hf measurable_const
  have h1 : ∀ x, ∑' y : {y | G.Reachable x y}, f x y = ∑' y, g x y := fun x => by
    rw [tsum_subtype {y | G.Reachable x y} fun y => f x y]
    refine tsum_congr fun y => ?_
    rw [indicator_apply]
    rfl
  have h2 : ∀ x, ∑' y : {y | G.Reachable x y}, f y x = ∑' y, g y x := fun x => by
    rw [tsum_subtype {y | G.Reachable x y} fun y => f y x]
    refine tsum_congr fun y => ?_
    rw [indicator_apply]
    exact ite_congr (propext ⟨fun h => h.symm, fun h => h.symm⟩) (fun _ => rfl) fun _ => rfl
  rw [lintegral_congr h1, lintegral_congr h2]
  exact hG.toRel.lemma1 g hg fun x y h => ite_eq_right h

theorem IsGivenBy.isGraph [MeasurableEq X] (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) :
    hG.toRel.IsGraph G where
  measurable := by
    classical
    have h1 : (fun q : X × X => G.Adj q.1 q.2) = fun q => ∃ a, q.1 ∈ (Paper10.letter h a).source ∧
        (Paper10.letter h a).source.piecewise (Paper10.letter h a) id q.1 = q.2 := by
      funext q
      rw [hG.adj_iff_letter]
      exact propext (exists_congr fun a => and_congr_right fun h2 => by rw [piecewise_eq_of_mem _ _ _ h2])
    rw [h1]
    refine Measurable.exists fun a => ((hG.letter a).source.mem.comp measurable_fst).and (Measurable.eq ?_ measurable_snd)
    exact ((hG.letter a).measurable_piecewise subset_rfl (hG.letter a).source).comp measurable_fst
  rel h := h.reachable
  finite := hfin

end Words

namespace MPRel.IsGraph

variable {R : MPRel μ} {G : SimpleGraph X} {A B : Set X}

theorem reachable (hG : R.IsGraph G) {x y : X} (h : G.Reachable x y) : R.r x y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact R.refl _
  | cons e _ ih => exact R.equiv.trans (hG.rel e) ih

theorem del (hG : R.IsGraph G) (hA : MeasurableSet A) : R.IsGraph (Paper10.del G A) where
  measurable := hG.measurable.and ((hA.mem.comp measurable_fst).not.and (hA.mem.comp measurable_snd).not)
  rel h := hG.rel h.1
  finite x := (hG.finite x).subset fun _ h => h.1

/-- The connectedness relation of a Borel graph is a Borel set of pairs. -/
theorem measurable_reachable [MeasurableEq X] (hG : R.IsGraph G) : Measurable fun q : X × X => G.Reachable q.1 q.2 := by
  let D : ℕ → X → X → Prop := fun n => Nat.rec (fun x y => x = y) (fun _ D x y => ∃ z, R.r x z ∧ (G.Adj x z ∧ D z y)) n
  have hD : ∀ n, Measurable fun q : X × X => D n q.1 q.2 := by
    intro n
    induction n with
    | zero => exact measurable_fst.eq measurable_snd
    | succ n ih =>
      refine R.measurable_exists (Q := fun (q : X × X) z => G.Adj q.1 z ∧ D n z q.2) measurable_fst ?_
      exact (hG.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).and
        (ih.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have h : (fun q : X × X => G.Reachable q.1 q.2) = fun q => ∃ n, D n q.1 q.2 := by
    funext ⟨x, y⟩
    refine propext ⟨?_, ?_⟩
    · change G.Reachable x y → ∃ n, D n x y
      rintro ⟨p⟩
      induction p with
      | nil => exact ⟨0, rfl⟩
      | cons e _ ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n + 1, _, hG.rel e, e, hn⟩
    · change (∃ n, D n x y) → G.Reachable x y
      rintro ⟨n, hn⟩
      induction n generalizing x with
      | zero => exact (show x = y from hn) ▸ SimpleGraph.Reachable.refl x
      | succ n ih =>
        obtain ⟨z, -, e, h1⟩ := hn
        exact e.reachable.trans (ih z h1)
  rw [h]
  exact Measurable.exists hD

end MPRel.IsGraph

section Comp

variable {G : SimpleGraph X} {A : Set X} {x y : X} {K : Set X}

variable {R : MPRel μ} [MeasurableEq X]

theorem measurable_comp (hG : R.IsGraph G) (hA : MeasurableSet A) : Measurable fun q : X × X => q.2 ∈ comp G A q.1 :=
  (hG.del hA).measurable_reachable

theorem rel_of_mem_comp (hG : R.IsGraph G) (hA : MeasurableSet A) (h : y ∈ comp G A x) : R.r x y := (hG.del hA).reachable h

/-- The points in finite components of `G - A` whose number of points has a given property form a Borel set. -/
theorem measurableSet_card (hG : R.IsGraph G) (hA : MeasurableSet A) (P : ℕ → Prop) :
    MeasurableSet {x | x ∉ A ∧ (comp G A x).Finite ∧ P (comp G A x).ncard} := by
  have h1 := R.measurable_encard measurable_id (measurable_comp hG hA) fun x y h => rel_of_mem_comp hG hA h
  have h2 : {x | x ∉ A ∧ (comp G A x).Finite ∧ P (comp G A x).ncard} =
      {x | x ∉ A ∧ ∃ n : ℕ, P n ∧ ((comp G A x).encard : ℝ≥0∞) = n} := by
    ext x
    simp only [mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨fun ⟨h3, h4⟩ => ⟨_, h4, ?_⟩, fun ⟨n, h3, h4⟩ => ?_⟩
    · rw [← h3.cast_ncard_eq]; rfl
    · have h5 : (comp G A x).encard = n := by
        have : ((comp G A x).encard : ℝ≥0∞) = ((n : ℕ∞) : ℝ≥0∞) := by rw [h4]; rfl
        exact_mod_cast this
      have h6 : (comp G A x).Finite := finite_of_encard_eq_coe h5
      refine ⟨h6, ?_⟩
      have : (comp G A x).ncard = n := by rw [← h6.cast_ncard_eq] at h5; exact_mod_cast h5
      rwa [this]
  rw [h2]
  exact (hA.mem.not.and (Measurable.exists fun n => measurable_const.and (h1.eq_const _))).setOf

/-- The points in finite odd components of `G - A` form a Borel set. -/
theorem measurableSet_odd (hG : R.IsGraph G) (hA : MeasurableSet A) :
    MeasurableSet {x | x ∉ A ∧ (comp G A x).Finite ∧ Odd (comp G A x).ncard} := measurableSet_card hG hA Odd

/-- A set of finite components with a Borel union is a Borel family. -/
theorem isFam_of_subset (hG : R.IsGraph G) (hA : MeasurableSet A) {𝒦 : Set (Set X)} (h : 𝒦 ⊆ finComps G A)
    (hm : MeasurableSet (⋃₀ 𝒦)) : R.IsFam 𝒦 where
  finite K hK := by obtain ⟨-, -, -, h1⟩ := h hK; exact h1
  nonempty K hK := by obtain ⟨x, -, rfl, -⟩ := h hK; exact ⟨x, mem_comp_self⟩
  disjoint K hK L hL hne := by
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    rw [(mem_finComps_iff (h hK) hx).2, (mem_finComps_iff (h hL) hx').2]
  rel K hK x hx y hy := rel_of_mem_comp hG hA ((mem_finComps_iff (h hK) hx).2 ▸ hy)
  measurable := by
    have h1 : (fun q : X × X => ∃ K ∈ 𝒦, q.1 ∈ K ∧ q.2 ∈ K) = fun q => q.1 ∈ ⋃₀ 𝒦 ∧ q.2 ∈ comp G A q.1 := by
      funext q
      refine propext ⟨fun ⟨K, hK, h1, h2⟩ => ⟨⟨K, hK, h1⟩, (mem_finComps_iff (h hK) h1).2 ▸ h2⟩, fun ⟨⟨K, hK, h1⟩, h2⟩ => ?_⟩
      exact ⟨K, hK, h1, (mem_finComps_iff (h hK) h1).2 ▸ h2⟩
    rw [h1]
    exact (hm.mem.comp measurable_fst).and (measurable_comp hG hA)

theorem isFam_oddComps (hG : R.IsGraph G) (hA : MeasurableSet A) : R.IsFam (oddComps G A) :=
  isFam_of_subset hG hA oddComps_subset (by rw [sUnion_oddComps]; exact measurableSet_odd hG hA)

/-- The number `ω(A)` is at most the measure of the complement of `A`. -/
theorem omega_le (hG : R.IsGraph G) (hA : MeasurableSet A) : omega μ G A ≤ μ Aᶜ :=
  (isFam_oddComps hG hA).count_le_sUnion.trans (measure_mono (by rw [sUnion_oddComps]; exact fun _ h => h.1))

theorem omega_ne_top [IsFiniteMeasure μ] (hG : R.IsGraph G) (hA : MeasurableSet A) : omega μ G A ≠ ∞ :=
  ((omega_le hG hA).trans_lt (measure_lt_top μ _)).ne

end Comp

end Paper10
