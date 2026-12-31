import SparseErrors.Stages
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic

/-! Sections 1.2 and 3. Borel bookkeeping and Theorem A conditional on (4).
    The construction of the finite stages is a separate problem. -/

namespace SparseErrors
open scoped Classical Pointwise
open Filter

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- The graph of a Borel relation is measurable in the product space. -/
def BorelRel (F : X → X → Prop) : Prop := MeasurableSet {p : X × X | F p.1 p.2}

/-- Increasing exhaustion by finite Borel equivalence relations. -/
structure Exhausts (R : ℕ → X → X → Prop) (F : X → X → Prop) : Prop where
  eqv : ∀ n, Equivalence (R n)
  borel : ∀ n, BorelRel (R n)
  finite : ∀ n x, {y | R n x y}.Finite
  inc : ∀ n k, n ≤ k → ∀ x y, R n x y → R k x y
  covers : ∀ x y, F x y ↔ ∃ n, R n x y

def Hyperfinite (F : X → X → Prop) : Prop := ∃ R, Exhausts R F

variable {R : ℕ → X → X → Prop} {F : X → X → Prop}

theorem Exhausts.equivalence (e : Exhausts R F) : Equivalence F := by
  constructor
  · exact fun x => (e.covers x x).mpr ⟨0, (e.eqv 0).refl x⟩
  · intro x y h
    obtain ⟨n, hn⟩ := (e.covers x y).mp h
    exact (e.covers y x).mpr ⟨n, (e.eqv n).symm hn⟩
  · intro x y z hxy hyz
    obtain ⟨n, hn⟩ := (e.covers x y).mp hxy
    obtain ⟨k, hk⟩ := (e.covers y z).mp hyz
    exact (e.covers x z).mpr ⟨max n k, (e.eqv _).trans
      (e.inc _ _ (le_max_left n k) _ _ hn) (e.inc _ _ (le_max_right n k) _ _ hk)⟩

theorem Exhausts.borel_union (e : Exhausts R F) : BorelRel F := by
  unfold BorelRel
  simp only [e.covers, Set.ofPred_exists]
  exact MeasurableSet.iUnion e.borel

/-- Restrict the very same finite relations to a subset. -/
theorem Exhausts.restrict (e : Exhausts R F) (Z : Set X) :
    Exhausts (fun n (x y : Z) => R n x y) (fun (x y : Z) => F x y) := by
  refine ⟨fun n => ?_, fun n => ?_, fun n x => ?_, fun n k h x y => e.inc n k h x y,
    fun x y => e.covers x y⟩
  · exact ⟨fun x => (e.eqv n).refl x, fun h => (e.eqv n).symm h,
      fun h h' => (e.eqv n).trans h h'⟩
  · exact (e.borel n).preimage ((measurable_subtypeVal.comp measurable_fst).prodMk
      (measurable_subtypeVal.comp measurable_snd))
  · exact (e.finite n x).preimage Subtype.val_injective.injOn

/-- The regularity required by (4), including a single finite rational range. -/
structure BorelTransfer (L : Finset G) (C A : Set X) (h : ℕ) (m : X → X → ℝ)
    : Prop extends IsTransfer L C A h m where
  measurable : Measurable (Function.uncurry m)
  rational : ∃ Q : Finset ℚ, ∀ x y, ∃ q ∈ Q, m x y = (q : ℝ)

theorem BorelTransfer.restrict {L : Finset G} {C A : Set X} {n : ℕ} {m : X → X → ℝ}
    (t : BorelTransfer L C A n m) {D : Set X} (hs : D ⊆ C) (hd : MeasurableSet D)
    {h : ℕ} (hh : 0 < h) (hn : h ≤ n) : BorelTransfer L D A h (keep D m) := by
  refine ⟨t.toIsTransfer.restrict hs hh hn, ?_, ?_⟩
  · exact Measurable.ite (hd.preimage measurable_fst) t.measurable measurable_const
  · obtain ⟨Q, hQ⟩ := t.rational
    refine ⟨insert 0 Q, fun x y => ?_⟩
    by_cases hx : x ∈ D
    · obtain ⟨q, hq, he⟩ := hQ x y
      exact ⟨q, Finset.mem_insert_of_mem hq, by simp [keep, hx, he]⟩
    · exact ⟨0, Finset.mem_insert_self .., by simp [keep, hx]⟩

/-- Section 1.2, the data supplied by the finite-stage construction.
    Index zero can be equality. Positive indices carry the estimates. -/
structure Stages (G : Type*) [Group G] [MulAction G X] (A : ℕ → Set X) where
  R : ℕ → X → X → Prop
  T : ℕ → Finset G
  L : ℕ → Finset G
  D : ℕ → Finset G
  whole : A 0 = Set.univ
  sets : ∀ i, MeasurableSet (A i)
  eqv : ∀ n, Equivalence (R n)
  borel : ∀ n, BorelRel (R n)
  inc : ∀ n k, n ≤ k → ∀ x y, R n x y → R k x y
  moves : ∀ n x y, R n x y → ∃ g ∈ D n, g • x = y
  tests : Monotone T
  exhaustive : ∀ g, ∃ n, g ∈ T n
  oneT : ∀ n, 1 ∈ T n
  oneD : ∀ n, 1 ∈ D n
  one : ∀ n, 0 < n → 1 ∈ L n
  transfer : ∀ n, 0 < n → ∀ i, i ≤ n → ∃ m,
    BorelTransfer (L n) (A i ∩ errors (R n) (T n)) (A i) n m

variable {A : ℕ → Set X}

/-- The stage displacements imply finite classes. -/
theorem Stages.exhausts (s : Stages G A) : Exhausts s.R (unionRel s.R) := by
  refine ⟨s.eqv, s.borel, ?_, s.inc, fun _ _ => Iff.rfl⟩
  intro n x
  exact ((s.D n).finite_toSet.image (fun g => g • x)).subset
    (fun y hy => s.moves n x y hy)

theorem Stages.suborbit (s : Stages G A) (x y : X) (h : unionRel s.R x y) :
    y ∈ MulAction.orbit G x := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨g, _, hg⟩ := s.moves n x y hn
  exact MulAction.mem_orbit_iff.mpr ⟨g, hg⟩

variable [MeasurableConstSMul G X]

theorem BorelRel.errors_measurable (hf : BorelRel F) (T : Finset G) :
    MeasurableSet (errors F T) := by
  have he : errors F T = ⋃ g ∈ T, {x | ¬ F x (g • x)} := by
    ext x
    simp [errors]
  rw [he]
  exact MeasurableSet.biUnion T.countable_toSet fun g _ =>
    (hf.preimage (measurable_id.prodMk (measurable_const_smul g))).compl

/-- Section 1.2, the Borel row restriction in Theorem A. -/
theorem Stages.final_transfer (s : Stages G A) (i : ℕ) (S : Finset G) (h : ℕ) (hh : 0 < h) :
    ∃ L : Finset G, ∃ m, BorelTransfer L (A i ∩ errors (unionRel s.R) S) (A i) h m := by
  obtain ⟨n, hs, hi, hn⟩ := ((eventually_covers s.T s.tests s.exhaustive S).and
    ((eventually_ge_atTop i).and (eventually_ge_atTop h))).exists
  obtain ⟨m, hm⟩ := s.transfer n (hh.trans_le hn) i hi
  have sub : A i ∩ errors (unionRel s.R) S ⊆ A i ∩ errors (s.R n) (s.T n) :=
    Set.inter_subset_inter_right _ (errors_mono (fun _ _ hxy => ⟨n, hxy⟩) hs)
  exact ⟨s.L n, _, hm.restrict sub ((s.sets i).inter
    (s.exhausts.borel_union.errors_measurable S)) hh hn⟩

/-- Theorem A conditional on the finite stages of Section 1.2. The same
    relation and the same transfer work for all finite source subsets. -/
theorem theoremA_of_stages (s : Stages G A) :
    ∃ F : X → X → Prop, Equivalence F ∧ BorelRel F ∧ Hyperfinite F ∧
      (∀ x y, F x y → y ∈ MulAction.orbit G x) ∧
      ∀ i (S : Finset G) (h : ℕ), 0 < h → ∃ L : Finset G, ∃ m,
        BorelTransfer L (A i ∩ errors F S) (A i) h m ∧
        ∀ Y : Finset X, ↑Y ⊆ A i ∩ errors F S → h * Y.card ≤ ((L • Y).filter (· ∈ A i)).card := by
  refine ⟨unionRel s.R, s.exhausts.equivalence, s.exhausts.borel_union,
    ⟨s.R, s.exhausts⟩, s.suborbit, ?_⟩
  intro i S h hh
  obtain ⟨L, m, ht⟩ := s.final_transfer i S h hh
  exact ⟨L, m, ht, ht.toIsTransfer.expansion⟩

end SparseErrors
