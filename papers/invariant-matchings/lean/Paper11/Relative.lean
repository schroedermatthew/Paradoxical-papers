import Mathlib.Topology.Compactness.Compact
import Paper11.NameLoads
import Paper3.FSigmaBaire

/-!
# Paper 11: loads that are locally constant on pieces (Sections 8.5 and 13.2)

A load can jump between finitely many pieces of the space and be locally constant on each piece. If the pieces are countable unions of closed sets, then all fibers
are countable unions of closed sets. So the load is Borel, and it is of Baire class one if it is bounded.
-/

namespace Paper11

open Set Paper3 Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {α β γ : Type*}

/-- The map is locally constant on the set `E` with its relative topology. -/
def RelLC (E : Set X) (f : X → α) : Prop := ∀ x ∈ E, ∀ᶠ y in 𝓝[E] x, f y = f x

namespace RelLC

variable {E : Set X}

theorem of_lc {f : X → α} (h : IsLocallyConstant f) : RelLC E f := fun x _ => ((IsLocallyConstant.iff_eventually_eq f).1 h x).filter_mono nhdsWithin_le_nhds

theorem const (a : α) : RelLC E fun _ : X => a := fun _ _ => Eventually.of_forall fun _ => rfl

theorem univ_iff {f : X → α} : RelLC univ f ↔ IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  exact ⟨fun h x => by have h1 := h x (mem_univ x); rwa [nhdsWithin_univ] at h1, fun h x _ => by rw [nhdsWithin_univ]; exact h x⟩

theorem mono {E' : Set X} {f : X → α} (h : RelLC E f) (hE : E' ⊆ E) : RelLC E' f := fun x hx => (h x (hE hx)).filter_mono (nhdsWithin_mono x hE)

theorem comb (F : α → β → γ) {a : X → α} {b : X → β} (ha : RelLC E a) (hb : RelLC E b) : RelLC E fun x => F (a x) (b x) := fun x hx => by
  filter_upwards [ha x hx, hb x hx] with y h1 h2
  rw [h1, h2]

theorem comp {f : X → α} (h : RelLC E f) (φ : α → β) : RelLC E fun x => φ (f x) := fun x hx => by
  filter_upwards [h x hx] with y h1
  rw [h1]

theorem comp_continuous {E' : Set Y} {f : Y → α} (h : RelLC E' f) {g : X → Y} (hg : Continuous g) (hE : ∀ x ∈ E, g x ∈ E') : RelLC E fun x => f (g x) :=
  fun x hx => (hg.continuousWithinAt.tendsto_nhdsWithin hE).eventually (h (g x) (hE x hx))

theorem congr {f f' : X → α} (h : RelLC E f) (hf : ∀ x ∈ E, f' x = f x) : RelLC E f' := fun x hx => by
  filter_upwards [h x hx, self_mem_nhdsWithin] with y h1 h2
  rw [hf y h2, hf x hx, h1]

/-- A map on a clopen set and zero elsewhere. -/
theorem ite {f : X → ℕ} (h : RelLC E f) {q : X → Prop} [DecidablePred q] (hq : IsClopen {x | q x}) : RelLC E fun x => if q x then f x else 0 := fun x hx => by
  by_cases h1 : q x
  · filter_upwards [h x hx, nhdsWithin_le_nhds (hq.2.mem_nhds h1)] with y h2 h3
    rw [ite_eq_left h1, ite_eq_left (show q y from h3), h2]
  · filter_upwards [nhdsWithin_le_nhds (hq.1.isOpen_compl.mem_nhds (show x ∈ {x | q x}ᶜ from h1))] with y h3
    rw [ite_eq_right h1, ite_eq_right (show ¬ q y from h3)]

theorem and {P : Prop} [Decidable P] {f : X → ℕ} (h : RelLC E f) : RelLC E fun x => if P then f x else 0 := by
  by_cases hP : P
  · simp only [hP, ite_true]; exact h
  · simp only [hP, ite_false]; exact const 0

theorem sigma {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)] {E : Set (Σ i, A i)} {f : (Σ i, A i) → α}
    (h : ∀ i, RelLC (Sigma.mk i ⁻¹' E) fun x => f ⟨i, x⟩) : RelLC E f := by
  rintro ⟨i, x⟩ hx
  have h1 := h i x hx
  rw [eventually_nhdsWithin_iff] at h1 ⊢
  rw [(Topology.IsOpenEmbedding.sigmaMk (σ := A) (i := i)).map_nhds_eq x |>.symm, eventually_map]
  exact h1

theorem pi {J : Type*} [Finite J] {f : J → X → α} (h : ∀ j, RelLC E (f j)) : RelLC E fun x j => f j x := fun x hx => by
  filter_upwards [eventually_all.2 fun j => h j x hx] with y h1
  exact funext h1

/-- A subset of a piece on which a relatively locally constant map has a given value. -/
theorem fiber_eq {f : X → α} (h : RelLC E f) (v : α) : ∃ O, IsOpen O ∧ E ∩ f ⁻¹' {v} = E ∩ O := by
  refine ⟨⋃₀ {O | IsOpen O ∧ ∀ y ∈ O ∩ E, f y = v}, isOpen_sUnion fun O hO => hO.1, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hv⟩
    obtain ⟨O, hO, hxO, h1⟩ := mem_nhdsWithin.1 (h x hx)
    exact ⟨hx, O, ⟨hO, fun y hy => (h1 hy).trans hv⟩, hxO⟩
  · rintro ⟨hx, O, hO, hxO⟩
    exact ⟨hx, hO.2 x ⟨hxO, hx⟩⟩

end RelLC

/-! ### Countable unions of closed sets -/

/-- The map is locally constant on each set of a countable cover by countable unions of closed sets. -/
structure Pieces (X : Type*) [TopologicalSpace X] (J : Type*) where
  set : J → Set X
  fsigma : ∀ j, IsFSigma (set j)
  cover : ∀ x, ∃ j, x ∈ set j

variable {J : Type*} [Countable J] [SecondCountableTopology X] (hb : TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U}) (P : Pieces X J)

include hb in
/-- All fibers are countable unions of closed sets. -/
theorem Pieces.fiber_fsigma {f : X → α} (h : ∀ j, RelLC (P.set j) f) (v : α) : IsFSigma (f ⁻¹' {v}) := by
  have h1 : f ⁻¹' {v} = ⋃ j, P.set j ∩ f ⁻¹' {v} := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun hx => (P.cover x).imp fun j hj => ⟨hj, hx⟩, fun ⟨j, hj⟩ => hj.2⟩
  rw [h1]
  refine IsFSigma.iUnion fun j => ?_
  obtain ⟨O, hO, h2⟩ := (h j).fiber_eq v
  rw [h2]
  exact (P.fsigma j).inter (IsFSigma.of_isOpen hb hO)

include hb in
/-- A bounded load that is locally constant on the pieces is of Baire class one. -/
theorem Pieces.baireOne [CompactSpace X] {f : X → ℕ} {N : ℕ} (hN : ∀ x, f x ≤ N) (h : ∀ j, RelLC (P.set j) f) : BaireOne f := by
  let g : X → Fin (N + 1) := fun x => ⟨f x, Nat.lt_succ_of_le (hN x)⟩
  have h1 : BaireOne g := baireOne_of_fSigma_fibers hb fun a => P.fiber_fsigma hb (fun j => by
    intro x hx
    filter_upwards [h j x hx] with y hy
    exact Fin.ext hy) a
  exact h1.comp Fin.val

end Paper11
