import Paper1.Measured
import Paper1.Descent
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Examples for Theorem 9.1

The first example states the theorem for the system that Section 9.1 writes out, with ordinary sets.

In the others the integers act on a Cantor space by the powers of a homeomorphism `T`. The system has one
unknown `P` and the equation `P = X \ T P`.

1. The translation `T x = x + 1` of the 3-adic integers is minimal. The system has a solution by sets, but
   no clopen solution. So the conclusion of Theorem 9.1 fails for this action.
2. For a generic minimal action of the integers on a Cantor space the system has a clopen solution.
-/

namespace Paper1

open Topology TopologicalSpace

/-! ### The system in the text -/

open Classical in
/-- The system `P ⊆ C`, `g P ⊔ Q = D` of Section 9.1. -/
noncomputable def sampleSystem {Γ : Type*} (g : Γ) : System Γ (Fin 2) (Fin 2) :=
  {(.inter (.unknown 0) (.const 0), .unknown 0),
    (.inter (.move g (.unknown 0)) (.unknown 1), .empty),
    (.union (.move g (.unknown 0)) (.unknown 1), .const 1)}

theorem solves_sampleSystem {Γ Z : Type*} [SMul Γ Z] {g : Γ} {c P : Fin 2 → Set Z} :
    Solves (sampleSystem g) c P ↔ P 0 ⊆ c 0 ∧ (fun z => g • z) '' P 0 ∩ P 1 = ∅ ∧
      (fun z => g • z) '' P 0 ∪ P 1 = c 1 := by
  unfold Solves sampleSystem
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  exact and_congr Set.inter_eq_left Iff.rfl

/-- **Theorem 9.1 for the system in the text**, with ordinary sets. -/
theorem example91_system (Γ X : Type*) [Group Γ] [Countable Γ] [TopologicalSpace X] [IsCantor X] :
    ∃ 𝒢 : Set (Act Γ X), IsGδ 𝒢 ∧ Dense 𝒢 ∧ ∀ α ∈ 𝒢, ∀ (g : Γ) (C D : Set X), IsClopen C →
      IsClopen D → (∃ P Q : Set X, P ⊆ C ∧ α.map g '' P ∩ Q = ∅ ∧ α.map g '' P ∪ Q = D) →
        ∃ P Q : Set X, IsClopen P ∧ IsClopen Q ∧ P ⊆ C ∧ α.map g '' P ∩ Q = ∅ ∧
          α.map g '' P ∪ Q = D := by
  obtain ⟨𝒢, h1, h2, h3⟩ := theorem91.{0} (Γ := Γ) (X := X)
  refine ⟨𝒢, h1, h2, fun α hα g C D hC hD => ?_⟩
  rintro ⟨P, Q, h⟩
  have hc : ∀ i, IsClopen ((![C, D] : Fin 2 → Set X) i) := by
    intro i
    fin_cases i
    · exact hC
    · exact hD
  obtain ⟨R, hR, hs⟩ := (h3 α hα).1.setsSuffice 2 2 (sampleSystem g) ![C, D] hc
    ⟨![P, Q], solves_sampleSystem.2 h⟩
  exact ⟨R 0, R 1, hR 0, hR 1, solves_sampleSystem.1 hs⟩

/-! ### The 3-adic integers as a Cantor space -/

instance : IsCantor ℤ_[3] where
  nonempty := inferInstance
  compact := inferInstance
  metrizable := inferInstance
  zeroDimensional := inferInstance
  not_isOpen_singleton x hx := by
    have h0 : IsOpen ({0} : Set ℤ_[3]) := by
      have h1 : IsOpen ((fun y : ℤ_[3] => x + y) ⁻¹' {x}) :=
        hx.preimage (continuous_const.add continuous_id)
      have e : (fun y : ℤ_[3] => x + y) ⁻¹' {x} = {0} := by
        ext y
        simp
      rwa [e] at h1
    haveI : DiscreteTopology ℤ_[3] := discreteTopology_of_isOpen_singleton_zero h0
    haveI : Finite ℤ_[3] := finite_of_compact_of_discrete
    haveI : Infinite ℤ_[3] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[3]) Nat.cast_injective
    exact not_finite ℤ_[3]

/-- The translations by the integers form a minimal action. -/
instance : MulAction.IsMinimal (Multiplicative ℤ) ℤ_[3] := by
  refine ⟨fun x => ?_⟩
  have h1 : DenseRange fun n : ℤ => (n : ℤ_[3]) + x :=
    (Homeomorph.addRight x).surjective.denseRange.comp PadicInt.denseRange_intCast
      (Homeomorph.addRight x).continuous
  refine h1.mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨Multiplicative.ofAdd n, rfl⟩

/-- The action of the integers on the 3-adic integers by translations. -/
noncomputable def adicAction : Act (Multiplicative ℤ) ℤ_[3] := Act.conj (Homeomorph.refl ℤ_[3])

/-! ### The system -/

/-- The system `P = X \ g P` with one unknown and no constants. -/
def alternate {Γ : Type*} (g : Γ) : System Γ (Fin 0) (Fin 1) :=
  {(.unknown 0, .compl (.move g (.unknown 0)))}

theorem solves_alternate {Γ Z : Type*} [SMul Γ Z] {g : Γ} {c : Fin 0 → Set Z} {P : Fin 1 → Set Z} :
    Solves (alternate g) c P ↔ ∀ z, z ∈ P 0 ↔ z ∉ (fun z => g • z) '' P 0 := by
  unfold Solves alternate
  simp only [Finset.mem_singleton, forall_eq]
  exact Set.ext_iff

/-- **The conclusion of Theorem 9.1 fails for some minimal actions.** For the translations of the 3-adic
integers the system `P = X \ T P` has a solution by sets, but no clopen solution. -/
theorem example91 : adicAction ∈ minimalActions (Multiplicative ℤ) ℤ_[3] ∧ ¬adicAction.SetsSuffice := by
  refine ⟨Act.isMinimal_conj _, fun h => ?_⟩
  obtain ⟨_, _, ⟨P, hP⟩, h4⟩ := example96.{0}
  obtain ⟨Q, hQ, hs⟩ := h 0 1 (alternate addOne) (fun i => i.elim0) (fun i => i.elim0)
    ⟨fun _ => P, solves_alternate.2 hP⟩
  exact h4 ℤ_[3] id Subtype.val ⟨continuous_id, Function.surjective_id, fun _ _ => rfl⟩
    (fun _ _ => Iff.rfl) ⟨Q 0, hQ 0, solves_alternate.1 hs⟩

/-! ### Generic minimal actions of the integers -/

section Integers

variable {Z : Type*} [MulAction (Multiplicative ℤ) Z]

/-- A free action of the integers has a set that contains every other point of each orbit. -/
theorem exists_alternate_of_free (h : IsFreeAction (Multiplicative ℤ) Z) :
    ∃ P : Set Z, ∀ z, z ∈ P ↔ z ∉ (fun z => addOne • z) '' P := by
  -- count the steps from a representative of the orbit
  let r : Z → Z := fun x => (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) Z) x).out
  have hr : ∀ x, ∃ n : ℤ, x = Multiplicative.ofAdd n • r x := by
    intro x
    have h1 : (MulAction.orbitRel (Multiplicative ℤ) Z).r (r x) x := Quotient.exact (Quotient.out_eq _)
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h1
    exact ⟨Multiplicative.toAdd g⁻¹, by
      rw [← hg]
      exact (inv_smul_smul g x).symm⟩
  have hr1 : ∀ x, r (addOne⁻¹ • x) = r x := by
    intro x
    have h1 : Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) Z) (addOne⁻¹ • x) =
        Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) Z) x :=
      Quotient.sound (MulAction.orbitRel_apply.2 ⟨addOne⁻¹, rfl⟩)
    exact congrArg Quotient.out h1
  choose n hn using hr
  have hstep : ∀ x, n x = n (addOne⁻¹ • x) + 1 := by
    intro x
    have h1 : addOne⁻¹ • x = Multiplicative.ofAdd (n (addOne⁻¹ • x)) • r x := by
      have h2 := hn (addOne⁻¹ • x)
      rwa [hr1] at h2
    have h3 : Multiplicative.ofAdd (n x) • r x =
        (addOne * Multiplicative.ofAdd (n (addOne⁻¹ • x))) • r x := by
      rw [mul_smul, ← h1, smul_inv_smul, ← hn]
    have h4 : (Multiplicative.ofAdd (n x))⁻¹ * (addOne * Multiplicative.ofAdd (n (addOne⁻¹ • x))) = 1 := by
      refine h _ (r x) ?_
      rw [mul_smul, ← h3, inv_smul_smul]
    have h5 : Multiplicative.ofAdd (n x) = addOne * Multiplicative.ofAdd (n (addOne⁻¹ • x)) :=
      inv_mul_eq_one.1 h4
    have h6 : n x = 1 + n (addOne⁻¹ • x) := congrArg Multiplicative.toAdd h5
    rw [h6, add_comm]
  refine ⟨{x | Even (n x)}, fun x => ?_⟩
  rw [mem_translate, Set.mem_setOf_eq, Set.mem_setOf_eq, hstep x, Int.even_add_one]

/-- A minimal action of the integers on a Cantor space is free. -/
theorem isFreeAction_of_isMinimal [TopologicalSpace Z] [IsCantor Z]
    [ContinuousConstSMul (Multiplicative ℤ) Z] [MulAction.IsMinimal (Multiplicative ℤ) Z] :
    IsFreeAction (Multiplicative ℤ) Z := by
  intro g x hg
  by_contra hne
  -- otherwise some orbit is finite
  have hn : Multiplicative.toAdd g ≠ 0 := hne
  have hfin : (MulAction.orbit (Multiplicative ℤ) x).Finite := by
    refine ((Set.finite_Ico (0 : ℤ) |Multiplicative.toAdd g|).image
      fun r => Multiplicative.ofAdd r • x).subset ?_
    rintro _ ⟨m, rfl⟩
    refine ⟨Multiplicative.toAdd m % Multiplicative.toAdd g,
      ⟨Int.emod_nonneg _ hn, Int.emod_lt_abs _ hn⟩, ?_⟩
    have h1 : g ^ (Multiplicative.toAdd m / Multiplicative.toAdd g) • x = x :=
      Subgroup.zpow_mem (MulAction.stabilizer (Multiplicative ℤ) x) (MulAction.mem_stabilizer_iff.2 hg) _
    have h2 : m = Multiplicative.ofAdd (Multiplicative.toAdd m % Multiplicative.toAdd g) *
        g ^ (Multiplicative.toAdd m / Multiplicative.toAdd g) := by
      refine Multiplicative.toAdd.injective ?_
      rw [toAdd_mul, toAdd_ofAdd, toAdd_zpow, smul_eq_mul, mul_comm]
      exact (Int.emod_add_mul_ediv _ _).symm
    change _ = m • x
    conv_rhs => rw [h2, mul_smul, h1]
  have huniv : (Set.univ : Set Z).Finite := by
    have h1 := (MulAction.dense_orbit (Multiplicative ℤ) x).closure_eq
    rw [hfin.isClosed.closure_eq] at h1
    rwa [h1] at hfin
  haveI : Finite Z := Set.finite_univ_iff.1 huniv
  exact IsCantor.not_isOpen_singleton x (isOpen_discrete _)

end Integers

/-- **An application of Theorem 9.1.** For a generic minimal action of the integers on a Cantor space `X`,
some clopen set `P` satisfies `P = X \ T P`. -/
theorem example91_generic (X : Type*) [TopologicalSpace X] [IsCantor X] :
    (minimalActions (Multiplicative ℤ) X).Nonempty ∧
      ∃ 𝒢 : Set (minimalActions (Multiplicative ℤ) X), IsGδ 𝒢 ∧ Dense 𝒢 ∧
        ∀ α ∈ 𝒢, ∃ P : Set X, IsClopen P ∧ ∀ x, x ∈ P ↔ x ∉ (α : Act (Multiplicative ℤ) X).map addOne '' P := by
  obtain ⟨b⟩ := nonempty_homeomorph ℤ_[3] X
  refine ⟨⟨Act.conj b, Act.isMinimal_conj b⟩, ?_⟩
  haveI : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  obtain ⟨𝒢, h1, h2, h3⟩ := theorem91_minimal.{0} (Γ := Multiplicative ℤ) (X := X)
  refine ⟨𝒢, h1, h2, fun α hα => ?_⟩
  haveI : MulAction.IsMinimal (Multiplicative ℤ) (α : Act (Multiplicative ℤ) X).Space := α.2
  obtain ⟨P, hP⟩ := exists_alternate_of_free
    (isFreeAction_of_isMinimal (Z := (α : Act (Multiplicative ℤ) X).Space))
  obtain ⟨Q, hQ, hs⟩ := (h3 α hα).1.setsSuffice 0 1 (alternate addOne) (fun i => i.elim0) (fun i => i.elim0)
    ⟨fun _ => P, solves_alternate.2 hP⟩
  exact ⟨Q 0, hQ 0, solves_alternate.1 hs⟩

/-- Some action has an invariant probability: the trivial action and a point mass. -/
theorem measuredActions_nonempty (Γ X : Type*) [Group Γ] [TopologicalSpace X] [MeasurableSpace X]
    [Nonempty X] : (measuredActions Γ X).Nonempty := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact ⟨Act.equivHom.symm 1, MeasureTheory.Measure.dirac x, inferInstance, fun _ =>
    MeasureTheory.Measure.map_id⟩

end Paper1
