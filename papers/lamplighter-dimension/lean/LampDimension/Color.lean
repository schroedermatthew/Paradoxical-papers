import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # §6.3. Qualitative clock input from the project's earlier Corollary 2

This argument supplies clocks at arbitrary accuracy. It gives no claim about
the quantitative list size or simultaneous diameter in Theorem A. -/

set_option autoImplicit false

/-! A finite Borel coloring separating the distinct points of every translate window. -/

namespace MajorityClock

variable {X : Type*} {I : Type} [MeasurableSpace X] [StandardBorelSpace X] [Fintype I]

/-- A basic open set can isolate a point from its finitely many distinct neighbors. -/
private theorem countableColor (t : I → X → X) (ht : ∀ i, Measurable (t i)) :
    ∃ k : X → ℕ, Measurable k ∧ ∀ x i, k x = k (t i x) → t i x = x := by
  classical
  let := upgradeStandardBorel X
  obtain ⟨B, hB⟩ := TopologicalSpace.exists_seq_basis X
  let good (x : X) (n : ℕ) := x ∈ B n ∧ ∀ i, t i x ∈ B n → t i x = x
  have existsGood (x : X) : ∃ n, good x n := by
    let S := Set.range (fun i => t i x) \ {x}
    have hS : S.Finite := (Set.finite_range _).sdiff
    have hx : x ∈ Sᶜ := fun h => h.2 rfl
    obtain ⟨_, ⟨n, rfl⟩, hn, hsub⟩ :=
      hB.exists_subset_of_mem_open hx hS.isClosed.isOpen_compl
    refine ⟨n, hn, fun i hi => ?_⟩
    by_contra hne
    exact hsub hi ⟨⟨i, rfl⟩, hne⟩
  have measGood (n : ℕ) : MeasurableSet {x | good x n} := by
    have hb := (hB.isOpen (Set.mem_range_self n)).measurableSet
    exact (hb.mem.and (Measurable.forall fun i =>
      (hb.mem.comp (ht i)).imp ((ht i).eq measurable_id))).setOf
  let k := fun x => Nat.find (existsGood x)
  have hk (x : X) : good x (k x) := Nat.find_spec (existsGood x)
  refine ⟨k, measurable_find existsGood measGood, fun x i heq => (hk x).2 i ?_⟩
  rw [heq]
  exact (hk _).1

/-- Each stage recolors one independent set. A palette with one extra color lets us
avoid even the provisional colors of neighbors waiting for a later stage. -/
private theorem greedyColor (t : I → X → X) (ht : ∀ i, Measurable (t i))
    (hsym : ∀ x i, ∃ j, t j (t i x) = x) :
    ∃ c : X → Fin (Fintype.card I + 1),
      Measurable c ∧ ∀ x i, c x = c (t i x) → t i x = x := by
  classical
  obtain ⟨k, hk, hsep⟩ := countableColor t ht
  let C := Fin (Fintype.card I + 1)
  have available (f : I → C) : ∃ a : C, ∀ i, a ≠ f i := by
    by_contra! hall
    have h : Function.Surjective f := fun a => (hall a).imp fun _ h => h.symm
    simpa [C] using Fintype.card_le_of_surjective f h
  choose pick hpick using available
  let stage : ℕ → X → C := Nat.rec (fun _ => 0) fun n prev x =>
    if k x = n then pick (fun i => prev (t i x)) else prev x
  have hstage (n : ℕ) : Measurable (stage n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact Measurable.ite (hk.eq_const n).setOf
        ((measurable_of_finite pick).comp (measurable_pi_iff.mpr fun i => ih.comp (ht i))) ih
  let c (x : X) := stage (k x + 1) x
  have hmeas : Measurable (fun p : X × ℕ => stage (p.2 + 1) p.1) :=
    measurable_from_prod_countable_left fun n => hstage (n + 1)
  have stable (x : X) (m : ℕ) (hm : k x + 1 ≤ m) : stage m x = c x := by
    induction hm with
    | refl => rfl
    | @step m h ih =>
      have hne : k x ≠ m := Nat.ne_of_lt h
      exact (ite_eq_right hne).trans ih
  have later (x : X) (i : I) (h : k (t i x) < k x) : c x ≠ c (t i x) := by
    rw [← stable (t i x) (k x) h]
    have hcx : c x = pick (fun j => stage (k x) (t j x)) := ite_eq_left rfl
    rw [hcx]
    exact hpick _ i
  refine ⟨c, hmeas.comp (measurable_id.prodMk hk), fun x i heq => ?_⟩
  rcases lt_trichotomy (k x) (k (t i x)) with h | h | h
  · obtain ⟨j, hj⟩ := hsym x i
    exact False.elim (later (t i x) j (by rwa [hj]) (by rwa [hj, eq_comm]))
  · exact hsep x i h
  · exact False.elim (later x i h heq)

/-- A single Borel coloring is injective on every set of points reached using `Q`.
Repeated points caused by stabilizers impose no additional constraint. -/
theorem finiteColor {G : Type} {X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableConstSMul G X] (Q : Finset G) :
    ∃ n : ℕ, ∃ c : X → Fin n, Measurable c ∧ ∀ x : X, ∀ g ∈ Q, ∀ h ∈ Q,
      c (g • x) = c (h • x) → g • x = h • x := by
  let t (p : Q × Q) (x : X) := (p.2.val * p.1.val⁻¹) • x
  have ht (p : Q × Q) : Measurable (t p) := measurable_const_smul _
  have hsym (x : X) (p : Q × Q) : ∃ q, t q (t p x) = x := by
    exact ⟨p.swap, by simp [t, mul_smul]⟩
  obtain ⟨c, hc, hsep⟩ := greedyColor t ht hsym
  refine ⟨_, c, hc, fun x g hg h hh heq => ?_⟩
  have he : t (⟨g, hg⟩, ⟨h, hh⟩) (g • x) = h • x := by simp [t, mul_smul]
  exact (hsep (g • x) _ (heq.trans (congrArg c he.symm))).symm.trans he

end MajorityClock

namespace MajorityClock

/-- Rank all labels by their images under a permutation. The fraction of orders
whose first label from `U` lies in `L` is at least any lower bound for |L| / |U|. -/
theorem goodOrders {A : Type} [Fintype A] [LinearOrder A] (L U : Finset A)
    (sub : L ⊆ U) (hu : U.Nonempty) (ε : ℝ)
    (h : (1 - ε) * (U.card : ℝ) ≤ (L.card : ℝ)) :
    ∃ S : Finset (Equiv.Perm A),
      (1 - ε) * (Fintype.card (Equiv.Perm A) : ℝ) ≤ (S.card : ℝ) ∧
      ∀ π ∈ S, ∃ a ∈ L, ∀ b ∈ U, π a ≤ π b := by
  have ex (π : Equiv.Perm A) : ∃ a ∈ U, ∀ b ∈ U, π a ≤ π b :=
    U.exists_min_image π hu
  choose first first_mem least using ex
  obtain ⟨b, hb⟩ := hu
  let orders := (Finset.univ : Finset (Equiv.Perm A))
  let m := (orders.filter fun π => first π = b).card
  -- Every label in U comes first in exactly m orders.
  have count (T : Finset A) (hT : T ⊆ U) :
      (orders.filter fun π => first π ∈ T).card = T.card * m := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    apply Finset.sum_const_nat
    intro a ha
    have stays (x : A) (hx : x ∈ U) : Equiv.swap a b x ∈ U := by
      rw [Equiv.swap_apply_def]
      split
      · exact hb
      split
      · exact hT ha
      · exact hx
    -- Precomposing by (a b) exchanges the two fibers of first.
    apply Finset.card_equiv ((Equiv.swap a b).equivCongr (Equiv.refl A))
    intro π
    let ρ := (Equiv.swap a b).equivCongr (Equiv.refl A) π
    have key : first π = Equiv.swap a b (first ρ) := by
      apply π.injective
      apply le_antisymm
      · exact least π _ (stays _ (first_mem ρ))
      · simpa only [ρ, Equiv.equivCongr_apply_apply, Equiv.symm_swap,
          Equiv.refl_apply, Equiv.swap_apply_self] using least ρ _ (stays _ (first_mem π))
    simp only [orders, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [key, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  refine ⟨orders.filter (fun π => first π ∈ L), ?_, fun π hπ =>
    ⟨first π, (Finset.mem_filter.mp hπ).2, least π⟩⟩
  have allOrders : Fintype.card (Equiv.Perm A) = U.card * m := by
    simpa [orders, first_mem] using count U (Finset.Subset.refl U)
  rw [allOrders, count L sub, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

end MajorityClock
