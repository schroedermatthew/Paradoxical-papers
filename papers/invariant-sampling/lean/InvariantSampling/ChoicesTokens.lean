import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! §2 of Invariant choices, random averaging and smoothness.
Finite Borel colorings, order counts and labels counted with multiplicity.
The order bound here counts bad permutations directly over the naturals. -/

namespace InvariantSampling.Choices

open Finset

section Coloring
variable {X : Type*} {I : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Fintype I]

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
theorem finiteColor {G : Type*} {X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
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

end Coloring

/-- The first label in a uniformly ordered union is uniform there. -/
theorem badOrders {A : Type} [Fintype A] [LinearOrder A] (L U : Finset A)
    (sub : L ⊆ U) (hu : U.Nonempty) (B : Finset (Equiv.Perm A))
    (bad : ∀ π ∈ B, ∀ a ∈ L, (∀ b ∈ U, π a ≤ π b) → False) :
    B.card * U.card ≤ (U.card - L.card) * Fintype.card (Equiv.Perm A) := by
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
  have allOrders : Fintype.card (Equiv.Perm A) = U.card * m := by
    simpa [orders, first_mem] using count U (Finset.Subset.refl U)
  have hcnt : B.card ≤ (U.card - L.card) * m := by
    have hsub : B ⊆ orders.filter (fun π => first π ∈ U \ L) := by
      intro π hπ
      exact mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr
        ⟨first_mem π, fun h => bad π hπ _ h (least π)⟩⟩
    have h := card_le_card hsub
    rwa [count _ sdiff_subset, card_sdiff_of_subset sub] at h
  calc
    _ ≤ ((U.card - L.card) * m) * U.card := Nat.mul_le_mul_right _ hcnt
    _ = _ := by rw [allOrders]; ac_rfl

abbrev Token (n k : ℕ) := Fin n ×ₗ Fin k

variable {G : Type*} {X : Type*} {n k : ℕ}

def multiplicity (Q : Finset G) (f : Q → Fin n) (z : Fin n) : ℕ :=
  (univ.filter (fun a : Q => f a = z)).card

def tokens (k : ℕ) (Q : Finset G) (f : Q → Fin n) : Finset (Token n k) :=
  univ.biUnion fun z : Fin n =>
    (univ.filter fun j : Fin k => j.val < multiplicity Q f z).image
      (fun j => toLex (z, j))

theorem mem_tokens {Q : Finset G} {f : Q → Fin n} {a : Token n k} :
    a ∈ tokens k Q f ↔ (ofLex a).2.val < multiplicity Q f (ofLex a).1 := by
  rw [tokens, mem_biUnion]
  constructor
  · rintro ⟨z, _, ha⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hj).2
  · intro h
    exact ⟨(ofLex a).1, mem_univ _, mem_image.mpr
      ⟨(ofLex a).2, mem_filter.mpr ⟨mem_univ _, h⟩, by simp⟩⟩

theorem card_tokens (Q : Finset G) (f : Q → Fin n) (hk : Q.card < k) :
    (tokens k Q f).card = Q.card := by
  unfold tokens
  rw [card_biUnion]
  · trans ∑ z : Fin n, multiplicity Q f z
    · refine sum_congr rfl fun z _ => ?_
      rw [card_image_of_injective _ (by
        intro i j hij
        exact (congrArg Prod.snd (toLex.injective hij)))]
      have bound : multiplicity Q f z < k := by
        unfold multiplicity
        exact lt_of_le_of_lt (card_filter_le _ _) (by simpa using hk)
      let b : Fin k := ⟨multiplicity Q f z, bound⟩
      have eq : (univ.filter fun j : Fin k => j.val < multiplicity Q f z) = Iio b := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_Iio]
        rfl
      rw [eq, Fin.card_Iio]
    · unfold multiplicity
      rw [sum_card_fiberwise_eq_card_filter]
      simp
  · intro z _ w _ ne
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    obtain ⟨j, _, he⟩ := mem_image.mp hv
    exact ne (congrArg Prod.fst (toLex.injective he.symm))

theorem tokens_mono {Q R : Finset G} {f : Q → Fin n} {g : R → Fin n}
    (e : Q → R) (inj : Function.Injective e) (agree : ∀ a, f a = g (e a)) :
    tokens k Q f ⊆ tokens k R g := by
  intro a ha
  apply mem_tokens.mpr
  refine lt_of_lt_of_le (mem_tokens.mp ha) ?_
  unfold multiplicity
  refine card_le_card_of_injOn e ?_ inj.injOn
  intro b hb
  exact mem_filter.mpr ⟨mem_univ _, (agree b).symm.trans (mem_filter.mp hb).2⟩

/-- A deterministic choice of an address from a finite pattern. Its color
is the color of every least token under the given permutation. -/
theorem chooseAddress (Q : Finset G) (hq : Q.Nonempty) (hk : Q.card < k)
    (π : Equiv.Perm (Token n k)) :
    ∃ pick : (Q → Fin n) → Q, ∀ f a, a ∈ tokens k Q f →
      (∀ b ∈ tokens k Q f, π a ≤ π b) → f (pick f) = (ofLex a).1 := by
  classical
  refine Classical.axiomOfChoice (β := fun _ : Q → Fin n => ↥Q)
    (r := fun f u => ∀ a ∈ tokens k Q f, (∀ b ∈ tokens k Q f, π a ≤ π b) →
      f u = (ofLex a).1) ?_
  intro f
  have hpos : (tokens k Q f).Nonempty := by
    rw [← card_pos, card_tokens Q f hk]
    exact hq.card_pos
  obtain ⟨b, hb, low⟩ := exists_min_image _ π hpos
  have hmass : 0 < multiplicity Q f (ofLex b).1 :=
    lt_of_le_of_lt (Nat.zero_le _) (mem_tokens.mp hb)
  obtain ⟨u, hu⟩ := card_pos.mp hmass
  refine ⟨u, fun a ha h => ?_⟩
  have he : a = b := π.injective (le_antisymm (h _ hb) (low _ ha))
  rw [he]
  exact (mem_filter.mp hu).2

variable [Group G] [MulAction G X]

def patternOf (c : X → Fin n) (Q : Finset G) (x : X) : Q → Fin n :=
  fun a => c (a.val • x)

theorem commonWindow (c : X → Fin n) (x : X) (L Q U : Finset G) (g : G)
    (inside : ∀ a ∈ L, a * g⁻¹ ∈ Q) (outside : ∀ a ∈ Q, a * g ∈ U) :
    tokens k L (patternOf c L x) ⊆ tokens k Q (patternOf c Q (g • x)) ∧
    tokens k Q (patternOf c Q (g • x)) ⊆ tokens k U (patternOf c U x) := by
  constructor
  · apply tokens_mono (fun a => ⟨a.val * g⁻¹, inside _ a.property⟩)
    · intro a b h
      exact Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
    · intro a
      simp [patternOf, mul_smul]
  · apply tokens_mono (fun a => ⟨a.val * g, outside _ a.property⟩)
    · intro a b h
      exact Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
    · intro a
      simp [patternOf, mul_smul]

end InvariantSampling.Choices
