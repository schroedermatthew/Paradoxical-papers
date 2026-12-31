import Mathlib.Basic.Finite.Sum
import Paper2.Adjoin

/-!
# Adding a finite family of named matchings (§10)

Start with vacant names for the new edges. At each step apply Lemma 8
to the entire current forest, so the matching avoids cycles involving
any of its predecessors. An empty pair needs no new edges.
-/

noncomputable section
open Classical TopologicalSpace

namespace Paper2.Graph

open Cells Named

variable {V I J Q : Type*} [TopologicalSpace V]

/-- Give the old graph additional, initially inactive, names. -/
private def vacant (G : Graph V I) (J : Type*) : Graph V (I ⊕ J) where
  left := G.left
  left_clopen := G.left_clopen
  active := Sum.elim G.active (fun _ => ∅)
  clopen := by
    rintro (i | j)
    · exact G.clopen i
    · exact isClopen_empty
  turn := Sum.elim G.turn (fun _ => Homeomorph.refl V)
  invol := by
    rintro (i | j)
    · exact G.invol i
    · exact fun _ => rfl
  stays := by
    rintro (i | j)
    · exact G.stays i
    · exact fun _ h => h
  changes := by
    rintro (i | j)
    · exact G.changes i
    · exact fun _ h => False.elim h
  unique := by
    rintro x (i | _) (j | _) hi hj he
    · exact congrArg Sum.inl (G.unique x i j hi hj he)
    · exact False.elim hj
    · exact False.elim hi
    · exact False.elim hi

/-- Retain names along an injection. -/
private def along (G : Graph V J) (e : I ↪ J) : Graph V I where
  left := G.left
  left_clopen := G.left_clopen
  active i := G.active (e i)
  clopen i := G.clopen (e i)
  turn i := G.turn (e i)
  invol i := G.invol (e i)
  stays i := G.stays (e i)
  changes i := G.changes (e i)
  unique x i j hi hj he := e.injective (G.unique x (e i) (e j) hi hj he)

/-- Move the fresh name into the vacant position and forget that position's
previous label. No equivalence of the two name types is required. -/
private def slot (k : I) : I ↪ Option I where
  toFun i := if i = k then none else some i
  inj' := by
    intro i j he
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp_all

private theorem slot_same (k : I) : slot k k = none := ite_eq_left rfl
private theorem slot_other (k : I) {i : I} (hi : i ≠ k) : slot k i = some i := ite_eq_right hi

variable [AddCommMonoid Q] {μ : Set V → Q}

/-- The image of any subset of the first clopen under the new color.
This will transfer preservation from the restricted clopens to the graph. -/
private theorem exchange_image {A B U : Set V} (e : A ≃ₜ B) (hU : U ⊆ A) :
    exchange e '' U = Subtype.val '' (e '' ((Subtype.val : A → V) ⁻¹' U)) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨⟨u, hU hu⟩, hu, rfl⟩, (from_left e ⟨u, hU hu⟩).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u.val, hu, from_left e u⟩

variable [CompactSpace V] [MetrizableSpace V] [ZeroDimensionalSpace V] [Finite I]

private theorem fill_slot (G : Graph V I) (k : I) (hk : G.active k = ∅)
    (hg : G.graph.IsAcyclic) (hinv : ∀ r ∈ G.pairs, μ r.1 = μ r.2)
    (hs : Pairing.Splitting μ) (hd : DivisibleCone Q)
    {A B : Set V} (ha : IsClopen A) (hb : IsClopen B)
    (hl : A ⊆ G.left) (hr : B ⊆ G.leftᶜ) (he : μ A = μ B) :
    ∃ H : Graph V I, H.graph.IsAcyclic ∧ (∀ r ∈ H.pairs, μ r.1 = μ r.2) ∧
      H.left = G.left ∧ (∀ i, i ≠ k → H.active i = G.active i) ∧
      (∀ i, i ≠ k → H.turn i = G.turn i) ∧ H.active k = A ∪ B ∧ H.turn k '' A = B := by
  by_cases hn : A.Nonempty
  · have hn' := (hs.nonempty_iff hb).mpr (he ▸ hs.detects _ ha hn)
    let : Nonempty A := hn.to_subtype
    let : Nonempty B := hn'.to_subtype
    have hdis : Disjoint A B := Set.disjoint_left.mpr fun _ a b => hr b (hl a)
    obtain ⟨f, hf⟩ := lemma8 (G := ofGraph G) hg ha hb hdis (splitting_value hs ha)
      (splitting_value hs hb) hd (by simpa using he)
    have cross (x : A) : (f.map x).val ∈ G.left ↔ x.val ∉ G.left :=
      iff_of_false (hr (f.map x).property) (not_not.mpr (hl x.property))
    let K := adjoinGraph ha hb hdis hf cross
    have inv (r : Set V × Set V) (h : r ∈ K.pairs) : μ r.1 = μ r.2 := by
      obtain ⟨_ | i, hc, hsub, hm⟩ := h
      · have hU : r.1 ⊆ A := by
          intro x hx
          obtain ⟨hw, hx⟩ := hsub hx
          exact Or.resolve_right (show x ∈ A ∪ B from hw) (fun h => hr h hx)
        rw [hm]
        change μ r.1 = μ (exchange f.map '' r.1)
        rw [exchange_image f.map hU]
        have h := f.preserves ((Subtype.val : A → V) ⁻¹' r.1) (hc.preimage continuous_subtypeVal)
        have h₁ : (Subtype.val : A → V) '' (Subtype.val ⁻¹' r.1) = r.1 := by
          ext x
          exact ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun hx => ⟨⟨x, hU hx⟩, hx, rfl⟩⟩
        unfold value at h
        rwa [h₁] at h
      · exact hinv r ⟨i, hc, hsub, hm⟩
    refine ⟨along K (slot k), ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · apply (adjoinGraph_acyclic ha hb hdis hf cross).anti
      rintro x y ⟨i, hi, he⟩
      exact ⟨slot k i, hi, he⟩
    · rintro r ⟨i, hi⟩
      exact inv r ⟨slot k i, hi⟩
    · intro i hi
      change K.active (slot k i) = _
      rw [slot_other k hi]
      rfl
    · intro i hi
      change K.turn (slot k i) = _
      rw [slot_other k hi]
      rfl
    · change K.active (slot k k) = _
      rw [slot_same]
      rfl
    · change K.turn (slot k k) '' A = B
      rw [slot_same]
      change exchange f.map '' A = B
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [from_left f.map ⟨y, hy⟩]
        exact (f.map ⟨y, hy⟩).property
      · intro hx
        refine ⟨_, (f.map.symm ⟨x, hx⟩).property, ?_⟩
        rw [from_left, f.map.apply_symm_apply]
  · have hm : ¬ B.Nonempty := by rwa [hs.nonempty_iff hb, ← he, ← hs.nonempty_iff ha]
    have hA := Set.not_nonempty_iff_eq_empty.mp hn
    have hB := Set.not_nonempty_iff_eq_empty.mp hm
    exact ⟨G, hg, hinv, rfl, fun _ _ => rfl, fun _ _ => rfl, by simp [hk, hA, hB],
      by simp [hA, hB]⟩

/-- Adjoin all the prescribed pairs while keeping every old matching
unchanged. A pair with empty source automatically has empty target. -/
theorem adjoin_family [Finite J] (G : Graph V I)
    (hg : G.graph.IsAcyclic) (hinv : ∀ r ∈ G.pairs, μ r.1 = μ r.2)
    (hs : Pairing.Splitting μ) (hd : DivisibleCone Q)
    (A B : J → Set V) (ha : ∀ j, IsClopen (A j)) (hb : ∀ j, IsClopen (B j))
    (hl : ∀ j, A j ⊆ G.left) (hr : ∀ j, B j ⊆ G.leftᶜ) (he : ∀ j, μ (A j) = μ (B j)) :
    ∃ H : Graph V (I ⊕ J), H.graph.IsAcyclic ∧ (∀ r ∈ H.pairs, μ r.1 = μ r.2) ∧
      H.left = G.left ∧ (∀ i, H.active (.inl i) = G.active i) ∧
      (∀ i, H.turn (.inl i) = G.turn i) ∧ (∀ j, H.active (.inr j) = A j ∪ B j) ∧
      (∀ j, H.turn (.inr j) '' A j = B j) := by
  let := Fintype.ofFinite J
  have build (S : Finset J) :
      ∃ H : Graph V (I ⊕ J), H.graph.IsAcyclic ∧ (∀ r ∈ H.pairs, μ r.1 = μ r.2) ∧
        H.left = G.left ∧ (∀ i, H.active (.inl i) = G.active i) ∧
        (∀ i, H.turn (.inl i) = G.turn i) ∧
        (∀ j ∈ S, H.active (.inr j) = A j ∪ B j ∧ H.turn (.inr j) '' A j = B j) ∧
        (∀ j ∉ S, H.active (.inr j) = ∅) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨vacant G J, ?_, ?_, rfl, fun _ => rfl, fun _ => rfl, by simp, fun _ _ => rfl⟩
      · apply hg.anti
        rintro x y ⟨i | j, hx, he⟩
        · exact ⟨i, hx, he⟩
        · exact False.elim hx
      · rintro r ⟨i | j, hc, hsub, he⟩
        · exact hinv r ⟨i, hc, hsub, he⟩
        · have h₀ : r.1 = ∅ := Set.eq_empty_of_forall_notMem fun _ hx => (hsub hx).1
          rw [he, h₀, Set.image_empty]
    | @insert j S hj ih =>
      obtain ⟨H, hH, inv, hleft, holdA, holdT, hfilled, hempty⟩ := ih
      obtain ⟨K, hK, inv', hleft', hact, hturn, hnew, hmap⟩ :=
        fill_slot H (.inr j) (hempty j hj) hH inv hs hd (ha j) (hb j)
          (by rw [hleft]; exact hl j) (by rw [hleft]; exact hr j) (he j)
      refine ⟨K, hK, inv', hleft'.trans hleft, fun i =>
        (hact (.inl i) (by simp)).trans (holdA i), fun i =>
        (hturn (.inl i) (by simp)).trans (holdT i), ?_, ?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact ⟨hnew, hmap⟩
        · have hn : (Sum.inr k : I ⊕ J) ≠ .inr j :=
            fun e => hj (Sum.inr.inj e ▸ hk)
          rw [hact _ hn, hturn _ hn]
          exact hfilled k hk
      · intro k hk
        have hn : (Sum.inr k : I ⊕ J) ≠ .inr j :=
          fun e => hk (Finset.mem_insert.mpr (.inl (Sum.inr.inj e)))
        exact (hact _ hn).trans (hempty k fun h => hk (Finset.mem_insert_of_mem h))
  obtain ⟨H, hH, inv, hleft, holdA, holdT, hnew, _⟩ := build Finset.univ
  exact ⟨H, hH, inv, hleft, holdA, holdT, fun j => (hnew j (Finset.mem_univ j)).1,
    fun j => (hnew j (Finset.mem_univ j)).2⟩

end Paper2.Graph

