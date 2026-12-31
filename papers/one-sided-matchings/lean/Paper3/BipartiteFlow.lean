import Paper3.FillingHomeo

/-!
# Paper 3, Appendix B.1 (Rule 3): Alternating-path edge weights and permitted-pair homeomorphisms

Proves `exists_bipartite_edge_weights` (assigning edge charges via alternating signs along
paths to a fixed source cell) and Rule 3 (`Filling.exists_presHomeo_bipartite`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace BaireCompletion


/-- **Graph-theoretic edge-weight assignment for Rule 3**: given finite nonempty `I, J`, a
connected bipartite relation `E : I → J → Prop`, and vertex demands `wA : I → Γ`, `wB : J → Γ`
with equal totals, there exist edge weights `e : I → J → Γ` supported on `E` whose row sums equal
`wA` and column sums equal `wB`. -/
theorem exists_bipartite_edge_weights {I J Γ : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [AddCommGroup Γ]
    (E : I → J → Prop)
    (hconn : ∀ u v : I ⊕ J, Relation.ReflTransGen
      (fun a b : I ⊕ J => match a, b with
        | Sum.inl i, Sum.inr j => E i j
        | Sum.inr j, Sum.inl i => E i j
        | _, _ => False) u v)
    (wA : I → Γ) (wB : J → Γ) (htot : ∑ i, wA i = ∑ j, wB j) :
    ∃ e : I → J → Γ,
      (∀ i j, ¬ E i j → e i j = 0) ∧
      (∀ i, ∑ j, e i j = wA i) ∧
      (∀ j, ∑ i, e i j = wB j) := by
  let Adj : I ⊕ J → I ⊕ J → Prop := fun a b =>
    match a, b with
    | Sum.inl i, Sum.inr j => E i j
    | Sum.inr j, Sum.inl i => E i j
    | _, _ => False
  -- Helper: for any `u v : I ⊕ J` connected by `ReflTransGen Adj u v` and any `c : Γ`,
  -- build alternating edge weights `e` supported on `E` whose net signed demand is `+c` at `u`
  -- (where side `I` has sign `+1` and side `J` has sign `-1`) and `-c` at `v`!
  -- Specifically: `(∑ j, e i j) = (if u = inl i then c else 0) - (if v = inl i then c else 0)`
  -- and `(∑ i, e i j) = (if v = inr j then c else 0) - (if u = inr j then c else 0)`!
  have hpath : ∀ {u v : I ⊕ J}, Relation.ReflTransGen Adj u v → ∀ c : Γ,
      ∃ e : I → J → Γ,
        (∀ i j, ¬ E i j → e i j = 0) ∧
        (∀ i, ∑ j, e i j = (if u = Sum.inl i then c else 0) - (if v = Sum.inl i then c else 0)) ∧
        (∀ j, ∑ i, e i j = (if v = Sum.inr j then c else 0) - (if u = Sum.inr j then c else 0)) := by
    intro u v h
    induction h with
    | refl =>
      intro c
      exact ⟨fun _ _ => 0, fun _ _ _ => rfl, fun i => by simp, fun j => by simp⟩
    | @tail b d _ hbd ih =>
      intro c
      obtain ⟨e₁, hsup₁, hA₁, hB₁⟩ := ih c
      cases b with
      | inl i₀ =>
        cases d with
        | inl _ => exact hbd.elim
        | inr j₀ =>
          have hE : E i₀ j₀ := hbd
          let e : I → J → Γ := fun i j => e₁ i j + (if i = i₀ ∧ j = j₀ then c else 0)
          refine ⟨e, fun i j hn => ?_, fun i => ?_, fun j => ?_⟩
          · have hneq : ¬ (i = i₀ ∧ j = j₀) := fun ⟨h1, h2⟩ => hn (h1 ▸ h2 ▸ hE)
            simp [e, hsup₁ i j hn, hneq]
          · simp only [e, Finset.sum_add_distrib, hA₁ i]
            by_cases hi : i = i₀
            · subst hi; simp [Finset.sum_ite_eq']
            · simp [hi, Ne.symm hi, false_and]
          · simp only [e, Finset.sum_add_distrib, hB₁ j]
            by_cases hj : j = j₀
            · subst hj; simp [Finset.sum_ite_eq']; abel
            · simp [hj, Ne.symm hj, and_false]
      | inr j₀ =>
        cases d with
        | inr _ => exact hbd.elim
        | inl i₀ =>
          have hE : E i₀ j₀ := hbd
          let e : I → J → Γ := fun i j => e₁ i j + (if i = i₀ ∧ j = j₀ then -c else 0)
          refine ⟨e, fun i j hn => ?_, fun i => ?_, fun j => ?_⟩
          · have hneq : ¬ (i = i₀ ∧ j = j₀) := fun ⟨h1, h2⟩ => hn (h1 ▸ h2 ▸ hE)
            simp [e, hsup₁ i j hn, hneq]
          · simp only [e, Finset.sum_add_distrib, hA₁ i]
            by_cases hi : i = i₀
            · subst hi; simp [Finset.sum_ite_eq']; abel
            · simp [hi, Ne.symm hi, false_and]
          · simp only [e, Finset.sum_add_distrib, hB₁ j]
            by_cases hj : j = j₀
            · subst hj; simp [Finset.sum_ite_eq']; abel
            · simp [hj, Ne.symm hj, and_false]
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let eA (i : I) : I → J → Γ := Classical.choose (hpath (hconn (Sum.inl i) (Sum.inl i₀)) (wA i))
  let eB (j : J) : I → J → Γ := Classical.choose (hpath (hconn (Sum.inl i₀) (Sum.inr j)) (wB j))
  have heA (i : I) := Classical.choose_spec (hpath (hconn (Sum.inl i) (Sum.inl i₀)) (wA i))
  have heB (j : J) := Classical.choose_spec (hpath (hconn (Sum.inl i₀) (Sum.inr j)) (wB j))
  let e : I → J → Γ := fun i j => (∑ a : I, eA a i j) + (∑ b : J, eB b i j)
  refine ⟨e, fun i j hn => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [e]
    rw [Finset.sum_eq_zero fun a _ => (heA a).1 i j hn,
        Finset.sum_eq_zero fun b _ => (heB b).1 i j hn, add_zero]
  · simp only [e, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j a => eA a i j),
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j b => eB b i j)]
    have h1 : (∑ a : I, ∑ j : J, eA a i j) = wA i - (if i = i₀ then ∑ a : I, wA a else 0) := by
      have hsub : (∑ a : I, ∑ j : J, eA a i j) =
          ∑ a : I, ((if (Sum.inl a : I ⊕ J) = Sum.inl i then wA a else 0) -
                    (if (Sum.inl i₀ : I ⊕ J) = Sum.inl i then wA a else 0)) :=
        Finset.sum_congr rfl fun a _ => (heA a).2.1 i
      rw [hsub, Finset.sum_sub_distrib]
      simp only [Sum.inl.injEq]
      by_cases hi : i = i₀
      · subst hi; simp [Finset.sum_ite_eq']
      · have hi' : i₀ ≠ i := Ne.symm hi
        simp [hi, hi', Finset.sum_ite_eq']
    have h2 : (∑ b : J, ∑ j : J, eB b i j) = if i = i₀ then ∑ b : J, wB b else 0 := by
      have hsub : (∑ b : J, ∑ j : J, eB b i j) =
          ∑ b : J, ((if (Sum.inl i₀ : I ⊕ J) = Sum.inl i then wB b else 0) -
                    (if (Sum.inr b : I ⊕ J) = Sum.inl i then wB b else 0)) :=
        Finset.sum_congr rfl fun b _ => (heB b).2.1 i
      rw [hsub]
      simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte, sub_zero]
      by_cases hi : i = i₀
      · subst hi; simp
      · have hi' : i₀ ≠ i := Ne.symm hi; simp [hi, hi']
    rw [h1, h2, htot]
    by_cases hi : i = i₀ <;> simp [hi]
  · simp only [e, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i a => eA a i j),
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i b => eB b i j)]
    have h1 : (∑ a : I, ∑ i : I, eA a i j) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [(heA a).2.2 j]; simp
    have h2 : (∑ b : J, ∑ i : I, eB b i j) = wB j := by
      have hsub : (∑ b : J, ∑ i : I, eB b i j) =
          ∑ b : J, ((if (Sum.inr b : I ⊕ J) = Sum.inr j then wB b else 0) -
                    (if (Sum.inl i₀ : I ⊕ J) = Sum.inr j then wB b else 0)) :=
        Finset.sum_congr rfl fun b _ => (heB b).2.2 j
      rw [hsub]
      simp
    rw [h1, h2, zero_add]


/-- **Rule 3**: Given finite nonempty clopen partitions of Cantor spaces `A, B` and a connected
bipartite relation `E` of permitted pairs of cells, construct a charge-preserving homeomorphism
`f : A ≃ₜ B` using only permitted pairs. -/
theorem Filling.exists_presHomeo_bipartite {A B I J Γ : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [AddCommGroup Γ]
    (hCA : IsCantor A) (hCB : IsCantor B)
    {μ : ClopenCharge A Γ} {ν : ClopenCharge B Γ}
    (hμ : μ.Filling) (hν : ν.Filling) (htot : μ.total = ν.total)
    (cellA : I → {S : Set A // IsClopen S}) (cellB : J → {S : Set B // IsClopen S})
    (neA : ∀ i, (cellA i).1.Nonempty) (neB : ∀ j, (cellB j).1.Nonempty)
    (disjA : Pairwise fun i₁ i₂ => Disjoint (cellA i₁).1 (cellA i₂).1)
    (disjB : Pairwise fun j₁ j₂ => Disjoint (cellB j₁).1 (cellB j₂).1)
    (covA : (⋃ i, (cellA i).1) = Set.univ) (covB : (⋃ j, (cellB j).1) = Set.univ)
    (E : I → J → Prop)
    (hconn : ∀ u v : I ⊕ J, Relation.ReflTransGen
      (fun a b : I ⊕ J => match a, b with
        | Sum.inl i, Sum.inr j => E i j
        | Sum.inr j, Sum.inl i => E i j
        | _, _ => False) u v) :
    ∃ f : A ≃ₜ B, μ.Preserves ν f ∧ ∀ i j x, x ∈ (cellA i).1 → f x ∈ (cellB j).1 → E i j := by
  have hsumA : ∑ i, μ.val (cellA i) = μ.total := by
    have h := μ.sum_biUnion Finset.univ cellA (fun i _ j _ hne => disjA hne)
    rw [μ.val_eq_of_eq _ isClopen_univ (by simpa using covA)] at h
    exact h.symm
  have hsumB : ∑ j, ν.val (cellB j) = ν.total := by
    have h := ν.sum_biUnion Finset.univ cellB (fun i _ j _ hne => disjB hne)
    rw [ν.val_eq_of_eq _ isClopen_univ (by simpa using covB)] at h
    exact h.symm
  obtain ⟨e, he_supp, heA, heB⟩ :=
    exists_bipartite_edge_weights E hconn (fun i => μ.val (cellA i)) (fun j => ν.val (cellB j))
      (hsumA.trans (htot.trans hsumB.symm))
  -- Every `i : I` has at least one neighbor `j : J` (by connectedness to any `j₀ : J`)!
  have hdegA : ∀ i : I, ∃ j : J, E i j := fun i => by
    obtain ⟨j₀⟩ := ‹Nonempty J›
    rcases Relation.ReflTransGen.cases_head (hconn (Sum.inl i) (Sum.inr j₀)) with h | ⟨b, hab, _⟩
    · cases h
    · cases b with
      | inl _ => exact hab.elim
      | inr j => exact ⟨j, hab⟩
  have hdegB : ∀ j : J, ∃ i : I, E i j := fun j => by
    obtain ⟨i₀⟩ := ‹Nonempty I›
    rcases Relation.ReflTransGen.cases_head (hconn (Sum.inr j) (Sum.inl i₀)) with h | ⟨b, hab, _⟩
    · cases h
    · cases b with
      | inr _ => exact hab.elim
      | inl i => exact ⟨i, hab⟩
  -- For each `i : I`, split `cellA i` across `{j : J // E i j}` with charges `e i j`!
  let NA (i : I) := {j : J // E i j}
  let NB (j : J) := {i : I // E i j}
  have hsplitA : ∀ i : I, ∃ VA : NA i → {S : Set A // IsClopen S},
      (∀ j, (VA j).1.Nonempty) ∧
      (Pairwise fun j₁ j₂ => Disjoint (VA j₁).1 (VA j₂).1) ∧
      (⋃ j, (VA j).1) = (cellA i).1 ∧
      (∀ j, μ.val (VA j) = e i j.1) := fun i => by
    let eqv : Fin (Fintype.card (NA i)) ≃ NA i := (Fintype.equivFin (NA i)).symm
    have hpos : 0 < Fintype.card (NA i) := by
      obtain ⟨j, hj⟩ := hdegA i
      exact Fintype.card_pos_iff.mpr ⟨⟨j, hj⟩⟩
    have hsum : ∑ k : Fin (Fintype.card (NA i)), e i (eqv k).1 = μ.val (cellA i) := by
      rw [← heA i]
      calc ∑ k : Fin (Fintype.card (NA i)), e i (eqv k).1
          = ∑ j : NA i, e i j.1 := Equiv.sum_comp eqv (fun j : NA i => e i j.1)
        _ = ∑ j ∈ Finset.univ.filter (fun j : J => E i j), e i j := by
            refine Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
        _ = ∑ j : J, e i j := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact he_supp i j hj
    obtain ⟨V, hne, hdisj, hun, hch⟩ :=
      Filling.split_fin hμ (neA i) hpos (fun k => e i (eqv k).1) hsum
    refine ⟨fun j => V (eqv.symm j), fun j => hne _, fun j₁ j₂ h => hdisj (fun h' => h (eqv.symm.injective h')),
      ?_, fun j => by simpa using hch (eqv.symm j)⟩
    rw [← hun]; ext x; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨j, hj⟩ => ⟨eqv.symm j, hj⟩, fun ⟨k, hk⟩ => ⟨eqv k, by simpa using hk⟩⟩
  have hsplitB : ∀ j : J, ∃ VB : NB j → {S : Set B // IsClopen S},
      (∀ i, (VB i).1.Nonempty) ∧
      (Pairwise fun i₁ i₂ => Disjoint (VB i₁).1 (VB i₂).1) ∧
      (⋃ i, (VB i).1) = (cellB j).1 ∧
      (∀ i, ν.val (VB i) = e i.1 j) := fun j => by
    let eqv : Fin (Fintype.card (NB j)) ≃ NB j := (Fintype.equivFin (NB j)).symm
    have hpos : 0 < Fintype.card (NB j) := by
      obtain ⟨i, hi⟩ := hdegB j
      exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
    have hsum : ∑ k : Fin (Fintype.card (NB j)), e (eqv k).1 j = ν.val (cellB j) := by
      rw [← heB j]
      calc ∑ k : Fin (Fintype.card (NB j)), e (eqv k).1 j
          = ∑ i : NB j, e i.1 j := Equiv.sum_comp eqv (fun i : NB j => e i.1 j)
        _ = ∑ i ∈ Finset.univ.filter (fun i : I => E i j), e i j := by
            refine Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
        _ = ∑ i : I, e i j := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact he_supp i j hi
    obtain ⟨V, hne, hdisj, hun, hch⟩ :=
      Filling.split_fin hν (neB j) hpos (fun k => e (eqv k).1 j) hsum
    refine ⟨fun i => V (eqv.symm i), fun i => hne _, fun i₁ i₂ h => hdisj (fun h' => h (eqv.symm.injective h')),
      ?_, fun i => by simpa using hch (eqv.symm i)⟩
    rw [← hun]; ext y; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨eqv.symm i, hi⟩, fun ⟨k, hk⟩ => ⟨eqv k, by simpa using hk⟩⟩
  let VA (i : I) := Classical.choose (hsplitA i)
  let VB (j : J) := Classical.choose (hsplitB j)
  have hVA (i : I) := Classical.choose_spec (hsplitA i)
  have hVB (j : J) := Classical.choose_spec (hsplitB j)
  -- Index permitted pairs `Pair := {p : I × J // E p.1 p.2}` and apply Rule 2 on each!
  let Pair := {p : I × J // E p.1 p.2}
  let pA (p : Pair) : {S : Set A // IsClopen S} := VA p.1.1 ⟨p.1.2, p.2⟩
  let pB (p : Pair) : {S : Set B // IsClopen S} := VB p.1.2 ⟨p.1.1, p.2⟩
  have hpA_disj : Pairwise fun p₁ p₂ : Pair => Disjoint (pA p₁).1 (pA p₂).1 := fun p₁ p₂ hne => by
    by_cases hi : p₁.1.1 = p₂.1.1
    · rcases p₁ with ⟨⟨i₁, j₁⟩, h1⟩; rcases p₂ with ⟨⟨i₂, j₂⟩, h2⟩
      dsimp at hi; subst hi
      have hj : (⟨j₁, h1⟩ : NA i₁) ≠ ⟨j₂, h2⟩ := fun h => hne (Subtype.ext (Prod.ext rfl (congrArg Subtype.val h)))
      exact (hVA i₁).2.1 hj
    · exact (disjA hi).mono ((hVA p₁.1.1).2.2.1 ▸ Set.subset_iUnion (fun k => (VA p₁.1.1 k).1) _)
        ((hVA p₂.1.1).2.2.1 ▸ Set.subset_iUnion (fun k => (VA p₂.1.1 k).1) _)
  have hpB_disj : Pairwise fun p₁ p₂ : Pair => Disjoint (pB p₁).1 (pB p₂).1 := fun p₁ p₂ hne => by
    by_cases hj : p₁.1.2 = p₂.1.2
    · rcases p₁ with ⟨⟨i₁, j₁⟩, h1⟩; rcases p₂ with ⟨⟨i₂, j₂⟩, h2⟩
      dsimp at hj; subst hj
      have hi : (⟨i₁, h1⟩ : NB j₁) ≠ ⟨i₂, h2⟩ := fun h => hne (Subtype.ext (Prod.ext (congrArg Subtype.val h) rfl))
      exact (hVB j₁).2.1 hi
    · exact (disjB hj).mono ((hVB p₁.1.2).2.2.1 ▸ Set.subset_iUnion (fun k => (VB p₁.1.2 k).1) _)
        ((hVB p₂.1.2).2.2.1 ▸ Set.subset_iUnion (fun k => (VB p₂.1.2 k).1) _)
  have hpA_cov : (⋃ p : Pair, (pA p).1) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by rw [covA]; trivial : x ∈ ⋃ i, (cellA i).1)
    rw [← (hVA i).2.2.1, Set.mem_iUnion] at hi
    obtain ⟨⟨j, hij⟩, hxj⟩ := hi
    exact ⟨⟨(i, j), hij⟩, hxj⟩
  have hpB_cov : (⋃ p : Pair, (pB p).1) = Set.univ := by
    ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (by rw [covB]; trivial : y ∈ ⋃ j, (cellB j).1)
    rw [← (hVB j).2.2.1, Set.mem_iUnion] at hj
    obtain ⟨⟨i, hij⟩, hyi⟩ := hj
    exact ⟨⟨(i, j), hij⟩, hyi⟩
  have hcell_homeo : ∀ p : Pair, ∃ fp : (pA p).1 ≃ₜ (pB p).1,
      (μ.restrict (pA p).1 (pA p).2).Preserves (ν.restrict (pB p).1 (pB p).2) fp := fun p =>
    Filling.exists_presHomeo
      (isCantor_of_isClopen hCA (pA p).2 ((hVA p.1.1).1 _))
      (isCantor_of_isClopen hCB (pB p).2 ((hVB p.1.2).1 _))
      (hμ.restrict _ _) (hν.restrict _ _)
      (by rw [ClopenCharge.restrict_total, ClopenCharge.restrict_total,
              (hVA p.1.1).2.2.2, (hVB p.1.2).2.2.2])
  let fp (p : Pair) := Classical.choose (hcell_homeo p)
  have hfp (p : Pair) := Classical.choose_spec (hcell_homeo p)
  let F := patchHomeo pA pB hpA_disj hpB_disj hpA_cov hpB_cov fp
  refine ⟨F, patchHomeo_preserves pA pB hpA_disj hpB_disj hpA_cov hpB_cov fp hfp, fun i j x hxA hfxB => ?_⟩
  obtain ⟨p, hxp⟩ := Set.mem_iUnion.mp (by rw [hpA_cov]; trivial : x ∈ ⋃ p : Pair, (pA p).1)
  have hpi : p.1.1 = i := by
    by_contra hne
    have hsub : (pA p).1 ⊆ (cellA p.1.1).1 := (hVA p.1.1).2.2.1 ▸ Set.subset_iUnion (fun k => (VA p.1.1 k).1) _
    exact Set.disjoint_left.mp (disjA hne) (hsub hxp) hxA
  have hfxp : F x ∈ (pB p).1 := by
    rw [patchHomeo_apply pA pB hpA_disj hpB_disj hpA_cov hpB_cov fp hxp]
    exact (fp p ⟨x, hxp⟩).2
  have hpj : p.1.2 = j := by
    by_contra hne
    have hsub : (pB p).1 ⊆ (cellB p.1.2).1 := (hVB p.1.2).2.2.1 ▸ Set.subset_iUnion (fun k => (VB p.1.2 k).1) _
    exact Set.disjoint_left.mp (disjB hne) (hsub hfxp) hfxB
  rw [← hpi, ← hpj]; exact p.2


end BaireCompletion
end Paper3
