import Paper3.BipartiteFlow

/-!
# Paper 3, Appendix B.1: Avoiding finitely many partial homeomorphisms

Defines `ClopenPartialMap` and proves `Filling.exists_presHomeo_avoiding` and
`Filling.exists_presHomeo_avoiding_near`: inside arbitrarily fine paired clopen partitions,
a charge-preserving homeomorphism can be perturbed to avoid finitely many forbidden partial
homeomorphisms between clopens.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace BaireCompletion

/-! ### 3. Partial homeomorphisms between clopens & avoiding a finite list -/

/-- A partial homeomorphism between clopen subsets `dom ⊆ A` and `rng ⊆ B`. -/
structure ClopenPartialMap (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] where
  dom : {S : Set A // IsClopen S}
  rng : {S : Set B // IsClopen S}
  equiv : dom.1 ≃ₜ rng.1

/-- **Avoiding a finite list (Appendix B.1)**: given Cantor spaces `A, B` with filling charges of
equal total and `s` forbidden partial homeomorphisms `F : Fin s → ClopenPartialMap A B`, there
exists a charge-preserving homeomorphism `f : A ≃ₜ B` disjoint from the graph of every `F k`. -/
theorem Filling.exists_presHomeo_avoiding {A B Γ : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [AddCommGroup Γ] (hCA : IsCantor A) (hCB : IsCantor B)
    {μ : ClopenCharge A Γ} {ν : ClopenCharge B Γ}
    (hμ : μ.Filling) (hν : ν.Filling) (htot : μ.total = ν.total)
    {s : ℕ} (F : Fin s → ClopenPartialMap A B) :
    ∃ f : A ≃ₜ B, μ.Preserves ν f ∧
      ∀ (k : Fin s) (x : A) (hx : x ∈ (F k).dom.1), f x ≠ ((F k).equiv ⟨x, hx⟩).1 := by
  let m := 2 * s + 1
  have hm : 0 < m := by omega
  let wA : Fin m → Γ := fun i => if i.1 = 0 then μ.total else 0
  have hwA : ∑ i : Fin m, wA i = μ.total := by
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp [wA]
    · intro b _ hb
      have hb0 : b.1 ≠ 0 := fun h => hb (Fin.ext h)
      simp only [wA, hb0, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hAne : (Set.univ : Set A).Nonempty := by obtain ⟨a⟩ := hCA.nonempty; exact ⟨a, trivial⟩
  have hBne : (Set.univ : Set B).Nonempty := by obtain ⟨b⟩ := hCB.nonempty; exact ⟨b, trivial⟩
  obtain ⟨CA, hCAne, hCAdisj, hCAcov, _⟩ :=
    Filling.split_fin hμ (U := ⟨Set.univ, isClopen_univ⟩) hAne hm wA hwA
  obtain ⟨CB, hCBne, hCBdisj, hCBcov, _⟩ :=
    Filling.split_fin hν (U := ⟨Set.univ, isClopen_univ⟩) hBne hm wA (hwA.trans htot)
  -- Coarse index functions `cA : A → Fin m`, `cB : B → Fin m`!
  have hcA_ex : ∀ x : A, ∃ c : Fin m, x ∈ (CA c).1 := fun x =>
    Set.mem_iUnion.mp (by rw [hCAcov]; trivial)
  have hcB_ex : ∀ y : B, ∃ c : Fin m, y ∈ (CB c).1 := fun y =>
    Set.mem_iUnion.mp (by rw [hCBcov]; trivial)
  let cA (x : A) : Fin m := Classical.choose (hcA_ex x)
  let cB (y : B) : Fin m := Classical.choose (hcB_ex y)
  have hcA_mem (x : A) : x ∈ (CA (cA x)).1 := Classical.choose_spec (hcA_ex x)
  have hcB_mem (y : B) : y ∈ (CB (cB y)).1 := Classical.choose_spec (hcB_ex y)
  have hcA_uniq : ∀ x c, x ∈ (CA c).1 → cA x = c := fun x c hc => by
    by_contra hne; exact Set.disjoint_left.mp (hCAdisj hne) (hcA_mem x) hc
  have hcB_uniq : ∀ y c, y ∈ (CB c).1 → cB y = c := fun y c hc => by
    by_contra hne; exact Set.disjoint_left.mp (hCBdisj hne) (hcB_mem y) hc
  -- Fine tags `tagA : A → Fin m × (Fin s → Option (Fin m))` and `tagB`!
  let Tag := Fin m × (Fin s → Option (Fin m))
  let tagA (x : A) : Tag :=
    (cA x, fun k => if hx : x ∈ (F k).dom.1 then some (cB ((F k).equiv ⟨x, hx⟩).1) else none)
  let tagB (y : B) : Tag :=
    (cB y, fun k => if hy : y ∈ (F k).rng.1 then some (cA ((F k).equiv.symm ⟨y, hy⟩).1) else none)
  have hclop_tagA : ∀ t : Tag, IsClopen {x : A | tagA x = t} := fun t => by
    have hEq : {x : A | tagA x = t} =
        (CA t.1).1 ∩ ⋂ k : Fin s,
          match t.2 k with
          | none => ((F k).dom.1)ᶜ
          | some c => Subtype.val '' ((F k).equiv ⁻¹' (Subtype.val ⁻¹' (CB c).1)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro htag
        have h1 : cA x = t.1 := congrArg Prod.fst htag
        have h2 : ∀ k, (if hx : x ∈ (F k).dom.1 then some (cB ((F k).equiv ⟨x, hx⟩).1) else none) = t.2 k :=
          fun k => congrFun (congrArg Prod.snd htag) k
        refine ⟨h1 ▸ hcA_mem x, fun k => ?_⟩
        have hk := h2 k
        cases ht : t.2 k with
        | none =>
          rw [ht] at hk
          by_cases hx : x ∈ (F k).dom.1
          · simp [hx] at hk
          · exact hx
        | some c =>
          rw [ht] at hk
          by_cases hx : x ∈ (F k).dom.1
          · simp only [hx, ↓reduceDIte, Option.some.injEq] at hk
            exact ⟨⟨x, hx⟩, by simpa [hk] using hcB_mem ((F k).equiv ⟨x, hx⟩).1, rfl⟩
          · simp [hx] at hk
      · rintro ⟨hx1, hx2⟩
        refine Prod.ext (hcA_uniq x t.1 hx1) (funext fun k => ?_)
        have hk := hx2 k
        cases ht : t.2 k with
        | none =>
          rw [ht] at hk
          have hnot : x ∉ (F k).dom.1 := hk
          dsimp only [tagA]; simp [hnot]
        | some c =>
          rw [ht] at hk
          rcases hk with ⟨⟨x', hx'⟩, hc', hxx'⟩
          dsimp at hxx'; subst hxx'
          dsimp only [tagA]; simp only [hx', ↓reduceDIte, Option.some.injEq]
          exact hcB_uniq _ c hc'
    rw [hEq]
    refine (CA t.1).2.inter (isClopen_iInter_of_finite fun k => ?_)
    cases ht : t.2 k with
    | none => exact (F k).dom.2.compl
    | some c =>
      have hcl : IsClopen ((F k).equiv ⁻¹' (Subtype.val ⁻¹' (CB c).1)) :=
        ((CB c).2.preimage continuous_subtypeVal).preimage (F k).equiv.continuous
      exact ⟨(F k).dom.2.isClosed.isClosedMap_subtypeVal _ hcl.isClosed,
             (F k).dom.2.isOpen.isOpenMap_subtypeVal _ hcl.isOpen⟩
  have hclop_tagB : ∀ u : Tag, IsClopen {y : B | tagB y = u} := fun u => by
    have hEq : {y : B | tagB y = u} =
        (CB u.1).1 ∩ ⋂ k : Fin s,
          match u.2 k with
          | none => ((F k).rng.1)ᶜ
          | some c => Subtype.val '' ((F k).equiv.symm ⁻¹' (Subtype.val ⁻¹' (CA c).1)) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro htag
        have h1 : cB y = u.1 := congrArg Prod.fst htag
        have h2 : ∀ k, (if hy : y ∈ (F k).rng.1 then some (cA ((F k).equiv.symm ⟨y, hy⟩).1) else none) = u.2 k :=
          fun k => congrFun (congrArg Prod.snd htag) k
        refine ⟨h1 ▸ hcB_mem y, fun k => ?_⟩
        have hk := h2 k
        cases hu : u.2 k with
        | none =>
          rw [hu] at hk
          by_cases hy : y ∈ (F k).rng.1
          · simp [hy] at hk
          · exact hy
        | some c =>
          rw [hu] at hk
          by_cases hy : y ∈ (F k).rng.1
          · simp only [hy, ↓reduceDIte, Option.some.injEq] at hk
            exact ⟨⟨y, hy⟩, by simpa [hk] using hcA_mem ((F k).equiv.symm ⟨y, hy⟩).1, rfl⟩
          · simp [hy] at hk
      · rintro ⟨hy1, hy2⟩
        refine Prod.ext (hcB_uniq y u.1 hy1) (funext fun k => ?_)
        have hk := hy2 k
        cases hu : u.2 k with
        | none =>
          rw [hu] at hk
          have hnot : y ∉ (F k).rng.1 := hk
          dsimp only [tagB]; simp [hnot]
        | some c =>
          rw [hu] at hk
          rcases hk with ⟨⟨y', hy'⟩, hc', hyy'⟩
          dsimp at hyy'; subst hyy'
          dsimp only [tagB]; simp only [hy', ↓reduceDIte, Option.some.injEq]
          exact hcA_uniq _ c hc'
    rw [hEq]
    refine (CB u.1).2.inter (isClopen_iInter_of_finite fun k => ?_)
    cases hu : u.2 k with
    | none => exact (F k).rng.2.compl
    | some c =>
      have hcl : IsClopen ((F k).equiv.symm ⁻¹' (Subtype.val ⁻¹' (CA c).1)) :=
        ((CA c).2.preimage continuous_subtypeVal).preimage (F k).equiv.symm.continuous
      exact ⟨(F k).rng.2.isClosed.isClosedMap_subtypeVal _ hcl.isClosed,
             (F k).rng.2.isOpen.isOpenMap_subtypeVal _ hcl.isOpen⟩
  -- Restrict to nonempty tag fibers `I` and `J`!
  let I := {t : Tag // ({x : A | tagA x = t}).Nonempty}
  let J := {u : Tag // ({y : B | tagB y = u}).Nonempty}
  have : Nonempty I := by obtain ⟨a⟩ := hCA.nonempty; exact ⟨⟨tagA a, a, rfl⟩⟩
  have : Nonempty J := by obtain ⟨b⟩ := hCB.nonempty; exact ⟨⟨tagB b, b, rfl⟩⟩
  let cellA (i : I) : {S : Set A // IsClopen S} := ⟨{x : A | tagA x = i.1}, hclop_tagA i.1⟩
  let cellB (j : J) : {S : Set B // IsClopen S} := ⟨{y : B | tagB y = j.1}, hclop_tagB j.1⟩
  -- Permitted relation `E i j`: no `F k` maps a point of `cellA i` into `cellB j`!
  let E : I → J → Prop := fun i j =>
    ∀ (k : Fin s) (x : A), x ∈ (cellA i).1 → (hx : x ∈ (F k).dom.1) → ((F k).equiv ⟨x, hx⟩).1 ∉ (cellB j).1
  -- Key counting bound: if `¬ E i j`, then `j.1.1` is one of the `≤ s` values `i.1.2 k`!
  have hforbA : ∀ (i : I) (j : J), ¬ E i j → ∃ k : Fin s, i.1.2 k = some j.1.1 := fun i j hnot => by
    dsimp only [E] at hnot
    push Not at hnot
    rcases hnot with ⟨k, x, hxi, hxdom, hfxj⟩
    have ht : tagA x = i.1 := hxi
    have hu : tagB ((F k).equiv ⟨x, hxdom⟩).1 = j.1 := hfxj
    refine ⟨k, ?_⟩
    rw [← ht, ← hu]
    simp [tagA, tagB, hxdom]
  have hforbB : ∀ (i : I) (j : J), ¬ E i j → ∃ k : Fin s, j.1.2 k = some i.1.1 := fun i j hnot => by
    dsimp only [E] at hnot
    push Not at hnot
    rcases hnot with ⟨k, x, hxi, hxdom, hfxj⟩
    have ht : tagA x = i.1 := hxi
    have hu : tagB ((F k).equiv ⟨x, hxdom⟩).1 = j.1 := hfxj
    have hyrng : ((F k).equiv ⟨x, hxdom⟩).1 ∈ (F k).rng.1 := ((F k).equiv ⟨x, hxdom⟩).2
    refine ⟨k, ?_⟩
    rw [← ht, ← hu]
    simp [tagA, tagB, hyrng]
  -- Any two `i₁, i₂ : I` share a permitted `j : J`!
  have hcommon : ∀ i₁ i₂ : I, ∃ j : J, E i₁ j ∧ E i₂ j := fun i₁ i₂ => by
    let bad : Finset (Fin m) :=
      Finset.univ.filter fun c => (∃ k : Fin s, i₁.1.2 k = some c) ∨ (∃ k : Fin s, i₂.1.2 k = some c)
    have hcard_bad : bad.card ≤ 2 * s := by
      let f1 : Fin s → Option (Fin m) := i₁.1.2
      let f2 : Fin s → Option (Fin m) := i₂.1.2
      let S1 : Finset (Fin m) := (Finset.univ.image f1).biUnion fun o => o.toFinset
      let S2 : Finset (Fin m) := (Finset.univ.image f2).biUnion fun o => o.toFinset
      have hsub : bad ⊆ S1 ∪ S2 := fun c hc => by
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rcases hc with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨some c, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩, by simp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨some c, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩, by simp⟩)
      have hc1 : S1.card ≤ s := by
        calc S1.card ≤ ∑ o ∈ Finset.univ.image f1, o.toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _o ∈ Finset.univ.image f1, 1 := Finset.sum_le_sum fun o _ => by cases o <;> simp
          _ = (Finset.univ.image f1).card := by simp
          _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
          _ = s := by simp
      have hc2 : S2.card ≤ s := by
        calc S2.card ≤ ∑ o ∈ Finset.univ.image f2, o.toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _o ∈ Finset.univ.image f2, 1 := Finset.sum_le_sum fun o _ => by cases o <;> simp
          _ = (Finset.univ.image f2).card := by simp
          _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
          _ = s := by simp
      calc bad.card ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
        _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
        _ ≤ s + s := Nat.add_le_add hc1 hc2
        _ = 2 * s := by omega
    have hlt : bad.card < (Finset.univ : Finset (Fin m)).card := by simp [m]; omega
    obtain ⟨c, _, hcnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨y, hyc⟩ := hCBne c
    let j : J := ⟨tagB y, y, rfl⟩
    have hj1 : j.1.1 = c := hcB_uniq y c hyc
    refine ⟨j, ?_, ?_⟩
    · by_contra hnot
      obtain ⟨k, hk⟩ := hforbA i₁ j hnot
      rw [hj1] at hk
      exact hcnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨k, hk⟩⟩)
    · by_contra hnot
      obtain ⟨k, hk⟩ := hforbA i₂ j hnot
      rw [hj1] at hk
      exact hcnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨k, hk⟩⟩)
  -- Every `j : J` has a permitted neighbor `i : I`!
  have hnbB : ∀ j : J, ∃ i : I, E i j := fun j => by
    let bad : Finset (Fin m) := Finset.univ.filter fun c => ∃ k : Fin s, j.1.2 k = some c
    have hcard_bad : bad.card ≤ s := by
      let S1 : Finset (Fin m) := (Finset.univ.image j.1.2).biUnion fun o => o.toFinset
      have hsub : bad ⊆ S1 := fun c hc => by
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        obtain ⟨k, hk⟩ := hc
        exact Finset.mem_biUnion.mpr ⟨some c, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩, by simp⟩
      calc bad.card ≤ S1.card := Finset.card_le_card hsub
        _ ≤ ∑ o ∈ Finset.univ.image j.1.2, o.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _o ∈ Finset.univ.image j.1.2, 1 := Finset.sum_le_sum fun o _ => by cases o <;> simp
        _ = (Finset.univ.image j.1.2).card := by simp
        _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
        _ = s := by simp
    have hlt : bad.card < (Finset.univ : Finset (Fin m)).card := by simp [m]; omega
    obtain ⟨c, _, hcnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨x, hxc⟩ := hCAne c
    let i : I := ⟨tagA x, x, rfl⟩
    have hi1 : i.1.1 = c := hcA_uniq x c hxc
    refine ⟨i, ?_⟩
    by_contra hnot
    obtain ⟨k, hk⟩ := hforbB i j hnot
    rw [hi1] at hk
    exact hcnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk⟩)
  -- Bipartite graph `E` is connected!
  let Adj : I ⊕ J → I ⊕ J → Prop := fun a b =>
    match a, b with
    | Sum.inl i, Sum.inr j => E i j
    | Sum.inr j, Sum.inl i => E i j
    | _, _ => False
  have hconnI : ∀ i₁ i₂ : I, Relation.ReflTransGen Adj (Sum.inl i₁) (Sum.inl i₂) := fun i₁ i₂ => by
    obtain ⟨j, h1, h2⟩ := hcommon i₁ i₂
    exact Relation.ReflTransGen.head (b := Sum.inr j) h1 (Relation.ReflTransGen.single h2)
  have hconn : ∀ u v : I ⊕ J, Relation.ReflTransGen Adj u v := fun u v => by
    cases u with
    | inl i₁ =>
      cases v with
      | inl i₂ => exact hconnI i₁ i₂
      | inr j₂ =>
        obtain ⟨i₂, h2⟩ := hnbB j₂
        exact (hconnI i₁ i₂).tail h2
    | inr j₁ =>
      obtain ⟨i₁, h1⟩ := hnbB j₁
      cases v with
      | inl i₂ => exact Relation.ReflTransGen.head h1 (hconnI i₁ i₂)
      | inr j₂ =>
        obtain ⟨i₂, h2⟩ := hnbB j₂
        exact Relation.ReflTransGen.head h1 ((hconnI i₁ i₂).tail h2)
  -- Apply Rule 3!
  obtain ⟨f, hf_pres, hf_E⟩ :=
    Filling.exists_presHomeo_bipartite hCA hCB hμ hν htot cellA cellB
      (fun i => i.2) (fun j => j.2)
      (fun i₁ i₂ hne => Set.disjoint_left.mpr fun x h1 h2 => hne (Subtype.ext (h1.symm.trans h2)))
      (fun j₁ j₂ hne => Set.disjoint_left.mpr fun y h1 h2 => hne (Subtype.ext (h1.symm.trans h2)))
      (by ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨⟨tagA x, x, rfl⟩, rfl⟩)
      (by ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨⟨tagB y, y, rfl⟩, rfl⟩)
      E hconn
  refine ⟨f, hf_pres, fun k x hx hEq => ?_⟩
  let i : I := ⟨tagA x, x, rfl⟩
  let j : J := ⟨tagB (f x), f x, rfl⟩
  have hEij : E i j := hf_E i j x rfl rfl
  exact hEij k x rfl hx (by rw [← hEq]; rfl)

/-- **Small avoiding perturbation**: given any charge-preserving homeomorphism `f₀ : A ≃ₜ B`,
`ε > 0`, and `s` forbidden partial homeomorphisms `F : Fin s → ClopenPartialMap A B`, there
exists a charge-preserving `f : A ≃ₜ B` avoiding every `F k` with
`∀ x, dist (f x) (f₀ x) < ε` and `∀ y, dist (f.symm y) (f₀.symm y) < ε`. -/
theorem Filling.exists_presHomeo_avoiding_near {A B Γ : Type*}
    [MetricSpace A] [MetricSpace B] [AddCommGroup Γ]
    (hCA : IsCantor A) (hCB : IsCantor B)
    {μ : ClopenCharge A Γ} {ν : ClopenCharge B Γ}
    (hμ : μ.Filling) (hν : ν.Filling)
    (f₀ : A ≃ₜ B) (hf₀ : μ.Preserves ν f₀)
    {ε : ℝ} (hε : 0 < ε)
    {s : ℕ} (F : Fin s → ClopenPartialMap A B) :
    ∃ f : A ≃ₜ B, μ.Preserves ν f ∧
      (∀ (k : Fin s) (x : A) (hx : x ∈ (F k).dom.1), f x ≠ ((F k).equiv ⟨x, hx⟩).1) ∧
      (∀ x : A, dist (f x) (f₀ x) < ε) ∧
      (∀ y : B, dist (f.symm y) (f₀.symm y) < ε) := by
  have := hCA.compact
  have := hCB.compact
  -- By uniform continuity of `f₀`, pick `δ > 0` (`δ ≤ ε`) so `dist x₁ x₂ < δ → dist (f₀ x₁) (f₀ x₂) < ε`!
  have huc : UniformContinuous f₀ := CompactSpace.uniformContinuous_of_continuous f₀.continuous
  obtain ⟨δ₀, hδ₀, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  let δ := min ε δ₀
  have hδ : 0 < δ := lt_min hε hδ₀
  obtain ⟨r, cellA, hneA, hdisjA, hcovA, hdiamA⟩ :=
    exists_clopen_partition_diam_lt hCA.clopenBasis isClopen_univ hδ
  let cellB (i : Fin r) : {S : Set B // IsClopen S} :=
    ⟨f₀ '' (cellA i).1, ⟨f₀.isClosedMap _ (cellA i).2.isClosed, f₀.isOpenMap _ (cellA i).2.isOpen⟩⟩
  have hdisjB : Pairwise fun i j => Disjoint (cellB i).1 (cellB j).1 :=
    fun i j hne => Set.disjoint_image_of_injective f₀.injective (hdisjA hne)
  have hcovB : (⋃ i, (cellB i).1) = Set.univ := by
    rw [show (⋃ i, (cellB i).1) = f₀ '' (⋃ i, (cellA i).1) from (Set.image_iUnion).symm,
        hcovA, Set.image_univ, f₀.surjective.range_eq]
  -- Inside each cell `i : Fin r`, restrict each `F k` to `cellA i ↔ cellB i` and apply `exists_presHomeo_avoiding`!
  have hcell : ∀ i : Fin r, ∃ fi : (cellA i).1 ≃ₜ (cellB i).1,
      (μ.restrict (cellA i).1 (cellA i).2).Preserves (ν.restrict (cellB i).1 (cellB i).2) fi ∧
      ∀ (k : Fin s) (x : (cellA i).1) (hx : x.1 ∈ (F k).dom.1), (fi x).1 ≠ ((F k).equiv ⟨x.1, hx⟩).1 := fun i => by
    let F_i (k : Fin s) : ClopenPartialMap (cellA i).1 (cellB i).1 :=
      let D : Set (cellA i).1 := {x | ∃ hx : x.1 ∈ (F k).dom.1, ((F k).equiv ⟨x.1, hx⟩).1 ∈ (cellB i).1}
      let R : Set (cellB i).1 := {y | ∃ hy : y.1 ∈ (F k).rng.1, ((F k).equiv.symm ⟨y.1, hy⟩).1 ∈ (cellA i).1}
      have hDcl : IsClopen D := by
        have hEq : D = Subtype.val ⁻¹' (Subtype.val '' ((F k).equiv ⁻¹' (Subtype.val ⁻¹' (cellB i).1))) := by
          ext x
          simp only [D, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
          constructor
          · rintro ⟨hx, hfx⟩; exact ⟨x.1, hx, hfx, rfl⟩
          · rintro ⟨a, ha, hfa, hax⟩; exact ⟨hax ▸ ha, by subst hax; exact hfa⟩
        rw [hEq]
        have hcl : IsClopen ((F k).equiv ⁻¹' (Subtype.val ⁻¹' (cellB i).1)) :=
          ((cellB i).2.preimage continuous_subtypeVal).preimage (F k).equiv.continuous
        have hclImg : IsClopen (Subtype.val '' ((F k).equiv ⁻¹' (Subtype.val ⁻¹' (cellB i).1))) :=
          ⟨(F k).dom.2.isClosed.isClosedMap_subtypeVal _ hcl.isClosed,
           (F k).dom.2.isOpen.isOpenMap_subtypeVal _ hcl.isOpen⟩
        exact hclImg.preimage continuous_subtypeVal
      have hRcl : IsClopen R := by
        have hEq : R = Subtype.val ⁻¹' (Subtype.val '' ((F k).equiv.symm ⁻¹' (Subtype.val ⁻¹' (cellA i).1))) := by
          ext y
          simp only [R, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
          constructor
          · rintro ⟨hy, hfy⟩; exact ⟨y.1, hy, hfy, rfl⟩
          · rintro ⟨b, hb, hfb, hby⟩; exact ⟨hby ▸ hb, by subst hby; exact hfb⟩
        rw [hEq]
        have hcl : IsClopen ((F k).equiv.symm ⁻¹' (Subtype.val ⁻¹' (cellA i).1)) :=
          ((cellA i).2.preimage continuous_subtypeVal).preimage (F k).equiv.symm.continuous
        have hclImg : IsClopen (Subtype.val '' ((F k).equiv.symm ⁻¹' (Subtype.val ⁻¹' (cellA i).1))) :=
          ⟨(F k).rng.2.isClosed.isClosedMap_subtypeVal _ hcl.isClosed,
           (F k).rng.2.isOpen.isOpenMap_subtypeVal _ hcl.isOpen⟩
        exact hclImg.preimage continuous_subtypeVal
      { dom := ⟨D, hDcl⟩
        rng := ⟨R, hRcl⟩
        equiv :=
          { toFun := fun ⟨x, hxD⟩ =>
              ⟨⟨((F k).equiv ⟨x.1, hxD.1⟩).1, hxD.2⟩,
               ⟨((F k).equiv ⟨x.1, hxD.1⟩).2, by simp [x.2]⟩⟩
            invFun := fun ⟨y, hyR⟩ =>
              ⟨⟨((F k).equiv.symm ⟨y.1, hyR.1⟩).1, hyR.2⟩,
               ⟨((F k).equiv.symm ⟨y.1, hyR.1⟩).2, by simp [y.2]⟩⟩
            left_inv := fun ⟨x, hxD⟩ => by ext; simp
            right_inv := fun ⟨y, hyR⟩ => by ext; simp
            continuous_toFun := by
              refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
              have h1 : Continuous (fun z : D => (⟨z.1.1, z.2.1⟩ : (F k).dom.1)) :=
                Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _
              exact continuous_subtypeVal.comp ((F k).equiv.continuous.comp h1)
            continuous_invFun := by
              refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
              have h1 : Continuous (fun z : R => (⟨z.1.1, z.2.1⟩ : (F k).rng.1)) :=
                Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _
              exact continuous_subtypeVal.comp ((F k).equiv.symm.continuous.comp h1) } }
    obtain ⟨fi, hfi_pres, hfi_av⟩ :=
      Filling.exists_presHomeo_avoiding
        (isCantor_of_isClopen hCA (cellA i).2 (hneA i))
        (isCantor_of_isClopen hCB (cellB i).2 ((hneA i).image f₀))
        (hμ.restrict _ _) (hν.restrict _ _)
        (by rw [ClopenCharge.restrict_total, ClopenCharge.restrict_total]; exact (hf₀ (cellA i)).symm)
        F_i
    refine ⟨fi, hfi_pres, fun k x hx hEq => ?_⟩
    have hfx_in : ((F k).equiv ⟨x.1, hx⟩).1 ∈ (cellB i).1 := hEq ▸ (fi x).2
    have hxD : x ∈ (F_i k).dom.1 := ⟨hx, hfx_in⟩
    exact hfi_av k x hxD (Subtype.ext hEq)
  let fi (i : Fin r) := Classical.choose (hcell i)
  have hfi (i : Fin r) := Classical.choose_spec (hcell i)
  let f := patchHomeo cellA cellB hdisjA hdisjB hcovA hcovB fi
  refine ⟨f, patchHomeo_preserves cellA cellB hdisjA hdisjB hcovA hcovB fi (fun i => (hfi i).1), ?_, ?_, ?_⟩
  · intro k x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (by rw [hcovA]; trivial : x ∈ ⋃ i, (cellA i).1)
    rw [patchHomeo_apply cellA cellB hdisjA hdisjB hcovA hcovB fi hxi]
    exact (hfi i).2 k ⟨x, hxi⟩ hx
  · intro x
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (by rw [hcovA]; trivial : x ∈ ⋃ i, (cellA i).1)
    have hfx : f x ∈ (cellB i).1 := by
      rw [patchHomeo_apply cellA cellB hdisjA hdisjB hcovA hcovB fi hxi]
      exact (fi i ⟨x, hxi⟩).2
    obtain ⟨x', hx'i, hfx'⟩ := hfx
    rw [← hfx']
    exact hδ_uc ((hdiamA i x' hx'i x hxi).trans_le (min_le_right ε δ₀))
  · intro y
    obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp (by rw [hcovB]; trivial : y ∈ ⋃ i, (cellB i).1)
    obtain ⟨x₀, hx₀i, rfl⟩ := hyi
    have hfx0 : f.symm (f₀ x₀) ∈ (cellA i).1 := by
      by_contra hnot
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (by rw [hcovA]; trivial : f.symm (f₀ x₀) ∈ ⋃ j, (cellA j).1)
      have hne : j ≠ i := fun h => hnot (h ▸ hxj)
      have h1 : f (f.symm (f₀ x₀)) ∈ (cellB j).1 := by
        rw [patchHomeo_apply cellA cellB hdisjA hdisjB hcovA hcovB fi hxj]
        exact (fi j ⟨_, hxj⟩).2
      rw [f.apply_symm_apply] at h1
      exact Set.disjoint_left.mp (hdisjB hne) h1 ⟨x₀, hx₀i, rfl⟩
    rw [f₀.symm_apply_apply]
    exact (hdiamA i (f.symm (f₀ x₀)) hfx0 x₀ hx₀i).trans_le (min_le_left ε δ₀)


end BaireCompletion
end Paper3
