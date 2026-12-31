import Paper4.EdgeCount
import Paper4.FreeFacts
import Paper4.Runs

/-!
# Paper 4: rows of three rotations and one more rotation (Section 5.6, Lemma 7)

The free group on a letter `b` and on three letters for each row `j` acts on `X`. A target `(j, y)` is joined to its
three sources `(s j i)⁻¹ • y`. Moreover `b` joins `x` to `b • x`. If all stabilizers are cyclic, a finite part of this
graph has at most as many edges as vertices. The lemma `card_rows_le` states this in the form in which it is used.
-/

namespace Paper4

open MulAction FreeGroup

/-- The group of rotations: the free group on `b` and on the letters `(j, i)` with `i < 3`. -/
abbrev Rot (J : Type*) := FreeGroup (Option (J × Fin 3))

/-- The letter `b`. -/
def rotB (J : Type*) : Rot J := of none

variable {J X : Type*}

/-- The three letters of row `j`. -/
def rot (j : J) (i : Fin 3) : Rot J := of (some (j, i))

section Words

theorem rot_injective {j j' : J} {i i' : Fin 3} (h : rot j i = rot j' i') : j = j' ∧ i = i' := by
  have h1 := Option.some.inj (FreeGroup.of_injective h)
  exact Prod.ext_iff.1 h1

/-- Two different letters of a row do not differ by a power of `b`, because `a⁻¹ a'` is a reduced word without the letter `b`. -/
theorem eq_of_rot_mem {j : J} {i k : Fin 3} (h : (rot j k)⁻¹ * rot j i ∈ Subgroup.zpowers (rotB J)) : k = i := by
  by_contra hki
  have h1 : FreeGroup.IsReduced [((some (j, k) : Option (J × Fin 3)), false), (some (j, i), true)] := by simp [hki]
  exact Option.some_ne_none _ (fst_eq_of_mem_zpowers h1 h _ (List.mem_cons_self ..))

/-- Reduced words of the form `a⁻¹ b` are determined by the two letters. -/
theorem inv_mul_of_inj {α : Type*} {a b a' b' : α} (h : a ≠ b) (h' : a' ≠ b')
    (e : (of a)⁻¹ * of b = (of a')⁻¹ * of b') : a = a' ∧ b = b' := by
  classical
  have h1 : ∀ x y : α, x ≠ y → FreeGroup.reduce [(x, false), (y, true)] = [(x, false), (y, true)] := by
    intro x y hxy
    refine FreeGroup.IsReduced.reduce_eq ?_
    rw [FreeGroup.IsReduced, List.isChain_cons_cons]
    exact ⟨fun h2 => absurd h2 hxy, List.isChain_singleton _⟩
  have h2 : FreeGroup.mk [(a, false), (b, true)] = FreeGroup.mk [(a', false), (b', true)] := e
  have h3 := FreeGroup.reduce.sound h2
  rw [h1 a b h, h1 a' b' h'] at h3
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h3
  exact h3

/-- A nonzero power of `b` between two words `a⁻¹ a'` gives a reduced word with letters other than `b`. So this word is not a power
of `b`. -/
theorem quot_zpow_quot_notMem {j j' : J} {i k i' k' : Fin 3} {l : ℤ} (hl : l ≠ 0) (h : k ≠ i) (h' : k' ≠ i') :
    ((rot j' k')⁻¹ * rot j' i')⁻¹ * rotB J ^ l * ((rot j k)⁻¹ * rot j i) ∉ Subgroup.zpowers (rotB J) := by
  classical
  intro hmem
  have hB : ∀ t ∈ (rotB J ^ l).toWord, t.1 = none := fst_eq_of_mem_zpowers isReduced_toWord (by
    rw [mk_toWord]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) l)
  have hB0 : (rotB J ^ l).toWord ≠ [] := fun h1 => by
    have h2 := congrArg (expSum (none : Option (J × Fin 3))) (toWord_eq_nil_iff.1 h1)
    have h3 : expSum (none : Option (J × Fin 3)) (rotB J ^ l) = Multiplicative.ofAdd l := expSum_zpow _ _
    rw [h3, _root_.map_one] at h2
    exact hl (Multiplicative.ofAdd.injective h2)
  let A : List (Option (J × Fin 3) × Bool) := [(some (j', i'), false), (some (j', k'), true)]
  let C : List (Option (J × Fin 3) × Bool) := [(some (j, k), false), (some (j, i), true)]
  have hred : FreeGroup.IsReduced (A ++ (rotB J ^ l).toWord ++ C) := by
    refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨?_, isReduced_toWord, fun x hx y hy e => ?_⟩, ?_, fun x hx y hy e => ?_⟩
    · change FreeGroup.IsReduced A
      simp [A, Ne.symm h']
    · have h1 := hB y (List.mem_of_mem_head? hy)
      simp only [A, List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_some_iff] at hx
      rw [← e, ← hx] at h1
      exact absurd h1 (Option.some_ne_none _)
    · change FreeGroup.IsReduced C
      simp [C, h]
    · rw [List.getLast?_append_of_ne_nil _ hB0] at hx
      have h1 := hB x (List.mem_of_mem_getLast? hx)
      simp only [C, List.head?_cons, Option.mem_some_iff] at hy
      rw [e, ← hy] at h1
      exact absurd h1 (Option.some_ne_none _)
  have hmk : FreeGroup.mk (A ++ (rotB J ^ l).toWord ++ C) =
      ((rot j' k')⁻¹ * rot j' i')⁻¹ * rotB J ^ l * ((rot j k)⁻¹ * rot j i) := by
    rw [← mul_mk, ← mul_mk, mk_toWord, mul_inv_rev, inv_inv]
    rfl
  exact Option.some_ne_none _ (fst_eq_of_mem_zpowers hred (hmk ▸ hmem) (some (j, k), false) (by simp [C]))

end Words

section Count

variable [MulAction (Rot J) X]

open Classical in
/-- A second basis of the free group: in each row the first letter is divided out of the other two. -/
noncomputable def newBasis (J : Type*) (o : Option (J × Fin 3)) : Rot J := match o with
  | none => rotB J
  | some p => if p.2 = 0 then rot p.1 0 else (rot p.1 0)⁻¹ * rot p.1 p.2

theorem newBasis_injective (J : Type*) : Function.Injective (FreeGroup.lift (newBasis J)) := by
  classical
  let d : Option (J × Fin 3) → Rot J := fun o => match o with
    | none => rotB J
    | some p => if p.2 = 0 then rot p.1 0 else rot p.1 0 * rot p.1 p.2
  have h0 : ∀ j : J, FreeGroup.lift d (rot j 0) = rot j 0 := fun j => by simp [rot, d]
  have h1 : ∀ (j : J) (i : Fin 3), i ≠ 0 → FreeGroup.lift d (rot j i) = rot j 0 * rot j i := fun j i hi => by
    rw [rot, FreeGroup.lift_apply_of]
    simp [d, hi, rot]
  have h2 : (FreeGroup.lift d).comp (FreeGroup.lift (newBasis J)) = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun o => ?_
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, MonoidHom.id_apply]
    rcases o with _ | ⟨j, i⟩
    · simp [newBasis, rotB, d]
    · by_cases hi : i = 0
      · subst hi
        simp only [newBasis, if_true, h0]
        rfl
      · simp only [newBasis, if_neg hi, _root_.map_mul, _root_.map_inv, h0, h1 j i hi, inv_mul_cancel_left]
        rfl
  intro x y e
  have h3 := congrArg (FreeGroup.lift d) e
  have h4 : ∀ z, FreeGroup.lift d (FreeGroup.lift (newBasis J) z) = z := fun z => by
    have := DFunLike.congr_fun h2 z
    exact this
  rwa [h4, h4] at h3

/-- **Lemma 7 (a), the count for rows of three rotations.** Let `F` be a finite set of targets, `Y` a finite set of sources and
`D` a set of edges between them. Then there are at most as many edges in `D` as there are targets in `F` and ends in `Y`
together. The links of `Y` along `b` are counted on both sides and cancel. -/
theorem card_rows_le {X₀ : Set X} (hX₀ : ∀ (g : Rot J), ∀ x ∈ X₀, g • x ∈ X₀)
    (hcyc : ∀ x ∈ X₀, IsCyclic (stabilizer (Rot J) x)) {Y : Finset X} (hY : ∀ x ∈ Y, x ∈ X₀) {F : Finset (J × X)}
    (hF : ∀ q ∈ F, q.2 ∈ X₀) {D : Finset ((J × X) × Fin 3)}
    (hD : ∀ p ∈ D, p.1 ∈ F ∧ (rot p.1.1 p.2)⁻¹ • p.1.2 ∈ Y) : D.card ≤ F.card + (runEnds (rotB J) Y).card := by
  classical
  let base : J × X → X := fun q => (rot q.1 0)⁻¹ • q.2
  let V : Finset X := Y ∪ (F.filter fun q => base q ∉ Y).image base
  let K₁ : Finset (X × Option (J × Fin 3)) := (Y.filter fun x => rotB J • x ∈ Y).image fun x => (x, none)
  let ed : (J × X) × Fin 3 → X × Option (J × Fin 3) := fun p => ((rot p.1.1 p.2)⁻¹ • p.1.2, some (p.1.1, p.2))
  let K₂ : Finset (X × Option (J × Fin 3)) := (D.filter fun p => p.2 ≠ 0).image ed
  have hVX : ∀ x ∈ V, x ∈ X₀ := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact hY x h
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      exact hX₀ _ _ (hF q (Finset.mem_filter.1 hq).1)
  have hbase : ∀ q ∈ F, base q ∈ V := by
    intro q hq
    by_cases h : base q ∈ Y
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hq, h⟩))
  -- the edge count in the new basis
  have key : (K₁ ∪ K₂).card ≤ V.card := by
    refine card_edges_le_of_motions_of_mem (s := newBasis J) (fun x hx => ?_) fun e he => ?_
    · haveI := hcyc x (hVX x hx)
      let f : (stabilizer (Rot J) x).comap (FreeGroup.lift (newBasis J)) →* stabilizer (Rot J) x :=
        { toFun := fun g => ⟨FreeGroup.lift (newBasis J) g, g.2⟩
          map_one' := Subtype.ext (_root_.map_one _)
          map_mul' := fun a b => Subtype.ext (_root_.map_mul _ _ _) }
      exact isCyclic_of_injective f fun a b e => Subtype.ext (newBasis_injective J (congrArg Subtype.val e))
    · rcases Finset.mem_union.1 he with h | h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
        exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine ⟨Finset.mem_union_left _ (hD p h1).2, ?_⟩
        have h3 : newBasis J (ed p).2 • (ed p).1 = base p.1 := by
          simp only [ed, newBasis, if_neg h2]
          rw [mul_smul, smul_inv_smul]
        rw [h3]
        exact hbase _ (hD p h1).1
  have c0 : Disjoint K₁ K₂ := by
    rw [Finset.disjoint_left]
    rintro e h1 h2
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨p, _, h3⟩ := Finset.mem_image.1 h2
    simp [ed] at h3
  have c1 : K₁.card = (Y.filter fun x => rotB J • x ∈ Y).card :=
    Finset.card_image_of_injective _ fun x y h => (Prod.ext_iff.1 h).1
  have c2 : K₂.card = (D.filter fun p => p.2 ≠ 0).card := by
    refine Finset.card_image_of_injective _ ?_
    rintro ⟨⟨j, y⟩, i⟩ ⟨⟨j', y'⟩, i'⟩ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain ⟨e3, e4⟩ := Prod.ext_iff.1 (Option.some.inj e2)
    change j = j' at e3
    change i = i' at e4
    subst e3
    subst e4
    have e5 : y = y' := smul_left_cancel _ e1
    rw [e5]
  have c3 : (D.filter fun p => ¬ p.2 ≠ 0).card ≤ (F.filter fun q => base q ∈ Y).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => ?_) fun p hp p' hp' e => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      have h3 : p.2 = 0 := not_not.1 h2
      have h4 := (hD p h1).2
      rw [h3] at h4
      exact Finset.mem_filter.2 ⟨(hD p h1).1, h4⟩
    · have h3 : p.2 = 0 := not_not.1 (Finset.mem_filter.1 hp).2
      have h3' : p'.2 = 0 := not_not.1 (Finset.mem_filter.1 hp').2
      exact Prod.ext e (h3.trans h3'.symm)
  have c4 : V.card ≤ Y.card + (F.filter fun q => base q ∉ Y).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have c5 := card_links (rotB J) Y
  have c6 := Finset.card_filter_add_card_filter_not (s := D) fun p => p.2 ≠ 0
  have c7 := Finset.card_filter_add_card_filter_not (s := F) fun q => base q ∈ Y
  rw [Finset.card_union_of_disjoint c0, c1, c2] at key
  omega

end Count

end Paper4
