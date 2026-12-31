import Paper4.TwoPieces

/-!
# Paper 4: Proposition 22 (two pieces per copy)
-/

namespace Paper4

open Topology
open scoped Pointwise

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X]

/-- **Statement 5 of Proposition 22.** Two elements `g true` and `g false` freely generate a subgroup, and
there is a continuous equivariant map from `X` to the boundary of the free group. -/
def HasMapToEnds (Γ X : Type*) [Group Γ] [MulAction Γ X] [TopologicalSpace X] : Prop :=
  ∃ g : Bool → Γ, Function.Injective (FreeGroup.lift g) ∧
    ∃ f : X → ends Bool, Continuous f ∧ ∀ (w : FreeGroup Bool) x, f (FreeGroup.lift g w • x) = w • f x

/-- **Statement 3 implies statement 5.** By Lemma 20 the four sets may be assumed to cover the space. Then
no itinerary ends. -/
theorem HasTwoPairs.hasMapToEnds [ContinuousConstSMul Γ X] [Countable X] [Nonempty X]
    (h : HasTwoPairs Γ X) : HasMapToEnds Γ X := by
  obtain ⟨g, P₀, hP₀, hc₀⟩ := hasTwoPairs_iff.1 h
  obtain ⟨P, hP, hc⟩ := lemma20 hP₀ hc₀
  have h5 := hP.toIsPacking.pair_iff (g := g)
  letI : MulAction (FreeGroup Bool) X := MulAction.compHom X (FreeGroup.lift g)
  have hsmul : ∀ (w : FreeGroup Bool) (x : X), w • x = FreeGroup.lift g w • x := fun _ _ => rfl
  haveI : ContinuousConstSMul (FreeGroup Bool) X := ⟨fun w => continuous_const_smul (FreeGroup.lift g w)⟩
  have hgen : ∀ t (x : X), FreeGroup.mk [(t, true)] • x = g t • x := fun t x => by
    rw [hsmul]
    change FreeGroup.lift g (FreeGroup.of t) • x = _
    rw [FreeGroup.lift_apply_of]
  -- (96) for all four letters
  have h49 : ∀ (l : Bool × Bool) (x : X), x ∈ P l ↔ (FreeGroup.mk [l])⁻¹ • x ∉ P (bar l) := by
    rintro ⟨t, _ | _⟩ x
    · have h1 : (FreeGroup.mk [((t, false) : Bool × Bool)])⁻¹ • x = g t • x := by
        rw [← mk_bar]
        exact hgen t x
      rw [h1]
      have h2 := h5 t (g t • x)
      rw [inv_smul_smul] at h2
      change _ ↔ g t • x ∉ P (t, true)
      rw [h2, not_not]
    · have h1 : (FreeGroup.mk [((t, true) : Bool × Bool)])⁻¹ • x = (g t)⁻¹ • x := by
        rw [inv_smul_eq_iff, hgen, smul_inv_smul]
      rw [h1]
      exact h5 t x
  have hdisj : ∀ (x : X) (l l' : Bool × Bool), x ∈ P l → x ∈ P l' → l = l' := hP.disjoint
  obtain ⟨φ, hφ, hequi, hfirst, _⟩ := lemma21 hdisj h49 hc
  -- if `φ x = w` were finite, then `φ (w⁻¹ • x)` would be the empty word
  have hinf : ∀ x, (φ x).IsInfinite := by
    intro x n hn
    obtain ⟨w, hw⟩ := Word.exists_smul_empty hn
    have h1 : φ (w⁻¹ • x) = Word.empty := by rw [hequi, ← hw, inv_smul_smul]
    obtain ⟨l, hl⟩ := hP.cover (w⁻¹ • x) (Set.mem_univ _)
    have h2 := hfirst l _ hl
    rw [h1] at h2
    exact absurd h2.symm (Option.some_ne_none l)
  refine ⟨g, ?_, fun x => ⟨φ x, hinf x⟩, hφ.subtype_mk _, fun w x => Subtype.ext (hequi w x)⟩
  -- each of the four sets is nonempty
  have hne : ∀ l, (P l).Nonempty := by
    intro l
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h1 : ∀ x : X, x ∈ P (bar l) := fun x => by
      rw [h49, bar_bar, hempty]
      exact id
    obtain ⟨x⟩ := ‹Nonempty X›
    by_cases h2 : x ∈ P (!l.1, true)
    · have h3 := congrArg Prod.fst (hdisj _ _ _ h2 (h1 x))
      simp [bar] at h3
    · rw [h5, not_not] at h2
      have h3 := congrArg Prod.fst (hdisj _ _ _ h2 (h1 _))
      simp [bar] at h3
  -- a nonempty reduced word moves the set of a suitable letter off itself
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne1
  rcases hL : w.toWord with _ | ⟨l, L⟩
  · exact hne1 (FreeGroup.toWord_eq_nil_iff.1 hL)
  have hred : FreeGroup.IsReduced (l :: L) := by
    rw [← hL]
    exact FreeGroup.isReduced_toWord
  obtain ⟨t, ht1, ht2⟩ : ∃ t : Bool × Bool, t ≠ bar ((l :: L).getLast (List.cons_ne_nil _ _)) ∧ t ≠ l := by
    have h1 : ∀ l l' : Bool × Bool, ∃ t : Bool × Bool, t ≠ l' ∧ t ≠ l := by decide
    exact h1 _ _
  obtain ⟨x, hx⟩ := hne t
  have h1 := pingpong hdisj (fun l x hx => (h49 l _).2 (by rwa [inv_smul_smul])) L l hred x
    fun h2 => ht1 (hdisj _ _ _ hx h2)
  rw [← hL, FreeGroup.mk_toWord, hsmul, hw, one_smul] at h1
  exact ht2 (hdisj _ _ _ hx h1)

/-- **Statement 5 implies statement 3.** The infinite words that begin with a given letter form a clopen set,
and the boundary is `C(a) ⊔ a • C(a⁻¹) = C(b) ⊔ b • C(b⁻¹)`. Take the preimages. -/
theorem HasMapToEnds.hasTwoPairs (h : HasMapToEnds Γ X) : HasTwoPairs Γ X := by
  obtain ⟨g, _, f, hf, hequi⟩ := h
  refine hasTwoPairs_iff.2 ⟨g, fun l => {x | (f x : Word Bool) 0 = some l}, isPacking_of_pairs ?_ ?_,
    fun l => (Word.isClopen_letter 0 (some l)).preimage (continuous_subtype_val.comp hf)⟩
  · intro x l l' h1 h2
    exact Option.some.inj (h1.symm.trans h2)
  · intro t y
    have h1 : (f ((g t)⁻¹ • y) : Word Bool) = Word.push (t, false) (f y) := by
      have h2 := hequi (FreeGroup.mk [((t, false) : Bool × Bool)]) y
      have h3 : FreeGroup.lift g (FreeGroup.mk [((t, false) : Bool × Bool)]) = (g t)⁻¹ := by
        have h4 : FreeGroup.mk [((t, false) : Bool × Bool)] = (FreeGroup.of t)⁻¹ := rfl
        rw [h4, map_inv, FreeGroup.lift_apply_of]
      rw [h3] at h2
      rw [h2, SubMulAction.val_smul, Word.smul_letter]
    change (f y : Word Bool) 0 = some (t, true) ↔ (f ((g t)⁻¹ • y) : Word Bool) 0 ≠ some (t, false)
    rw [h1]
    by_cases h2 : (f y : Word Bool) 0 = some (bar (t, false))
    · rw [Word.push_of_eq h2]
      refine iff_of_true h2 ?_
      have h3 := (f y : Word Bool).reduced h2
      rw [bar_bar] at h3
      exact h3
    · rw [Word.push_of_ne h2]
      exact iff_of_false h2 (by simp)

/-- **Proposition 22 (two pieces per copy).** For an action by homeomorphisms on a nonempty countable space
the following are equivalent. (1) `p_m = 2 m` for some `m ≥ 2`. (2) `p_m = 2 m` for every `m ≥ 2`. (3) There are
pairwise disjoint clopen sets `P`, `P'`, `Q`, `Q'` with `X = P ⊔ γ • P' = Q ⊔ δ • Q'` for some `γ`, `δ`. (4)
Two translates of some gap cover `X`, that is, `c = 2`. (5) Two elements freely generate a subgroup, and there
is a continuous equivariant map to its boundary. -/
theorem proposition22 [ContinuousConstSMul Γ X] [Countable X] [Nonempty X] :
    List.TFAE [∃ m ≥ 2, minPieces Γ (Set.univ : Set X) IsClopen m = (2 * m : ℕ),
      ∀ m ≥ 2, minPieces Γ (Set.univ : Set X) IsClopen m = (2 * m : ℕ),
      HasTwoPairs Γ X, gapNumber Γ X = 2, HasMapToEnds Γ X] := by
  tfae_have 1 → 3 := fun ⟨_, hm, h⟩ => hasTwoPairs_of_minPieces hm h
  tfae_have 3 → 4 := gapNumber_eq_two
  tfae_have 4 → 2 := fun h _ hm => theorem19_a h hm
  tfae_have 2 → 1 := fun h => ⟨2, le_rfl, h 2 le_rfl⟩
  tfae_have 3 → 5 := HasTwoPairs.hasMapToEnds
  tfae_have 5 → 3 := HasMapToEnds.hasTwoPairs
  tfae_finish

/-! ### The same condition in terms of the number of motions -/

/-- A decomposition into `m` copies with two pieces for each copy, one of them moved by the identity. -/
theorem exists_pairs_of_minPieces [Nonempty X] {m : ℕ} (hm : 2 ≤ m)
    (h : minPieces Γ (Set.univ : Set X) IsClopen m = (2 * m : ℕ)) :
    ∃ (g : Fin m → Γ) (Q : Fin m × Bool → Set X),
      IsSolution Set.univ Prod.fst (fun i : Fin m × Bool => cond i.2 1 (g i.1)) Q ∧ ∀ i, (Q i).Nonempty ∧ IsClopen (Q i) := by
  obtain ⟨row, s, P, hP, hc⟩ := exists_of_minPieces_eq h
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  have h1 : ∀ j, Nat.card {i // row i = j} = 2 := by
    have h2 : ∑ j : Fin m, 2 = ∑ j, Nat.card {i // row i = j} := by
      rw [← card_eq_sum_rows row, Nat.card_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm]
    have h3 := (Finset.sum_eq_sum_iff_of_le fun j _ => two_le_row hP (fun i => (hc i).1) j).1 h2
    exact fun j => (h3 j (Finset.mem_univ j)).symm
  choose i₁ i₂ h12 r1 r2 h3 using fun j => exists_pair_of_row hP.toIsPacking (h1 j)
  let e : Fin m × Bool → Fin (2 * m) := fun i => cond i.2 (i₁ i.1) (i₂ i.1)
  have hrow : ∀ i, row (e i) = i.1 := by
    rintro ⟨j, _ | _⟩
    · exact r2 j
    · exact r1 j
  have he : Function.Injective e := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ h4
    have h5 : j = j' := (hrow (j, b)).symm.trans ((congrArg row h4).trans (hrow (j', b')))
    subst h5
    cases b <;> cases b'
    · rfl
    · exact absurd h4.symm (h12 j)
    · exact absurd h4 (h12 j)
    · rfl
  have hsurj : Function.Surjective e :=
    ((Fintype.bijective_iff_injective_and_card e).2 ⟨he, by simp [mul_comm]⟩).2
  refine ⟨fun j => (s (i₁ j))⁻¹ * s (i₂ j), fun i => P (e i), ⟨isPacking_of_pairs
    (fun x i i' h4 h5 => he (hP.disjoint x _ _ h4 h5)) h3, fun x hx => ?_⟩, fun i => hc _⟩
  obtain ⟨i, hi⟩ := hP.cover x hx
  obtain ⟨k, rfl⟩ := hsurj i
  exact ⟨k, hi⟩

/-- `X` has a decomposition into `m` copies with nonempty clopen pieces and exactly `k` different motions. -/
def HasSolutionWithMotions (Γ X : Type*) [Group Γ] [MulAction Γ X] [TopologicalSpace X] (m k : ℕ) : Prop :=
  ∃ (n : ℕ) (row : Fin n → Fin m) (s : Fin n → Γ) (P : Fin n → Set X),
    IsSolution Set.univ row s P ∧ (∀ i, (P i).Nonempty ∧ IsClopen (P i)) ∧ (Set.range s).ncard = k

/-- **The remark after Proposition 22.** For `m ≥ 2` the condition `p_m = 2 m` holds exactly when there is a
decomposition into `m` copies with clopen pieces and only `m + 1` different motions. -/
theorem minPieces_eq_two_mul_iff [ContinuousConstSMul Γ X] [Nonempty X] {m : ℕ} (hm : 2 ≤ m) :
    minPieces Γ (Set.univ : Set X) IsClopen m = (2 * m : ℕ) ↔ HasSolutionWithMotions Γ X m (m + 1) := by
  classical
  constructor
  · intro h
    obtain ⟨g, Q, hQ, hc⟩ := exists_pairs_of_minPieces hm h
    let e : Fin (2 * m) ≃ Fin m × Bool := Fintype.equivOfCardEq (by simp [mul_comm])
    have hE := hQ.reindex e (Equiv.refl _)
    refine ⟨2 * m, _, _, _, hE, fun i => hc _, le_antisymm ?_ ?_⟩
    · have h1 : Set.range (fun i => cond (e i).2 1 (g (e i).1)) ⊆ insert 1 (Set.range g) := by
        rintro _ ⟨i, rfl⟩
        rcases h2 : (e i).2 with _ | _
        · exact Or.inr ⟨(e i).1, by simp [h2]⟩
        · exact Or.inl (by simp [h2])
      refine (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans ?_)
      have h2 : (Set.range g).ncard ≤ Nat.card (Fin m) := by
        rw [← Set.image_univ, ← Set.ncard_univ]
        exact Set.ncard_image_le (Set.toFinite _)
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h2
      omega
    · have h1 := (few_motions (by rwa [Fintype.card_fin]) hE).1
      rwa [Fintype.card_fin] at h1
  · rintro ⟨n, row, s, P, hP, hc, hcard⟩
    obtain ⟨g, Q, hQ, hQc⟩ := (few_motions (by rwa [Fintype.card_fin]) hP).2 (by rw [hcard, Fintype.card_fin])
    have h1 : ∀ i, IsClopen (Q i) := hQc fun i => (hc i).2
    refine le_antisymm ?_ (two_mul_le_minPieces hm)
    have h2 := hQ.minPieces_le h1
    rwa [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm] at h2

end Paper4
