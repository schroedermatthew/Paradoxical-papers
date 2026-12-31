import Paper4.FourChoices
import Paper4.Combine
import Paper4.CenterRows
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Paper 4: the center in dimension four (Section 9.8)

A small ball around the center is a target in every row. In row 0 it is its own source. In the rows B and C it comes from a ball
around the inverse image of the center under a motion with a translation. In the other rows of type A the center needs one more
motion each, a translation. The centers of these balls are chosen so that short words take them to different points.
-/

namespace Paper4

open Topology Metric
open scoped Classical

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

/-- The motions with a translation part. -/
def shifted {a : ℕ} : FourLetter a → Bool
  | (.inl _, _) => false
  | (.inr b, c) => b || c

/-- **The conclusions of Lemma 10**, with `T` for the letters with a translation part. There are at most `(1 + 1 / M) |Y|` edges in a
finite set `Y`, the image of the center under a reduced word of length at most `n` with letters in `T` is not zero and determines the
first letter of the word, and no nontrivial word in the other letters fixes a nonzero vector. -/
structure Spread {Λ : Type*} (g : Λ → 𝔽 ≃ᵢ 𝔽) (T : Λ → Prop) (M n : ℕ) : Prop where
  edges : ∀ (Y : Finset 𝔽) (K : Finset (𝔽 × Λ)), (∀ e ∈ K, (¬T e.2 → e.1 ≠ 0) ∧ e.1 ∈ Y ∧ g e.2 e.1 ∈ Y) →
    M * K.card ≤ (M + 1) * Y.card
  fixed : ∀ l, ¬T l → g l 0 = 0
  first : ∀ W W' : List (Λ × Bool), FreeGroup.IsReduced W → FreeGroup.IsReduced W' → W.length ≤ n → W'.length ≤ n →
    (∃ x ∈ W, T x.1) → (∃ x ∈ W', T x.1) → FreeGroup.lift g (FreeGroup.mk W) 0 = FreeGroup.lift g (FreeGroup.mk W') 0 →
      W.head? = W'.head?
  center : ∀ W : List (Λ × Bool), FreeGroup.IsReduced W → W.length ≤ n → (∃ x ∈ W, T x.1) → FreeGroup.lift g (FreeGroup.mk W) 0 ≠ 0
  central : ∀ W : List (Λ × Bool), FreeGroup.IsReduced W → W ≠ [] → (∀ x ∈ W, ¬T x.1) → ∀ x : 𝔽, x ≠ 0 →
    FreeGroup.lift g (FreeGroup.mk W) x ≠ x

/-- Short words are not the identity. -/
theorem Spread.free {Λ : Type*} {g : Λ → 𝔽 ≃ᵢ 𝔽} {T : Λ → Prop} {M n : ℕ} (hs : Spread g T M n) (W : List (Λ × Bool))
    (hW : FreeGroup.IsReduced W) (hne : W ≠ []) (hl : W.length ≤ n) : FreeGroup.lift g (FreeGroup.mk W) ≠ 1 := by
  intro h
  by_cases hB : ∃ x ∈ W, T x.1
  · refine hs.center W hW hl hB ?_
    rw [h]
    rfl
  · push Not at hB
    obtain ⟨x, hx⟩ := exists_ne (0 : 𝔽)
    refine hs.central W hW hne hB x hx ?_
    rw [h]
    rfl

section Labels

variable {a : ℕ}

/-- The word of a label. -/
def posW (i : FourLabel a) : List (FourLetter a × Bool) := i.2.elim [] fun b => [((i.1, b), true)]

/-- The word of the inverse of a label. -/
def negW (i : FourLabel a) : List (FourLetter a × Bool) := i.2.elim [] fun b => [((i.1, b), false)]

variable (D : FourData a)

theorem lift_posW (i : FourLabel a) (W : List (FourLetter a × Bool)) (x : 𝔽) :
    FreeGroup.lift D.move (FreeGroup.mk (posW i ++ W)) x = D.lmove i (FreeGroup.lift D.move (FreeGroup.mk W) x) := by
  obtain ⟨j, _ | b⟩ := i
  · rfl
  · rfl

theorem lift_negW (i : FourLabel a) (W : List (FourLetter a × Bool)) (x : 𝔽) :
    FreeGroup.lift D.move (FreeGroup.mk (negW i ++ W)) x = (D.lmove i).symm (FreeGroup.lift D.move (FreeGroup.mk W) x) := by
  obtain ⟨j, _ | b⟩ := i
  · rfl
  · rfl

/-- A label that takes a ball to the center. -/
def FillLabel (z : FourLabel a) : Prop := ∀ b, z.2 = some b → shifted (z.1, b) = true

/-- The center of this ball. -/
noncomputable def fillCenter (z : FourLabel a) : 𝔽 := (D.lmove z).symm 0

theorem fillCenter_eq (z : FourLabel a) : fillCenter D z = FreeGroup.lift D.move (FreeGroup.mk (negW z)) 0 := by
  have h := lift_negW D z [] 0
  rw [List.append_nil] at h
  exact h.symm

variable {D} {M n : ℕ} (hs : Spread D.move (fun l => shifted l = true) M n)
include hs

/-- The word of a point `g_i c` other than the center. -/
theorem word_of_ne {i z : FourLabel a} (hz : FillLabel z) (h : D.lmove i (fillCenter D z) ≠ 0) :
    FreeGroup.IsReduced (posW i ++ negW z) ∧ (∃ x ∈ posW i ++ negW z, shifted x.1 = true) ∧ (posW i ++ negW z).length ≤ 2 := by
  obtain ⟨j, _ | b⟩ := i <;> obtain ⟨jz, _ | bz⟩ := z
  · exact absurd rfl h
  · exact ⟨by simp [posW, negW], ⟨((jz, bz), false), by simp [posW, negW], hz bz rfl⟩, by simp [posW, negW]⟩
  · refine ⟨by simp [posW, negW], ⟨((j, b), true), by simp [posW, negW], ?_⟩, by simp [posW, negW]⟩
    by_contra h1
    exact h (hs.fixed (j, b) h1)
  · refine ⟨?_, ⟨((jz, bz), false), by simp [posW, negW], hz bz rfl⟩, by simp [posW, negW]⟩
    simp only [posW, negW, Option.elim_some, List.cons_append, List.nil_append, FreeGroup.isReduced_cons_cons,
      FreeGroup.IsReduced.singleton, and_true]
    intro h1
    exfalso
    refine h ?_
    change D.move (j, b) ((D.move (jz, bz)).symm 0) = 0
    rw [h1]
    exact IsometryEquiv.apply_symm_apply _ _

/-- Two labels of a row do not take two of these centers to the same point other than the center. -/
theorem fill_single (hn : 3 ≤ n) {i i' z z' : FourLabel a} (hz : FillLabel z) (hz' : FillLabel z') (hrow : i.1 = i'.1) (hne : i ≠ i')
    (h : D.lmove i (fillCenter D z) = D.lmove i' (fillCenter D z')) : D.lmove i (fillCenter D z) = 0 := by
  by_contra h0
  obtain ⟨r1, t1, l1⟩ := word_of_ne hs hz h0
  obtain ⟨r2, t2, l2⟩ := word_of_ne hs hz' (h ▸ h0)
  have h1 := hs.first _ _ r1 r2 (by omega) (by omega) t1 t2 (by
    rw [lift_posW, lift_posW, ← fillCenter_eq, ← fillCenter_eq]
    exact h)
  obtain ⟨j, _ | b⟩ := i <;> obtain ⟨j', _ | b'⟩ := i' <;> obtain ⟨jz, _ | bz⟩ := z <;> obtain ⟨jz', _ | bz'⟩ := z' <;>
    simp_all [posW, negW]

theorem fill_apart (hn : 3 ≤ n) {i i' j j' z z' : FourLabel a} (hz : FillLabel z) (hz' : FillLabel z') (hrow : i.1 = j.1)
    (hrow' : i'.1 = j'.1) (hne : j ≠ j') (h0 : D.lmove i (fillCenter D z) ≠ 0) (h0' : D.lmove i' (fillCenter D z') ≠ 0)
    (h : (D.lmove j).symm (D.lmove i (fillCenter D z)) = (D.lmove j').symm (D.lmove i' (fillCenter D z'))) : i = j ∨ i' = j' := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hij, hij'⟩ := hcon
  have key : ∀ {i j z : FourLabel a}, FillLabel z → i.1 = j.1 → i ≠ j → D.lmove i (fillCenter D z) ≠ 0 →
      FreeGroup.IsReduced (negW j ++ (posW i ++ negW z)) ∧ (∃ x ∈ negW j ++ (posW i ++ negW z), shifted x.1 = true) ∧
        (negW j ++ (posW i ++ negW z)).length ≤ 3 := by
    intro i j z hz hrow hij h0
    obtain ⟨r1, ⟨x, hx, t1⟩, l1⟩ := word_of_ne hs hz h0
    refine ⟨?_, ⟨x, List.mem_append_right _ hx, t1⟩, ?_⟩
    · obtain ⟨j', _ | b'⟩ := j
      · exact r1
      · obtain ⟨j, _ | b⟩ := i
        · obtain ⟨jz, _ | bz⟩ := z
          · exact FreeGroup.IsReduced.singleton
          · exact FreeGroup.isReduced_cons_cons.2 ⟨fun _ => rfl, r1⟩
        · refine FreeGroup.isReduced_cons_cons.2 ⟨fun h1 => absurd ?_ hij, r1⟩
          obtain ⟨h2, h3⟩ := Prod.mk.inj h1
          exact Prod.ext h2.symm (congrArg some h3.symm)
    · obtain ⟨j', _ | b'⟩ := j
      · exact l1.trans (by norm_num)
      · rw [List.length_append]
        simp only [negW, Option.elim_some, List.length_singleton] at l1 ⊢
        omega
  obtain ⟨r1, t1, l1⟩ := key hz hrow hij h0
  obtain ⟨r2, t2, l2⟩ := key hz' hrow' hij' h0'
  have h1 := hs.first _ _ r1 r2 (by omega) (by omega) t1 t2 (by
    rw [lift_negW, lift_negW, lift_posW, lift_posW, ← fillCenter_eq, ← fillCenter_eq]
    exact h)
  have hsome : ∀ {i j : FourLabel a}, i.1 = j.1 → i ≠ j → j.2 = none → ∃ b, i = (j.1, some b) := by
    rintro ⟨k, _ | b⟩ ⟨k', _ | e⟩ h1 h2 h3
    · exact absurd (Prod.ext h1 rfl) h2
    · cases h3
    · exact ⟨b, Prod.ext h1 rfl⟩
    · cases h3
  obtain ⟨k, _ | e⟩ := j <;> obtain ⟨k', _ | e'⟩ := j'
  · obtain ⟨b, rfl⟩ := hsome hrow hij rfl
    obtain ⟨b', rfl⟩ := hsome hrow' hij' rfl
    have h2 : (((k, b), true) : FourLetter a × Bool) = ((k', b'), true) := Option.some.inj h1
    exact hne (Prod.ext (congrArg (fun q : FourLetter a × Bool => q.1.1) h2) rfl)
  · obtain ⟨b, rfl⟩ := hsome hrow hij rfl
    have h2 : (((k, b), true) : FourLetter a × Bool) = ((k', e'), false) := Option.some.inj h1
    exact absurd (congrArg Prod.snd h2) (by simp)
  · obtain ⟨b', rfl⟩ := hsome hrow' hij' rfl
    have h2 : (((k, e), false) : FourLetter a × Bool) = ((k', b'), true) := Option.some.inj h1
    exact absurd (congrArg Prod.snd h2) (by simp)
  · have h2 : (((k, e), false) : FourLetter a × Bool) = ((k', e'), false) := Option.some.inj h1
    exact hne (Prod.ext (congrArg (fun q : FourLetter a × Bool => q.1.1) h2)
      (congrArg (fun q : FourLetter a × Bool => some q.1.2) h2))

omit hs in
theorem reduced_cons {x y : FourLetter a × Bool} {L : List (FourLetter a × Bool)} (h : x.1 ≠ y.1 ∨ x.2 = y.2)
    (hL : FreeGroup.IsReduced (y :: L)) : FreeGroup.IsReduced (x :: y :: L) :=
  FreeGroup.isReduced_cons_cons.2 ⟨fun h1 => h.resolve_left (not_not.2 h1), hL⟩

omit hs in
theorem letter_ne {k l : FourRow a} {b e : Bool} (h : ((k, some b) : FourLabel a) ≠ (l, some e)) : ((k, b) : FourLetter a) ≠ (l, e) :=
  fun h1 => h (congrArg (fun q : FourLetter a => (q.1, some q.2)) h1)

omit hs in
theorem reduced_two {i i' : FourLabel a} (hrow : i.1 = i'.1) (hne : i ≠ i') : FreeGroup.IsReduced (negW i' ++ (posW i ++ [])) ∧
    negW i' ++ (posW i ++ []) ≠ [] ∧ (negW i' ++ (posW i ++ [])).length ≤ 4 := by
  obtain ⟨j, _ | b⟩ := i <;> obtain ⟨j', _ | b'⟩ := i' <;> obtain rfl : j = j' := hrow
  · exact absurd rfl hne
  · simp [posW, negW]
  · simp [posW, negW]
  · refine ⟨FreeGroup.isReduced_cons_cons.2 ⟨fun h1 => absurd ?_ hne, FreeGroup.IsReduced.singleton⟩, by simp [posW, negW],
      by simp [posW, negW]⟩
    rw [(Prod.mk.inj h1).2]

omit hs in
theorem reduced_four {i i' j j' : FourLabel a} (hrow : i.1 = j.1) (hrow' : i'.1 = j'.1) (hij : i ≠ j) (hij' : i' ≠ j') (hne : j ≠ j') :
    FreeGroup.IsReduced (negW i' ++ (posW j' ++ (negW j ++ (posW i ++ [])))) ∧ negW i' ++ (posW j' ++ (negW j ++ (posW i ++ []))) ≠ [] ∧
      (negW i' ++ (posW j' ++ (negW j ++ (posW i ++ [])))).length ≤ 4 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, o⟩ := i
    obtain ⟨k', o'⟩ := i'
    obtain ⟨l, _ | e⟩ := j <;> obtain ⟨l', _ | e'⟩ := j' <;> obtain rfl : k = l := hrow <;> obtain rfl : k' = l' := hrow'
    · obtain _ | b := o
      · exact absurd rfl hij
      obtain _ | b' := o'
      · exact absurd rfl hij'
      exact reduced_cons (Or.inl fun h => hne (congrArg (fun q : FourLetter a => ((q.1, none) : FourLabel a)) h).symm)
        FreeGroup.IsReduced.singleton
    · obtain _ | b := o
      · exact absurd rfl hij
      have h1 : FreeGroup.IsReduced [(((k', e'), true) : FourLetter a × Bool), ((k, b), true)] :=
        reduced_cons (Or.inr rfl) FreeGroup.IsReduced.singleton
      obtain _ | b' := o'
      · exact h1
      · exact reduced_cons (Or.inl (letter_ne hij')) h1
    · obtain _ | b' := o'
      · exact absurd rfl hij'
      obtain _ | b := o
      · exact reduced_cons (Or.inr rfl) FreeGroup.IsReduced.singleton
      · exact reduced_cons (Or.inr rfl) (reduced_cons (Or.inl (letter_ne hij).symm) FreeGroup.IsReduced.singleton)
    · have h1 : FreeGroup.IsReduced ((((k, e), false) : FourLetter a × Bool) :: (posW (k, o) ++ [])) := by
        obtain _ | b := o
        · exact FreeGroup.IsReduced.singleton
        · exact reduced_cons (Or.inl (letter_ne hij).symm) FreeGroup.IsReduced.singleton
      have h2 : FreeGroup.IsReduced ((((k', e'), true) : FourLetter a × Bool) :: ((k, e), false) :: (posW (k, o) ++ [])) :=
        reduced_cons (Or.inl (letter_ne hne).symm) h1
      obtain _ | b' := o'
      · exact h2
      · exact reduced_cons (Or.inl (letter_ne hij')) h2
  · obtain ⟨k, _ | b⟩ := i <;> obtain ⟨l, _ | e⟩ := j
    · exact absurd (Prod.ext hrow rfl) hij
    · simp [posW, negW]
    · simp [posW, negW]
    · simp [posW, negW]
  · obtain ⟨k, _ | b⟩ := i <;> obtain ⟨k', _ | b'⟩ := i' <;> obtain ⟨l, _ | e⟩ := j <;> obtain ⟨l', _ | e'⟩ := j' <;> simp [posW, negW]

end Labels

section Choice

/-- An isometry other than the identity moves the points of a dense open set. -/
theorem dense_moved {f : 𝔽 ≃ᵢ 𝔽} (hf : f ≠ 1) : IsOpen {y | f y ≠ y} ∧ Dense {y | f y ≠ y} := by
  have h1 : IsClosed {y | f y = y} := isClosed_eq f.continuous continuous_id
  refine ⟨h1.isOpen_compl, ?_⟩
  change Dense {y | f y = y}ᶜ
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra h2
  have h3 := (isOpen_interior (s := {y | f y = y})).affineSpan_eq_top (Set.nonempty_iff_ne_empty.2 h2)
  have h4 : (f.toRealAffineIsometryEquiv.toAffineEquiv : 𝔽 →ᵃ[ℝ] 𝔽) = AffineMap.id ℝ 𝔽 := AffineMap.ext_on h3 fun y hy =>
    interior_subset hy
  exact hf (IsometryEquiv.ext fun y => congrArg (fun g : 𝔽 →ᵃ[ℝ] 𝔽 => g y) h4)

theorem exists_rat_avoid {ι : Type*} {F : Set ι} (hF : F.Finite) {A : ι → Set 𝔽} (h : ∀ i ∈ F, IsOpen (A i) ∧ Dense (A i)) {ε : ℝ}
    (hε : 0 < ε) : ∃ y ∈ ratPoints (Fin 4), ‖y‖ < ε ∧ ∀ i ∈ F, y ∈ A i := by
  have h1 : Dense (⋂ i ∈ F, A i) := dense_biInter_of_isOpen (fun i hi => (h i hi).1) hF.countable fun i hi => (h i hi).2
  have h2 : IsOpen (⋂ i ∈ F, A i) := hF.isOpen_biInter fun i hi => (h i hi).1
  obtain ⟨z, hz, hz'⟩ := h1.inter_open_nonempty (ball 0 ε) isOpen_ball ⟨0, mem_ball_self hε⟩
  obtain ⟨y, ⟨hy, hy'⟩, hyq⟩ := exists_ratPoint (isOpen_ball.inter h2) ⟨z, hz, hz'⟩
  exact ⟨y, hyq, mem_ball_zero_iff.1 hy, fun i hi => Set.mem_iInter₂.1 hy' i hi⟩

variable {a : ℕ}

/-- **Generic centers.** Short words take them to different points. -/
theorem exists_generic (D : FourData a) {base : Set 𝔽} (hb : base.Finite) {ε : ℝ} (hε : 0 < ε) : ∃ x : ℕ → 𝔽,
    (∀ k, x k ∈ ratPoints (Fin 4) ∧ ‖x k‖ < ε ∧ ∀ W : List (FourLetter a × Bool), W.length ≤ 4 →
      (FreeGroup.lift D.move (FreeGroup.mk W) (x k) = x k → FreeGroup.lift D.move (FreeGroup.mk W) = 1) ∧
        ∀ c ∈ base, FreeGroup.lift D.move (FreeGroup.mk W) (x k) ≠ c ∧ FreeGroup.lift D.move (FreeGroup.mk W) c ≠ x k) ∧
      ∀ k k', k ≠ k' → ∀ W : List (FourLetter a × Bool), W.length ≤ 4 → FreeGroup.lift D.move (FreeGroup.mk W) (x k) ≠ x k' := by
  let mot : List (FourLetter a × Bool) → 𝔽 ≃ᵢ 𝔽 := fun W => FreeGroup.lift D.move (FreeGroup.mk W)
  have key : ∀ C : Set 𝔽, C.Finite → ∃ y ∈ ratPoints (Fin 4), ‖y‖ < ε ∧ ∀ W : List (FourLetter a × Bool), W.length ≤ 4 →
      (mot W y = y → mot W = 1) ∧ ∀ c ∈ C, mot W y ≠ c ∧ mot W c ≠ y := by
    intro C hC
    have hA : ∀ W ∈ {W : List (FourLetter a × Bool) | W.length ≤ 4}, IsOpen ({y | mot W y = y → mot W = 1} ∩ (mot W ⁻¹' C ∪ mot W '' C)ᶜ) ∧
        Dense ({y | mot W y = y → mot W = 1} ∩ (mot W ⁻¹' C ∪ mot W '' C)ᶜ) := by
      intro W _
      have h1 : IsOpen {y | mot W y = y → mot W = 1} ∧ Dense {y | mot W y = y → mot W = 1} := by
        by_cases h2 : mot W = 1
        · have h3 : {y | mot W y = y → mot W = 1} = Set.univ := Set.eq_univ_of_forall fun _ _ => h2
          rw [h3]
          exact ⟨isOpen_univ, dense_univ⟩
        · have h3 : {y | mot W y = y → mot W = 1} = {y | mot W y ≠ y} := by
            ext y
            exact ⟨fun h4 h5 => h2 (h4 h5), fun h4 h5 => absurd h5 h4⟩
          rw [h3]
          exact dense_moved h2
      have h3 : (mot W ⁻¹' C ∪ mot W '' C).Finite := (hC.preimage (mot W).injective.injOn).union (hC.image _)
      exact ⟨h1.1.inter h3.isClosed.isOpen_compl, h1.2.inter_of_isOpen_left (h3.countable.dense_compl ℝ) h1.1⟩
    obtain ⟨y, hy, hy', h⟩ := exists_rat_avoid (List.finite_length_le (FourLetter a × Bool) 4) hA hε
    refine ⟨y, hy, hy', fun W hW => ⟨(h W hW).1, fun c hc => ⟨fun e => (h W hW).2 (Or.inl ?_), fun e => (h W hW).2 (Or.inr ⟨c, hc, e⟩)⟩⟩⟩
    rw [Set.mem_preimage, e]
    exact hc
  obtain ⟨x, hx, hx'⟩ := exists_seq_of_forall_finset_exists
    (fun y : 𝔽 => y ∈ ratPoints (Fin 4) ∧ ‖y‖ < ε ∧ ∀ W : List (FourLetter a × Bool), W.length ≤ 4 →
      (mot W y = y → mot W = 1) ∧ ∀ c ∈ base, mot W y ≠ c ∧ mot W c ≠ y)
    (fun x y => ∀ W : List (FourLetter a × Bool), W.length ≤ 4 → mot W y ≠ x ∧ mot W x ≠ y) (fun s _ => by
      obtain ⟨y, h1, h2, h3⟩ := key (base ∪ s) (hb.union s.finite_toSet)
      exact ⟨y, ⟨h1, h2, fun W hW => ⟨(h3 W hW).1, fun c hc => (h3 W hW).2 c (Or.inl hc)⟩⟩, fun c hc W hW => (h3 W hW).2 c (Or.inr hc)⟩)
  refine ⟨x, hx, fun k k' hk W hW => ?_⟩
  rcases lt_or_gt_of_ne hk with h | h
  · exact (hx' k k' h W hW).2
  · exact (hx' k' k h W hW).1

end Choice

section Centers

variable {k : ℕ}

/-- The centers of the balls: the center itself in row 0, the points `x i` in the other rows of type A, and the inverse images of the
center under the motions `lS` and `lC true` in the rows B and C. -/
noncomputable def centers (D : FourData (k + 1)) (x : Fin k → 𝔽) : FourRow (k + 1) → 𝔽 :=
  Sum.elim (Fin.cons 0 x) fun b => fillCenter D (.inr b, some true)

/-- The properties of the centers. -/
structure GoodCenters (D : FourData (k + 1)) (c : FourRow (k + 1) → 𝔽) (r : ℝ) : Prop where
  rat : ∀ j, c j ∈ ratPoints (Fin 4)
  small : ∀ j, ‖c j‖ < r / 8
  zero : c (.inl 0) = 0
  inj : Function.Injective c
  single : ∀ j j' (i i' : FourLabel (k + 1)), i.1 = i'.1 → i ≠ i' → D.lmove i (c j) = D.lmove i' (c j') → D.lmove i (c j) = 0
  apart : ∀ l l' (i i' j j' : FourLabel (k + 1)), i.1 = j.1 → i'.1 = j'.1 → j ≠ j' → D.lmove i (c l) ≠ 0 → D.lmove i' (c l') ≠ 0 →
    (D.lmove j).symm (D.lmove i (c l)) = (D.lmove j').symm (D.lmove i' (c l')) → ∃ l'', (D.lmove j).symm (D.lmove i (c l)) = c l''

theorem exists_goodCenters {D : FourData (k + 1)} {M n : ℕ} (hs : Spread D.move (fun l => shifted l = true) M n) (hn : 4 ≤ n)
    (hD : ∀ l, D.move l ∈ ratMotions 4) {r : ℝ} (hr : 0 < r)
    (hη : ∀ i x, ‖D.lmove i x‖ ≤ ‖x‖ + r / 16 ∧ ‖(D.lmove i).symm x‖ ≤ ‖x‖ + r / 16) :
    ∃ x : Fin k → 𝔽, GoodCenters D (centers D x) r := by
  let cb : Option Bool → 𝔽 := fun o => o.elim 0 fun b => fillCenter D (.inr b, some true)
  obtain ⟨x, hx, hx'⟩ := exists_generic D (Set.finite_range cb) (show 0 < r / 8 by positivity)
  let y : Fin k → 𝔽 := fun i => x i
  refine ⟨y, ?_⟩
  -- each center is one of the generic points or comes from a label
  have hcase : ∀ j, (∃ i : Fin k, j = .inl i.succ) ∨ ∃ o, centers D y j = cb o ∧ ∃ z : FourLabel (k + 1), FillLabel z ∧
      centers D y j = fillCenter D z ∧ j = o.elim (.inl 0) .inr := by
    rintro (i | b)
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact Or.inr ⟨none, rfl, (.inl 0, none), fun b hb => absurd hb (by simp), rfl, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
    · refine Or.inr ⟨some b, rfl, (.inr b, some true), fun b' hb => ?_, rfl, rfl⟩
      obtain rfl : true = b' := Option.some.inj hb
      simp [shifted]
  have hgen : ∀ j j', ((∃ i : Fin k, j = .inl i.succ) ∨ ∃ i : Fin k, j' = .inl i.succ) → ∀ W : List (FourLetter (k + 1) × Bool),
      W.length ≤ 4 → FreeGroup.lift D.move (FreeGroup.mk W) (centers D y j) = centers D y j' →
        j = j' ∧ FreeGroup.lift D.move (FreeGroup.mk W) = 1 := by
    intro j j' hor W hW h
    rcases hcase j with ⟨i, rfl⟩ | ⟨o, ho, -, -, -, hj⟩ <;> rcases hcase j' with ⟨i', rfl⟩ | ⟨o', ho', -, -, -, hj'⟩
    · change FreeGroup.lift D.move (FreeGroup.mk W) (x i) = x i' at h
      by_cases h1 : i = i'
      · subst h1
        exact ⟨rfl, ((hx i).2.2 W hW).1 h⟩
      · exact absurd h (hx' i i' (fun h2 => h1 (Fin.ext h2)) W hW)
    · rw [ho'] at h
      exact absurd h (((hx i).2.2 W hW).2 _ ⟨o', rfl⟩).1
    · rw [ho] at h
      exact absurd h (((hx i').2.2 W hW).2 _ ⟨o, rfl⟩).2
    · exfalso
      have hno : ∀ (o : Option Bool) (i : Fin k), (.inl i.succ : FourRow (k + 1)) ≠ o.elim (.inl 0) .inr := by
        rintro (_ | b) i h1
        · exact Fin.succ_ne_zero i (Sum.inl.inj h1)
        · exact absurd h1 (by simp)
      rcases hor with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact hno o i (hi.symm.trans hj)
      · exact hno o' i (hi.symm.trans hj')
  have hcb : ∀ o o', cb o = cb o' → o = o' := by
    have h1 : ∀ b, fillCenter D (.inr b, some true) ≠ 0 := by
      intro b
      rw [fillCenter_eq]
      refine hs.center _ FreeGroup.IsReduced.singleton (by simpa [negW] using (by omega : 1 ≤ n)) ⟨((.inr b, true), false), by simp [negW], ?_⟩
      simp [shifted]
    rintro (_ | b) (_ | b') h
    · rfl
    · exact absurd h.symm (h1 b')
    · exact absurd h (h1 b)
    · have h2 := hs.first (negW (.inr b, some true)) (negW (.inr b', some true)) FreeGroup.IsReduced.singleton
        FreeGroup.IsReduced.singleton (by simpa [negW] using (by omega : 1 ≤ n)) (by simpa [negW] using (by omega : 1 ≤ n))
        ⟨((.inr b, true), false), by simp [negW], by simp [shifted]⟩ ⟨((.inr b', true), false), by simp [negW], by simp [shifted]⟩ (by
          rw [← fillCenter_eq, ← fillCenter_eq]
          exact h)
      have h3 : (((.inr b, true), false) : FourLetter (k + 1) × Bool) = ((.inr b', true), false) := Option.some.inj h2
      exact congrArg some (Sum.inr.inj (congrArg (fun q : FourLetter (k + 1) × Bool => q.1.1) h3))
  constructor
  · intro j
    rcases j with i | b
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact ratPoints_zero
      · exact (hx i).1
    · refine ((hD (.inr b, true)).2 _).1 ?_
      have h1 : D.move (.inr b, true) (centers D y (.inr b)) = 0 := IsometryEquiv.apply_symm_apply _ _
      rw [h1]
      exact ratPoints_zero
  · intro j
    rcases j with i | b
    · refine Fin.cases ?_ (fun i => ?_) i
      · change ‖(0 : 𝔽)‖ < r / 8
        rw [norm_zero]
        positivity
      · exact (hx i).2.1
    · have h1 := (hη (.inr b, some true) 0).2
      rw [norm_zero, zero_add] at h1
      exact lt_of_le_of_lt h1 (by linarith)
  · rfl
  · intro j j' h
    by_cases hor : (∃ i : Fin k, j = .inl i.succ) ∨ ∃ i : Fin k, j' = .inl i.succ
    · exact (hgen j j' hor [] (by simp) h).1
    · push Not at hor
      rcases hcase j with ⟨i, hi⟩ | ⟨o, ho, -, -, -, hj⟩
      · exact absurd hi (hor.1 i)
      rcases hcase j' with ⟨i, hi⟩ | ⟨o', ho', -, -, -, hj'⟩
      · exact absurd hi (hor.2 i)
      rw [hj, hj', hcb o o' (ho.symm.trans (h.trans ho'))]
  · intro j j' i i' hrow hne h
    by_cases hor : (∃ l : Fin k, j = .inl l.succ) ∨ ∃ l : Fin k, j' = .inl l.succ
    · exfalso
      obtain ⟨r1, r2, r3⟩ := reduced_two hrow hne
      refine hs.free _ r1 r2 (by omega) (hgen j j' hor _ r3 ?_).2
      rw [lift_negW, lift_posW, IsometryEquiv.symm_apply_eq]
      exact h
    · push Not at hor
      rcases hcase j with ⟨l, hl⟩ | ⟨o, -, z, hz, hcz, -⟩
      · exact absurd hl (hor.1 l)
      rcases hcase j' with ⟨l, hl⟩ | ⟨o', -, z', hz', hcz', -⟩
      · exact absurd hl (hor.2 l)
      rw [hcz, hcz'] at h
      rw [hcz]
      exact fill_single hs (by omega) hz hz' hrow hne h
  · intro l l' i i' j j' hrow hrow' hne h0 h0' h
    by_cases hij : i = j
    · exact ⟨l, by rw [hij, IsometryEquiv.symm_apply_apply]⟩
    by_cases hij' : i' = j'
    · exact ⟨l', by rw [h, hij', IsometryEquiv.symm_apply_apply]⟩
    exfalso
    by_cases hor : (∃ i : Fin k, l = .inl i.succ) ∨ ∃ i : Fin k, l' = .inl i.succ
    · obtain ⟨r1, r2, r3⟩ := reduced_four hrow hrow' hij hij' hne
      refine hs.free _ r1 r2 (by omega) (hgen l l' hor _ r3 ?_).2
      rw [lift_negW, lift_posW, lift_negW, lift_posW, IsometryEquiv.symm_apply_eq]
      change D.lmove j' ((D.lmove j).symm (D.lmove i (centers D y l))) = _
      rw [h, IsometryEquiv.apply_symm_apply]
    · push Not at hor
      rcases hcase l with ⟨i, hi⟩ | ⟨o, -, z, hz, hcz, -⟩
      · exact absurd hi (hor.1 i)
      rcases hcase l' with ⟨i, hi⟩ | ⟨o', -, z', hz', hcz', -⟩
      · exact absurd hi (hor.2 i)
      rw [hcz] at h h0
      rw [hcz'] at h h0'
      rcases fill_apart hs (by omega) hz hz' hrow hrow' hne h0 h0' h with h1 | h1
      · exact hij h1
      · exact hij' h1

/-- **The radius of the balls.** -/
theorem GoodCenters.exists_radius {D : FourData (k + 1)} {c : FourRow (k + 1) → 𝔽} {r : ℝ} (hc : GoodCenters D c r) (hr : 0 < r) :
    ∃ ρ, 0 < ρ ∧ Irrational (ρ ^ 2) ∧ D.Holes (⋃ j, ball (c j) ρ) (ball 0 ρ) r ∧
      ∀ j j' x, x ∈ ball (c j) ρ → x ∈ ball (c j') ρ → j = j' := by
  -- finitely many points
  let P : Set 𝔽 := insert 0 (Set.range c ∪ Set.range (fun q : FourLabel (k + 1) × FourRow (k + 1) => D.lmove q.1 (c q.2)) ∪
    Set.range fun q : FourLabel (k + 1) × FourLabel (k + 1) × FourRow (k + 1) => (D.lmove q.1).symm (D.lmove q.2.1 (c q.2.2)))
  have hP : P.Finite := (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).insert _
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_le (F := {p : 𝔽 × 𝔽 | p ∈ P ×ˢ P ∧ p.1 ≠ p.2}) ((hP.prod hP).subset fun p hp => hp.1)
    (fun p => dist p.1 p.2) fun p hp => dist_pos.2 hp.2
  have hsep : ∀ p ∈ P, ∀ q ∈ P, dist p q < ε → p = q := fun p hp q hq hd => by
    by_contra h1
    exact absurd (h (p, q) ⟨⟨hp, hq⟩, h1⟩) (not_le.2 hd)
  obtain ⟨ρ, hρ, hρ', hirr⟩ := exists_irrational_sq (show 0 < min (ε / 2) (r / 8) by positivity)
  have h1 : 2 * ρ < ε := by linarith [min_le_left (ε / 2) (r / 8)]
  have h2 : ρ < r / 8 := by linarith [min_le_right (ε / 2) (r / 8)]
  have m0 : (0 : 𝔽) ∈ P := Set.mem_insert _ _
  have m1 : ∀ j, c j ∈ P := fun j => Set.mem_insert_of_mem _ (Or.inl (Or.inl ⟨j, rfl⟩))
  have m2 : ∀ i j, D.lmove i (c j) ∈ P := fun i j => Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨(i, j), rfl⟩))
  have m3 : ∀ i i' j, (D.lmove i).symm (D.lmove i' (c j)) ∈ P := fun i i' j => Set.mem_insert_of_mem _ (Or.inr ⟨(i, i', j), rfl⟩)
  have hclose : ∀ {p q x : 𝔽}, p ∈ P → q ∈ P → dist x p < ρ → dist x q < ρ → p = q := fun {p q x} hp hq h3 h4 =>
    hsep p hp q hq (by
      have h5 := dist_triangle_left p q x
      linarith)
  have hmove : ∀ (i : FourLabel (k + 1)) (y : 𝔽) (j), (D.lmove i).symm y ∈ ball (c j) ρ → dist y (D.lmove i (c j)) < ρ := by
    intro i y j h3
    rw [mem_ball, ← (D.lmove i).dist_eq, IsometryEquiv.apply_symm_apply] at h3
    exact h3
  refine ⟨ρ, hρ, hirr, ⟨?_, ?_, ?_, ?_, ?_⟩, fun j j' x hx hx' => hc.inj (hclose (m1 j) (m1 j') hx hx')⟩
  · intro x hx
    refine Set.mem_iUnion.2 ⟨.inl 0, ?_⟩
    rw [hc.zero]
    exact hx
  · refine Set.mem_iUnion.2 ⟨.inl 0, ?_⟩
    rw [hc.zero]
    exact mem_ball_self hρ
  · intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    have h3 := hc.small j
    have h4 : ‖x - c j‖ < ρ := mem_ball_iff_norm.1 hj
    have h5 := norm_le_norm_add_norm_sub' x (c j)
    linarith
  · intro i i' hrow hne y hy hy'
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
    obtain ⟨j', hj'⟩ := Set.mem_iUnion.1 hy'
    have h3 := hc.single j j' i i' hrow hne (hclose (m2 i j) (m2 i' j') (hmove i y j hj) (hmove i' y j' hj'))
    have h4 := hmove i y j hj
    rwa [h3] at h4
  · intro i i' j j' hrow hrow' hne y y' hy0 hy0' hy hy' h
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hy
    obtain ⟨l', hl'⟩ := Set.mem_iUnion.1 hy'
    have h3 := hmove i y l hl
    have h4 := hmove i' y' l' hl'
    have h5 : dist ((D.lmove j).symm y) ((D.lmove j).symm (D.lmove i (c l))) < ρ := by rwa [(D.lmove j).symm.dist_eq]
    have h6 : dist ((D.lmove j).symm y) ((D.lmove j').symm (D.lmove i' (c l'))) < ρ := by rwa [h, (D.lmove j').symm.dist_eq]
    obtain ⟨l'', hl''⟩ := hc.apart l l' i i' j j' hrow hrow' hne (fun h7 => hy0 (by rwa [h7] at h3)) (fun h7 => hy0' (by rwa [h7] at h4))
      (hclose (m3 j i l) (m3 j' i' l') h5 h6)
    rw [hl''] at h5
    exact Set.mem_iUnion.2 ⟨l'', h5⟩

end Centers

end Paper4
