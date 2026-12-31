import Paper4.FourMarks
import Paper4.RowChoices

/-!
# Paper 4: the conditions of Lemma 9 in dimension four (Section 9.8)

Small balls are removed near the center from the sources and from the targets. A target near the center loses at most one of its
three labels, and two such targets have no common source. So the walks of forced choices near the sphere stay as they were, and
those near the center have at most one step.
-/

namespace Paper4

open scoped Classical

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

variable {a : ℕ}

/-- The labels in dimension four. -/
abbrev FourLabel (a : ℕ) := OptLabel (FourRow a)

namespace FourData

variable (D : FourData a)

/-- The motion of a label. -/
noncomputable def lmove (i : FourLabel a) : 𝔽 ≃ᵢ 𝔽 := i.2.elim (IsometryEquiv.refl 𝔽) fun b => D.move (i.1, b)

/-- What the construction needs from the data near the sphere. -/
structure Good (S : Set 𝔽) (G : Set (FreeGroup (FourLetter a))) : Prop where
  sep : D.Separated S
  words : ∀ y, D.Marked S y → ∀ g ∈ G, ∀ g' ∈ G, FreeGroup.lift D.move g y = FreeGroup.lift D.move g' y → g = g'
  marks : ∀ y, D.Marked S y → ∀ w : Fin 4 → FreeGroup (FourLetter a),
    (∀ i, w i ∈ G ∧ D.Marked S (FreeGroup.lift D.move (w i) y)) → ¬Function.Injective w

/-- The holes near the center: `Hs` is removed from the sources and `Ht` from the targets of every row. -/
structure Holes (Hs Ht : Set 𝔽) (r : ℝ) : Prop where
  sub : Ht ⊆ Hs
  zero : 0 ∈ Hs
  small : ∀ x ∈ Hs, ‖x‖ < r / 4
  single : ∀ i i' : FourLabel a, i.1 = i'.1 → i ≠ i' → ∀ y, (D.lmove i).symm y ∈ Hs → (D.lmove i').symm y ∈ Hs → y ∈ Ht
  apart : ∀ i i' j j' : FourLabel a, i.1 = j.1 → i'.1 = j'.1 → j ≠ j' → ∀ y y', y ∉ Ht → y' ∉ Ht → (D.lmove i).symm y ∈ Hs →
    (D.lmove i').symm y' ∈ Hs → (D.lmove j).symm y = (D.lmove j').symm y' → (D.lmove j).symm y ∈ Hs

end FourData

/-- A set that lies between the open and the closed ball and depends on the norm only. -/
structure IsBall (S : Set 𝔽) (r : ℝ) : Prop where
  le : ∀ x ∈ S, ‖x‖ ≤ r
  mem : ∀ x, ‖x‖ < r → x ∈ S
  norm : ∀ x y : 𝔽, ‖x‖ = ‖y‖ → x ∈ S → y ∈ S

section Labels

theorem three_labels {j : FourRow a} {x y : FourLabel a} (h : ∀ i : FourLabel a, i.1 = j → i = x ∨ i = y) : False := by
  have h1 := h (j, none) rfl
  have h2 := h (j, some false) rfl
  have h3 := h (j, some true) rfl
  have n12 : ((j, none) : FourLabel a) ≠ (j, some false) := by simp
  have n13 : ((j, none) : FourLabel a) ≠ (j, some true) := by simp
  have n23 : ((j, some false) : FourLabel a) ≠ (j, some true) := by simp
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact n12 (h1.trans h2.symm)
  · exact n12 (h1.trans h2.symm)
  · exact n13 (h1.trans h3.symm)
  · exact n23 (h2.trans h3.symm)
  · exact n23 (h2.trans h3.symm)
  · exact n13 (h1.trans h3.symm)
  · exact n12 (h1.trans h2.symm)
  · exact n12 (h1.trans h2.symm)

/-- The kind of a step. -/
def kindOf (x y : FourLabel a) : Kind :=
  match x.1, x.2, y.2 with
  | .inr false, none, _ => .down
  | .inr false, some _, _ => .up
  | .inr true, none, some c => .fwd c
  | .inr true, some c, _ => .bwd c
  | _, _, _ => .up

end Labels

variable {Γ Z : Type*} [Group Γ] [MulAction Γ Z] {D : FourData a} {π : Z → 𝔽} {s : FourLabel a → Γ} {S Hs Ht : Set 𝔽} {r : ℝ}

/-- The labels act on `Z` as the motions of the data act on the space. -/
structure CarriesFour (D : FourData a) (π : Z → 𝔽) (s : FourLabel a → Γ) : Prop where
  inj : Function.Injective π
  idl : ∀ j, s (j, none) = 1
  move : ∀ i x, π (s i • x) = D.lmove i (π x)

namespace CarriesFour

theorem back (h : CarriesFour D π s) (i : FourLabel a) (y : Z) : π ((s i)⁻¹ • y) = (D.lmove i).symm (π y) := by
  rw [IsometryEquiv.eq_symm_apply, ← h.move, smul_inv_smul]

theorem word (h : CarriesFour D π s) (g : FreeGroup (FourLabel a)) :
    ∀ x, π (FreeGroup.lift s g • x) = FreeGroup.lift D.move (toLetters g) (π x) := by
  have key : ∀ (i : FourLabel a) (x : Z), π (s i • x) = FreeGroup.lift D.move (letterOf i) (π x) := by
    rintro ⟨j, _ | b⟩ x
    · rw [h.move]
      simp only [letterOf, FourData.lmove, Option.elim_none, map_one]
      rfl
    · rw [h.move]
      simp [letterOf, FourData.lmove]
  induction g using FreeGroup.induction_on with
  | one =>
    intro x
    simp
  | of i =>
    intro x
    simpa [toLetters] using key i x
  | inv_of i _ =>
    intro x
    have h1 := key i ((s i)⁻¹ • x)
    rw [smul_inv_smul] at h1
    simp only [map_inv, FreeGroup.lift_apply_of, toLetters]
    rw [h1]
    exact ((FreeGroup.lift D.move (letterOf i)).symm_apply_apply _).symm
  | mul v w hv hw =>
    intro x
    rw [map_mul, mul_smul, hv, hw, map_mul, map_mul]
    rfl

end CarriesFour

section Steps

variable (hc : CarriesFour D π s) (hS : IsBall S r) (hr : 0 < r) (hH : D.Holes Hs Ht r)
  (hη : ∀ i x, ‖D.lmove i x‖ ≤ ‖x‖ + r / 16 ∧ ‖(D.lmove i).symm x‖ ≤ ‖x‖ + r / 16)

/-- The target has a source in a hole. -/
def FourData.New (D : FourData a) (Hs : Set 𝔽) (j : FourRow a) (y : 𝔽) : Prop := ∃ i : FourLabel a, i.1 = j ∧ (D.lmove i).symm y ∈ Hs

include hH hη in
theorem new_norm {j : FourRow a} {y : 𝔽} (h : D.New Hs j y) : ‖y‖ < 5 * r / 16 := by
  obtain ⟨i, -, h1⟩ := h
  have h2 := (hη i ((D.lmove i).symm y)).1
  rw [IsometryEquiv.apply_symm_apply] at h2
  have h3 := hH.small _ h1
  linarith

include hH hη in
/-- Every source of a target that lost a label to a hole is near the center. -/
theorem new_source_norm {j : FourRow a} {y : 𝔽} (h : D.New Hs j y) (i : FourLabel a) :
    ‖(D.lmove i).symm y‖ < 3 * r / 8 := by
  linarith [new_norm hH hη h, (hη i y).2]

include hS hη in
/-- Missing the ball forces the target and all of its sources near the sphere. -/
theorem sphere_norm {i : FourLabel a} {y : 𝔽} (h : (D.lmove i).symm y ∉ S) :
    15 * r / 16 ≤ ‖y‖ ∧ ∀ j, 7 * r / 8 ≤ ‖(D.lmove j).symm y‖ := by
  have h1 : r ≤ ‖(D.lmove i).symm y‖ := not_lt.1 fun h2 => h (hS.mem _ h2)
  have h2 : 15 * r / 16 ≤ ‖y‖ := by linarith [(hη i y).2]
  refine ⟨h2, fun j => ?_⟩
  have h3 := (hη j ((D.lmove j).symm y)).1
  rw [IsometryEquiv.apply_symm_apply] at h3
  linarith

variable {x x' : Z} {l l' : FourLabel a}

include hc in
/-- The sources of the target of a step. -/
theorem step_sources (h : ChoiceStep (π ⁻¹' (S \ Hs)) (fun _ : FourRow a => π ⁻¹' (S \ Ht)) Prod.fst s l l' x x') :
    (D.lmove l).symm (D.lmove l (π x)) = π x ∧ (D.lmove l').symm (D.lmove l (π x)) = π x' ∧
      ∀ i : FourLabel a, i.1 = l.1 → (D.lmove i).symm (D.lmove l (π x)) ∈ S → (D.lmove i).symm (D.lmove l (π x)) ∉ Hs → i = l ∨ i = l' := by
  refine ⟨IsometryEquiv.symm_apply_apply _ _, ?_, fun i hi h1 h2 => h.only i hi ?_⟩
  · rw [IsometryEquiv.symm_apply_eq, ← hc.move, ← hc.move, h.eq]
  · change π ((s i)⁻¹ • s l • x) ∈ S \ Hs
    rw [hc.back, hc.move]
    exact ⟨h1, h2⟩

include hc hS hη in
/-- An old step misses a source because of the sphere. -/
theorem old_source_norm (h : ChoiceStep (π ⁻¹' (S \ Hs)) (fun _ : FourRow a => π ⁻¹' (S \ Ht)) Prod.fst s l l' x x')
    (hold : ¬D.New Hs l.1 (D.lmove l (π x))) (j : FourLabel a) :
    7 * r / 8 ≤ ‖(D.lmove j).symm (D.lmove l (π x))‖ := by
  by_contra hcon
  refine three_labels (j := l.1) (x := l) (y := l') fun i hi => ?_
  refine (step_sources hc h).2.2 i hi ?_ fun h1 => hold ⟨i, hi, h1⟩
  exact by_contra fun h1 => hcon ((sphere_norm hS hη h1).2 j)

include hc hS in
/-- **A step whose sources avoid the holes** is a step near the sphere. -/
theorem old_step (h : ChoiceStep (π ⁻¹' (S \ Hs)) (fun _ : FourRow a => π ⁻¹' (S \ Ht)) Prod.fst s l l' x x')
    (hold : ¬D.New Hs l.1 (D.lmove l (π x))) :
    (l = (.inr false, none) ∧ l' = (.inr false, some false) ∧ D.StepAt S .down (π x) (π x')) ∨
      (l = (.inr false, some false) ∧ l' = (.inr false, none) ∧ D.StepAt S .up (π x) (π x')) ∨
      (∃ c, l = (.inr true, none) ∧ l' = (.inr true, some c) ∧ D.StepAt S (.fwd c) (π x) (π x')) ∨
      ∃ c, l = (.inr true, some c) ∧ l' = (.inr true, none) ∧ D.StepAt S (.bwd c) (π x) (π x') := by
  obtain ⟨h1, h2, h3⟩ := step_sources hc h
  set y := D.lmove l (π x) with hy
  have hyS : y ∈ S := by
    have h4 := h.target
    change π (s l • x) ∈ S \ Ht at h4
    rw [hc.move] at h4
    exact h4.1
  have hxS : π x ∈ S := h.mem.1
  have hxS' : π x' ∈ S := h.mem'.1
  have havail : ∀ i : FourLabel a, i.1 = l.1 → (D.lmove i).symm y ∈ S → i = l ∨ i = l' := fun i hi h4 =>
    h3 i hi h4 fun h5 => hold ⟨i, hi, h5⟩
  have hnone := havail (l.1, none) rfl hyS
  -- central rotations keep the norm
  have hcen : ∀ (j : FourRow a) (b : Bool), D.shift (j, b) = 0 → (D.lmove (j, some b)).symm y ∈ S := by
    intro j b h4
    refine hS.norm y _ ?_ hyS
    have h5 : D.lmove (j, some b) ((D.lmove (j, some b)).symm y) = y := IsometryEquiv.apply_symm_apply _ _
    have h6 : ∀ z, D.lmove (j, some b) z = D.L (j, b) z := fun z => by
      change D.move (j, b) z = _
      rw [FourData.move_apply, h4, add_zero]
    rw [h6] at h5
    conv_lhs => rw [← h5]
    exact LinearIsometryEquiv.norm_map _ _
  obtain ⟨j, o⟩ := l
  obtain ⟨j', o'⟩ := l'
  obtain rfl : j' = j := h.row_eq
  rcases j' with i | _ | _
  · -- the rows of type A keep all labels
    exfalso
    refine three_labels (a := a) (j := .inl i) (x := (.inl i, o)) (y := (.inl i, o')) fun k hk => ?_
    obtain ⟨k1, _ | b⟩ := k
    · obtain rfl : k1 = .inl i := hk
      exact hnone
    · obtain rfl : k1 = .inl i := hk
      exact havail _ rfl (hcen _ b rfl)
  · -- the row of type B
    have hR := havail (.inr false, some false) rfl (hcen _ false rfl)
    have hs : ∀ w, D.move lS w = y → w ∉ S := by
      intro w hw hwS
      have h4 : (D.lmove (.inr false, some true)).symm y = w := by
        rw [IsometryEquiv.symm_apply_eq]
        exact hw.symm
      refine three_labels (a := a) (j := .inr false) (x := (.inr false, o)) (y := (.inr false, o')) fun k hk => ?_
      obtain ⟨k1, _ | _ | _⟩ := k
      · obtain rfl : k1 = .inr false := hk
        exact hnone
      · obtain rfl : k1 = .inr false := hk
        exact hR
      · obtain rfl : k1 = .inr false := hk
        exact havail _ rfl (by rw [h4]; exact hwS)
    rcases hnone with h4 | h4
    · obtain rfl : none = o := (Prod.mk.inj h4).2
      obtain rfl : some false = o' := by
        rcases hR with h5 | h5
        · exact absurd (Prod.mk.inj h5).2 (by simp)
        · exact (Prod.mk.inj h5).2
      have h5 : y = π x := hy
      refine Or.inl ⟨rfl, rfl, ?_, h5 ▸ hyS, fun w hw => hs w (hw.trans h5.symm)⟩
      have h6 : D.lmove (.inr false, some false) (π x') = y := by rw [← h2, IsometryEquiv.apply_symm_apply]
      rw [← h5, ← h6]
      exact (add_zero _).symm
    · obtain rfl : none = o' := (Prod.mk.inj h4).2
      obtain rfl : some false = o := by
        rcases hR with h5 | h5
        · exact (Prod.mk.inj h5).2
        · exact absurd (Prod.mk.inj h5).2 (by simp)
      have h5 : y = π x' := h2
      refine Or.inr (Or.inl ⟨rfl, rfl, ?_, h5 ▸ hyS, fun w hw => hs w (hw.trans h5.symm)⟩)
      rw [← h5, hy]
      exact (add_zero _).symm
  · -- the row of type C
    have hs : ∀ c, o = some c ∨ o' = some c → ∀ w, D.move (lC !c) w = y → w ∉ S := by
      intro c hoc w hw hwS
      have h4 : (D.lmove (.inr true, some !c)).symm y = w := by
        rw [IsometryEquiv.symm_apply_eq]
        exact hw.symm
      have h5 := havail (.inr true, some !c) rfl (by rw [h4]; exact hwS)
      rcases hnone with h6 | h6
      · obtain rfl : none = o := (Prod.mk.inj h6).2
        obtain rfl : o' = some c := hoc.resolve_left (by simp)
        rcases h5 with h5 | h5
        · exact absurd (Prod.mk.inj h5).2 (by simp)
        · exact absurd (Prod.mk.inj h5).2 (by simp)
      · obtain rfl : none = o' := (Prod.mk.inj h6).2
        obtain rfl : o = some c := hoc.resolve_right (by simp)
        rcases h5 with h5 | h5
        · exact absurd (Prod.mk.inj h5).2 (by simp)
        · exact absurd (Prod.mk.inj h5).2 (by simp)
    rcases hnone with h4 | h4
    · obtain rfl : none = o := (Prod.mk.inj h4).2
      rcases o' with _ | c
      · exact absurd rfl h.ne
      have h5 : y = π x := hy
      have h6 : D.lmove (.inr true, some c) (π x') = y := by rw [← h2, IsometryEquiv.apply_symm_apply]
      exact Or.inr (Or.inr (Or.inl ⟨c, rfl, rfl, h6.trans h5, hxS, hxS', fun w hw => hs c (Or.inr rfl) w (hw.trans h5.symm)⟩))
    · obtain rfl : none = o' := (Prod.mk.inj h4).2
      rcases o with _ | c
      · exact absurd rfl h.ne
      have h5 : y = π x' := h2
      exact Or.inr (Or.inr (Or.inr ⟨c, rfl, rfl, h5, hxS', hxS, fun w hw => hs c (Or.inl rfl) w (hw.trans h5.symm)⟩))

variable {n : ℕ} {z : ℕ → Z} {b b' : ℕ → FourLabel a}

include hc hS in
/-- A walk whose steps avoid the holes is a walk near the sphere. -/
theorem old_walk (hw : IsWalk (π ⁻¹' (S \ Hs)) (fun _ : FourRow a => π ⁻¹' (S \ Ht)) Prod.fst s n z b b') (h0 : π (z 0) ∈ S)
    (hold : ∀ k < n, ¬D.New Hs (b k).1 (D.lmove (b k) (π (z k)))) : D.Walk S n (fun k => π (z k)) fun k => kindOf (b k) (b' k) := by
  have key := fun k hk => old_step hc hS (hw.1 k hk) (hold k hk)
  constructor
  · intro i hi
    rcases i with - | i
    · exact h0
    · exact (hw.1 i hi).mem'.1
  · intro i hi
    rcases key i hi with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨c, h1, h2, h3⟩ | ⟨c, h1, h2, h3⟩ <;> rw [h1, h2] <;> exact h3
  · intro i hi
    have hne := hw.2 i hi
    rcases key i (by omega) with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨c, h1, h2, -⟩ | ⟨c, h1, h2, -⟩ <;>
      rcases key (i + 1) hi with ⟨h1', h2', -⟩ | ⟨h1', h2', -⟩ | ⟨c', h1', h2', -⟩ | ⟨c', h1', h2', -⟩ <;>
        rw [h1', h2] at hne <;> rw [h1, h2, h1', h2'] <;> simp_all [kindOf, Kind.Next]

include hc hS hr hH hη in
/-- Two consecutive steps avoid the holes. -/
theorem no_new_pair {k : ℕ} (hw : IsWalk (π ⁻¹' (S \ Hs)) (fun _ : FourRow a => π ⁻¹' (S \ Ht)) Prod.fst s n z b b') (hk : k + 1 < n) :
    ¬D.New Hs (b k).1 (D.lmove (b k) (π (z k))) ∧ ¬D.New Hs (b (k + 1)).1 (D.lmove (b (k + 1)) (π (z (k + 1)))) := by
  have s1 := hw.1 k (by omega)
  have s2 := hw.1 (k + 1) hk
  obtain ⟨-, a2, -⟩ := step_sources hc s1
  obtain ⟨b1, -, -⟩ := step_sources hc s2
  set y := D.lmove (b k) (π (z k)) with hy
  set y' := D.lmove (b (k + 1)) (π (z (k + 1))) with hy'
  have hT : y ∉ Ht := by
    have h4 := s1.target
    change π (s (b k) • z k) ∈ S \ Ht at h4
    rw [hc.move] at h4
    exact h4.2
  have hT' : y' ∉ Ht := by
    have h4 := s2.target
    change π (s (b (k + 1)) • z (k + 1)) ∈ S \ Ht at h4
    rw [hc.move] at h4
    exact h4.2
  -- both steps have a source in a hole, or none has
  have hboth : D.New Hs (b k).1 y → D.New Hs (b (k + 1)).1 y' → False := by
    rintro ⟨i, hi, h1⟩ ⟨i', hi', h1'⟩
    have h2 := hH.apart i i' (b' k) (b (k + 1)) (hi.trans s1.row_eq.symm) hi' (hw.2 k hk).symm y y' hT hT' h1 h1' (a2.trans b1.symm)
    rw [a2] at h2
    exact s1.mem'.2 h2
  constructor
  · intro h1
    by_cases h2 : D.New Hs (b (k + 1)).1 y'
    · exact hboth h1 h2
    have h3 := new_source_norm hH hη h1 (b' k)
    have h4 := old_source_norm hc hS hη s2 h2 (b (k + 1))
    rw [a2] at h3
    rw [b1] at h4
    linarith
  · intro h1
    by_cases h2 : D.New Hs (b k).1 y
    · exact hboth h2 h1
    have h3 := new_source_norm hH hη h1 (b (k + 1))
    have h4 := old_source_norm hc hS hη s1 h2 (b' k)
    rw [b1] at h3
    rw [a2] at h4
    linarith

include hc hS hr hH hη in
/-- The target of a mark. -/
theorem mark_four {q : FourRow a × Z} (hq : IsMark (π ⁻¹' (S \ Hs)) (fun _ : FourRow a => π ⁻¹' (S \ Ht)) Prod.fst s q) :
    q.1 = .inr true ∧ D.Marked S (π q.2) ∧ ∀ x ∈ srcs (π ⁻¹' (S \ Hs)) Prod.fst s q, x = q.2 := by
  obtain ⟨j, y⟩ := q
  have hyT : π y ∈ S \ Ht := hq.1
  have huniq : ∀ i i' : FourLabel a, i.1 = j → i'.1 = j → (D.lmove i).symm (π y) ∈ S → (D.lmove i).symm (π y) ∉ Hs →
      (D.lmove i').symm (π y) ∈ S → (D.lmove i').symm (π y) ∉ Hs → i = i' := by
    intro i i' hi hi' h1 h2 h3 h4
    refine hq.label_unique (i := i) (i' := i') hi ?_ hi' ?_
    · change π ((s i)⁻¹ • y) ∈ S \ Hs
      rw [hc.back]
      exact ⟨h1, h2⟩
    · change π ((s i')⁻¹ • y) ∈ S \ Hs
      rw [hc.back]
      exact ⟨h3, h4⟩
  have hold : ∀ i : FourLabel a, i.1 = j → (D.lmove i).symm (π y) ∉ Hs := by
    intro i hi h1
    have h2 : ∀ k, (D.lmove k).symm (π y) ∈ S := fun k =>
      hS.mem _ (lt_trans (new_source_norm hH hη (j := j) ⟨i, hi, h1⟩ k) (by linarith))
    -- the other two labels are available
    obtain ⟨k, k', hk, hk', hki, hki', hkk⟩ : ∃ k k' : FourLabel a, k.1 = j ∧ k'.1 = j ∧ k ≠ i ∧ k' ≠ i ∧ k ≠ k' := by
      obtain ⟨j', _ | _ | _⟩ := i
      · exact ⟨(j, some false), (j, some true), rfl, rfl, by simp, by simp, by simp⟩
      · exact ⟨(j, none), (j, some true), rfl, rfl, by simp, by simp, by simp⟩
      · exact ⟨(j, none), (j, some false), rfl, rfl, by simp, by simp, by simp⟩
    exact hkk (huniq k k' hk hk' (h2 k) (fun h3 => hyT.2 (hH.single k i (hk.trans hi.symm) hki _ h3 h1)) (h2 k')
      fun h3 => hyT.2 (hH.single k' i (hk'.trans hi.symm) hki' _ h3 h1))
  have hone : ∀ o, (D.lmove (j, some o)).symm (π y) ∉ S := fun o h1 => by
    have h2 := huniq (j, some o) (j, none) rfl rfl h1 (hold _ rfl) hyT.1 (hold (j, none) rfl)
    exact absurd (Prod.mk.inj h2).2 (by simp)
  have hcen : ∀ b : Bool, D.shift (j, b) = 0 → False := by
    intro b h4
    refine hone b (hS.norm (π y) _ ?_ hyT.1)
    have h5 : D.lmove (j, some b) ((D.lmove (j, some b)).symm (π y)) = π y := IsometryEquiv.apply_symm_apply _ _
    have h6 : ∀ z, D.lmove (j, some b) z = D.L (j, b) z := fun z => by
      change D.move (j, b) z = _
      rw [FourData.move_apply, h4, add_zero]
    rw [h6] at h5
    conv_lhs => rw [← h5]
    exact LinearIsometryEquiv.norm_map _ _
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rcases j with i | _ | _
    · exact (hcen false rfl).elim
    · exact (hcen false rfl).elim
    · rfl
  · rcases j with i | _ | _
    · exact (hcen false rfl).elim
    · exact (hcen false rfl).elim
    · refine ⟨hyT.1, fun c w hw hwS => hone c ?_⟩
      have h4 : (D.lmove (.inr true, some c)).symm (π y) = w := by
        rw [IsometryEquiv.symm_apply_eq]
        exact hw.symm
      rw [h4]
      exact hwS
  · obtain ⟨i, hi, hxS, hix⟩ := mem_srcs.1 hx
    have hxS' : π x ∈ S \ Hs := hxS
    rw [← hix, hc.back] at hxS'
    have h1 : i = (j, none) := huniq i (j, none) hi rfl hxS'.1 hxS'.2 hyT.1 (hold (j, none) rfl)
    rw [← hix, h1, hc.idl, inv_one, one_smul]

include hS hη in
theorem mark_norm {y : 𝔽} (h : D.Marked S y) : 15 * r / 16 ≤ ‖y‖ := by
  have h1 : (D.lmove (.inr true, some true)).symm y ∉ S := h.2 true _ (IsometryEquiv.apply_symm_apply (D.lmove (.inr true, some true)) y)
  exact (sphere_norm hS hη h1).1

include hc hS hr hH hη in
/-- A walk from a mark, or a walk with two steps, stays near the sphere. -/
theorem walk_four (hw : IsWalk (π ⁻¹' (S \ Hs)) (fun _ : FourRow a => π ⁻¹' (S \ Ht)) Prod.fst s n z b b') (h0 : π (z 0) ∈ S)
    (h : D.Marked S (π (z 0)) ∨ 2 ≤ n) : D.Walk S n (fun k => π (z k)) fun k => kindOf (b k) (b' k) := by
  refine old_walk hc hS hw h0 fun k hk => ?_
  by_cases h1 : k + 1 < n
  · exact (no_new_pair hc hS hr hH hη hw h1).1
  rcases k with - | k
  · rcases h with h | h
    · intro h2
      have h3 := new_source_norm hH hη h2 (b 0)
      rw [IsometryEquiv.symm_apply_apply] at h3
      have h5 := mark_norm hS hη h
      linarith
    · omega
  · exact (no_new_pair hc hS hr hH hη hw hk).2

end Steps

section Peel

variable {N : ℕ} {G : Set (FreeGroup (FourLetter a))}

/-- The number of edges for all labels except the identities, between points that do not belong to the center. -/
theorem CarriesFour.card_edges_le (hc : CarriesFour D π s)
    (hedge : ∀ (Y : Finset 𝔽) (K : Finset (𝔽 × FourLetter a)), (∀ e ∈ K, e.1 ≠ 0 ∧ e.1 ∈ Y ∧ D.move e.2 e.1 ∈ Y) →
      (4 * N + 1) * K.card ≤ (4 * N + 1 + 1) * Y.card)
    (Y : Finset Z) (K : Finset (Z × FourLabel a)) (hK : ∀ e ∈ K, π e.1 ≠ 0 ∧ e.1 ∈ Y ∧ s e.2 • e.1 ∈ Y ∧ e.2 ≠ idLabel e.2.1) :
    (4 * N + 1) * K.card ≤ (4 * N + 1 + 1) * Y.card := by
  let f : Z × FourLabel a → 𝔽 × FourLetter a := fun e => (π e.1, (e.2.1, e.2.2.getD true))
  have h1 : ∀ e ∈ K, ∃ b, e.2 = (e.2.1, some b) := by
    rintro ⟨x, j, _ | b⟩ he
    · exact absurd rfl (hK _ he).2.2.2
    · exact ⟨b, rfl⟩
  have h2 : (K.image f).card = K.card := by
    refine Finset.card_image_of_injOn ?_
    rintro ⟨x, i⟩ he ⟨x', i'⟩ he' hff
    obtain ⟨b, hb⟩ := h1 _ he
    obtain ⟨b', hb'⟩ := h1 _ he'
    obtain ⟨h3, h4⟩ := Prod.mk.inj hff
    obtain ⟨h5, h6⟩ := Prod.mk.inj h4
    dsimp only at hb hb' h3 h5 h6
    rw [hb, hb'] at h6
    refine Prod.ext (hc.inj h3) ?_
    dsimp only
    rw [hb, hb', h5]
    exact congrArg (fun o => (i'.1, some o)) h6
  have h3 := hedge (Y.image π) (K.image f) (by
    intro e he
    obtain ⟨⟨x, i⟩, he', rfl⟩ := Finset.mem_image.1 he
    obtain ⟨b, hb⟩ := h1 _ he'
    obtain ⟨h7, h4, h5, -⟩ := hK _ he'
    dsimp only at hb h4 h5 h7
    refine ⟨h7, Finset.mem_image_of_mem _ h4, ?_⟩
    · have h6 : D.move (f (x, i)).2 (f (x, i)).1 = π (s i • x) := by
        rw [hb, hc.move]
        rfl
      rw [h6]
      exact Finset.mem_image_of_mem _ h5)
  rwa [h2, Finset.card_image_of_injective _ hc.inj] at h3

/-- The conditions that the proof of Lemma 9 uses, in dimension four. -/
theorem FourData.Good.shortChoices (hg : D.Good S G) (hc : CarriesFour D π s) (hS : IsBall S r) (hr : 0 < r) (hH : D.Holes Hs Ht r)
    (hη : ∀ i x, ‖D.lmove i x‖ ≤ ‖x‖ + r / 16 ∧ ‖(D.lmove i).symm x‖ ≤ ‖x‖ + r / 16)
    (hG : ∀ g ∈ wordBall (Prod.fst : FourLabel a → FourRow a) idLabel (4 * N), toLetters g ∈ G)
    (hedge : ∀ (Y : Finset 𝔽) (K : Finset (𝔽 × FourLetter a)), (∀ e ∈ K, e.1 ≠ 0 ∧ e.1 ∈ Y ∧ D.move e.2 e.1 ∈ Y) →
      (4 * N + 1) * K.card ≤ (4 * N + 1 + 1) * Y.card) :
    ShortChoices (π ⁻¹' (S \ Hs)) (fun _ : FourRow a => π ⁻¹' (S \ Ht)) Prod.fst s idLabel 147 N 3 where
  row_idl _ := rfl
  s_idl := hc.idl
  rows := ⟨⟨.inr true, .inr false, by simp⟩⟩
  sub _ _ hx := ⟨hx.1, fun h => hx.2 (hH.sub h)⟩
  one_le q hq := by
    obtain ⟨j, y⟩ := q
    have hy : π y ∈ S \ Ht := hq
    by_cases h1 : π y ∈ Hs
    · refine one_le_deg (i := (j, some true)) rfl ?_
      change π ((s (j, some true))⁻¹ • y) ∈ S \ Hs
      rw [hc.back]
      have h2 := new_source_norm hH hη (j := j) (y := π y) ⟨(j, none), rfl, h1⟩ (j, some true)
      refine ⟨hS.mem _ (by linarith), fun h2 => hy.2 ?_⟩
      exact hH.single (j, some true) (j, none) rfl (by simp) _ h2 h1
    · refine one_le_deg (i := (j, none)) rfl ?_
      change π ((s (j, none))⁻¹ • y) ∈ S \ Hs
      rw [hc.back]
      exact ⟨hy.1, h1⟩
  le_three q _ := (deg_le_card (F := (Finset.univ : Finset (Option Bool)).image fun o => (q.1, o)) fun i hi _ =>
    Finset.mem_image.2 ⟨i.2, Finset.mem_univ _, Prod.ext hi.symm rfl⟩).trans (Finset.card_image_le.trans le_rfl)
  walk x b b' hw := hg.sep.walk _ _ (walk_four hc hS hr hH hη hw (hw.1 0 (by norm_num)).mem.1 (Or.inr (by norm_num)))
  marks := by
    intro l x b b' q q' hw hq hq' hx hx'
    obtain ⟨h1, h2, h3⟩ := mark_four hc hS hr hH hη hq
    obtain ⟨h4, h5, h6⟩ := mark_four hc hS hr hH hη hq'
    have h7 := h3 _ hx
    have h8 := h6 _ hx'
    have hw' := walk_four hc hS hr hH hη hw (by rw [h7]; exact h2.1) (Or.inl (by rw [h7]; exact h2))
    have h9 : l = 0 := hg.sep.ends l _ _ hw' (by rw [h7]; exact h2) (by rw [h8]; exact h5)
    refine Prod.ext (h1.trans h4.symm) ?_
    rw [← h7, ← h8, h9]
  words := by
    intro q hq g hgW g' hgW' heq
    have h1 := hg.words (π q.2) (mark_four hc hS hr hH hη hq).2.1 _ (hG g hgW) _ (hG g' hgW') (by rw [← hc.word, ← hc.word, heq])
    rw [← ofLetters_toLetters _ g hgW, ← ofLetters_toLetters _ g' hgW', h1]
  few := by
    intro q hq Q hQ
    by_contra h1
    obtain ⟨v⟩ : Nonempty (Fin 4 ↪ Q) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_coe]
      omega)
    choose g hgW hgq using fun i => (hQ (v i) (v i).2).2
    have h2 : ∀ i, FreeGroup.lift D.move (toLetters (g i)) (π q.2) = π (v i).1.2 := fun i => by rw [← hc.word, hgq]
    have h3 := fun i => mark_four hc hS hr hH hη (hQ (v i) (v i).2).1
    refine hg.marks (π q.2) (mark_four hc hS hr hH hη hq).2.1 (fun i => toLetters (g i)) (fun i => ⟨hG _ (hgW i), ?_⟩) ?_
    · rw [h2]
      exact (h3 i).2.1
    · intro i i' hii
      refine v.injective (Subtype.ext (Prod.ext ((h3 i).1.trans (h3 i').1.symm) (hc.inj ?_)))
      rw [← h2, ← h2]
      exact congrArg (fun w => FreeGroup.lift D.move w (π q.2)) hii
  edges Y K hK := hc.card_edges_le hedge Y K fun e he => by
    obtain ⟨h1, h2, h3, h4, -⟩ := hK e he
    exact ⟨fun h5 => h4.2 (by rw [h5]; exact hH.zero), h1, h2, h3⟩
  reserved := by
    refine Or.inr ⟨le_rfl, fun q hq hdeg => ?_⟩
    obtain ⟨j, y⟩ := q
    -- all three labels are available
    have hall : ∀ i : FourLabel a, i.1 = j → π ((s i)⁻¹ • y) ∈ S \ Hs := by
      intro i hi
      by_contra h1
      have h2 : deg (π ⁻¹' (S \ Hs)) Prod.fst s (j, y) ≤ 2 := by
        have h3 := deg_le_card (S := π ⁻¹' (S \ Hs)) (row := Prod.fst) (s := s) (q := (j, y))
          (F := ((Finset.univ : Finset (Option Bool)).erase i.2).image fun o => (j, o)) fun k hk hk' => by
            refine Finset.mem_image.2 ⟨k.2, Finset.mem_erase.2 ⟨fun h4 => h1 ?_, Finset.mem_univ _⟩, Prod.ext hk.symm rfl⟩
            have h5 : k = i := Prod.ext (hk.trans hi.symm) h4
            rw [← h5]
            exact hk'
        refine h3.trans (Finset.card_image_le.trans ?_)
        rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
        rfl
      rw [hdeg] at h2
      omega
    by_contra hcon
    push Not at hcon
    -- so every source is the end of a walk from a mark
    have hres : ∀ i : FourLabel a, i.1 = j → D.Reserved S ((D.lmove i).symm (π y)) := by
      intro i hi
      obtain ⟨l, x, b, b', q', hw, hq', hx, hxl⟩ := hcon ((s i)⁻¹ • y) (mem_srcs.2 ⟨i, hi, hall i hi, rfl⟩)
      obtain ⟨-, h5, h6⟩ := mark_four hc hS hr hH hη hq'
      have h7 := h6 _ hx
      refine ⟨l, _, _, walk_four hc hS hr hH hη hw (by rw [h7]; exact h5.1) (Or.inl (by rw [h7]; exact h5)), ?_, ?_⟩
      · simp only [h7]
        exact h5
      · simp only [hxl]
        exact hc.back i y
    have h1 := hres (j, none) rfl
    have h2 := hres (j, some false) rfl
    have h3 := hres (j, some true) rfl
    rcases j with i | _ | _
    · exact hg.sep.rowA i (π y) ⟨h1, h2, h3⟩
    · exact hg.sep.rowB (π y) ⟨h1, h2, h3⟩
    · refine hg.sep.rowC (π y) ?_ ?_ ⟨h1, h3⟩
      · have h4 := (hall (.inr true, some true) rfl).1
        rw [hc.back] at h4
        exact h4
      · have h4 := (hall (.inr true, some false) rfl).1
        rw [hc.back] at h4
        exact h4

/-- **The conditions of Lemma 9** in dimension four. -/
theorem FourData.Good.criterion (hg : D.Good S G) (hc : CarriesFour D π s) (hS : IsBall S r) (hr : 0 < r) (hH : D.Holes Hs Ht r)
    (h0 : 0 ∈ Ht) (hη : ∀ i x, ‖D.lmove i x‖ ≤ ‖x‖ + r / 16 ∧ ‖(D.lmove i).symm x‖ ≤ ‖x‖ + r / 16)
    (hN : 24 * (Fintype.card (FourLabel a) ^ 2 + 1) ^ 147 ≤ N)
    (hG : ∀ g ∈ wordBall (Prod.fst : FourLabel a → FourRow a) idLabel (4 * N), toLetters g ∈ G)
    (hedge : ∀ (Y : Finset 𝔽) (K : Finset (𝔽 × FourLetter a)), (∀ e ∈ K, e.1 ≠ 0 ∧ e.1 ∈ Y ∧ D.move e.2 e.1 ∈ Y) →
      (4 * N + 1) * K.card ≤ (4 * N + 1 + 1) * Y.card) :
    Criterion (π ⁻¹' (S \ Hs)) (fun _ : FourRow a => π ⁻¹' (S \ Ht)) Prod.fst s idLabel 147 N :=
  (hg.shortChoices hc hS hr hH hη hG hedge).criterion le_rfl (by norm_num) hN
    (fun _ hq => (mark_four hc hS hr hH hη hq).2.2) fun Y K hY hK =>
      hc.card_edges_le hedge Y K fun e he => by
        refine ⟨fun h1 => ?_, hK e he⟩
        rcases hY e.1 (hK e he).1 with h2 | ⟨_, h2⟩
        · exact h2.2 (by rw [h1]; exact hH.zero)
        · exact h2.2 (by rw [h1]; exact h0)

end Peel

end Paper4
