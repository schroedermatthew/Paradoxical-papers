import Paper2.LayoutEndpoints
import Paper2.LayoutSeed
import Paper2.LayoutJoin

/-!
# Carrying the old marks into the completed layout (§8)

Pull back both blocks of the old marks from the two rooted copies and
extend by zero on every new name. The two projections supply the old
parts of the perfect loads and the one-sided offers respectively.
-/

noncomputable section
open Classical
namespace Paper2.Layout
open Rooted.Rows CompletionColors

variable {d t m : ℕ} (hd : 2 ≤ d) (hm : 0 < m)
    (n : Fin (d-1) → ℕ) (g : Fin t → ℕ)

local notation "W" => Sum.elim n g
local notation "L" => layered W hd hm
local notation "E" => terminal W hd hm
local notation "B" => Base hd hm n g
local notation "S" => Space hd hm n g
local notation "K" => Fin (d-1) ⊕ Fin t
local notation "R" => site hd hm n g

/-- Both old copies carry the same rows. Reversing the sides does not
change the loads. -/
private def baseMark : S → Color d → K → ℕ :=
  let f := fun x : B => (L).load Stage.vector x.1
  Sum.elim f (Sum.elim f (fun _ => 0))

/-- Off both old copies the entire row is absent. -/
private def gap : S → K → ℕ :=
  let f := fun x : B => deficit W hd hm x.1
  Sum.elim f (Sum.elim f (fun _ => W))

private theorem baseMark_total (x : S) :
    (∑ i, baseMark hd hm n g x i) + gap hd hm n g x = W := by
  rcases x with x | x | y
  · exact total W hd hm x.1
  · exact total W hd hm x.1
  · simp [baseMark, gap]

private theorem baseMark_valid :
    (baseGraph hd hm n g).Valid (baseMark hd hm n g) := by
  have hv := (L).valid Stage.vector
  constructor
  · rintro (x | x | y) i hi
    · exact hv.off x.1 i hi
    · exact hv.off x.1 i hi
    · rfl
  · rintro (x | x | y) i hi
    · exact hv.symm x.1 i hi
    · exact hv.symm x.1 i hi
    · exact False.elim hi

private theorem lc_sum {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X → Z} {b : Y → Z} (ha : IsLocallyConstant a) (hb : IsLocallyConstant b) :
    IsLocallyConstant (Sum.elim a b) :=
  fun U => isOpen_sum_iff.mpr ⟨ha U, hb U⟩

private theorem baseMark_lc : IsLocallyConstant (baseMark hd hm n g) := by
  have h : IsLocallyConstant (fun x : B => (L).load Stage.vector x.1) :=
    ((L).lc_load Stage.vector).comp_continuous continuous_fst
  exact lc_sum h (lc_sum h (.const 0))

/-- Only the original colors retain their old marks. -/
private def marks : S → Name d g → K → ℕ :=
  fun x => Sum.elim (Sum.elim (baseMark hd hm n g x) (fun _ => 0)) (fun _ => 0)

private theorem marks_lc : IsLocallyConstant (marks hd hm n g) :=
  (baseMark_lc hd hm n g).comp fun v => Sum.elim (Sum.elim v (fun _ => 0)) (fun _ => 0)

private theorem marks_total (x : S) (j : K) :
    (∑ i, marks hd hm n g x i j) + gap hd hm n g x j = W j := by
  have h := congrFun (baseMark_total hd hm n g x) j
  simpa [Pi.add_apply, Finset.sum_apply, marks, Fintype.sum_sum_type] using h

private theorem marks_valid {H : Graph S (Name d g)}
    (J : Joined (baseGraph hd hm n g) R H) : H.Valid (marks hd hm n g) := by
  have hv := baseMark_valid hd hm n g
  constructor
  · rintro x ((i | b) | a) hi
    · apply hv.off x i
      rw [← J.old i]
      exact hi
    · rfl
    · rfl
  · rintro x ((i | b) | a) hi
    · change baseMark hd hm n g (H.turn (orig i) x) i = baseMark hd hm n g x i
      rw [J.turn i]
      apply hv.symm
      rw [← J.old i]
      exact hi
    · rfl
    · rfl

private theorem gap_last (x : S) (j : Fin t) :
    oldTotal g (R x).z (R x).region j = g j - gap hd hm n g x (.inr j) := by
  rcases x with x | x | ⟨a, y⟩
  · by_cases hx : x.1 ∈ E
    · rw [site₀ _ _ _ _ _ hx]
      rfl
    · rw [site_old₀ _ _ _ _ _ hx]
      simp [oldTotal, Site.region, gap, deficit, hx]
  · by_cases hx : x.1 ∈ E
    · rw [site₁ _ _ _ _ _ hx]
      rfl
    · rw [site_old₁ _ _ _ _ _ hx]
      simp [oldTotal, Site.region, gap, deficit, hx]
  · cases a <;> simp [site, Site.region, oldTotal, gap]

private theorem gap_old (x : S) (h : (R x).region = .old) : gap hd hm n g x = 0 := by
  rcases x with x | x | ⟨a, y⟩
  · by_cases hx : x.1 ∈ E
    · rw [site₀ _ _ _ _ _ hx] at h
      cases h
    · simp [gap, deficit, hx]
  · by_cases hx : x.1 ∈ E
    · rw [site₁ _ _ _ _ _ hx] at h
      cases h
    · simp [gap, deficit, hx]
  · cases a <;> cases h

private theorem gap_aux (x : S) (h : (R x).region.original = false) :
    gap hd hm n g x = W := by
  rcases x with x | x | y
  · by_cases hx : x.1 ∈ E
    · rw [site₀ _ _ _ _ _ hx] at h
      cases h
    · rw [site_old₀ _ _ _ _ _ hx] at h
      cases h
  · by_cases hx : x.1 ∈ E
    · rw [site₁ _ _ _ _ _ hx] at h
      cases h
    · rw [site_old₁ _ _ _ _ _ hx] at h
      cases h
  · rfl

/-- The last block of each old mark supplies the old part of §8.1. -/
theorem old_vectors (hd' : 3 ≤ d) {H : Graph S (Name d g)}
    (J : Joined (baseGraph hd hm n g) R H) (T : Table H hd')
    (hr : ∀ x, ∃ b, T.region x = (R x).region.tag b) :
    ∃ v : S → Name d g → Fin t → ℕ, H.Valid v ∧ IsLocallyConstant v ∧
      ∀ x, ∑ i, v x i = oldTotal g (R x).z (T.region x) := by
  have hv := marks_valid hd hm n g J
  refine ⟨fun x i j => marks hd hm n g x i (.inr j), ⟨?_, ?_⟩,
    (marks_lc hd hm n g).comp (fun v i j => v i (.inr j)), ?_⟩
  · intro x i hi
    funext j
    exact congrFun (hv.off x i hi) (.inr j)
  · intro x i hi
    funext j
    exact congrFun (hv.symm x i hi) (.inr j)
  · intro x
    obtain ⟨b, hb⟩ := hr x
    funext j
    rw [hb, oldTotal_tag, gap_last, Finset.sum_apply]
    exact Nat.eq_sub_of_add_eq (marks_total hd hm n g x (.inr j))

/-- A first-block coordinate is full away from terminals in both old
copies, bounded everywhere, and supported on the old spaces. -/
theorem old_arrows (hd' : 3 ≤ d) {H : Graph S (Name d g)}
    (J : Joined (baseGraph hd hm n g) R H) (T : Table H hd')
    (hr : ∀ x, ∃ b, T.region x = (R x).region.tag b) (j : Fin (d-1)) :
    ∃ w : S → Name d g → ℕ, H.Valid w ∧ IsLocallyConstant w ∧
      (∀ x, T.region x = .old → ∑ i, w x i = n j) ∧
      (∀ x, ∑ i, w x i ≤ n j) ∧
      (∀ x, (T.region x).original = false → ∑ i, w x i = 0) := by
  have hv := marks_valid hd hm n g J
  refine ⟨fun x i => marks hd hm n g x i (.inl j), ⟨?_, ?_⟩,
    (marks_lc hd hm n g).comp (fun v i => v i (.inl j)), ?_, ?_, ?_⟩
  · intro x i hi
    exact congrFun (hv.off x i hi) (.inl j)
  · intro x i hi
    exact congrFun (hv.symm x i hi) (.inl j)
  · intro x h
    obtain ⟨b, hb⟩ := hr x
    rw [hb, tag_old_iff] at h
    have he := marks_total hd hm n g x (.inl j)
    rw [gap_old _ _ _ _ x h, Pi.zero_apply, add_zero] at he
    exact he
  · intro x
    exact Nat.le.intro (marks_total hd hm n g x (.inl j))
  · intro x h
    obtain ⟨b, hb⟩ := hr x
    rw [hb, tag_original] at h
    have he := marks_total hd hm n g x (.inl j)
    rw [gap_aux _ _ _ _ x h] at he
    exact Nat.add_right_cancel (he.trans (zero_add _).symm)

end Paper2.Layout

