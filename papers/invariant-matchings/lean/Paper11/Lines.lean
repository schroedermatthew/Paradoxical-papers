import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Ring.Int.Parity
import Paper11.Attach

/-!
# Paper 11: the identity and a map without periodic points (Sections 7.4 and 9.2)

Take two copies `(false, x)` and `(true, x)` of a space and a bijection `T` of the space without periodic points. Join `(false, x)` to `(true, x)` and to
`(true, T x)`. The components are lines, so the graph is a forest.
-/

namespace Paper11

open Set Function

variable {X : Type*} (T : Equiv.Perm X)

/-- The name `false` is the identity between the copies and the name `true` is the step. -/
def lines : Sys Bool (Bool × X) where
  act _ := univ
  t b x := match b, x with
    | false, (s, x) => (!s, x)
    | true, (false, x) => (true, T x)
    | true, (true, x) => (false, T⁻¹ x)
  inv b := ⟨fun x => by rcases b with _ | _ <;> rcases x with ⟨_ | _, x⟩ <;> simp, fun _ _ => mem_univ _, fun x hx => absurd (mem_univ x) hx⟩

/-- The points of the line of `x`, numbered along the line. -/
def linePt (x : X) (k : ℤ) : Bool × X := if Even k then (false, (T ^ (k / 2)) x) else (true, (T ^ ((k + 1) / 2)) x)

/-- The direction in which the edge `b` leaves the point `k`. -/
def dir (b : Bool) (k : ℤ) : ℤ := if (b = true ↔ Even k) then 1 else -1

theorem lines_linePt (b : Bool) (x : X) (k : ℤ) : (lines T).t b (linePt T x k) = linePt T x (k + dir b k) := by
  have hz : ∀ n : ℤ, T ((T ^ n) x) = (T ^ (n + 1)) x := fun n => by rw [add_comm, zpow_add, zpow_one]; rfl
  have hz' : ∀ n : ℤ, T⁻¹ ((T ^ n) x) = (T ^ (n - 1)) x := fun n => by rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]; rfl
  rcases b with _ | _ <;> by_cases hk : Even k
  · have h1 : ¬ Even (k + -1) := by rw [Int.even_add]; simp [hk]
    rw [dir, ite_eq_right (by simp [hk]), linePt, linePt, ite_eq_left hk, ite_eq_right h1, neg_add_cancel_right]; rfl
  · have h1 : Even (k + 1) := by rw [Int.even_add_one]; exact hk
    rw [dir, ite_eq_left (by simp [hk]), linePt, linePt, ite_eq_right hk, ite_eq_left h1]; rfl
  · have h1 : ¬ Even (k + 1) := by rw [Int.even_add_one]; exact not_not.2 hk
    rw [dir, ite_eq_left (by simp [hk]), linePt, linePt, ite_eq_left hk, ite_eq_right h1]
    change (true, T ((T ^ (k / 2)) x)) = _
    rw [hz]
    congr 3
    omega
  · have h1 : Even (k + -1) := by rw [Int.even_add]; simp [hk]
    rw [dir, ite_eq_right (by simp [hk]), linePt, linePt, ite_eq_right hk, ite_eq_left h1]
    change (false, T⁻¹ ((T ^ ((k + 1) / 2)) x)) = _
    rw [hz']
    congr 3
    omega

/-- A reduced walk moves along the line in one direction. -/
theorem lines_go (x : X) (w : List Bool) (b : Bool) (k : ℤ) (h : Red (b :: w)) :
    (lines T).go (b :: w) (linePt T x k) = linePt T x (k + dir b k * (w.length + 1)) := by
  induction w generalizing b k with
  | nil => rw [Sys.go_cons, lines_linePt]; simp
  | cons c w ih =>
    obtain ⟨h1, h2⟩ := red_cons_cons.1 h
    rw [Sys.go_cons, lines_linePt, ih c _ h2]
    have h3 : dir c (k + dir b k) = dir b k := by
      have h4 : c = !b := by rcases b with _ | _ <;> rcases c with _ | _ <;> simp_all
      subst h4
      by_cases hk : Even k <;> rcases b with _ | _ <;> simp [dir, hk, Int.even_add]
    rw [h3, List.length_cons]
    congr 1
    push_cast; ring

/-- The points of a line are different. -/
theorem linePt_injective (hT : ∀ (n : ℕ) (x : X), 0 < n → (T ^ n) x ≠ x) (x : X) : Injective (linePt T x) := by
  have h1 : ∀ m n : ℤ, (T ^ m) x = (T ^ n) x → m = n := by
    have h2 : ∀ m n : ℤ, m < n → (T ^ m) x ≠ (T ^ n) x := fun m n hmn h => by
      have h3 : (T ^ (n - m).toNat) ((T ^ m) x) = (T ^ m) x := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, h]
      exact hT _ _ (by omega) h3
    intro m n h
    rcases lt_trichotomy m n with h3 | h3 | h3
    · exact absurd h (h2 m n h3)
    · exact h3
    · exact absurd h.symm (h2 n m h3)
  intro k l h
  rw [linePt, linePt] at h
  split_ifs at h with hk hl hl
  · have h2 := h1 _ _ (congrArg Prod.snd h)
    obtain ⟨a, rfl⟩ := hk; obtain ⟨b, rfl⟩ := hl; omega
  · exact absurd (congrArg Prod.fst h) (by simp)
  · exact absurd (congrArg Prod.fst h) (by simp)
  · have h2 := h1 _ _ (congrArg Prod.snd h)
    rw [Int.not_even_iff_odd] at hk hl
    obtain ⟨a, rfl⟩ := hk; obtain ⟨b, rfl⟩ := hl; omega

/-- **The graph is a forest.** -/
theorem forest_lines (hT : ∀ (n : ℕ) (x : X), 0 < n → (T ^ n) x ≠ x) : (lines T).Forest := by
  intro w h0 hr y _ hcl
  obtain ⟨x, k, rfl⟩ : ∃ x k, y = linePt T x k := by
    rcases y with ⟨_ | _, x⟩
    · exact ⟨x, 0, by simp [linePt]⟩
    · exact ⟨x, -1, by simp [linePt]⟩
  obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil h0
  rw [lines_go T x w b k hr] at hcl
  have h1 := linePt_injective T hT x hcl
  have h2 : dir b k * ((w.length : ℤ) + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rw [dir] at h3; split_ifs at h3; omega
  · omega

/-- Two points of the two copies are on the same line if they agree up to a power of `T`; the identity and the step keep the line. -/
theorem lines_t (b s : Bool) (x : X) : ∃ (n : ℤ), (lines T).t b (s, x) = (!s, (T ^ n) x) := by
  rcases b with _ | _
  · exact ⟨0, rfl⟩
  · rcases s with _ | _
    · exact ⟨1, by rw [zpow_one]; rfl⟩
    · exact ⟨-1, by rw [zpow_neg_one]; rfl⟩

end Paper11
