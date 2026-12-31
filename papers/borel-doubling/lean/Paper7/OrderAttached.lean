import Mathlib.Data.Set.Finite.List
import Paper7.OrderSites
import Paper7.OrderThin

/-! # Paper 7, §10.1. The finite trees at the enlarged sites -/

noncomputable section
open Classical Function Set
namespace Paper7.Ordering.Sites
open Pairing Cells

variable {X I : Type} [MeasurableSpace X] {R : X → X → Prop} {r : ℕ}
    (A : Sites I X R r)

/-- Starting at x, each step leads to a nonsite whose chosen parent is
the preceding point on the word. -/
def valid : X → List I → Prop
  | _, [] => True
  | x, i :: w => A.a (A.child x i) = i ∧ A.child x i ∉ A.root ∧ valid (A.child x i) w

theorem valid_prefix (x) (w) (h : A.valid x w) (j : ℕ) : A.valid x (w.take j) := by
  induction w generalizing x j with
  | nil => simpa using h
  | cons i w ih =>
    cases j with
    | zero => trivial
    | succ j => exact ⟨h.1,h.2.1,ih _ h.2.2 _⟩

theorem valid_alive (x) (w) (h : A.valid x w) (hx : x ∉ A.root)
    (n : ℕ) (hn : n ≤ w.length) : A.alive n x := by
  induction w generalizing x n with
  | nil =>
    obtain rfl : n = 0 := by simpa using hn
    exact hx
  | cons i w ih =>
    cases n with
    | zero => exact hx
    | succ n => exact ⟨hx,i,h.1,ih _ h.2.2 h.2.1 _ (Nat.le_of_succ_le_succ hn)⟩

theorem valid_borel (w) : MeasurableSet {x | A.valid x w} := by
  induction w with
  | nil => simp [valid]
  | cons i w ih =>
    exact ((A.label i).preimage (A.inverse i)).inter
      ((A.roots.compl.preimage (A.inverse i)).inter (ih.preimage (A.inverse i)))

variable [Fintype I] (hs : ∀ x, ¬ A.tall x)

include hs in
theorem valid_finite (x) : {w | A.valid x w}.Finite := by
  have fail (i : I) : ∃ n, ¬ A.alive n (A.child x i) := not_forall.mp (hs _)
  choose n hn using fail
  refine (List.finite_length_le I (Finset.univ.sup n)).subset ?_
  rintro (_|⟨i,w⟩) hw
  · exact Nat.zero_le _
  have h : w.length < n i := lt_of_not_ge fun he =>
    hn i (A.valid_alive _ w hw.2.2 hw.2.1 _ he)
  exact (show w.length + 1 ≤ _ from h).trans (Finset.le_sup (Finset.mem_univ i))

def pool (x) := (A.valid_finite hs x).toFinset

theorem pool_borel : BorelChoice (A.pool hs) := by
  intro t
  have eq : {x | A.pool hs x = t} =
      ⋂ w, {x | A.valid x w ↔ w ∈ t} := by
    ext x
    simp [pool,Finset.ext_iff]
  rw [eq]
  apply MeasurableSet.iInter
  intro w
  by_cases h : w ∈ t
  · simpa [h] using A.valid_borel w
  · simp only [h,iff_false]
    exact (A.valid_borel w).compl

theorem pool_order (x) : ∃ l : List (List I), l.toFinset = A.pool hs x ∧ Attached Child [] l := by
  have root : [] ∈ A.pool hs x := (A.valid_finite hs x).mem_toFinset.mpr trivial
  have reach : ∀ P : List I → Prop, P [] →
      (∀ y z, z ∈ A.pool hs x → Child y z → P y → P z) →
      ∀ z ∈ A.pool hs x, P z := by
    intro P h₀ h z
    induction z using List.reverseRecOn with
    | nil => exact fun _ => h₀
    | append_singleton u i ih =>
      intro hz
      apply h u _ hz ⟨i,rfl⟩
      have hv := (A.valid_finite hs x).mem_toFinset.mp hz
      apply ih
      apply (A.valid_finite hs x).mem_toFinset.mpr
      simpa [List.take_append] using A.valid_prefix x _ hv u.length
  obtain ⟨l,he,hl⟩ := attached root reach
  refine ⟨l,?_,hl⟩
  rw [← he]
  ext
  simp

omit [Fintype I] in
theorem reaches (y) : ∃ n, A.up^[n] y ∈ A.root := by
  induction y using WellFounded.induction (measure A.distance).wf with
  | h y ih =>
    by_cases h : y ∈ A.root
    · exact ⟨0,h⟩
    obtain ⟨n,hn⟩ := ih (A.up y) (A.down y h)
    exact ⟨n+1,by rw [iterate_succ_apply]; exact hn⟩

def time (y : X) := Nat.find (A.reaches y)

theorem time_borel : Measurable A.time :=
  measurable_find A.reaches (fun n => A.roots.preimage (A.up_borel.iterate n))

def top (y) := A.up^[A.time y] y

omit [Fintype I] in
theorem top_root (y) : A.top y ∈ A.root := Nat.find_spec (A.reaches y)

theorem top_borel : Measurable A.top :=
  measurable_switch (a := A.time) (fun n => A.time_borel (measurableSet_singleton n)) _
    (fun n => A.up_borel.iterate n)

def route (y : X) : ℕ → List I
  | 0 => []
  | n+1 => A.a (A.up^[n] y) :: route y n

omit [Fintype I] in
theorem route_read (y : X) (n : ℕ) : read A.g (A.up^[n] y) (A.route y n) = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',route,read]
    simpa only [up,parent,Equiv.symm_apply_apply] using ih

def word (y) := A.route y (A.time y)

theorem words : BorelChoice A.word := by
  have h (n) : BorelChoice (fun y => A.route y n) := by
    induction n with
    | zero =>
      intro w
      by_cases he : ([] : List I) = w <;> simp [route,he]
    | succ n ih =>
      exact ((A.label.pre (A.up_borel.iterate n)).prod ih).comp fun p => p.1 :: p.2
  intro w
  have eq : {y | A.word y = w} =
      ⋃ n, {y | A.time y = n} ∩ {y | A.route y n = w} := by ext; simp [word]
  rw [eq]
  exact MeasurableSet.iUnion fun n => (A.time_borel (measurableSet_singleton n)).inter (h _ _)

omit [Fintype I] in
theorem here (y) : A.valid (A.top y) (A.word y) := by
  have hv (n) (hn : n ≤ A.time y) : A.valid (A.up^[n] y) (A.route y n) := by
    induction n with
    | zero => trivial
    | succ n ih =>
      have ho : A.up^[n] y ∉ A.root := Nat.find_min (A.reaches y) hn
      rw [iterate_succ_apply',route,valid]
      simp only [child,up,parent,Equiv.symm_apply_apply]
      exact ⟨trivial,ho,ih (by omega)⟩
  exact hv _ le_rfl

omit [Fintype I] in
theorem path (x) (w) (hw : A.valid x w) :
    let y := read A.g x w
    A.up^[w.length] y = x ∧ A.route y w.length = w ∧
      ∀ j < w.length, A.up^[j] y ∉ A.root := by
  induction w generalizing x with
  | nil => exact ⟨rfl,rfl,fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | cons i w ih =>
    obtain ⟨hu,hr,he⟩ := ih _ hw.2.2
    simp only [read,List.length_cons]
    rw [← show A.child x i = (A.g i).symm x from rfl]
    refine ⟨?_,?_,?_⟩
    · rw [iterate_succ_apply',hu,A.parent_child hw.1]
    · rw [route,hu,hr,hw.1]
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact he _ h
      · rw [hu]
        exact hw.2.1

omit [Fintype I] in
theorem recover (x) (hx : x ∈ A.root) (w) (hw : A.valid x w) :
    A.top (read A.g x w) = x ∧ A.word (read A.g x w) = w := by
  obtain ⟨hu,hr,he⟩ := A.path x w hw
  have ht : A.time (read A.g x w) = w.length := by
    apply le_antisymm (Nat.find_min' (A.reaches _) (hu.symm ▸ hx))
    exact le_of_not_gt fun h => he _ h (A.top_root _)
  rw [top,word,ht]
  exact ⟨hu,hr⟩

end Paper7.Ordering.Sites
