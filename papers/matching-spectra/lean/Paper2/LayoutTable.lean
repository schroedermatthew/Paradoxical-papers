import Paper2.LayoutEndpoints
import Paper2.LayoutJoin
import Paper2.LayoutSeed

/-!
# Verifying the color table on the joined graph (§§7.3–8.1)

Read the old star directly from the active tests of the base graph.
Its cardinality and missing color come from the rooted row. The image
equations for the new names check both orientations of every edge.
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
local notation "R" => site hd hm n g
local notation "G" => baseGraph hd hm n g

def oldColors (x : S) : Finset (Color d) :=
  Finset.univ.filter fun i => x ∈ (G).active i

theorem oldColors_mem (x : S) (i : Color d) :
    i ∈ oldColors hd hm n g x ↔ x ∈ (G).active i := by simp [oldColors]

theorem oldColors_aux (x : S) (a : Aux d g) (h : R x = .aux a) :
    oldColors hd hm n g x = ∅ := by
  ext i
  simp [oldColors_mem, site_stop hd hm n g x a h i]

private theorem ready_root (hd' : 3 ≤ d) (x : B) (s : Finset (Color d))
    (hs : ∀ i, i ∈ s ↔ x.1 ∈ (L).graph.active i) :
    (x.1 ∉ E → Ready hd' s .old) ∧
    (∀ hx : x.1 ∈ E, Ready hd' s (.terminal (endCell hd hm n g x hx).1.val)) := by
  have he : s.card + (if x.1 ∈ E then 1 else 0) = d := by
    have eq : s = Finset.univ.filter (fun i => x.1 ∈ (L).graph.active i) := by
      ext i
      simp [hs i]
    rw [eq, Finset.card_filter]
    exact degree W hd hm x.1
  constructor
  · intro h
    simpa [Ready, h] using he
  · intro hx
    rw [ite_eq_left hx] at he
    obtain ⟨hne, hmiss⟩ := reserved W hd hm x.1 hx
    exact ⟨by omega, fun h => hmiss ((hs _).mp h), hne⟩

theorem ready_site (hd' : 3 ≤ d) (x : S) :
    Ready hd' (oldColors hd hm n g x) (R x).region := by
  rcases x with x | x | ⟨a, y⟩
  · have h := ready_root hd hm n g hd' x _ (oldColors_mem hd hm n g (.inl x))
    by_cases hx : x.1 ∈ E
    · rw [site₀ _ _ _ _ _ hx]
      exact h.2 hx
    · rw [site_old₀ _ _ _ _ _ hx]
      exact h.1 hx
  · have h := ready_root hd hm n g hd' x _ (oldColors_mem hd hm n g (.inr (.inl x)))
    by_cases hx : x.1 ∈ E
    · rw [site₁ _ _ _ _ _ hx]
      exact h.2 hx
    · rw [site_old₁ _ _ _ _ _ hx]
      exact h.1 hx
  · cases a with
    | p₀ | p₁ => trivial
    | r₀ e | r₁ e | j₀ e | j₁ e => exact fun h => e.1.property (congrArg Fin.val h)

private theorem move_forward {V I : Type*} [TopologicalSpace V] {H : Graph V I} {i : I}
    {U D : Set V} (he : H.turn i '' U = D) {x : V} (hx : x ∈ U) :
    H.turn i x ∈ D := by
  rw [← he]
  exact ⟨x, hx, rfl⟩

private theorem move_back {V I : Type*} [TopologicalSpace V] {H : Graph V I} {i : I}
    {U D : Set V} (he : H.turn i '' U = D) {x : V} (hx : x ∈ D) :
    H.turn i x ∈ U := by
  rw [← he] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [H.invol]
  exact hy

/-- The actual named graph has the prescribed finite role table, with
the J₁ tag determined by its α edge and all copied deficits compatible. -/
theorem actual_table (hd' : 3 ≤ d) {H : Graph S (Name d g)} (J : Joined G R H) :
    ∃ T : Table H hd', T.role = role hd' ∧
      (∀ x, ∃ b, T.region x = (R x).region.tag b) ∧
      (∀ x i, x ∈ H.active i → Agreement (T.role i) (T.region x)
        (T.region (H.turn i x)) (R x).z (R (H.turn i x)).z) := by
  refine table_exists hd' H R (oldColors hd hm n g) (site_lc hd hm n g)
    (ready_site hd hm n g hd') (oldColors_aux hd hm n g) ?_ ?_ ?_ ?_ ?_
  · rintro x ((i | b) | a)
    · change x ∈ H.active (orig i) ↔ i ∈ oldColors hd hm n g x
      rw [J.old, oldColors_mem]
    · change x ∈ H.active (mid b) ↔ _
      rw [J.center]
      rfl
    · rw [J.maps]
      rfl
  · intro x b hx
    exact move_forward (J.toCenter b) hx
  · intro x b hx
    exact move_back (J.toCenter b) hx
  · intro x a hx
    exact move_forward (J.move a) hx
  · intro x a hx
    exact move_back (J.move a) hx

end Paper2.Layout

