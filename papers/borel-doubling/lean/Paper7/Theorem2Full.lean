import Paper7.DistanceRecords

/-! # Paper 7, Theorem 2. Walks on both spaces and physical rays on rooted types -/

open Paper7.Barrier Paper7.Threshold Function Set
open Paper7.Arrays.Example (T)
namespace Paper7.TreeGame

/-- The constant and root are fixed before the profile. On the tree the
displayed walks themselves lift to the indicated simple physical rays. -/
theorem theorem2_full {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    (∀ (F : X n → X n) (a : Within n d F),
      ∃ (B : ℕ) (root : X n), ∀ b, Profile b →
      ∃ (y : ℕ → X n) (c : ℕ → Palette n), y 0 = root ∧ Injective (prefixPath c) ∧
      ∀ j, move n (c j) (y j) = y (j+1) ∧ y j = (prefixPath c j).foldr turn root ∧
        Paper2.Rooted.Path turn root (prefixPath c j) ∧ c j ∈ (star (y j)).inc ∧
        b j + 1 ≤ a.complete.dist (y j) ∧ a.complete.dist (y j) ≤ b j + B) ∧
    (∀ (F : T n → T n) (a : Within n d F), ∃ B, Tracks (move n) a.complete.dist B) := by
  let : NeZero n := ⟨by omega⟩
  refine ⟨?_,(theorem2 hn d).2⟩
  intro F a
  have h := complete_of_hits (A := (range F)ᶜ) a.2.2.1
  have dist : ∀ x, a.complete.dist x = h.dist x :=
    a.complete.dist_map h id (fun i x => generator_turn i x) rfl
  obtain ⟨B,x,_,rays⟩ := rooted_records hn a h
  refine ⟨B,x,fun b hb => ?_⟩
  obtain ⟨c,hi,hc⟩ := rays b hb
  refine ⟨fun j => (prefixPath c j).foldr turn x,c,rfl,hi,fun j => ?_⟩
  obtain ⟨path,inc,low,high⟩ := hc j
  exact ⟨generator_turn (c j) _,rfl,path,inc,(dist _).symm ▸ low,(dist _).symm ▸ high⟩

end Paper7.TreeGame
