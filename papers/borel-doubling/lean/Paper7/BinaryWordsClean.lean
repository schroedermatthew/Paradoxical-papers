import Paper7.BinaryWordsSteps
import Paper7.BinaryCountsBase

/-! # Paper 7, §15.5. Consequences of the radius-three exchange inequality

The padding is initial, so a moving path cannot become stationary.
On an opposed edge, one of the two sums of leg lengths exceeds three.
This forces a first round opposite a last round. The capacities at the
start and at the endpoint make both counts exactly one.
-/

noncomputable section
open Function Set Classical Paper7.Threshold

namespace Paper7.TreeGame.Fine.Choice
open Short
open scoped Paper7.TreeGame.Fine

variable {f : X 2 → X 2} (s : Choice 2 3 f)

private theorem round_le (a b : W → Option (Palette 2)) (u : W → X 2 → ℤ)
    (hu : ∀ t x, 0 ≤ u t x) (pad : ∀ t, b t = none → a t = none)
    (active : ∀ t x i, 0 < push a u t x → b t = some i → turn i x ≠ x)
    (x : X 2) : receives (count a u) x ≤ sends (count b (push a u)) x := by
  have le : Short.wait b (push a u) x ≤ Short.wait a u x := by
    apply Finset.sum_le_sum
    intro t _
    cases e : b t with
    | none => simp [still,push,pad t e,go]
    | some i =>
      have h : still (some i) (push a u t) x = 0 := by
        unfold still
        split
        · rename_i he
          exact le_antisymm (le_of_not_gt (fun v => active _ _ _ v e he)) (hu t _)
        rfl
      rw [h]
      unfold still
      split
      · exact hu _ _
      exact le_rfl
  have := (conservation a u x).2
  have := (conservation b (push a u) x).1
  omega

theorem first_moves (hi : Injective f) (hs : s.Normal) (x : X 2) :
    receives (s.binaryData hi).F x ≤ sends (s.binaryData hi).M x := by
  refine round_le fst mid s.U s.nonneg_U ?_ ?_ _
  · rintro ⟨_|⟨a,_|⟨b,_|⟨c,w⟩⟩⟩,_⟩ <;> simp [fst,mid,triple]
  · intro t y i h e
    obtain ⟨c,z,b,q,hz,_⟩ := s.read_middle h e
    exact s.live hs (k := 1) ⟨z,[c],b,q,hz,rfl⟩

theorem middle_moves (hi : Injective f) (hs : s.Normal) (x : X 2) :
    receives (s.binaryData hi).M x ≤ sends (s.binaryData hi).L x := by
  refine round_le mid lst s.V s.nonneg_V ?_ ?_ _
  · rintro ⟨_|⟨a,_|⟨b,_|⟨c,w⟩⟩⟩,_⟩ <;> simp [mid,lst,triple]
  · intro t y i h e
    exact s.live hs (s.read_last h e)

theorem opposite_positions (hs : s.Normal) {k l i x}
    (a : s.Traverses k i x) (b : s.Traverses l i (turn i x)) :
    (k = 2 ∧ l = 0) ∨ (k = 0 ∧ l = 2) := by
  obtain ⟨z,A,B,hz,rfl,rfl⟩ := a
  obtain ⟨y,C,D,hy,eq,rfl⟩ := b
  have p := (s.w z).property
  have q := (s.w y).property
  rw [hz,List.length_append,List.length_cons] at p
  rw [hy,List.length_append,List.length_cons] at q
  have := hs.2 _ _ _ _ _ _ _ hz hy eq.symm
  omega

private theorem cap_FL (D : ShortData f False) {i x} (ha : (star x).has i) :
    D.F i x ≤ 1 ∧ D.L i x ≤ 1 := by
  have a : i ∈ (star x).activeSet := Finset.mem_union.mpr ha
  have b : i ∈ (star (turn i x)).activeSet := Finset.mem_union.mpr (role_other ha).1
  have last := (Finset.single_le_sum (f := fun c => D.L c (turn c (turn i x)))
    (fun c _ => (D.nonneg c _).2.2) b).trans (D.last _)
  rw [invol] at last
  exact ⟨(Finset.single_le_sum (f := fun c => D.F c x)
    (fun c _ => (D.nonneg c _).1) a).trans (D.first _),last⟩

theorem clean (hi : Injective f) (hs : s.Normal) : Clean (s.binaryData hi) := by
  refine ⟨s.first_moves hi hs,s.middle_moves hi hs,?_⟩
  intro i x ha p q
  set D := s.binaryData hi
  set y := turn i x
  have a := D.nonneg i x
  have b := D.nonneg i y
  have c := cap_FL D ha
  have d := cap_FL D (x := y) (role_other ha).1
  have ff (u : 0 < D.F i x) (v : 0 < D.F i y) : False := by
    have := s.opposite_positions hs (s.pos_F hi u) (s.pos_F hi v)
    omega
  have fm (u : 0 < D.F i x) (v : 0 < D.M i y) : False := by
    have := s.opposite_positions hs (s.pos_F hi u) (s.pos_M hi v)
    omega
  have mf (u : 0 < D.M i x) (v : 0 < D.F i y) : False := by
    have := s.opposite_positions hs (s.pos_M hi u) (s.pos_F hi v)
    omega
  have mm (u : 0 < D.M i x) (v : 0 < D.M i y) : False := by
    have := s.opposite_positions hs (s.pos_M hi u) (s.pos_M hi v)
    omega
  have ml (u : 0 < D.M i x) (v : 0 < D.L i y) : False := by
    have := s.opposite_positions hs (s.pos_M hi u) (s.pos_L hi v)
    omega
  have lm (u : 0 < D.L i x) (v : 0 < D.M i y) : False := by
    have := s.opposite_positions hs (s.pos_L hi u) (s.pos_M hi v)
    omega
  have ll (u : 0 < D.L i x) (v : 0 < D.L i y) : False := by
    have := s.opposite_positions hs (s.pos_L hi u) (s.pos_L hi v)
    omega
  have mx : D.M i x = 0 := by
    by_contra e
    have u : 0 < D.M i x := by omega
    have f' : ¬ 0 < D.F i y := mf u
    have m' : ¬ 0 < D.M i y := mm u
    have l' : ¬ 0 < D.L i y := ml u
    omega
  have my : D.M i y = 0 := by
    by_contra e
    have v : 0 < D.M i y := by omega
    have f' : ¬ 0 < D.F i x := fun u => fm u v
    have l' : ¬ 0 < D.L i x := fun u => lm u v
    omega
  by_cases hx : 0 < D.F i x
  · have fy : ¬ 0 < D.F i y := ff hx
    have ly : 0 < D.L i y := by omega
    have lx : ¬ 0 < D.L i x := fun u => ll u ly
    left
    omega
  · have lx : 0 < D.L i x := by omega
    have ly : ¬ 0 < D.L i y := ll lx
    right
    omega

end Paper7.TreeGame.Fine.Choice
