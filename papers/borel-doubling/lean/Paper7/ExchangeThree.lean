import Paper7.ExchangeBase
import Paper7.Score

/-! # Paper 7, §§14 and 15.3. Counting opposed traversals at radius three

Unsigned counts retain multiplicity. An opposite traversal at radius
three forces every occurrence in the other direction to be a first
step or forces every such occurrence to be a last step. The respective
bounds then count starts and ends. The argument works for arbitrary n.
-/

noncomputable section
open Function Set Classical Paper7.Threshold
namespace Paper7.TreeGame.Fine
variable {n : ℕ}

private theorem pass_bound (w : List (Palette n)) (u : X n → ℤ)
    (hu : ∀ z, 0 ≤ u z ∧ u z ≤ 1) (i : Palette n) (x : X n) :
    pass w u i x ≤ w.length := by
  induction w generalizing u with
  | nil => simp [pass]
  | cons c w ih =>
    have := ih (u ∘ turn c) (fun _ => hu _)
    have := hu x
    rw [pass,List.length_cons,Nat.cast_add,Nat.cast_one]
    split <;> omega

private theorem measurable_pass (w : List (Palette n)) {u : X n → ℤ}
    (hu : Measurable u) (i : Palette n) : Measurable (pass w u i) := by
  induction w generalizing u with
  | nil => exact measurable_const
  | cons c w ih =>
    apply Measurable.add _ (ih (hu.comp (continuous_turn c).measurable))
    by_cases e : c = i
    · simpa only [e,ite_true] using hu
    · simp only [e,ite_false]
      exact measurable_const

private theorem first_bound (w : List (Palette n)) (u : X n → ℤ) (hu : ∀ z, 0 ≤ u z)
    (i : Palette n) (x : X n)
    (first : ∀ z a b, w = a ++ i :: b → 0 < u z → run a.reverse z = x → a = []) :
    pass w u i x ≤ u x := by
  cases w with
  | nil => exact hu x
  | cons c w =>
    have tail : pass w (u ∘ turn c) i x ≤ 0 := by
      by_contra! pos
      obtain ⟨z,a,b,eq,hz,e⟩ := (pass_pos w _ (fun _ => hu _) i x).mp pos
      have bad := first (turn c z) (c::a) b (by rw [eq]; rfl) hz
        (by rw [List.reverse_cons,run_append,run_cons,run_nil,invol,e])
      contradiction
    rw [pass]
    have := hu x
    split <;> omega

private theorem last_bound (w : List (Palette n)) (u : X n → ℤ) (hu : ∀ z, 0 ≤ u z)
    (i : Palette n) (x : X n)
    (last : ∀ z a b, w = a ++ i :: b → 0 < u z → run a.reverse z = x → b = []) :
    pass w u i x ≤ ends w u (turn i x) := by
  induction w generalizing u with
  | nil => exact hu _
  | cons c w ih =>
    have tail := ih (u ∘ turn c) (fun _ => hu _) (fun z a b e hz at_x =>
      last (turn c z) (c::a) b (by rw [e]; rfl) hz
        (by rw [List.reverse_cons,run_append,run_cons,run_nil,invol,at_x]))
    rw [pass,ends]
    split
    · rename_i e
      subst c
      by_cases p : 0 < u x
      · obtain rfl := last x [] w rfl p (run_nil x)
        simp [pass,ends,invol i x]
      omega
    omega

namespace Choice
variable {r : ℕ} {f : X n → X n} (s : Choice n r f)

/-- §14. At a live color the unsigned traversal count is bounded and Borel. -/
theorem traffic_bounds (i : Palette n) :
    Measurable (s.traffic i) ∧ ∀ x, 0 ≤ s.traffic i x ∧ s.traffic i x ≤ s.routes.R := by
  refine ⟨?_,fun x => ⟨Finset.sum_nonneg (fun a _ =>
    pass_nonneg _ _ (fun z => (s.routes.bit a z).1) _ _),?_⟩⟩
  · unfold traffic
    exact Finset.measurable_sum _ fun a _ => measurable_pass _ (s.routes.borel a) _
  · unfold traffic Routes.R
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun a _ => pass_bound _ _ (s.routes.bit a) _ _

theorem net_eq_traffic (i : Palette n) (x : X n) :
    s.routes.net s.routes.R i x = s.traffic i (turn i x) - s.traffic i x := by
  unfold Routes.net traffic
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ =>
    pass_flow _ _ _ (by exact_mod_cast s.routes.le_R a) i x

variable {s : Choice n 3 f} {i : Palette n} {x : X n}

private theorem at_most_one (h : s.NormalAt) (hi : Injective f)
    (opp : s.Uses i (turn i x)) : s.traffic i x ≤ 1 := by
  obtain ⟨y,c,d,hy,ey⟩ := opp
  have le := (s.w y).property
  rw [hy,List.length_append,List.length_cons] at le
  have position (u : Word n 3) (z a b) (e : s.routes.word u = a ++ i :: b)
      (hz : 0 < s.routes.src u z) (ex : run a.reverse z = x) :
      (d.length = 2 ∧ a = []) ∨ (d.length = 0 ∧ b = []) := by
    have ez : s.w z = u := by
      change 0 < (if s.w z = u then (1 : ℤ) else 0) at hz
      split at hz
      · assumption
      omega
    change u.val.reverse = a ++ i :: b at e
    have word : (s.w z).val = b.reverse ++ i :: a.reverse := by
      rw [ez,← List.reverse_reverse u.val,e]
      simp [List.reverse_cons]
    have len := (s.w z).property
    rw [word,List.length_append,List.length_cons] at len
    have alt := Scores.opposition_three (a := a.reverse.length) (b := b.reverse.length)
      (c := d.length) (d := c.length) (by omega) (by omega)
      (h.2 _ _ _ _ _ _ _ word hy (by rw [ex]; exact ey.symm))
    simp only [List.length_reverse] at alt
    simp only [← List.length_eq_zero_iff]
    omega
  by_cases first : d.length = 2
  · rw [← s.one_start x]
    exact Finset.sum_le_sum fun a _ => first_bound _ _ (fun z => (s.routes.bit a z).1) _ _
      (fun z l b e hz ex => ((position a z l b e hz ex).resolve_right (by omega)).2)
  · apply le_trans _ (s.at_most_one_end hi (turn i x))
    exact Finset.sum_le_sum fun a _ => last_bound _ _ (fun z => (s.routes.bit a z).1) _ _
      (fun z l b e hz ex => ((position a z l b e hz ex).resolve_left (by omega)).2)

/-- §15.3. Exactly one crossing in each direction, hence zero net flow. -/
theorem NormalAt.opposed_counts (h : s.NormalAt) (hi : Injective f)
    (a : s.Uses i x) (b : s.Uses i (turn i x)) :
    s.traffic i x = 1 ∧ s.traffic i (turn i x) = 1 ∧ s.routes.net s.routes.R i x = 0 := by
  have := at_most_one h hi b
  have := at_most_one h hi (x := turn i x) (i := i) (by rw [invol]; exact a)
  have := (s.traffic_ne _ _).mpr a
  have := (s.traffic_ne _ _).mpr b
  rw [s.net_eq_traffic]
  omega

/-- Thus a positive edge has only forward traversals. -/
theorem NormalAt.only_forward (h : s.NormalAt) (hi : Injective f)
    (p : 0 < s.routes.net s.routes.R i x) :
    s.Uses i (turn i x) ∧ ¬ s.Uses i x := by
  by_cases e : s.Uses i x ∧ s.Uses i (turn i x)
  · exact (p.ne' (h.opposed_counts hi e.1 e.2).2.2).elim
  have a := (s.net_pos i x e).mp p
  exact ⟨a,fun b => e ⟨b,a⟩⟩

end Choice
end Paper7.TreeGame.Fine
