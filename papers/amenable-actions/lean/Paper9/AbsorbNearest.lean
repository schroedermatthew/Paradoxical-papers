import Paper9.AbsorbReserve

/-! §6.1. For each point take a forbidden point at the earliest
possible tower level. If two inputs in a smaller class receive
different labels then both labels are forbidden points of that
smaller class. -/

open Set
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] {R : X → X → Prop} (A : Exhaustion R)
    (C : Set X)

def options (x : X) (m : ℕ) : Set X := {y | y ∈ C ∧ A.T m x y}

open scoped Classical in
noncomputable def first_hit (s : ℕ → Set X) (h : ∃ n, (s n).Nonempty) :=
  pick (s (Nat.find h)) (Nat.find_spec h)

lemma first_hit_spec {x : X} {m : ℕ} (h : ∃ n, (options A C x n).Nonempty)
    (hm : (options A C x m).Nonempty) :
    first_hit (options A C x) h ∈ options A C x m := by
  classical
  have a := pick_mem (Nat.find_spec h)
  exact ⟨a.1,A.mono (Nat.find_min' h hm) a.2⟩

lemma same_options {x y : X} {m : ℕ} (r : A.T m x y)
    (h : ¬ (options A C x m).Nonempty) : options A C x = options A C y := by
  funext i
  ext z
  by_cases e : m ≤ i
  · have t := (A.tower i).equiv
    exact ⟨fun hz => ⟨hz.1,t.trans (t.symm (A.mono e r)) hz.2⟩,
      fun hz => ⟨hz.1,t.trans (A.mono e r) hz.2⟩⟩
  · have t := (A.tower m).equiv
    exact iff_of_false (fun hz => h ⟨z,hz.1,A.mono (le_of_not_ge e) hz.2⟩)
      (fun hz => h ⟨z,hz.1,t.trans r (A.mono (le_of_not_ge e) hz.2)⟩)

lemma nearest (n : ℕ) (fallback : X → X)
    (constant : ∀ x y, A.T n x y → fallback x = fallback y) :
    ∃ f : X → X, (∀ x ∈ C, f x = x) ∧
      (∀ x, ¬ (options A C x n).Nonempty → f x = fallback x) ∧
      (∀ x, (options A C x n).Nonempty → f x ∈ C) ∧
      ∀ m ≤ n, ∀ x y, A.T m x y → f x ≠ f y → f x ∈ C ∧ A.T m x (f x) := by
  classical
  let g (s : ℕ → Set X) (z : X) :=
    if h : (s n).Nonempty then first_hit s ⟨n,h⟩ else z
  let f (x : X) := if x ∈ C then x else g (options A C x) (fallback x)
  have pick_at (m) (le : m ≤ n) (x) (h : (options A C x m).Nonempty) :
      f x ∈ options A C x m := by
    have hn : (options A C x n).Nonempty := by
      obtain ⟨z,hz,r⟩ := h
      exact ⟨z,hz,A.mono le r⟩
    by_cases a : x ∈ C
    · simpa only [f,ite_eq_left a] using
        (show x ∈ options A C x m from ⟨a,(A.tower m).equiv.refl x⟩)
    · simp only [f,ite_eq_right a,g,dite_eq_left hn]
      exact first_hit_spec A C _ h
  refine ⟨f,fun _ h => by simp [f,h],?_,fun x h => (pick_at n le_rfl x h).1,?_⟩
  · intro x h
    have a : x ∉ C := fun a => h ⟨x,a,(A.tower n).equiv.refl x⟩
    simp [f,a,g,h]
  · intro m le x y r ne
    apply pick_at m le
    by_contra miss
    have a : x ∉ C := fun a => miss ⟨x,a,(A.tower m).equiv.refl x⟩
    have b : y ∉ C := fun b => miss ⟨y,b,r⟩
    exact ne (by simp [f,a,b,same_options A C r miss,constant x y (A.mono le r)])

end Paper9.Absorb
