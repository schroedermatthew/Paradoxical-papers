import FiniteDeadlines.Net

/-! §3.1. Greedy maximal separated sets in the right invariant metric. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace FiniteDeadlines
variable {G : Type*} [Group G] [Countable G]

theorem separated (B : Balls G) (k : ℕ) :
    ∃ π : G → G, (∀ g, B.close k g (π g)) ∧
      ∀ g h, B.close k (π g) (π h) → π g = π h := by
  classical
  obtain ⟨a,onto⟩ := exists_surjective_nat G
  let far (g : G) (S : Set G) := ∀ h ∈ S, ¬ B.close k g h
  let u : ℕ → Set G := Nat.rec (motive := fun _ => Set G) ∅ (fun n S => if far (a n) S then insert (a n) S else S)
  have step (n : ℕ) : u (n+1) = @ite (Set G) (far (a n) (u n)) (Classical.propDecidable _) (insert (a n) (u n)) (u n) := rfl
  have mono : Monotone u := monotone_nat_of_le_succ fun n => by
    rw [step]
    split
    · exact subset_insert _ _
    exact le_rfl
  have near (g : G) : ∃ h ∈ ⋃ n, u n, B.close k g h := by
    obtain ⟨n,rfl⟩ := onto g
    rcases em (far (a n) (u n)) with e|e
    · exact ⟨a n,mem_iUnion.mpr ⟨n+1,by rw [step,ite_eq_left e]; exact mem_insert _ _⟩,
        B.stay _ _⟩
    unfold far at e
    push Not at e
    obtain ⟨h,hh,eh⟩ := e
    exact ⟨h,mem_iUnion.mpr ⟨n,hh⟩,eh⟩
  have sep (n) : ∀ g ∈ u n, ∀ h ∈ u n, B.close k g h → g = h := by
    induction n with
    | zero => exact fun _ h => False.elim h
    | succ n ih =>
      rw [step]
      split
      · rename_i yes
        rintro g (rfl|hg) h (rfl|hh) eq
        · rfl
        · exact (yes _ hh eq).elim
        · exact (yes _ hg (Balls.rev eq)).elim
        exact ih g hg h hh eq
      exact ih
  choose π mem hit using near
  refine ⟨π,hit,fun g h => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (mem g)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (mem h)
  exact sep (max i j) _ (mono (le_max_left _ _) hi) _ (mono (le_max_right _ _) hj)

end FiniteDeadlines
