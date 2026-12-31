import Paper9.StabilizerWindow

/-! Agreement after the first usable common class and eventual
stability of the last usable level on larger stabilizers. -/

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace Paper9.Embed.Window
variable {X G : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {Y : Set X} {p : Lists G X Y} {O : ℕ → Set X} (w : Window p O)

theorem common {x y : X} (hx : x ∈ Y) (hy : y ∈ Y) (h : p.Merges x y) :
    ∀ᶠ m in atTop, images (w.list m m x) x = images (w.list m m y) y := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop n,w.eventually_allowed hx n] with m hm ha
  have step (k : ℕ) (hk : n ≤ k) :
      w.allowed k m x → images (w.list m (k+1) x) x = images (w.list m (k+1) y) y := by
    intro a
    have b : w.allowed k m y := by
      rw [w.criterion hy,← hn _ hk,← w.criterion hx]
      exact a
    rw [list,list,ite_eq_left a,ite_eq_left b,(w.patch k).correct _ _ a.1 hx,
      (w.patch k).correct _ _ b.1 hy,hn _ hk]
  suffices ∀ j, n+1 ≤ j → images (w.list m j x) x = images (w.list m j y) y from this m hm
  intro j hj
  induction hj with
  | refl => exact step n le_rfl ha
  | @step k h' ih =>
    have hk : n ≤ k := Nat.le_of_succ_le h'
    by_cases a : w.allowed k m x
    · exact step k hk a
    have b : ¬w.allowed k m y := by
      rw [w.criterion hy,← hn _ hk,← w.criterion hx]
      exact a
    rw [list,list,ite_eq_right a,ite_eq_right b]
    exact ih

theorem constant (x : X) (k : ℕ) :
    ∃ F, ∀ᶠ m in atTop, w.list m k x = F := by
  induction k with
  | zero => exact ⟨{1},Eventually.of_forall fun _ => rfl⟩
  | succ k ih =>
    by_cases e : ∃ m, w.allowed k m x
    · obtain ⟨m,hm⟩ := e
      refine ⟨(w.patch k).val m x,?_⟩
      filter_upwards [eventually_ge_atTop m] with i hi
      rw [list,ite_eq_left (w.persists hm hi),(w.patch k).stays _ _ hm.1 _ hi]
    obtain ⟨F,hf⟩ := ih
    refine ⟨F,?_⟩
    filter_upwards [hf] with m hm
    rw [list,ite_eq_right (fun a => e ⟨_,a⟩),hm]

theorem freeze (x : X) (k : ℕ) (h : ∀ n ≥ k, x ∉ O n) :
    ∃ F, F ⊆ available p k ∧ ∀ᶠ m in atTop, w.list m m x = F := by
  obtain ⟨F,hf⟩ := w.constant x k
  obtain ⟨i,hi⟩ := hf.exists
  refine ⟨F,by rw [← hi]; exact w.sub i k x,?_⟩
  filter_upwards [eventually_ge_atTop k,hf] with m hm e
  suffices ∀ j, k ≤ j → w.list m j x = F from this _ hm
  intro j hj
  induction hj with
  | refl => exact e
  | @step j hj ih =>
    have a : ¬w.allowed j m x := fun he => h _ hj ((w.patch j).inside m x he.1)
    rw [list,ite_eq_right a,ih]

end Paper9.Embed.Window
