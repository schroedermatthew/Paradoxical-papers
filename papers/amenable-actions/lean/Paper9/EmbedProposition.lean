import Paper9.EmbedSeparation

/-! §8.2, Proposition 23. Arbitrarily varying finite dimension
bounds suffice along the exhaustion. -/

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace Paper9.Embed
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [Countable G]

theorem last_column (f : ℕ → ℕ) (e : ℕ → Prop) (k : ℕ)
    (h : ∀ n ≥ k, f (n+1) ≤ f n ∧ (e n → f (n+1) < f n)) :
    ∀ᶠ n in atTop, ¬e n := by
  have ex : ∃ i, ∃ n ≥ k, f n = i := ⟨_,k,le_rfl,rfl⟩
  obtain ⟨j,hj,e'⟩ := Nat.find_spec ex
  filter_upwards [eventually_ge_atTop j] with n hn
  have a : f n ≤ f j := by
    induction hn with
    | refl => exact le_rfl
    | @step n h' ih => exact (h _ (hj.trans h')).1.trans ih
  intro b
  have lt := lt_of_lt_of_le ((h _ (hj.trans hn)).2 b) a
  rw [e'] at lt
  exact Nat.find_min ex lt ⟨n+1,by omega,rfl⟩

theorem proposition23_rows (D : ℕ → Subgroup G) (le : Monotone D)
    (ex : ∀ g, ∃ n, g ∈ D n) (dim : ∀ n, ∃ b, DimRows G X (D n) b) :
    PropertyQ G X := by
  choose b hb using dim
  let I := fun n => (seg n).filter (fun g => g ∈ D n)
  have hi (n : ℕ) : Within (I n) (D n) := fun _ h => (mem_filter.mp h).2
  let T := fun n => Stage G X (D n) (b n) (b (n+1))
  obtain ⟨s₀,h₀,_⟩ := Stage.construct (hb 0) (b 1)
    (fun _ => ∅) (le_refl _) (I 0) (hi 0)
  choose next hn using fun n (s : T n) =>
    Stage.next (hb (n+1)) (b (n+2)) s (le (Nat.le_succ _)) (I (n+1)) (hi (n+1))
  let s : ∀ n, T n := Nat.rec (motive := T) s₀ next
  have hst (n : ℕ) : (s (n+1)).extendsStage (s n) := (hn n (s n)).2
  have incl (n : ℕ) : I n ⊆ (s n).a.A := by
    cases n with
    | zero => exact h₀
    | succ n => exact (hn n (s n)).1
  refine ⟨fun n => (s n).final,fun n => (s n).moves,
    fun n => (s n).equivalence,fun n => (s n).bound,fun n => (s n).clopen,?_⟩
  rintro x y ⟨g,rfl⟩
  obtain ⟨i,gi⟩ := ex g
  let k := i + idx g + 1
  have each (n : ℕ) (h : n ≥ k) : g ∈ (s n).a.A :=
    incl n (mem_filter.mpr ⟨mem_seg.mpr (by omega),le (by omega : i ≤ n) gi⟩)
  let loss n := (s n).loss x (g • x)
  have stop : ∀ᶠ n in atTop, 0 ∉ loss n := by
    apply last_column (fun n => (loss n).card) _ k
    intro n h
    have d := (s (n+1)).drops (s n) (hst n) (each _ h) x
    exact ⟨d.trans (card_le_card (erase_subset _ _)),fun e =>
      lt_of_le_of_lt d (card_erase_lt_of_mem e)⟩
  apply eventually_atTop.mp
  filter_upwards [stop,eventually_ge_atTop k] with n h hk
  exact (s n).output (each n hk) x h

end Paper9.Embed
