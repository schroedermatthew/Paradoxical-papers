import Paper9.EmbedDigits
import Mathlib.Data.Nat.Pairing

/-! §8.1. Encode a sequence of countable discrete labels by a binary
sequence with one marked place per row. Pairing the row and column
indices preserves eventual equality in both directions. -/

open Filter Topology
open scoped Classical
noncomputable section
namespace Paper9.Embed

def mark (a : ℕ → ℕ) (k : ℕ) : Bool := decide (a k.unpair.1 = k.unpair.2)

theorem mark_pair (a : ℕ → ℕ) (n : ℕ) : mark a (Nat.pair n (a n)) = true := by
  simp [mark]

theorem mark_read {a b : ℕ → ℕ} {l : ℕ} (e : ∀ k ≥ l, mark a k = mark b k) :
    ∀ n ≥ l, a n = b n := by
  intro n hn
  have h := (e _ (hn.trans (Nat.left_le_pair n (a n)))).symm.trans (mark_pair a n)
  symm
  simpa [mark] using h

theorem mark_tail {a b : ℕ → ℕ} (h : ∀ᶠ n in atTop, a n = b n) :
    E0 (mark a) (mark b) := by
  obtain ⟨l,hl⟩ := eventually_atTop.mp h
  have avoid (p : ℕ → ℕ) : ∀ᶠ k in atTop, ∀ n ∈ Finset.range l, Nat.pair n (p n) < k :=
    (Finset.range l).eventually_all.mpr fun n _ => eventually_gt_atTop _
  apply eventually_atTop.mp
  filter_upwards [avoid a,avoid b] with k ha hb
  by_cases hk : k.unpair.1 ≥ l
  · simp only [mark,hl _ hk]
  have test (p : ℕ → ℕ) (hp : ∀ n ∈ Finset.range l, Nat.pair n (p n) < k) :
      p k.unpair.1 ≠ k.unpair.2 := by
    intro e
    have le := hp _ (Finset.mem_range.mpr (lt_of_not_ge hk))
    rw [e,Nat.pair_unpair] at le
    exact lt_irrefl _ le
  simp [mark,test a ha,test b hb]

theorem encode {X : Type} [TopologicalSpace X] (E : X → X → Prop)
    {B : ℕ → Type} [∀ n, Countable (B n)] (b : ∀ n, X → B n)
    (lc : ∀ n, LC (b n)) (inj : ∀ x y, (∀ n, b n x = b n y) → x = y)
    (tail : ∀ x y, E x y ↔ ∀ᶠ n in atTop, b n x = b n y) : EmbedsE0 E := by
  choose c hc using fun n => Countable.exists_injective_nat (B n)
  let a (x : X) (n : ℕ) := c n (b n x)
  refine ⟨fun x => mark (a x),continuous_pi (fun k => ?_),?_,?_⟩
  · apply LC.continuous
    intro x
    filter_upwards [lc k.unpair.1 x] with y he
    change decide (c _ (b _ y) = _) = decide (c _ (b _ x) = _)
    rw [he]
  · intro x y h
    exact inj x y fun n => hc n (mark_read (a := a x) (b := a y)
      (l := 0) (fun k _ => congrFun h k) n (Nat.zero_le _))
  · intro x y
    rw [tail]
    constructor
    · exact fun h => mark_tail (h.mono fun n he => congrArg (c n) he)
    · rintro ⟨l,h⟩
      exact eventually_atTop.mpr ⟨l,fun n hn => hc n (mark_read h n hn)⟩

end Paper9.Embed
