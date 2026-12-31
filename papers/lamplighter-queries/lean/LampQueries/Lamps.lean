import LampQueries.Heavy

/-! # §3. Exposing the height and the lamps in order -/

open Finset
open scoped Classical
noncomputable section
namespace LampQueries

abbrev Lamps := ℤ → ℤ

def addLamp (j r : ℕ) (z : Lamps) : Lamps :=
  fun k => if k = j then z k + r else z k

/-- Expose the side information, height and first m lamps. -/
def trace {β : Type} (m : ℕ) (s : β) (h : ℤ) (z : Lamps) :=
  (s,h,fun i : Fin m => z i.val)

theorem trace_before {β : Type} (m r : ℕ) (s : β) (h : ℤ) (z : Lamps) :
    trace m s h (addLamp m r z) = trace m s h z := by
  unfold trace
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  have : (i.val : ℤ) ≠ m := by omega
  simp [addLamp,this]

theorem trace_more {β : Type} (m : ℕ) (s t : β) (h k : ℤ) (z w : Lamps) :
    trace (m+1) s h z = trace (m+1) t k w ↔
      (trace m s h z,z m) = (trace m t k w,w m) := by
  simp only [trace, Prod.mk.injEq,funext_iff]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,b,fun i => c i.castSucc⟩,c (Fin.last m)⟩
  · rintro ⟨⟨a,b,c⟩,d⟩
    refine ⟨a,b,fun i => ?_⟩
    by_cases e : i.val < m
    · exact c ⟨i.val,e⟩
    · simpa only [show i.val = m by omega] using d

namespace Law

variable {α β : Type} [Fintype α] {p : Law α} {n : ℕ}
    {S : α → β} {H : α → ℤ} {Z : α → Lamps}

def Stable (p : Law α) (n : ℕ) (S : α → β) (H : α → ℤ) (Z : α → Lamps) :=
  ∀ j : ℕ, j < n → ∀ r : ℕ, r < n → ∀ A : β → ℤ → Lamps → Prop,
    p.prob (fun i => A (S i) (H i) (Z i)) ≤
    p.prob (fun i => A (S i) (H i) (addLamp j r (Z i))) + 1/4

def seen (m : ℕ) (S : α → β) (H : α → ℤ) (Z : α → Lamps) :=
  fun i => trace m (S i) (H i) (Z i)

theorem Stable.earlier (st : p.Stable n S H Z) {j : ℕ} (hj : j < n) :
    p.Shift n (seen j S H Z) (fun i => Z i j) := by
  intro r hr A
  have g := st j hj r hr (fun s h z => A (trace j s h z) (z j))
  simp only [trace_before] at g
  simpa only [seen,addLamp,ite_true] using g

theorem Stable.gain_step (st : p.Stable n S H Z) (hn : 2 ≤ n) {j : ℕ} (hj : j < n) :
    (1/2:ℝ) * Real.log (n/2) ≤ p.gain (seen (j+1) S H Z) (seen j S H Z) := by
  have a := (st.earlier hj).information hn
  have b := p.mass_congr (seen (j+1) S H Z) (pair (seen j S H Z) (fun i => Z i j))
    (fun i k => trace_more j (S i) (S k) (H i) (H k) (Z i) (Z k))
  unfold gain at *
  simp_rw [b]
  exact a

/-- Conditional entropy of (Z,H) given S, written as a sum over the positive support. -/
def entropy (p : Law α) (S : α → β) (H : α → ℤ) (Z : α → Lamps) :=
  p.gain (fun i => (S i,H i,Z i)) S

/-- Lemma 5, first conclusion. Conditioning only on the earlier lamps
gives the same 1/4 test by projection of each shift. -/
theorem Stable.information (st : p.Stable n S H Z) (hn : 2 ≤ n) :
    (n/2:ℝ) * Real.log (n/2) ≤ p.entropy S H Z := by
  have lower (m : ℕ) (l : m ≤ n) :
      (m/2:ℝ) * Real.log (n/2) ≤ p.gain (seen m S H Z) S := by
    induction m with
    | zero =>
      simp only [Nat.cast_zero,zero_div,zero_mul]
      exact p.gain_nonneg _ _ (fun _ _ e => congrArg Prod.fst e)
    | succ m ih =>
      rw [p.chain _ (seen m S H Z) S,Nat.cast_succ]
      linarith [ih (by omega),st.gain_step hn l]
  unfold entropy
  rw [p.chain _ (seen n S H Z) S]
  suffices good : 0 ≤ p.gain (fun i => (S i,H i,Z i)) (seen n S H Z) from
    le_add_of_nonneg_of_le good (lower n le_rfl)
  exact p.gain_nonneg _ _ (fun _ _ e => congrArg
    (fun t : β × ℤ × Lamps => trace n t.1 t.2.1 t.2.2) e)

end Law
end LampQueries
