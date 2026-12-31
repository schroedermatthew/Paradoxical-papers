import Paper9.AbsorbPasting
import Mathlib.Analysis.SpecificLimits.Basic

/-! §6.1. Choose later levels with room for the next split and
compose the assignments. Equal labels stay equal. Distinct labels
in an old class stay in that class and approach the thin set. -/

open Set Filter Topology
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] {R : X → X → Prop} {A : Exhaustion R} {C : Set X}

noncomputable def around (C : Set X) (i : ℕ) := ⋃ y ∈ C, Metric.ball y (1 / ((i : ℝ)+1))

lemma around_finite (hc : IsClosed C) {B : Set X} (fb : B.Finite) :
    ∀ᶠ i in atTop, ∀ z ∈ B, z ∈ around C i → z ∈ C := by
  apply fb.eventually_all.mpr
  intro z _
  by_cases h : z ∈ C
  · exact Eventually.of_forall fun _ _ => h
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds h)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds pos)] with i hi
  intro a
  obtain ⟨y,hy,b⟩ := mem_iUnion₂.mp a
  exact (sub (Metric.mem_ball'.mpr ((Metric.mem_ball.mp b).trans hi)) hy).elim

structure Labels (A : Exhaustion R) (C : Set X) where
  k : ℕ → ℕ
  inc : StrictMono k
  f : ℕ → X → X
  cont : ∀ i, Continuous (f i)
  move : ∀ i z, A.T (k (i+1)) z (f i z)
  rule : ∀ i x, Rule A C (around C i) (k i) (fiber (A.T (k (i+1))) x) (f i)

lemma build_labels [CompactSpace X] [Nonempty X] [TotallyDisconnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] (A : Exhaustion R) (hr : MinimalAF R)
    (hc : IsClosed C) (ht : Thin R C) : Nonempty (Labels A C) := by
  have step (i n : ℕ) : ∃ k > n, ∃ g : X → X, Continuous g ∧ (∀ z, A.T k z (g z)) ∧
      ∀ x, Rule A C (around C i) n (fiber (A.T k) x) g := by
    obtain ⟨N,hN⟩ := class_bound (A.tower n)
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have p : 0 < N := (positive (A.tower n) x₀).trans_le (hN x₀).2
    obtain ⟨k,lt,b⟩ := room A hr.eqv hc ht (Nat.mul_pos (by decide : 0 < 2) p) n
    have o : IsOpen (around C i) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have cw : C ⊆ around C i := fun y hy => mem_iUnion₂.mpr ⟨y,hy,Metric.mem_ball_self
      (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos))⟩
    exact ⟨k,lt,paste_rule lt.le hc o cw (fun x => assign A C n k x p hN (b x))⟩
  choose next hnext using step
  let k := Nat.rec (motive := fun _ => ℕ) 0 next
  choose f cf mf rf using fun i => (hnext i (k i)).2
  exact ⟨k,strictMono_nat_of_lt_succ (fun i => (hnext i (k i)).1),f,cf,mf,rf⟩

namespace Labels
variable (D : Labels A C)

def q : ℕ → X → X
  | 0 => id
  | i+1 => D.f i ∘ q i

lemma cont_q (i) : Continuous (D.q i) := by
  induction i with
  | zero => exact continuous_id
  | succ i ih => exact (D.cont i).comp ih

lemma move_q (i) (x) : A.T (D.k i) x (D.q i x) := by
  induction i with
  | zero => exact (A.tower _).equiv.refl _
  | succ i ih =>
    exact (A.tower _).equiv.trans (A.mono (D.inc.monotone (Nat.le_succ i)) ih) (D.move i _)

lemma fixed (i) {x} (hx : x ∈ C) : D.q i x = x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [q,Function.comp_apply,ih]
    exact (D.rule i x).fixed _ ((A.tower _).equiv.refl _) hx

lemma stay {i j} (le : i ≤ j) {x y} (h : A.T (D.k i) x y) (ne : D.q j x ≠ D.q j y) :
    A.T (D.k i) x (D.q j x) := by
  induction le generalizing x y with
  | refl => exact D.move_q i _
  | @step j le ih =>
    have neq : D.q j x ≠ D.q j y := fun e => ne (congrArg (D.f j) e)
    have t := (A.tower (D.k i)).equiv
    have a := ih h neq
    have b := ih (t.symm h) neq.symm
    have r := t.trans (t.symm a) (t.trans h b)
    have v := (D.rule j (D.q j x)).track _ (D.inc.monotone le) _ ((A.tower _).equiv.refl _)
      _ (A.mono (D.inc.monotone (le_trans le (Nat.le_succ j))) r) r ne
    exact t.trans a v.2

lemma close {i j} (le : i ≤ j) {x y} (h : A.T (D.k i) x y) (ne : D.q (j+1) x ≠ D.q (j+1) y) :
    D.q (j+1) x ∈ around C j := by
  have neq : D.q j x ≠ D.q j y := fun e => ne (congrArg (D.f j) e)
  have t := (A.tower (D.k i)).equiv
  have r := t.trans (t.symm (D.stay le h neq)) (t.trans h (D.stay le (t.symm h) neq.symm))
  exact ((D.rule j (D.q j x)).track _ (D.inc.monotone le) _ ((A.tower _).equiv.refl _)
    _ (A.mono (D.inc.monotone (le_trans le (Nat.le_succ j))) r) r ne).1

end Labels
end Paper9.Absorb
