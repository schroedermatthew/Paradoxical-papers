import Paper9.TowerExtend
import Mathlib.Topology.ClopenBox

/-! §7.3. Schedule one clopen test and one group element per step.
Each is revisited with arbitrarily small error. Later stages preserve
the bounds, because they have fewer invariant probabilities. -/

open Set MeasureTheory TopologicalSpace
namespace Paper9.Tower
open Absorb
variable {X G : Type} [MetricSpace X] [Group G] [MulAction G X] [MeasurableSpace X]

def Balanced (R : X → X → Prop) (g : G) (U : Set X) (δ : ℝ) : Prop :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → Invariant R μ →
    |μ.real ((fun z => g • z) ⁻¹' U) - μ.real U| ≤ δ

/-- Only the clopen coboundary case of Lemma 19 is needed. -/
def Smoothing (G X : Type) [Group G] [MetricSpace X] [MulAction G X] [MeasurableSpace X] : Prop :=
  ∀ {R : X → X → Prop}, GTower G R → ∀ (g : G) (U : Set X), IsClopen U →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ S : X → X → Prop, GTower G S ∧ R ≤ S ∧ Balanced S g U δ

noncomputable def err (j : ℕ) := 1 / ((↑(j+1 : ℕ) : ℝ) + 1)

lemma err_pos (j : ℕ) : 0 < err j :=
  one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)

lemma err_lt (j : ℕ) : err j < 1 := by
  have p : (0 : ℝ) < ↑(j+1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  exact (div_lt_one (add_pos p one_pos)).mpr (lt_add_of_pos_left _ p)

lemma err_small {ε : ℝ} (p : 0 < ε) : ∃ j, err j < ε := by
  obtain ⟨j,h⟩ := exists_nat_one_div_lt p
  exact ⟨j,lt_of_le_of_lt (one_div_le_one_div_of_le
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
    (add_le_add_left (Nat.cast_le.mpr (Nat.le_succ j)) _)) h⟩

structure Schedule (G X : Type) [Group G] [MetricSpace X] [MulAction G X] [MeasurableSpace X] where
  T : ℕ → X → X → Prop
  good : ∀ n, GTower G (T n)
  inc : ∀ n, T n ≤ T (n+1)
  test : ∀ g : G, ∀ U : Set X, IsClopen U → ∀ j, ∃ n, Miss (T n) {g} (err j) ∧
    Balanced (T n) g U (err j)

variable [CompactSpace X] [TotallyDisconnectedSpace X] [Nonempty X]
    [Countable G] [ContinuousConstSMul G X]

lemma schedule_from {R : X → X → Prop} (hr : GTower G R)
    (cap : Capture G X) (sm : Smoothing G X) : ∃ D : Schedule G X, D.T 0 = R := by
  let : Countable (Clopens X) := Clopens.countable_iff_secondCountable.mpr inferInstance
  obtain ⟨p,hp⟩ := (countable_univ (α := G × Clopens X)).exists_eq_range univ_nonempty
  let V := {R : X → X → Prop // GTower G R}
  let a (i : ℕ) := (p i.unpair.1).1
  let b (i : ℕ) := (p i.unpair.1).2
  let d (i : ℕ) := err i.unpair.2
  have step (i : ℕ) (R : V) : ∃ S : V, R.val ≤ S.val ∧ Miss S.val {a i} (d i) ∧
      Balanced S.val (a i) (b i) (d i) := by
    obtain ⟨P,hP,le,mis⟩ := lemma18 cap R.property {a i} (err_pos i.unpair.2)
    obtain ⟨Q,hQ,le',bal⟩ := sm hP (a i) (b i) (b i).isClopen (d i) (err_pos _) (err_lt _)
    exact ⟨⟨Q,hQ⟩,le.trans le',mis.mono le',bal⟩
  choose f hf using step
  let t := Nat.rec (motive := fun _ => V) ⟨R,hr⟩ f
  refine ⟨⟨fun n => (t n).val,fun n => (t n).property,fun n => (hf n (t n)).1,?_⟩,rfl⟩
  intro g U h j
  have m : (g,(⟨U,h⟩ : Clopens X)) ∈ range p := hp ▸ mem_univ _
  obtain ⟨i,hi⟩ := m
  refine ⟨Nat.pair i j + 1,?_⟩
  simpa only [a,b,d,Nat.unpair_pair,hi] using! (hf (Nat.pair i j) (t (Nat.pair i j))).2

lemma schedule (cap : Capture G X) (sm : Smoothing G X) : Nonempty (Schedule G X) := by
  obtain ⟨D,_⟩ := schedule_from diagonal cap sm
  exact ⟨D⟩

end Paper9.Tower
