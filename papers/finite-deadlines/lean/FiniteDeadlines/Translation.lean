import FiniteDeadlines.Balls
import Mathlib.Tactic.Linarith

/-! # §§1–2. Right translation and the two inequalities in (7) -/

noncomputable section
open scoped Classical
open MulAction Filter
namespace FiniteDeadlines

variable {G X : Type*} [Group G] [MulAction G X]

/-- Equation (1), in the uniform epsilon formulation. -/
def Sample.small (μ : Sample G) (h : G) (ε : ℝ) : Prop :=
  ∀ A : Set G, |μ.mass h A - μ.mass 1 A| < ε

def Reiter (μ : ℕ → Sample G) :=
  ∀ h : G, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (μ n).small h ε

theorem Sample.move {μ : Sample G} {h : G} {ε : ℝ} (sm : μ.small h ε)
    (x : X) (C : Set X) : |μ.mass (h • x) C - μ.mass x C| < ε := by
  simpa [Sample.mass,smul_eq_mul,mul_smul] using sm {g | g • x ∈ C}

theorem Sample.mass_le (μ : Sample G) (R : Setoid X) (x y : X) :
    μ.mass x (cell R y) ≤ μ.M R x := by
  by_cases mem : cell R y ∈ μ.cells R x
  · exact Finset.le_sup' _ mem
  rw [μ.mass_off_sample R x y mem]
  obtain ⟨C,hC⟩ := μ.cells_nonempty R x
  exact (μ.mass_nonneg x C).trans (Finset.le_sup' _ hC)

theorem Sample.move_M {μ : Sample G} {h : G} {ε : ℝ} (sm : μ.small h ε)
    (x : X) (R : Setoid X) : |μ.M R (h • x) - μ.M R x| < ε := by
  have top (z : X) : ∃ y, μ.M R z = μ.mass z (cell R y) := by
    obtain ⟨C,hC,e⟩ := Finset.exists_mem_eq_sup' (μ.cells_nonempty R z) (μ.mass z)
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hC
    exact ⟨a • z,e⟩
  obtain ⟨a,ha⟩ := top x
  obtain ⟨b,hb⟩ := top (h • x)
  rw [abs_lt]
  constructor
  · linarith [(abs_lt.mp (Sample.move sm x (cell R a))).1,μ.mass_le R (h • x) a]
  · linarith [(abs_lt.mp (Sample.move sm x (cell R b))).2,μ.mass_le R x b]

theorem stable_score {μ : ℕ → Sample G} (r : Reiter μ) (P : ℕ → Setoid X)
    {t : ℕ → X → ℕ} (a : Agrees G t) (x y : X) (o : orbitRel G X x y)
    (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ n in atTop, |(μ n).M (P (t n x)) x - (μ n).M (P (t n y)) y| < ε := by
  obtain ⟨N,hn⟩ := a o
  obtain ⟨h,rfl⟩ := o
  filter_upwards [r h ε pos,eventually_ge_atTop N] with n sm ge
  rw [hn n ge]
  exact Sample.move_M sm y _

/-- Plug a countable Borel index into a family of Borel maps. -/
theorem vary {Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {i : X → I} (hi : Measurable i) {f : I → X → Y} (hf : ∀ n, Measurable (f n)) :
    Measurable fun x => f (i x) x :=
  (measurable_from_prod_countable_right (f := fun z : I × X => f z.1 z.2) hf).comp
    (hi.prodMk measurable_id)

end FiniteDeadlines
