import FiniteDeadlines.Radii
import FiniteDeadlines.Labels

/-! # §4.3. Labeling an old class and bounding a fiber before splitting -/
noncomputable section
open scoped Classical
open MulAction Filter
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Data
variable (D : Data G X)

def N (m k : ℕ) (x : X) := D.least m (D.R m k x) (D.d x) x
def I (m k : ℕ) (x : X) := D.t (D.N m k x) x

theorem N_tail {m : ℕ} {x y : X} (e : D.E m x y) (k : ℕ) : D.N m k x = D.N m k y := by
  rw [N,N,D.R_tail e,D.fixed e.1,D.least_tail e]

theorem I_tail {m : ℕ} {x y : X} (e : D.E m x y) (k : ℕ) : D.I m k x = D.I m k y := by
  rw [I,I,← D.N_tail e]
  exact (e.2.2 _ (D.least_spec _ _ _ _).1).1

theorem sample_tail {m : ℕ} {x y : X} (e : D.E m x y) (k : ℕ) :
    D.μ (D.N m k x) x = D.μ (D.N m k x) y :=
  (e.2.2 _ (D.least_spec _ _ _ _).1).2.2

theorem mN [Countable G] (m k : ℕ) : Measurable (D.N m k) := D.mleast m (D.mR m k)
theorem mI [Countable G] (m k : ℕ) : Measurable (D.I m k) := vary (D.mN m k) D.mt

def label (m k : ℕ) (f : X → X) (x : X) :=
  (D.μ (D.N m k x) x).pick (D.P (D.I m k x)) (f x)

def name (m k : ℕ) (f : X → X) (x : X) :=
  cell (D.P (D.I m k x)) (D.label m k f x)

def fiber (m k : ℕ) (f : X → X) : Setoid X := D.E m ⊓ Setoid.ker (D.name m k f)

theorem fiber_iff {m : ℕ} {x y : X} (k : ℕ) (f : X → X) :
    D.fiber m k f x y ↔ D.E m x y ∧
      D.P (D.I m k x) (D.label m k f x) (D.label m k f y) := by
  change D.E m x y ∧ D.name m k f x = D.name m k f y ↔ _
  apply and_congr_right
  intro e
  rw [name,name,← D.I_tail e]
  exact ⟨fun h => h.symm.subset ((D.P _).refl _),cell_eq⟩

theorem fiber_bound {m k : ℕ} (f : X → X)
    (hf : ∀ x, D.B.close (D.R m k x) (f x) x) (x : X) :
    (cell (D.fiber m k f) x).encard ≤
      ↑(D.q (D.N m k x) x * (D.B.K (D.R m k x)).card) := by
  let n := D.N m k x
  let i := D.I m k x
  let A := {z | D.P i (D.label m k f x) ((D.μ n x).pick (D.P i) z)}
  have count : A.encard ≤ ↑(D.q n x) :=
    ((D.μ n x).pick_count (D.P i) (D.size i) _).trans (Nat.cast_le.mpr (D.q_ge n x))
  let act (z : X × G) := z.2 • z.1
  have sub : cell (D.fiber m k f) x ⊆ act '' (A ×ˢ (D.B.K (D.R m k x) : Set G)) := by
    intro y h
    obtain ⟨e,rel⟩ := (D.fiber_iff k f).mp h
    obtain ⟨g,hg,eq⟩ := hf y
    rw [← D.R_tail e] at hg
    refine ⟨(f y,g),⟨?_,hg⟩,eq⟩
    unfold label at rel
    rw [← D.N_tail e,← D.I_tail e,← D.sample_tail e] at rel
    exact rel
  refine (Set.encard_le_encard sub).trans ((Set.encard_image_le _ _).trans ?_)
  rw [Set.encard_prod,Set.encard_coe_eq_coe_finsetCard,ENat.natCast_mul]
  exact mul_le_mul_of_nonneg_right count zero_le

variable [Countable G] [StandardBorelSpace X] [MeasurableConstSMul G X]

theorem fiber_test (m k : ℕ) {f : X → X} (hf : Measurable f) :
    Measurable fun z : X × X => D.fiber m k f z.1 z.2 := by
  have ml : Measurable (D.label m k f) :=
    vary ((D.mN m k).prodMk (D.mI m k))
      (f := fun z x => (D.μ z.1 x).pick (D.P z.2) (f x)) fun z =>
        (D.weights z.1).picked (D.graph z.2) hf
  simp_rw [fiber_iff]
  exact (D.test m).and (vary ((D.mI m k).comp measurable_fst)
    (f := fun i (z : X × X) => D.P i (D.label m k f z.1) (D.label m k f z.2))
    fun i => (D.graph i).comp ((ml.comp measurable_fst).prodMk (ml.comp measurable_snd)))

end Data
end FiniteDeadlines
