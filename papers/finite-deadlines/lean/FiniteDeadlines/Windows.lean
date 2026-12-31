import FiniteDeadlines.Fibers
import FiniteDeadlines.Dimension

/-! # §4.3. Counting names in a test window -/
noncomputable section
open scoped Classical
open MulAction Filter
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Data
variable (D : Data G X)

def window (m : ℕ) (x : X) := {y | D.E m x y ∧ D.B.close m x y}

theorem covers (x y : X) (o : orbitRel G X x y) :
    ∃ N, ∀ m ≥ N, y ∈ D.window m x := by
  obtain ⟨i,hi⟩ := D.reaches o
  obtain ⟨g,hg⟩ := (orbitRel G X).symm o
  obtain ⟨j,hj⟩ := D.B.full g
  exact ⟨max i j,fun _ le => ⟨D.inc ((le_max_left _ _).trans le) hi,
    g,D.B.mono ((le_max_right _ _).trans le) hj,hg⟩⟩

theorem nearby {m k : ℕ} {x y : X} {f : X → X} (hy : y ∈ D.window m x)
    (near : ∀ y, D.B.close (D.R m k y) y (f y)) :
    D.B.close (2*D.R m k x) x (f y) := by
  obtain ⟨g,hg,eg⟩ := hy.2
  obtain ⟨h,hh,eh⟩ := near y
  rw [← D.R_tail hy.1] at hh
  rw [two_mul]
  exact ⟨h*g,D.B.mul hh (D.B.mono (D.R_ge m k x) hg),by rw [mul_smul,eg,eh]⟩

theorem named {m k : ℕ} {x y : X} {f : X → X} (ok : D.Y m x) (hy : y ∈ D.window m x)
    (same : ∀ y, D.E m y (f y)) (near : ∀ y, D.B.close (D.R m k y) y (f y)) :
    D.name m k f y ∈ {C | C ∈ (D.μ (D.N m k x) x).cells (D.P (D.I m k x)) x ∧
      1/((D.d x:ℝ)+2) < (D.μ (D.N m k x) x).mass x C} := by
  have e := (D.E m).trans hy.1 (same y)
  have go : D.Y m (f y) := e.2.1.elim (fun h => h ▸ ok) And.right
  have spec := D.least_spec m (D.R m k x) (D.d x) x
  have hi := go (D.N m k x) spec.1
  rw [← D.fixed e.1,← (e.2.2 (D.N m k x) spec.1).1,← D.sample_tail e k] at hi
  obtain ⟨g,hg,eg⟩ := D.nearby hy near
  unfold name label
  rw [← D.I_tail hy.1,← D.N_tail hy.1,← D.sample_tail hy.1]
  apply heavy_nearby _ eg hi
  rw [show 2/((D.d x:ℝ)+2) - 1/((D.d x:ℝ)+2) = 1/((D.d x:ℝ)+2) by ring]
  exact spec.2 (D.N m k x) le_rfl g hg

theorem window_count {m k : ℕ} {x : X} {f : X → X} (ok : D.Y m x)
    (same : ∀ y, D.E m y (f y)) (near : ∀ y, D.B.close (D.R m k y) y (f y))
    (S : Setoid X) (glue : ∀ ⦃y z⦄, D.fiber m k f y z → D.B.close (2*D.R m k y) y z → S y z) :
    (cell S '' D.window m x).encard ≤ ↑(D.d x+1) := by
  refine le_trans (overlap_of_labels S _ (D.name m k f) _
    (fun _ h => D.named ok h same near) ?_) ((D.μ _ x).heavy _ x (D.d x))
  rintro y ⟨ea,g,hg,eg⟩ z ⟨eb,h,hh,eh⟩ eq
  apply glue ⟨(D.E m).trans ((D.E m).symm ea) eb,eq⟩
  rw [two_mul]
  have le := D.R_ge m k y
  exact ⟨h*g⁻¹,D.B.mul (D.B.mono le hh) (D.B.mono le (D.B.inv hg)),
    by rw [mul_smul,← eg,inv_smul_smul,eh]⟩

end Data
end FiniteDeadlines
