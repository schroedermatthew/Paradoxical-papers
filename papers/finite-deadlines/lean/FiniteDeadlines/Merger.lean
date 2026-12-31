import FiniteDeadlines.Windows
import FiniteDeadlines.Representatives
import FiniteDeadlines.Pieces

/-! # §4.3. Retaining earlier mergers and obtaining the finite-index exhaustion -/
noncomputable section
open scoped Classical
open MulAction Filter
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Data
variable (D : Data G X)

structure Stage (m : ℕ) where
  H : Setoid X
  test : Measurable fun z : X × X => H z.1 z.2
  fin : ∀ x, (cell H x).Finite
  sub : ∀ ⦃x y⦄, H x y → D.E m x y
  diam : ∀ ⦃x y⦄, H x y → D.B.close (D.R m m x) x y
  overlap : ∀ x, 0 < m → D.Y m x → (cell H '' D.window m x).encard ≤ ↑(D.d x+1)

variable [StandardBorelSpace X]
def zero : D.Stage 0 where
  H := Setoid.ker id
  test := measurable_fst.eq measurable_snd
  fin x := (Set.finite_singleton x).subset fun _ h => Eq.symm h
  sub := by
    intro x y (h : x = y)
    exact h ▸ (D.E 0).refl _
  diam := by
    intro x y (h : x = y)
    exact ⟨1,D.B.one _,(one_smul G x).trans h⟩
  overlap := by intro _ h; omega

variable [Countable G] [MeasurableConstSMul G X]

theorem advance {k : ℕ} (A : D.Stage k) :
    ∃ C : D.Stage (k+1), ∀ ⦃x y⦄, A.H x y → C.H x y := by
  let m := k+1
  have sub {x y} (h : A.H x y) : D.E m x y := D.inc (Nat.le_succ _) (A.sub h)
  have diam {x y} (h : A.H x y) : D.B.close (D.R m k x) x y := by
    obtain ⟨g,hg,eq⟩ := A.diam h
    exact ⟨g,D.B.mono (D.R_mono (Nat.le_succ k) k x) hg,eq⟩
  obtain ⟨f,mf,mem,constant⟩ := representatives A.H A.test A.fin
    (G := G) (fun _ _ h => (A.sub h).1)
  have near (x) := diam (mem x)
  have back (x) : D.B.close (D.R m k x) (f x) x := by
    obtain ⟨g,hg,eq⟩ := near x
    exact ⟨g⁻¹,D.B.inv hg,inv_smul_eq_iff.mpr eq.symm⟩
  have bound (x) := Set.encard_le_coe_iff_finite_ncard_le.mp (D.fiber_bound f back x)
  obtain ⟨S,ms,inside,glue,dist⟩ := D.B.split (D.fiber m k f) (fun x => 2 * D.R m k x)
    ((measurable_of_countable (fun a : ℕ => 2*a)).comp (D.mR m k))
    (fun e => congrArg (2*·) (D.R_tail e.1 k)) (D.fiber_test m k mf)
    (fun x => (bound x).1)
  have finite (x) : (cell S x).Finite := (bound x).1.subset fun _ h => inside h
  have step {x y} (h : S x y) : D.B.close (D.R m (k+1) x) x y := by
    obtain ⟨g,hg,eq⟩ := dist h
    exact ⟨g,D.B.mono (Nat.mul_le_mul_left _ (bound x).2) hg,eq⟩
  refine ⟨⟨S,ms,finite,fun _ _ h => (inside h).1,fun _ _ h => step h,
    fun _ _ ok => D.window_count ok (fun y => sub (mem y)) near S glue⟩,?_⟩
  intro x y h
  apply glue
  · refine ⟨sub h,?_⟩
    change D.name m k f x = D.name m k f y
    unfold name label
    rw [D.I_tail (sub h),D.sample_tail (sub h),D.N_tail (sub h),constant h]
  obtain ⟨g,hg,eq⟩ := diam h
  exact ⟨g,D.B.mono (show D.R m k x ≤ 2*D.R m k x by omega) hg,eq⟩

def levels : ∀ m, D.Stage m :=
  Nat.rec (motive := D.Stage) D.zero fun _ A => (D.advance A).choose

theorem tower : Tower G (fun m => (D.levels m).H) where
  test n := (D.levels n).test
  finite n := (D.levels n).fin
  inc := by
    intro i j le x y h
    induction j, le using Nat.le_induction with
    | base => exact h
    | succ j _ ih => exact (D.advance (D.levels j)).choose_spec ih
  inside := fun {i _ _} h => ((D.levels i).sub h).1

include D in
theorem hyperfinite : Hyperfinite G X := by
  apply hyperfinite_of_local D.tower D.window D.covers
  intro x
  obtain ⟨n,hn⟩ := eventually_atTop.1 (D.success x)
  exact ⟨D.d x,n+1,fun m hm => (D.levels m).overlap x (by omega)
    (fun i hi => hn i (by omega))⟩

end Data
end FiniteDeadlines
