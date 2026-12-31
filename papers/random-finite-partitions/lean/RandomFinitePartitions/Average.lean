import RandomFinitePartitions.Tables
import Mathlib.MeasureTheory.Integral.Prod

/-! # §3. Average the finite rows and pay twice the cut probability -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Fixed
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}

variable {B : Geometry E} {r S : ℕ}

theorem Row.hasSum {x : X} {u : X → ℝ} (h : Row B S x u) : HasSum u 1 := by
  have p : HasSum u (∑ z ∈ (B.finite S x).toFinset, u z) := hasSum_sum_of_ne_finset_zero (s := (B.finite S x).toFinset)
    (f := u) fun z n => h.2.1 z fun w => n ((Set.Finite.mem_toFinset _).mpr w)
  simpa only [h.2.2] using p.summable.hasSum

theorem Row.bound {x : X} {u : X → ℝ} (h : Row B S x u) (z : X) : u z ≤ 1 := by
  have l := h.hasSum.summable.sum_le_tsum {z} (fun i _ => h.1 i)
  simpa [h.2.2] using l

theorem Row.dist_bound {x y : X} {u v : X → ℝ} (a : Row B S x u) (b : Row B S y v) :
    dist u v ≤ 2 := by
  have q := a.hasSum.add b.hasSum
  have l (z) : |u z - v z| ≤ u z + v z :=
    abs_sub_le_iff.mpr ⟨by linarith [b.1 z],by linarith [a.1 z]⟩
  refine ((Summable.of_nonneg_of_le (fun _ => abs_nonneg _) l q.summable).tsum_le_tsum l
    q.summable).trans ?_
  rw [q.tsum_eq]
  norm_num

def BorelRows (B : Geometry E) (r S : ℕ) (t : ℝ) :=
  0 ≤ t ∧ ∃ p : Kernel E, (∀ x z, z ∉ B.W S x → p.p x z = 0) ∧
    ∀ x y, y ∈ B.W r x → p.defect x y ≤ t

theorem average [StandardBorelSpace X] {t ε : ℝ} (tp : 0 ≤ t) (ep : 0 < ε)
    (h : ∀ Y : Set X, Y.Finite → Y.Nonempty → Rows B r S Y t)
    (J : Random E Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sep : ∀ x y, y ∈ B.W r x → J.sep μ x y ≤ ε) : BorelRows B r S (t+2*ε) := by
  obtain ⟨p,m,row,pair⟩ := assign J h
  let f (x z : X) (ω : Ω) := p ω x z
  let u (x z : X) := ∫ ω, f x z ω ∂μ
  have int (x z : X) : Integrable (f x z) μ := by
    have mf : Measurable (f x z) := m.comp (measurable_id.prodMk (measurable_const (a := (x,z))))
    apply (integrable_const (μ := μ) (1:ℝ)).mono' mf.aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg ((row ω x).1 z)]
      exact (row ω x).bound z
  have support (x z : X) (no : z ∉ B.W S x) : u x z = 0 := by
    simp [u,f,fun ω => (row ω x).2.1 z no]
  have total (x : X) : HasSum (u x) 1 := by
    let A := (B.finite S x).toFinset
    have outside (z : X) (n : z ∉ A) : z ∉ B.W S x :=
      fun w => n ((Set.Finite.mem_toFinset _).mpr w)
    have eq (ω) : ∑ z ∈ A, f x z ω = 1 :=
      (tsum_eq_sum (f := p ω x) (s := A) (fun z n => (row ω x).2.1 z (outside z n))).symm.trans
        (row ω x).2.2
    have one : ∑ z ∈ A, u x z = 1 := by
      unfold u
      rw [← integral_finsetSum A (fun z _ => int x z)]
      simp [eq]
    simpa only [one] using hasSum_sum_of_ne_finset_zero (s := A) (f := u x)
      (fun z n => support x z (outside z n))
  let q : Kernel E := {
    p := u
    test := (m.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
    pos := fun x z => integral_nonneg fun ω => (row ω x).1 z
    total := total
    sub := fun x z e => support x z fun w => e (B.sub _ _ _ w) }
  refine ⟨by linarith,q,support,?_⟩
  intro x y w
  let A := ((B.finite S x).union (B.finite S y)).toFinset
  have off (z : X) (n : z ∉ A) : z ∉ B.W S x ∧ z ∉ B.W S y :=
    not_or.mp (fun c => n ((Set.Finite.mem_toFinset _).mpr c))
  let g (z : X) (ω : Ω) := |f x z ω - f y z ω|
  have ig (z) : Integrable (g z) μ := ((int x z).sub (int y z)).abs
  let C := J.cut x y
  have mc : MeasurableSet C := J.cut_measurable _ _
  let a := C.indicator (fun _ => (2 : ℝ))
  have ia : Integrable a μ := (integrable_const _).indicator mc
  have point (ω : Ω) : ∑ z ∈ A, g z ω ≤ t + a ω := by
    have eq : ∑ z ∈ A, g z ω = dist (p ω x) (p ω y) := by
      apply Eq.symm
      apply tsum_eq_sum
      intro z n
      simp only [(row ω x).2.1 z (off z n).1,(row ω y).2.1 z (off z n).2,sub_self,abs_zero]
    rw [eq]
    by_cases e : ω ∈ C
    · rw [show a ω = 2 from Set.indicator_of_mem e _]
      exact ((row ω x).dist_bound (row ω y)).trans (le_add_of_nonneg_left tp)
    rw [show a ω = 0 from Set.indicator_of_notMem e _,add_zero]
    exact pair ω x y (not_not.mp e) w
  change (∑' z, |u x z - u y z|) ≤ _
  rw [tsum_eq_sum (s := A) (fun z n => by
    rw [support x z (off z n).1,support y z (off z n).2,sub_self,abs_zero])]
  calc
    _ ≤ ∑ z ∈ A, ∫ ω, g z ω ∂μ := by
      refine Finset.sum_le_sum fun z _ => ?_
      unfold u
      rw [← integral_sub (int x z) (int y z)]
      exact abs_integral_le_integral_abs
    _ = ∫ ω, ∑ z ∈ A, g z ω ∂μ := (integral_finsetSum A (fun z _ => ig z)).symm
    _ ≤ ∫ ω, t + a ω ∂μ := integral_mono (integrable_finsetSum _ fun z _ => ig z)
      ((integrable_const _).add ia) point
    _ ≤ _ := by
      rw [integral_add (integrable_const t) ia,integral_const]
      unfold a
      rw [integral_indicator mc,setIntegral_const,smul_eq_mul,smul_eq_mul]
      have b : μ.real C ≤ ε := sep x y w
      simp only [probReal_univ,one_mul]
      linarith

end RandomFinitePartitions.Fixed
