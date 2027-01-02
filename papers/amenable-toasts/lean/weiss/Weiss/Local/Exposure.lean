import Weiss.Local.Scores
import Weiss.Local.Borel

/-! # Parallel exposure on one color

Each chart sees at most one active variable in its own fiber. Each test
also uses at most one active variable. Thus at a touched test the score
changes once for each menu index, in precisely the chart containing
the exposed variable.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset

namespace Weiss.Local.Charts
open Shearer

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    {T : Finset G} {n d : ℕ} (C : Charts T X n d) (s : Scores X n)
    (k : ℕ) (r : X → X → ℝ)

def active (i : Fin n) (y : X) : Finset X :=
  (C.fiber i y).filter fun v => (C.c v).val = k

/-- The change at a test due to the exposure at v, in the chart of
index i containing v. -/
def changeAt (i : Fin n) (v x : X) : ℝ :=
  if x ∈ sites T v then
    s i (C.z v i) x * r v x / C.charge s (r v) v i - s i (C.z v i) x
  else 0

def alter : Scores X n :=
  fun i y x => s i y x + ∑ v ∈ C.active k i y, C.changeAt s r i v x

theorem active_single {i : Fin n} {y v : X} (hv : v ∈ C.active k i y) :
    C.active k i y = {v} := by
  refine eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw => ?_⟩
  obtain ⟨hwf, hwk⟩ := mem_filter.mp hw
  obtain ⟨hvf, hvk⟩ := mem_filter.mp hv
  exact C.sep_fiber hwf hvf (Fin.ext (hwk.trans hvk.symm))

theorem alter_eq {i : Fin n} {v : X} (hv : (C.c v).val = k) :
    C.alter s k r i (C.z v i) =
      update (FOne.Adj (T*T)) (C.tests i (C.z v i)) (sites T v) (s i (C.z v i)) (r v) := by
  have hm : v ∈ C.active k i (C.z v i) := mem_filter.mpr ⟨C.mem_fiber.mpr rfl, hv⟩
  funext x
  rw [alter, C.active_single k hm, sum_singleton, changeAt, update]
  by_cases h : x ∈ sites T v
  · rw [if_pos h, if_pos h, add_sub_cancel]
    rfl
  · simp [h]

theorem valid_alter (hs : C.Valid s) (hr : ∀ v x, 0 ≤ r v x) :
    C.Valid (C.alter s k r) := by
  intro i y
  rcases (C.active k i y).eq_empty_or_nonempty with he | ⟨v,hv⟩
  · have hf : C.alter s k r i y = s i y := by
      funext x
      simp only [alter, he, sum_empty, add_zero]
    rw [hf]
    exact hs i y
  obtain ⟨hvy, hvk⟩ := mem_filter.mp hv
  rw [← C.mem_fiber.mp hvy, C.alter_eq s k r hvk]
  exact admissible_update (overlap_symm C.symm) (hs _ _) (C.subset_tests v i)
    (fun _ hx _ hy _ => overlap C.symm hx hy) (fun x _ => hr v x)

theorem alter_fixed (x : X) (i : Fin n) (y : X)
    (h : ∀ v ∈ sites T x, (C.c v).val = k → C.z v i ≠ y) :
    C.alter s k r i y x = s i y x := by
  unfold alter
  refine add_eq_left.mpr (sum_eq_zero fun v hv => ?_)
  obtain ⟨hvf, hvk⟩ := mem_filter.mp hv
  have hx : x ∉ sites T v := fun h' => h v (sites_rev C.symm h') hvk (C.mem_fiber.mp hvf)
  exact if_neg hx

theorem mass_fixed (x : X) (h : ∀ v ∈ sites T x, (C.c v).val ≠ k) :
    C.mass (C.alter s k r) x = C.mass s x := by
  refine prod_congr rfl fun i _ => prod_congr rfl fun y _ => ?_
  exact C.alter_fixed s k r x i y fun v hv hvk => (h v hv hvk).elim

theorem mass_touch {x v : X} (hv : v ∈ sites T x) (hvk : (C.c v).val = k) :
    C.mass (C.alter s k r) x =
      C.mass s x * ((r v x)^n / ∏ i, C.charge s (r v) v i) := by
  have hpart (i : Fin n) : (∏ y ∈ C.seen x i, C.alter s k r i y x) =
      (∏ y ∈ C.seen x i, s i y x) * (r v x / C.charge s (r v) v i) := by
    let g (y : X) := if y = C.z v i then r v x / C.charge s (r v) v i else 1
    have he : (∏ y ∈ C.seen x i, g y) = r v x / C.charge s (r v) v i := by
      unfold g
      rw [prod_ite_eq' _ _ (fun _ => r v x / C.charge s (r v) v i), if_pos (C.center_seen hv i)]
    rw [← he, ← prod_mul_distrib]
    refine prod_congr rfl fun y _ => ?_
    by_cases hy : y = C.z v i
    · subst y
      rw [C.alter_eq s k r hvk, update, if_pos (sites_rev C.symm hv)]
      simp only [g, if_true, ← mul_div_assoc, charge]
    · have hf (w : X) (hw : w ∈ sites T x) (hwk : (C.c w).val = k) : C.z w i ≠ y := by
        rw [C.sep_sites hw hv (Fin.ext (hwk.trans hvk.symm))]
        exact Ne.symm hy
      rw [C.alter_fixed s k r x i y hf]
      simp [g, hy]
  unfold mass
  simp_rw [hpart]
  rw [prod_mul_distrib, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]

variable [StandardBorelSpace X]

theorem borel_alter (hs : BorelScores s) (hr : Measurable (fun p : X × X => r p.1 p.2)) :
    BorelScores (C.alter s k r) := by
  intro i
  have hA : Family Measurable (fun p : X × X => C.active k i p.1) :=
    (C.fiber_family i measurable_fst).filter (p := fun _ v => (C.c v).val = k)
      fun _ hv => (measurable_active C.coloring k).preimage hv
  have hterm (v : X × X → X) (hv : Measurable v) :
      Measurable (fun p => C.changeAt s r i (v p) p.2) := by
    have hz := (hs i).comp (((C.centers i).comp hv).prodMk measurable_snd)
    have hd := (C.measurable_charge s hs hr i).comp hv
    have hrv := hr.comp (hv.prodMk measurable_snd)
    have hx := (sites_family C.moves T hv).mem measurable_snd
      (fun _ _ h h' => measurableSet_eq_fun h h')
    exact Measurable.ite hx (((hz.mul hrv).div hd).sub hz) measurable_const
  have hsum := hA.sum (f := fun p v => C.changeAt s r i v p.2)
    (fun _ _ h h' => measurableSet_eq_fun h h') hterm
  exact (hs i).add hsum

end Weiss.Local.Charts
