import RandomFinitePartitions.FiniteReport
import RandomFinitePartitions.Flat
import RandomFinitePartitions.Greedy
import RandomFinitePartitions.TicketOrder
import RandomFinitePartitions.Results

/-! # §3.2. Fixed-radius estimates with finite uniform lists -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Coupling
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

variable [StandardBorelSpace X] {B : Geometry E} {r S : ℕ}
open Fixed ProbabilityTheory

theorem estimate (U : Palette B r) (p : Kernel E) (off : ∀ x z, z ∉ B.W S x → p.p x z = 0)
    {x y : X} {δ : ℝ} {u v : Report}
    (l : Good (U.flat p S x) δ u) (h : Good (U.flat p S y) δ v) :
    2 * (1-overlap u.w v.w) ≤ p.defect x y + 4*δ := by
  have s := min_triangle u.nonneg (U.flat_nonneg p S x) (U.flat_nonneg p S y)
    u.total (U.flat_total p off x)
  have q := min_triangle u.nonneg (U.flat_nonneg p S y) v.nonneg u.total (U.flat_total p off y)
  have sym : overlap v.w (U.flat p S y) = overlap (U.flat p S y) v.w :=
    tsum_congr fun c => min_comm _ _
  linarith [l.2,h.2,U.flat_bound p off x y]

theorem uniform (h : UniformBalls B) (r S : ℕ) (ε : ℝ) (e : 0 < ε) :
    UniformLists B r (2*S) (phi (opt (BorelRows B r S)) + ε) := by
  let a := opt (BorelRows B r S)
  have ha : 0 ≤ a := Fixed.nonneg (fun _ p => p.1) (dirac B r S)
  have l : a < a + ε/2 := lt_add_of_pos_right _ (half_pos e)
  obtain ⟨t,⟨_,p,s,b⟩,lt⟩ := exists_lt_of_csInf_lt (s := {t | BorelRows B r S t})
    ⟨_,dirac B r S⟩ l
  let δ := min 1 (ε/8)
  have d : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨U,hU⟩ := finite_palette B h r
  obtain ⟨M,m⟩ := hU S
  let F := (Finset.range (M+1)).image fun j => (S,j)
  have limited (x : X) (c : C) (n : c ∉ F) : U.flat p S x c = 0 := by
    apply ite_eq_right
    rintro ⟨a,k⟩
    apply n
    refine Finset.mem_image.mpr ⟨U.paint S (U.center c x),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (m _)),Prod.ext a.symm ?_⟩
    exact a ▸ k.2
  obtain ⟨w,mw,fw,g⟩ := select_finite F (U.flat p S) (U.flat_measurable p S)
    (U.flat_nonneg p S) (U.flat_total p s) limited d (min_le_left _ _)
  obtain ⟨n,D,bound⟩ := finite_orders fw.toFinset
  let lab (σ : Orders n) (x : X) := (D σ (w x)).val
  let f (σ : Orders n) (x : X) := U.center (lab σ x) x
  have mf (σ) : Measurable (f σ) := (measurable_from_prod_countable_right
      (f := fun z : C × X => U.center z.1 z.2) U.center_measurable).comp
    (((measurable_of_countable fun j => (D σ j).val).comp mw).prodMk measurable_id)
  have sel (σ x) : (lab σ x).1 = S ∧ U.fits (lab σ x) x (f σ x) := by
    have pos := (g x).1 _ (D σ (w x)).prop
    change 0 < U.flat p S x (lab σ x) at pos
    by_contra no
    rw [Palette.flat,ite_eq_right no] at pos
    exact lt_irrefl _ pos
  have localize (σ x) : f σ x ∈ B.W S x := (sel σ x).1 ▸ (sel σ x).2.1
  have close (σ x y) (k : f σ x = f σ y) : y ∈ B.W (2*S) x := by
    have hx := localize σ x
    rw [k] at hx
    rw [two_mul]
    exact B.triangle hx (B.symm (localize σ y))
  let J : Random E (Orders n) := {
    part := fun σ => {
      toSetoid := Setoid.ker (f σ)
      test := ((mf σ).comp measurable_fst).eq ((mf σ).comp measurable_snd)
      fin := fun x => (B.finite _ _).subset fun y e => close σ x y e }
    sub := fun σ x y h => B.sub _ _ _ (close σ x y h)
    test := measurable_from_prod_countable_right fun σ =>
      ((mf σ).comp measurable_fst).eq ((mf σ).comp measurable_snd) }
  have ph : 0 ≤ phi a := by unfold phi; positivity
  refine ⟨add_nonneg ph e.le,n,J,close,?_⟩
  intro x y hxy
  have sub : J.cut x y ⊆ D ⁻¹' verdict (w x) (w y) := by
    intro σ no eq
    have k := (sel σ x).2
    change lab σ x = lab σ y at eq
    rw [eq] at k
    exact no (U.agree hxy k (sel σ y).2)
  have mem (z) : w z ∈ fw.toFinset := (Set.Finite.mem_toFinset _).mpr (mem_range_self _)
  refine (measureReal_mono sub).trans ((bound _ (mem x) _ (mem y)).trans ?_)
  have le := min_le (w x).nonneg (w y).nonneg (w x).total
  refine phi_add (show 0 ≤ 2 * (1-overlap (w x).w (w y).w) by linarith) ha e.le ?_
  have k : δ ≤ ε/8 := min_le_right _ _
  change 2 * (1-overlap (w x).w (w y).w) ≤ a + ε
  linarith [estimate U p s (g x) (g y),b x y hxy]

end RandomFinitePartitions.Coupling

namespace RandomFinitePartitions.Results
open Fixed
variable {X : Type} [MeasurableSpace X] {E : Setoid X}
variable [StandardBorelSpace X]

theorem proposition3 {B : Geometry E} (h : UniformBalls B) (r S D : ℕ) :
    opt (BorelRows B r D) ≤ 2 * opt (GlobalParts B r D) ∧
    opt (GlobalParts B r (2*S)) ≤ opt (UniformLists B r (2*S)) ∧
    opt (UniformLists B r (2*S)) ≤ phi (opt (BorelRows B r S)) :=
  ⟨proposition3_first B r D,
    opt_mono (fun _ p => p.1) ⟨_,Coupling.uniform h r S 1 one_pos⟩ (fun _ => lists_global),
    le_of_forall_pos_le_add fun ε e =>
      below (fun _ p => p.1) (Coupling.uniform h r S ε e)⟩

#print axioms proposition3

end RandomFinitePartitions.Results
