import AmenableToasts.Degree
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Graphs of uniform subexponential growth

Such a graph has bounded degree, and it is uniformly Borel amenable. For the distribution of `x` we
choose a random radius `k` between `1` and `R` and then a random point of the ball of radius `k`
around `x`. This construction is due to Tessera, and Elek and Timár noticed that it works for Borel
graphs. So Theorem 3 answers Question 2.1.25 in Weilacher's thesis. -/

set_option autoImplicit false
noncomputable section
namespace AmenableToasts
open scoped Classical

variable {X : Type*}

/-- **Uniform subexponential growth**, Definition 2.1.23 of the thesis. For every `ε > 0` the balls
of large radius `r` have at most `exp (ε * r)` points, uniformly in the center. -/
def SubexponentialGrowth (Γ : SimpleGraph X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ r ≥ N, ∀ x, {y | Near Γ r x y}.Finite ∧
    ({y | Near Γ r x y}.ncard : ℝ) ≤ Real.exp (ε*r)

section Balls
variable {Γ : SimpleGraph X}

theorem near_mono {m n : ℕ} (h : m ≤ n) {x y : X} (k : Near Γ m x y) : Near Γ n x y := by
  obtain ⟨p,hp⟩ := k
  exact ⟨p,hp.trans h⟩

theorem near_self (n : ℕ) (x : X) : Near Γ n x x := ⟨.nil,Nat.zero_le _⟩

theorem near_step {n : ℕ} {x y z : X} (h : Γ.Adj x y) (k : Near Γ n y z) : Near Γ (n+1) x z := by
  obtain ⟨p,hp⟩ := k
  exact ⟨.cons h p,by rw [SimpleGraph.Walk.length_cons]; omega⟩

/-- All balls are finite, and their size is bounded for every radius. -/
theorem SubexponentialGrowth.bound (h : SubexponentialGrowth Γ) (r : ℕ) :
    ∃ d : ℕ, ∀ x, {y | Near Γ r x y}.encard ≤ d := by
  obtain ⟨N,hN⟩ := h 1 one_pos
  obtain ⟨d,hd⟩ := exists_nat_ge (Real.exp (1*(max N r : ℕ)))
  refine ⟨d,fun x => ?_⟩
  obtain ⟨fin,le⟩ := hN (max N r) (le_max_left _ _) x
  have sub : {y | Near Γ r x y} ⊆ {y | Near Γ (max N r) x y} :=
    fun y k => near_mono (le_max_right _ _) k
  refine (Set.encard_le_encard sub).trans ?_
  rw [← fin.cast_ncard_eq]
  exact_mod_cast le.trans hd

end Balls

section Counting
variable [MeasurableSpace X] [StandardBorelSpace X]

/-- The number of different values of finitely many Borel functions is a Borel function. -/
theorem count_borel {m : ℕ} {e : Fin m → X → X} (he : ∀ i, Measurable (e i)) :
    Measurable fun x => ((Finset.univ.image fun i => e i x).card : ℝ) := by
  have eq (x : X) : ((Finset.univ.image fun i => e i x).card : ℝ) =
      ∑ i, if ∀ j < i, e j x ≠ e i x then 1 else 0 := by
    -- count the first index of every value
    let F := Finset.univ.filter fun i => ∀ j < i, e j x ≠ e i x
    have same : Finset.univ.image (fun i => e i x) = F.image fun i => e i x := by
      refine le_antisymm (fun z hz => ?_) (Finset.image_subset_image (Finset.subset_univ _))
      obtain ⟨i,-,hi⟩ := Finset.mem_image.mp hz
      have ne : (Finset.univ.filter fun i => e i x = z).Nonempty :=
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      obtain ⟨j,hj,low⟩ := Finset.exists_min_image _ id ne
      have hj := (Finset.mem_filter.mp hj).2
      refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun k hk ek => ?_⟩,hj⟩
      exact absurd (low k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ek.trans hj⟩)) (not_le.mpr hk)
    have inj : Set.InjOn (fun i => e i x) (F : Set (Fin m)) := by
      intro i hi j hj h
      have hi := (Finset.mem_filter.mp hi).2
      have hj := (Finset.mem_filter.mp hj).2
      rcases lt_trichotomy i j with l|l|l
      · exact (hj i l h).elim
      · exact l
      · exact (hi j l h.symm).elim
    rw [same,Finset.card_image_of_injOn inj,Finset.sum_boole]
  simp_rw [eq]
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  have e' : {x | ∀ j < i, e j x ≠ e i x} = ⋂ (j) (_ : j < i), {x | e j x = e i x}ᶜ := by
    ext x
    simp
  rw [e']
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (measurableSet_eq_fun (he j) (he i)).compl

/-- The size of a ball is a Borel function of its center. -/
theorem ball_borel {Γ : SimpleGraph X} {r d : ℕ}
    (borel : MeasurableSet {t : X × X | Near Γ r t.1 t.2})
    (bound : ∀ x, {y | Near Γ r x y}.encard ≤ d) :
    Measurable fun x => ({y | Near Γ r x y}.ncard : ℝ) := by
  obtain ⟨e,he,es,ee⟩ := neighbors d (Near Γ r) borel bound
  have eq (x : X) : {y | Near Γ r x y}.ncard = (Finset.univ.image fun i => e i x).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq,Finset.coe_image,Finset.coe_univ,Set.image_univ,Set.mem_range]
    constructor
    · exact ee x y
    · rintro ⟨i,rfl⟩
      rcases es i x with h|h
      · rw [h]
        exact near_self r x
      · exact h
  simp_rw [eq]
  exact count_borel he

end Counting

/-! ### Random balls -/

section Random
variable {Γ : SimpleGraph X}

/-- The number of points at distance at most `r` from `x`. -/
def ballSize (Γ : SimpleGraph X) (r : ℕ) (x : X) : ℝ := {y | Near Γ r x y}.ncard

/-- The uniform distribution on the ball of radius `r` around `x`. -/
def uniform (Γ : SimpleGraph X) (r : ℕ) (x z : X) : ℝ :=
  if Near Γ r x z then (ballSize Γ r x)⁻¹ else 0

variable (fin : ∀ r x, {y | Near Γ r x y}.Finite)
include fin

theorem ballSize_pos (r : ℕ) (x : X) : 0 < ballSize Γ r x :=
  Nat.cast_pos.mpr ((Set.ncard_pos (fin r x)).mpr ⟨x,near_self r x⟩)

theorem one_le_ballSize (r : ℕ) (x : X) : 1 ≤ ballSize Γ r x :=
  Nat.one_le_cast.mpr ((Set.ncard_pos (fin r x)).mpr ⟨x,near_self r x⟩)

theorem ballSize_mono {r s : ℕ} {x y : X} (h : ∀ z, Near Γ r x z → Near Γ s y z) :
    ballSize Γ r x ≤ ballSize Γ s y :=
  Nat.cast_le.mpr (Set.ncard_le_ncard h (fin s y))

omit fin in
theorem sum_ball {r : ℕ} {x : X} {U : Finset X} (h : ∀ z, Near Γ r x z → z ∈ U) (c : ℝ) :
    ∑ z ∈ U, (if Near Γ r x z then c else 0) = ballSize Γ r x*c := by
  have e : {y | Near Γ r x y} = ((U.filter fun z => Near Γ r x z : Finset X) : Set X) := by
    ext z
    simp only [Set.mem_ofPred_eq,Finset.coe_filter]
    exact ⟨fun k => ⟨h z k,k⟩,And.right⟩
  rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,ballSize,e,
    Set.ncard_coe_finset]

theorem sum_uniform {r : ℕ} {x : X} {U : Finset X} (h : ∀ z, Near Γ r x z → z ∈ U) :
    ∑ z ∈ U, uniform Γ r x z = 1 :=
  (sum_ball h _).trans (mul_inv_cancel₀ (ballSize_pos fin r x).ne')

/-- The uniform distributions of two neighbors on their balls of radius `k+1` have the ball of
radius `k` around `x` in common, and both balls lie in the ball of radius `k+2` around `x`. -/
theorem uniform_step {x y : X} (h : Γ.Adj x y) {k : ℕ} {U : Finset X}
    (hU : ∀ z, Near Γ (k+2) x z → z ∈ U) :
    ∑ z ∈ U, |uniform Γ (k+1) x z-uniform Γ (k+1) y z| ≤
      2*(Real.log (ballSize Γ (k+2) x)-Real.log (ballSize Γ k x)) := by
  have x1 (z : X) (q : Near Γ (k+1) x z) : Near Γ (k+2) x z := near_mono (Nat.le_succ _) q
  have y1 (z : X) (q : Near Γ (k+1) y z) : Near Γ (k+2) x z := near_step h q
  have big := ballSize_pos fin (k+2) x
  have small := ballSize_pos fin k x
  have both : ballSize Γ k x*(ballSize Γ (k+2) x)⁻¹ ≤
      ∑ z ∈ U, min (uniform Γ (k+1) x z) (uniform Γ (k+1) y z) := by
    rw [← sum_ball (fun z q => hU z (near_mono (by omega) q))]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with q
    · refine le_min ?_ ?_
      · rw [uniform,if_pos (near_mono (Nat.le_succ k) q)]
        exact inv_anti₀ (ballSize_pos fin _ _) (ballSize_mono fin x1)
      · rw [uniform,if_pos (near_step h.symm q)]
        exact inv_anti₀ (ballSize_pos fin _ _) (ballSize_mono fin y1)
    · refine le_min ?_ ?_ <;>
      · unfold uniform
        split_ifs
        · exact (inv_pos.mpr (ballSize_pos fin _ _)).le
        · exact le_rfl
  have total : ∑ z ∈ U, |uniform Γ (k+1) x z-uniform Γ (k+1) y z| =
      2-2*∑ z ∈ U, min (uniform Γ (k+1) x z) (uniform Γ (k+1) y z) := by
    have e (z : X) : |uniform Γ (k+1) x z-uniform Γ (k+1) y z| =
        uniform Γ (k+1) x z+uniform Γ (k+1) y z-
          2*min (uniform Γ (k+1) x z) (uniform Γ (k+1) y z) := by
      rcases le_total (uniform Γ (k+1) x z) (uniform Γ (k+1) y z) with l|l
      · rw [min_eq_left l,abs_of_nonpos (sub_nonpos.mpr l)]
        ring
      · rw [min_eq_right l,abs_of_nonneg (sub_nonneg.mpr l)]
        ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,sum_uniform fin fun z q => hU z (x1 z q),
      sum_uniform fin fun z q => hU z (y1 z q),← Finset.mul_sum]
    norm_num
  have log := Real.one_sub_inv_le_log_of_pos (div_pos big small)
  rw [Real.log_div big.ne' small.ne',inv_div,div_eq_mul_inv] at log
  linarith

end Random

/-! ### Graphs of uniform subexponential growth -/

section Growth
variable {Γ : SimpleGraph X}

/-- A graph of uniform subexponential growth has bounded degree. -/
theorem SubexponentialGrowth.degree (h : SubexponentialGrowth Γ) :
    ∃ d : ℕ, ∀ x, (Γ.neighborSet x).encard ≤ d := by
  obtain ⟨d,hd⟩ := h.bound 1
  refine ⟨d,fun x => (Set.encard_le_encard ?_).trans (hd x)⟩
  intro y (k : Γ.Adj x y)
  exact ⟨k.toWalk,le_rfl⟩

variable [MeasurableSpace X] [StandardBorelSpace X]

/-- The distance in a Borel graph of bounded degree is Borel. -/
theorem near_borel (borel : MeasurableSet {t : X × X | Γ.Adj t.1 t.2}) {d : ℕ}
    (deg : ∀ x, (Γ.neighborSet x).encard ≤ d) (r : ℕ) :
    MeasurableSet {t : X × X | Near Γ r t.1 t.2} := by
  obtain ⟨e,he,es,ee⟩ := neighbors d Γ.Adj borel deg
  induction r with
  | zero =>
    have eq : {t : X × X | Near Γ 0 t.1 t.2} = {t | t.1 = t.2} := by
      ext t
      constructor
      · rintro ⟨p,hp⟩
        exact SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.mp hp)
      · intro h
        change Near Γ 0 t.1 t.2
        rw [show t.1 = t.2 from h]
        exact near_self 0 _
    rw [eq]
    exact measurableSet_eq_fun measurable_fst measurable_snd
  | succ r ih =>
    have eq : {t : X × X | Near Γ (r+1) t.1 t.2} =
        {t | Near Γ r t.1 t.2} ∪ ⋃ i, {t | Near Γ r (e i t.1) t.2} := by
      ext t
      simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_iUnion]
      constructor
      · intro h
        obtain ⟨z,rfl|h,k⟩ := near_succ.mp h
        · exact Or.inl k
        · obtain ⟨i,rfl⟩ := ee _ _ h
          exact Or.inr ⟨i,k⟩
      · rintro (h|⟨i,h⟩)
        · exact near_mono (Nat.le_succ r) h
        · rcases es i t.1 with k|k
          · rw [k] at h
            exact near_mono (Nat.le_succ r) h
          · exact near_step k h
    rw [eq]
    exact ih.union (MeasurableSet.iUnion fun i =>
      (((he i).comp measurable_fst).prodMk measurable_snd) ih)

/-- **Lemma 11.** A Borel graph of uniform subexponential growth is uniformly Borel amenable. -/
theorem lemma11 (borel : MeasurableSet {t : X × X | Γ.Adj t.1 t.2}) (h : SubexponentialGrowth Γ) :
    UniformlyAmenableGraph Γ := by
  intro ε hε
  obtain ⟨d,deg⟩ := h.degree
  have near := near_borel borel deg
  choose m hm using h.bound
  have fin (r : ℕ) (x : X) : {y | Near Γ r x y}.Finite := Set.finite_of_encard_le_coe (hm r x)
  obtain ⟨N,hN⟩ := h (ε/8) (by positivity)
  let R := N+1
  have R0 : (0 : ℝ) < R := Nat.cast_pos.mpr (Nat.succ_pos N)
  have R1 : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr (Nat.succ_pos N)
  let p (x z : X) : ℝ := (∑ k ∈ Finset.range R, uniform Γ (k+1) x z)/R
  have nonneg (r : ℕ) (x z : X) : 0 ≤ uniform Γ r x z := by
    unfold uniform
    split_ifs
    · exact (inv_pos.mpr (ballSize_pos fin _ _)).le
    · exact le_rfl
  have supp (x z : X) (hz : p x z ≠ 0) : Near Γ R x z := by
    by_contra no
    refine hz ?_
    have zero : ∑ k ∈ Finset.range R, uniform Γ (k+1) x z = 0 := Finset.sum_eq_zero fun k hk =>
      if_neg fun q => no (near_mono (Finset.mem_range.mp hk) q)
    simp only [p,zero,zero_div]
  refine ⟨R,p,?_,fun x z => div_nonneg (Finset.sum_nonneg fun k _ => nonneg _ x z) R0.le,supp,
    fun x => ?_,fun x y e => ?_⟩
  · refine Measurable.div_const (Finset.measurable_sum _ fun k _ => ?_) _
    exact Measurable.ite (near (k+1))
      ((ball_borel (near (k+1)) (hm (k+1))).comp measurable_fst).inv measurable_const
  · have mem (z : X) (q : Near Γ R x z) : z ∈ (fin R x).toFinset := (fin R x).mem_toFinset.mpr q
    rw [sum_on fun z hz => mem z (supp x z hz),← Finset.sum_div,Finset.sum_comm,
      Finset.sum_congr rfl fun k hk => sum_uniform fin fun z q =>
        mem z (near_mono (Finset.mem_range.mp hk) q)]
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,div_self R0.ne']
  -- the sum over all radii telescopes
  let U := (fin (R+1) x).toFinset
  have mem (z : X) (q : Near Γ (R+1) x z) : z ∈ U := (fin (R+1) x).mem_toFinset.mpr q
  let l (k : ℕ) := Real.log (ballSize Γ k x)
  have l0 (k : ℕ) : 0 ≤ l k := Real.log_nonneg (one_le_ballSize fin k x)
  have tele (n : ℕ) : ∑ k ∈ Finset.range n, (l (k+2)-l k) = l (n+1)+l n-l 1-l 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      ring
  have up : l R ≤ l (R+1) := Real.log_le_log (ballSize_pos fin _ _)
    (ballSize_mono fin fun z q => near_mono (Nat.le_succ R) q)
  have top : l (R+1) ≤ ε/8*(R+1) := by
    have := (hN (R+1) (by omega) x).2
    rw [Nat.cast_succ] at this
    exact (Real.log_le_iff_le_exp (ballSize_pos fin _ _)).mpr this
  calc
    _ = ∑ z ∈ U, |p x z-p y z| := sum_on fun z hz => by
      by_contra no
      have a : p x z = 0 := by
        by_contra k
        exact no (mem z (near_mono (Nat.le_succ R) (supp x z k)))
      have b : p y z = 0 := by
        by_contra k
        exact no (mem z (near_step e (supp y z k)))
      exact hz (by rw [a,b,sub_zero,abs_zero])
    _ ≤ (∑ k ∈ Finset.range R, ∑ z ∈ U, |uniform Γ (k+1) x z-uniform Γ (k+1) y z|)/R := by
      rw [Finset.sum_comm,Finset.sum_div]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← sub_div,abs_div,abs_of_pos R0,← Finset.sum_sub_distrib]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) R0.le
    _ ≤ (∑ k ∈ Finset.range R, 2*(l (k+2)-l k))/R := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k hk => ?_) R0.le
      exact uniform_step fin e fun z q => mem z
        (near_mono (by have := Finset.mem_range.mp hk; omega) q)
    _ ≤ ε := by
      rw [← Finset.mul_sum,tele,div_le_iff₀ R0]
      nlinarith [l0 0,l0 1]

/-- **Corollary 4 (a).** A Borel graph of uniform subexponential growth on a standard Borel space is
hyperfinite and toastable, and its asymptotic separation index is at most one. -/
theorem corollary4_a (borel : MeasurableSet {t : X × X | Γ.Adj t.1 t.2})
    (h : SubexponentialGrowth Γ) : HyperfiniteGraph Γ ∧ Toastable Γ ∧ asi Γ ≤ 1 :=
  have ⟨a,b,c,_⟩ := theorem3 borel h.degree (lemma11 borel h)
  ⟨a,b,c⟩

end Growth
end AmenableToasts
