import FiniteDeadlines.TailClasses

/-! # §4.2. Least successful indices and recursive radii (11)–(13) -/
noncomputable section
open scoped Classical
open MulAction Filter
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Data
variable (D : Data G X)

def good (m r d N : ℕ) (x : X) :=
  m ≤ N ∧ ∀ i ≥ N, ∀ h ∈ D.B.K (2*r), (D.μ i x).small h (1/((d:ℝ)+2))

theorem found (m r d : ℕ) (x : X) : ∃ N, D.good m r d N x := by
  have h : ∀ᶠ n in atTop, ∀ g ∈ D.B.K (2*r), (D.μ n x).small g (1/((d:ℝ)+2)) :=
    (eventually_all_finite (D.B.K (2*r)).finite_toSet).mpr fun g _ =>
      D.reiter x g _ (by positivity)
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  exact ⟨max m n,le_max_left _ _,fun i hi => hn i ((le_max_right _ _).trans hi)⟩

def least (m r d : ℕ) (x : X) := Nat.find (D.found m r d x)

theorem least_spec (m r d : ℕ) (x : X) : D.good m r d (D.least m r d x) x :=
  Nat.find_spec (D.found m r d x)

theorem least_mono {m m' r r' : ℕ} (hm : m ≤ m') (hr : r ≤ r') (d : ℕ) (x : X) :
    D.least m r d x ≤ D.least m' r' d x := by
  have a := D.least_spec m' r' d x
  exact Nat.find_min' (D.found m r d x) ⟨hm.trans a.1,fun i hi g hg =>
    a.2 i hi g (D.B.mono (Nat.mul_le_mul_left 2 hr) hg)⟩

theorem least_tail {m : ℕ} {x y : X} (e : D.E m x y) (r d : ℕ) :
    D.least m r d x = D.least m r d y := by
  have trans (u v : X) (h : D.E m u v) : D.least m r d v ≤ D.least m r d u := by
    have a := D.least_spec m r d u
    apply Nat.find_min' (D.found m r d v)
    refine ⟨a.1,fun i hi g hg => ?_⟩
    rw [← (h.2.2 i (a.1.trans hi)).2.2]
    exact a.2 i hi g hg
  exact le_antisymm (trans y x ((D.E m).symm e)) (trans x y e)

def step (m r : ℕ) (x : X) :=
  (2*r) * (D.q (D.least m r (D.d x) x) x * (D.B.K r).card)

def R (m : ℕ) : ℕ → X → ℕ
  | 0, _ => m
  | k+1, x => D.step m (R m k x) x

theorem mleast [Countable G] (m : ℕ) {r : X → ℕ} (mr : Measurable r) :
    Measurable fun x => D.least m (r x) (D.d x) x := by
  have fix (z : ℕ × ℕ) : Measurable (D.least m z.1 z.2) := by
    apply measurable_find (fun x => D.found m z.1 z.2 x)
    intro N
    exact (measurable_const.and (Measurable.forall fun i => measurable_const.imp
      (Measurable.forall fun g => measurable_const.imp
        ((D.weights i).small g (1/((z.2:ℝ)+2)))))).setOf
  exact vary (mr.prodMk D.md) (f := fun z => D.least m z.1 z.2) fix

theorem mR [Countable G] (m k : ℕ) : Measurable (D.R m k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (measurable_of_countable (fun z : ℕ × ℕ => (2*z.1)*(z.2*(D.B.K z.1).card))).comp
      (ih.prodMk (vary (D.mleast m ih) D.mq))

theorem R_tail {m : ℕ} {x y : X} (e : D.E m x y) (k : ℕ) : D.R m k x = D.R m k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [R,R,step,step,ih,D.fixed e.1,D.least_tail e,
      (e.2.2 _ (D.least_spec m (D.R m k y) (D.d y) y).1).2.1]

theorem R_mono {m m' : ℕ} (le : m ≤ m') (k : ℕ) (x : X) :
    D.R m k x ≤ D.R m' k x := by
  induction k with
  | zero => exact le
  | succ k ih =>
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 ih)
      (Nat.mul_le_mul (envelope_mono D.c x (D.least_mono le ih _ x))
        (Finset.card_le_card (D.B.mono ih)))

theorem R_ge (m k : ℕ) (x : X) : m ≤ D.R m k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have pos := Finset.card_pos.mpr ⟨1,D.B.one (D.R m k x)⟩
    exact ih.trans ((show D.R m k x ≤ 2*D.R m k x by omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (D.q_pos _ _) pos)))

end Data
end FiniteDeadlines
