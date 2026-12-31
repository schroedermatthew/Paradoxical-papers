import FiniteDeadlines.Coarsen

/-! # §2.2. Simultaneous attainment by an increasing sequence

At time n coarsen successively for each j ≤ n. Later coarsenings preserve
the overlap bounds on earlier sets. This avoids disjointifying the cover.
-/
noncomputable section
open scoped Classical
open MulAction Filter
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]


structure Bounded (B : Balls G) (X : Type*) [MulAction G X] [MeasurableSpace X] where
  H : Setoid X
  r : ℕ
  test : Measurable fun z : X × X => H z.1 z.2
  diam : ∀ ⦃x y⦄, H x y → B.close r x y

variable (B : Balls G)

theorem Bounded.adm (A : Bounded B X) : Admissible G A.H := by
  refine ⟨A.test,?_,(B.K A.r).card,fun x => ?_⟩
  · intro x y h
    obtain ⟨g,_,e⟩ := A.diam (A.H.symm h)
    exact ⟨g,e⟩
  have sub : cell A.H x ⊆ (fun g : G => g • x) '' (B.K A.r : Set G) := fun _ h => A.diam h
  exact (Set.encard_le_encard sub).trans ((Set.encard_image_le _ _).trans
    (Set.encard_coe_eq_coe_finsetCard _).le)

variable [StandardBorelSpace X]

def initial : Bounded B X where
  H := Setoid.ker id
  r := 0
  test := measurable_fst.eq measurable_snd
  diam := fun x _ h => ⟨1,B.one _,(one_smul G x).trans h⟩

variable [Countable G] [MeasurableConstSMul G X]

theorem finite_round {Y : ℕ → Set X} {d : ℕ → ℕ} (dim : ∀ j, AsdimB B (Y j) (d j))
    (A : Bounded B X) (T : Finset G) (n : ℕ) :
    ∃ C : Bounded B X, (∀ ⦃x y⦄, A.H x y → C.H x y) ∧
      ∀ j < n, ∀ x ∈ Y j, (cell C.H '' ((fun g : G => g • x) '' (T : Set G))).encard ≤
        ↑(d j+1) := by
  induction n with
  | zero => exact ⟨A,fun _ _ h => h,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ n ih =>
    obtain ⟨C,inc,prev⟩ := ih
    obtain ⟨S,s,ms,sub,diam,new⟩ := lemma2 B (dim n) C.H C.test C.r C.diam T
    refine ⟨⟨S,s,ms,diam⟩,fun _ _ h => sub (inc h),?_⟩
    intro j hj x hx
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | le
    · exact new _ hx
    apply le_trans _ (prev j le x hx)
    apply overlap_of_labels S _ (cell C.H)
      (cell C.H '' ((fun g : G => g • x) '' (T : Set G))) (fun y hy => ⟨y,hy,rfl⟩)
    intro y _ z _ e
    exact sub (e.symm.subset (C.H.refl z))

/-- The supports can be arbitrary. A right Reiter sequence is needed only
for the upper bound. K_n is also included for the finite-index conclusion. -/
def addresses (μ : ℕ → ℕ → Sample G) (n : ℕ) :=
  B.K n ∪ (Finset.range (n+1)).biUnion fun j => (μ j n).support

theorem increasing_rounds {Y : ℕ → Set X} {d : ℕ → ℕ} (dim : ∀ j, AsdimB B (Y j) (d j))
    (μ : ℕ → ℕ → Sample G) :
    ∃ P : ℕ → Setoid X, Tower G P ∧ (∀ n, Admissible G (P n)) ∧
      ∀ n j, j ≤ n → ∀ x ∈ Y j,
        (cell (P n) '' ((fun g : G => g • x) '' (addresses B μ n : Set G))).encard ≤
          ↑(d j+1) := by
  let go (n : ℕ) (A : Bounded B X) := finite_round B dim A (addresses B μ n) (n+1)
  let seq : ℕ → Bounded B X := Nat.rec (initial B) (fun n A => (go n A).choose)
  have adm (n) := Bounded.adm B (seq (n+1))
  refine ⟨fun n => (seq (n+1)).H,⟨fun n => (adm n).test,?_,?_,
    fun {n _ _} h => (adm n).inside h⟩,adm,fun n j le => (go n (seq n)).choose_spec.2 j
      (Nat.lt_succ_of_le le)⟩
  · intro n x
    obtain ⟨_,hb⟩ := (adm n).size
    exact (Set.encard_le_coe_iff_finite_ncard_le.mp (hb x)).1
  · intro i j le x y h
    induction j,le using Nat.le_induction with
    | base => exact h
    | succ j _ ih => exact (go (j+1) (seq (j+1))).choose_spec.1 ih

end FiniteDeadlines
