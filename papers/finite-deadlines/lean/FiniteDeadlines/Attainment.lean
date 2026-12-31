import FiniteDeadlines.Rounds
import FiniteDeadlines.Pieces

/-! # §2.2. Theorem A and the finite-index conclusion -/
noncomputable section
open scoped Classical
open MulAction Filter
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]


variable [StandardBorelSpace X] [Countable G] [MeasurableConstSMul G X]

theorem attain_cover (B : Balls G) {Y : ℕ → Set X} {d : ℕ → ℕ}
    (dim : ∀ j, AsdimB B (Y j) (d j)) (μ : ℕ → ℕ → Sample G) :
    ∃ P : ℕ → Setoid X, ∃ h : Tower G P, (∀ n, Admissible G (P n)) ∧
      ∀ j x, x ∈ Y j → (cell h.limit '' orbit G x).encard ≤ ↑(d j+1) ∧
        ∀ a q, 1/((d j:ℝ)+1) ≤ entry q (μ a) P x := by
  obtain ⟨P,h,adm,local'⟩ := increasing_rounds B dim μ
  refine ⟨P,h,adm,?_⟩
  intro j x hx
  let W (n : ℕ) (y : X) := (fun g : G => g • y) '' (addresses B μ n : Set G)
  constructor
  · refine index_of_local h W x (d j) ?_ ⟨j,fun n le => local' n j le x hx⟩
    intro y o
    obtain ⟨g,hg⟩ := (orbitRel G X).symm o
    obtain ⟨n,hn⟩ := B.full g
    exact ⟨n,fun _ le => ⟨g,Finset.mem_union.mpr (.inl (B.mono le hn)),hg⟩⟩
  intro a q
  have hi : ∀ᶠ n in atTop, score q (μ a n) (P n) x ≤ 1 :=
    Eventually.of_forall fun n => (score_range q _ _ _).2.1.trans (score_range q _ _ _).2.2
  apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hi)
  filter_upwards [eventually_ge_atTop j,eventually_ge_atTop a] with n hj ha
  have sub : ((μ a n).cells (P n) x : Set (Set X)) ⊆ cell (P n) '' W n x := by
    intro C mem
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨g • x,⟨g,Finset.mem_union.mpr (.inr
      (Finset.mem_biUnion.mpr ⟨a,Finset.mem_range.mpr (Nat.lt_succ_of_le ha),hg⟩)),rfl⟩,rfl⟩
  have bound := (Set.encard_le_encard sub).trans (local' n j hj x hx)
  rw [Set.encard_coe_eq_coe_finsetCard,ENat.natCast_le_natCast] at bound
  have share := (μ a n).share (P n) x (d j) bound
  cases q
  · exact share.1
  · exact share.2

/-- The second assertion of Theorem A. The dimensions may vary unboundedly. -/
theorem theoremA_positive (B : Balls G) {μ : ℕ → Sample G} (r : Reiter μ) (q : Bool) :
    (∃ P : ℕ → ℕ → Setoid X, (∀ j n, Admissible G (P j n)) ∧
      ∀ x, ∃ j, 0 < entry q μ (P j) x) ↔
    ∃ Y : ℕ → Set X, (∀ i, ∃ d, AsdimB B (Y i) d) ∧ ∀ x : X, ∃ i, x ∈ Y i := by
  constructor
  · rintro ⟨_,adm,hi⟩
    exact theoremA_positive_necessary B r adm q hi
  · rintro ⟨Y,dim,cov⟩
    choose d hd using dim
    obtain ⟨P,_,adm,s⟩ := attain_cover B hd (fun _ => μ)
    refine ⟨fun _ => P,fun _ => adm,?_⟩
    intro x
    obtain ⟨j,hj⟩ := cov x
    exact ⟨0,lt_of_lt_of_le (by positivity) ((s j x hj).2 0 q)⟩

/-- Equation (4). A single increasing sequence, repeated as a constant list,
attains the bound for both scores and every sample sequence on the given list. -/
theorem theoremA [Nonempty X] (B : Balls G) {μ : ℕ → ℕ → Sample G} (r : ∀ a, Reiter (μ a)) :
    ∃ P : ℕ → Setoid X, Tower G P ∧ (∀ n, Admissible G (P n)) ∧
      ∀ a q, value q (μ a) (fun _ => P) = dimensionValue B X ∧
        ∀ L : ℕ → ℕ → Setoid X, (∀ j n, Admissible G (L j n)) →
          value q (μ a) L ≤ value q (μ a) (fun _ => P) := by
  suffices ∃ P : ℕ → Setoid X, Tower G P ∧ (∀ n, Admissible G (P n)) ∧
      ∀ a q, dimensionValue B X ≤ value q (μ a) (fun _ => P) by
    obtain ⟨P,h,adm,hi⟩ := this
    exact ⟨P,h,adm,fun a q =>
      ⟨le_antisymm (theoremA_upper B (r a) (fun _ => adm) q) (hi a q),
        fun _ ad => (theoremA_upper B (r a) ad q).trans (hi a q)⟩⟩
  unfold dimensionValue
  split
  · rename_i ex
    obtain ⟨Y,dim,cov⟩ := Nat.find_spec ex
    obtain ⟨P,h,adm,s⟩ := attain_cover B (d := fun _ => Nat.find ex) dim μ
    refine ⟨P,h,adm,fun a q => le_ciInf (fun x => ?_)⟩
    obtain ⟨j,hj⟩ := cov x
    simpa only [ciSup_const] using (s j x hj).2 a q
  · let H := initial B (X := X)
    have adm := Bounded.adm B H
    refine ⟨fun _ => H.H,⟨fun _ => H.test,?_,fun _ _ _ h => h,fun h => adm.inside h⟩,
      fun _ => adm,fun _ _ => value_nonneg ..⟩
    obtain ⟨_,hb⟩ := adm.size
    exact fun _ x => (Set.encard_le_coe_iff_finite_ncard_le.mp (hb x)).1

end FiniteDeadlines
