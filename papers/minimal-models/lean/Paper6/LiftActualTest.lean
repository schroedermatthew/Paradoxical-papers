import Paper6.BoardTest
import Paper6.MarkActualFiniteII
import Paper6.LiftActualMap
import Paper6.LiftActualFiller

/-! # The finite-stage test in Case II (§§8, 10.2–10.4)

The finite row set determines the forest and its ranks. The family
of test spaces is built from the continuous markings on the base.
No compatible family of test spaces for different stages is required. -/

noncomputable section
namespace Paper6.Lift
open scoped Paper5.Grove
open Classical Finset Paper5 Paper5.Exterior Paper5.Reduction Paper5.Reduction.Shapes
open Paper6.Flow Paper6.Board

variable {Γ W : Type} [Group Γ]
  [TopologicalSpace W] [CompactSpace W] [T2Space W] [TotallyDisconnectedSpace W]
  [MulAction Γ W] [ContinuousConstSMul Γ W] {B : SubMulAction Γ W} [CompactSpace B]
  {m n ℓ h N : ℕ}
  (A : Graph Γ B n ℓ) (d : Basis Γ m) (q : ℕ)
  (D : Proper (d.S ∪ A.T.image Inv.inv)) {big : 6 < n-ℓ} {room : (ℓ:ℝ)+2 ≤ (h:ℝ)}
  {J : ℕ → Shape Γ} {E : ℕ → Set B} {w : ℕ → (rules A d q).space}
  {t : ℕ → Test Γ B} {X : SubMulAction Γ (rules A d q).space}
  (large : q+1+h+ℓ+2 ≤ n-ℓ-h) (size : q = 2*h+4) (slots : q+2*h+4 ≤ m+3)
  (S : ℕ → SubMulAction Γ W) (cl : ∀ n, IsClosed (S n : Set W))
  (dec : ∀ n, (S (n+1) : Set W) ⊆ S n) (lim : (B : Set W) = ⋂ n, (S n : Set W))
  (change : ∀ n, Base.FiniteChanges Γ (S n)) (inf : period Γ B = 0)
  (free : ∀ (g : Γ) (x : B), g • x = x → g = 1)
  (u : Chosen (setupII A d q D big room) J E w t N)
  (stage : (X : Set (rules A d q).space) = (setupII A d q D big room).stage J E w N)

include large size slots cl dec lim change inf free stage

theorem test_of_partial (I : Rows) [Fintype I]
    (v : Partial (A.pullback u.base u.eqv) d (height I) q)
    (count : v.Counts D (fixed_sub A d) (arrow_sub A d) h)
    (p : ∀ c, v.p c = target q c.2)
    (reg : ∀ c, v.P c = u.region (ix c.1.val))
    (data : ∀ j s z, v.old j s z = (u.pre (ix j.val) z 1 s).val)
    (a : ℤ) (ha : a • (1 : C(model X I,ℤ)) ∈ differences Γ (model X I)) :
    (rowGcd I : ℤ) ∣ a := by
  obtain ⟨f,ef,_⟩ := map_of_ends A d q D u v count size slots p reg data
    (fillerII A d q D big room large) stage
  exact (v.residual count size slots).equation19_II S cl dec lim change inf free
    (fun c => ⟨c.1.val,c.1.property,(height_eq I c).symm⟩)
    (v.background count size slots) f ef a ha

include u in
/-- (19) at every stage with its chosen marks. Both copies of every
displayed row come from the actual prescribed fields. -/
theorem chosen_test (geo : Geometry D J N) (I : Finset ℕ+) : Test19 X I := by
  let v := finiteII A d q D u.toInput geo u.empty (I : Rows)
  have count := finiteII_count A d q D u.toInput geo u.empty (I : Rows)
  refine test_of_partial A d q D large size slots S cl dec lim change inf free u stage
    (I : Rows) v count (fun _ => rfl) (fun _ => rfl) ?_
  rintro j ⟨b,i,a|r⟩ z <;> rfl

/-- The finite test of §8 in Case II. The empty family is included,
and no comparison between the stage number and row heights is needed. -/
theorem testII [ZeroDimensionalSpace B]
    (hist : (setupII A d q D big room).History J E w t N)
    (I : Finset ℕ+) : Test19 X I := by
  obtain ⟨u⟩ := choose_stage hist (transportII A d q D big room) free
  exact chosen_test A d q D large size slots S cl dec lim change inf free u stage hist.data.geo I

end Paper6.Lift
