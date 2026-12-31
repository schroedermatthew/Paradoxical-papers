import Paper7.SmallGroup

/-! # §7.6. The two earlier existence conclusions from the free example

Restricting the action preserves both the clopen upper bound and the
exclusion for Borel pieces. The whole space is itself a clopen subset.
At two copies even the algebraic order on Borel types is perforated.
-/
open Set Function TopologicalSpace
open Paper7.Types Paper7.Recurrent
namespace Paper7.SmallGroup

/-- The threshold on a clopen set for a finitely generated free group.
We can take the whole space and exclude even Borel packings. -/
theorem clopen_subset (n : ℕ) (hn : 2 ≤ n) :
    ∃ (A : Extension.Data Γ (Y n) (Z n)) (H : Subgroup Γ),
      letI : MeasurableSpace A.K := borel _
      Group.FG H ∧ IsFreeGroup H ∧ Nonempty A.K ∧ CompactSpace A.K ∧
      MetrizableSpace A.K ∧ ZeroDimensionalSpace A.K ∧
      ContinuousConstSMul H A.K ∧ IsClopen (univ : Set A.K) ∧
      ClopenEquiv H A.K (n+1) n ∧ ∀ k, 1 ≤ k → k < n →
        ¬ Stone.Pack H (univ : Set A.K) (k+1) k ∧ ¬ Packs H A.K (k+1) k := by
  obtain ⟨A,H,fg,fr,ne,cp,met,zd,_,cts,_,u,lo⟩ := restrict_free n hn
  let : MeasurableSpace A.K := borel _
  let : BorelSpace A.K := ⟨rfl⟩
  have s := Copies.spectrum u lo
  refine ⟨A,H,fg,fr,ne,cp,met,zd,cts,isClopen_univ,u,fun k pos lt =>
    ⟨fun pk => ?_,lo k pos lt⟩⟩
  have := (s.clopen_packing (k+1) k pos).mp pk
  omega

/-- The preorder is the algebraic one on displays, which live in Type 1. -/
def AlmostUnperforated (T : Type 1) [AddCommMonoid T] [Preorder T] : Prop :=
  ∀ (x y : T) (r : ℕ), 0 < r → (r+1) • x ≤ r • y → x ≤ y

private theorem standard (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] : StandardBorelSpace X := by
  let : MetricSpace X := metrizableSpaceMetric X
  infer_instance

theorem failure {G X : Type} [Group G] [MulAction G X] [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [StandardBorelSpace X] [ContinuousConstSMul G X]
    (u : ClopenEquiv G X 3 2) (lo : ¬ Packs G X 2 1) :
    ¬ AlmostUnperforated (BorelType G X) := by
  let : MetricSpace X := metrizableSpaceMetric X
  have hg (g : G) : Measurable (fun x : X => g • x) := (continuous_const_smul g).measurable
  have six : ClopenEquiv G X 6 2 := u.above (by decide) le_rfl
  let a := whole G X
  have eq : (3 : ℕ) • (2 • a) = (2 : ℕ) • a := by
    rw [← mul_nsmul, show 3*2 = (6:ℕ) by decide]
    unfold a
    rw [multiples,multiples]
    exact (eq_iff _ _ _).mpr
      (related_of_equiv hg (schroeder_bernstein hg six.packs six.symm.packs))
  intro good
  obtain ⟨z,h⟩ := good (2 • a) a 2 (by decide) ⟨0,eq.symm.trans (add_zero _).symm⟩
  apply lo
  apply packs_of_le hg
  rw [one_nsmul]
  exact ⟨z,h⟩

/-- The free finitely generated Borel example in §7.6, with the two
witnesses multiples of a single type. -/
theorem free_perforation :
    ∃ (A : Extension.Data Γ (Y 2) (Z 2)) (H : Subgroup Γ),
      letI : MeasurableSpace A.K := borel _
      ∃ _ : StandardBorelSpace A.K, Group.FG H ∧ IsFreeGroup H ∧
      (∀ g : H, Measurable (fun x : A.K => g • x)) ∧
      (∀ g : H, g ≠ 1 → ∀ x : A.K, g • x ≠ x) ∧
      ¬ AlmostUnperforated (BorelType H A.K) := by
  obtain ⟨A,H,fg,fr,ne,cp,met,_,_,cts,free,u,lo⟩ := restrict_free 2 le_rfl
  let : MeasurableSpace A.K := borel _
  let : BorelSpace A.K := ⟨rfl⟩
  let : StandardBorelSpace A.K := standard A.K
  exact ⟨A,H,inferInstance,fg,fr,fun g => (continuous_const_smul g).measurable,
    free,failure u (lo 1 le_rfl (by decide))⟩

end Paper7.SmallGroup
