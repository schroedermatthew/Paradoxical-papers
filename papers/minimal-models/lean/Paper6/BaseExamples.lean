import Paper6.UniqueLifts
import Paper5.AmenableComparison

/-! # Examples of the period and the order on extensions, §§1.2 and 11

The statements about models assume the indicated data of Theorem B.
The arithmetic of the row sets does not depend on any action.
-/

namespace Paper6.Examples
open Set Function Paper5

/-- Keep the first row and use the remaining rows to code an arbitrary subset of ℕ. -/
def ones (S : Set ℕ) : Rows := insert 1 ((fun n => (⟨n+2,by omega⟩ : ℕ+)) '' S)

theorem ones_mem (n : ℕ) (S : Set ℕ) :
    (⟨n+2,by omega⟩ : ℕ+) ∈ ones S ↔ n ∈ S := by
  unfold ones
  constructor
  · rintro (e|⟨m,hm,e⟩)
    · have h := congrArg PNat.val e
      change n + 2 = 1 at h
      omega
    · have h := congrArg PNat.val e
      change m + 2 = n + 2 at h
      exact (Nat.add_right_cancel h) ▸ hm
  · exact fun h => .inr ⟨n,h,rfl⟩

theorem ones_injective : Injective ones := by
  intro S T h
  ext n
  rw [← ones_mem,← ones_mem,h]

theorem ones_gcd (S : Set ℕ) : rowGcd (ones S) = 1 :=
  Nat.eq_one_of_dvd_one (rowGcd_dvd (k := 1) (mem_insert _ _))

theorem pair_gcd (a b : ℕ+) : rowGcd {a,b} = Nat.gcd a.val b.val := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (rowGcd_dvd (mem_insert _ _))
      (rowGcd_dvd (mem_insert_of_mem _ (mem_singleton b)))
  · apply dvd_rowGcd.mpr
    intro k hk
    simp only [mem_insert_iff,mem_singleton_iff] at hk
    rcases hk with rfl|rfl
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.gcd_dvd_right _ _

theorem six_ten : rowGcd {6,10} = 2 := by rw [pair_gcd]; decide

variable {Γ Y R : Type} [Group Γ] [TopologicalSpace Y] [CompactSpace Y]
    {X : Rows → Type} [∀ J, TopologicalSpace (X J)] [∀ J, T2Space (X J)]
    (P : Diagram Y X)
    (π : ∀ J, X J → R) (r : Y → R)
    (base : ∀ J y, π J (P.q J y) = r y)
    {D : Set R} (dense : Dense (r ⁻¹' D))
    (single : ∀ J x y, π J x ∈ D → π J x = π J y → x = y)
    (varies : P.VariableRows)

include base dense single varies in
/-- The two directions of a homeomorphism over R force equality of the row sets. -/
theorem same_rows {I J : Rows} (e : X I ≃ₜ X J) (h : ∀ x, π J (e x) = π I x) : I = J := by
  have maps := P.map_iff π r base dense single varies
  refine Subset.antisymm ((maps J I).mp ⟨e.symm.toContinuousMap,?_⟩)
    ((maps I J).mp ⟨e.toContinuousMap,h⟩)
  intro y
  change π I (e.symm y) = π J y
  rw [← h,e.apply_symm_apply]

variable [∀ J, MulAction Γ (X J)] [∀ J, ContinuousConstSMul Γ (X J)]
    (per : ∀ J, period Γ (X J) = rowGcd J)

include base dense single varies per in
/-- §1.2. An injective family indexed by the power set of ℕ. Even without
equivariance no two distinct members are homeomorphic over R. -/
theorem continuum :
    Injective ones ∧ (∀ S, period Γ (X (ones S)) = 1) ∧
      ∀ S T, S ≠ T → ¬∃ e : X (ones S) ≃ₜ X (ones T), ∀ x, π _ (e x) = π _ x := by
  refine ⟨ones_injective,fun S => (per _).trans (ones_gcd S),?_⟩
  rintro S T ne ⟨e,he⟩
  exact ne (ones_injective (same_rows P π r base dense single varies e he))

include base dense single varies in
/-- §11. These two extensions are incomparable over R. -/
theorem incomparable :
    (¬∃ f : C(X {2},X {6,10}), ∀ x, π _ (f x) = π _ x) ∧
    (¬∃ f : C(X {6,10},X {2}), ∀ x, π _ (f x) = π _ x) := by
  have maps := P.map_iff π r base dense single varies
  rw [maps,maps]
  constructor
  · intro h
    have bad := h (show (6 : ℕ+) ∈ ({6,10} : Rows) from mem_insert _ _)
    exact (by decide : (6 : ℕ+) ≠ 2) bad
  · intro h
    have bad := h (show (2 : ℕ+) ∈ ({2} : Rows) from mem_singleton _)
    simp only [mem_insert_iff,mem_singleton_iff] at bad
    exact (by decide : ¬ ((2 : ℕ+) = 6 ∨ (2 : ℕ+) = 10)) bad

omit [∀ J, T2Space (X J)] in
include per in
/-- Neither singleton model permits a gain of two at any starting height. -/
theorem no_gain (i : ℕ) :
    ¬ Equidecomp Γ (X {6}) i (i+2) ∧ ¬ Equidecomp Γ (X {10}) i (i+2) := by
  have aux (j : ℕ+) (no : ¬ j.val ∣ 2) (h : Equidecomp Γ (X {j}) i (i+2)) : False := by
    have d := h.dvd
    rw [per,rowGcd_singleton,Nat.cast_add,add_sub_cancel_left,Int.natCast_dvd_natCast] at d
    exact no d
  exact ⟨aux 6 (by decide),aux 10 (by decide)⟩

variable [∀ J, CompactSpace (X J)] [∀ J, ZeroDimensionalSpace (X J)]
    (amen : ExactGroup.{0,0} Γ → ∀ J, TopologicallyAmenable Γ (X J))

omit [∀ J, T2Space (X J)] in
include per amen in
/-- §11. The two extensions have the same period, hence identical copy
relations for all positive counts in the exact case. -/
theorem same_counts :
    period Γ (X {2}) = 2 ∧ period Γ (X {6,10}) = 2 ∧
    (ExactGroup.{0,0} Γ → ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      (Equidecomp Γ (X {2}) i j ↔ Equidecomp Γ (X {6,10}) i j)) := by
  have h₂ : period Γ (X {2}) = 2 := (per _).trans (rowGcd_singleton _)
  have h₆ := (per _).trans six_ten
  refine ⟨h₂,h₆,fun h i j hi hj => ?_⟩
  rw [(amen h _).equidecomp_iff hi hj,(amen h _).equidecomp_iff hi hj,h₂,h₆]

variable [MulAction Γ Y]
    (he : ∀ J (g : Γ) y, P.q J (g • y) = g • P.q J y)

/-- The action on the fiber product is the restriction of the diagonal action. -/
noncomputable def joint (eqv : ∀ J (g : Γ) y, P.q J (g • y) = g • P.q J y)
    (I J : Rows) : SubMulAction Γ (X I × X J) where
  carrier := {z | P.drop (inter_subset_left : I ∩ J ⊆ I) z.1 =
    P.drop (inter_subset_right : I ∩ J ⊆ J) z.2}
  smul_mem' g z h := by
    change P.drop (inter_subset_left : I ∩ J ⊆ I) (g • z.1) =
      P.drop (inter_subset_right : I ∩ J ⊆ J) (g • z.2)
    rw [P.drop_equivariant eqv,P.drop_equivariant eqv]
    exact congrArg (g • ·) h

omit [∀ J, ZeroDimensionalSpace (X J)] in
include per in
/-- The period calculation on the actual fiber product, via B(d). -/
theorem fiber_period (hs : P.CanSplice) (I J : Rows) :
    period Γ (joint P he I J) = rowGcd (I ∪ J) := by
  let e : X (I ∪ J) ≃ₜ joint P he I J := P.fiberHomeo hs I J
  have h (g : Γ) (x) : e (g • x) = g • e x := by
    apply Subtype.ext
    exact Prod.ext (P.drop_equivariant he subset_union_left g x)
      (P.drop_equivariant he subset_union_right g x)
  have h' (g : Γ) (x) : e.symm (g • x) = g • e.symm x := by
    apply e.injective
    rw [e.apply_symm_apply,h,e.apply_symm_apply]
  rw [← per]
  exact Nat.dvd_antisymm (period_dvd_of_map e.symm.toContinuousMap h')
    (period_dvd_of_map e.toContinuousMap h)

include per amen in
/-- §11. The product over the empty-row model admits a gain of two
from one copy in the exact case. Doubling one copy always fails. -/
theorem fiber_counts (hs : P.CanSplice) :
    ({6} : Rows) ∩ {10} = ∅ ∧
    period Γ (joint P he {6} {10}) = 2 ∧
    ¬ Equidecomp Γ (joint P he {6} {10}) 1 2 ∧
    (ExactGroup.{0,0} Γ → Equidecomp Γ (joint P he {6} {10}) 1 3) := by
  have hp : period Γ (joint P he {6} {10}) = 2 := by
    rw [fiber_period P per he hs, singleton_union, six_ten]
  refine ⟨?_,hp,?_,?_⟩
  · exact Set.eq_empty_of_forall_notMem fun k hk =>
      (by decide : (6 : ℕ+) ≠ 10) ((show k = 6 from hk.1).symm.trans hk.2)
  · intro e
    have d := e.dvd
    rw [hp] at d
    exact (by decide : ¬ ((2 : ℕ) : ℤ) ∣ (↑(2 : ℕ) - ↑(1 : ℕ))) d
  · intro hx
    let F := joint P he {6} {10}
    have e : X (({6} : Rows) ∪ {10}) ≃ₜ F := P.fiberHomeo hs {6} {10}
    let _ : CompactSpace F := e.compactSpace
    let p : C(F,X {6}) := ⟨fun z => z.val.1,continuous_fst.comp continuous_subtypeVal⟩
    have ha := (amen hx {6}).lift p (fun _ _ => rfl)
    apply (ha.equidecomp_iff le_rfl (show 1 ≤ 3 by decide)).mpr
    change (period Γ (joint P he {6} {10}) : ℤ) ∣ _
    rw [hp]
    decide

end Paper6.Examples
