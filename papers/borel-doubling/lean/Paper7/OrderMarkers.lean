import Mathlib.Algebra.Order.Ring.Int
import Paper7.GreedyColor
import Paper7.AutoRayMap

/-! # Paper 7, §10.3. Nested cuts along any aperiodic Borel automorphism

A finite coloring separates the points within k steps. Among the previous
cuts retain the local color minima. A descent takes boundedly many steps, so
the retained set remains unbounded in both directions on each trajectory.
-/

noncomputable section
open Classical Function Set Filter
namespace Paper7.Ordering.Markers
variable {X : Type} [MeasurableSpace X] (F : X ≃ᵐ X)

def shift (i : ℤ) := ⇑((F.toEquiv : Equiv.Perm X) ^ i)

theorem shift_add (x : X) (i j) : shift F (i+j) x = shift F i (shift F j x) := by
  rw [shift,zpow_add,Equiv.Perm.mul_apply]
  rfl

theorem shift_zero (x : X) : shift F 0 x = x := by simp [shift]

theorem shift_nat (x : X) (n : ℕ) : shift F n x = F^[n] x := by
  rw [shift,zpow_natCast,Equiv.Perm.coe_pow]
  rfl

theorem shift_borel (i : ℤ) : Measurable (shift F i) := by
  cases i with
  | ofNat n =>
    change Measurable (shift F (n : ℤ))
    rw [show shift F (n : ℤ) = (⇑F)^[n] from funext (fun x => shift_nat F x n)]
    exact F.measurable.iterate _
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega,shift,zpow_neg,zpow_natCast,
      ← inv_pow,Equiv.Perm.coe_pow]
    exact F.symm.measurable.iterate _

def Both (S : Set X) : Prop := ∀ (x : X) (a : ℤ),
  (∃ i, a < i ∧ shift F i x ∈ S) ∧ (∃ i, i < a ∧ shift F i x ∈ S)

def Spaced (k : ℕ) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ i : ℤ, 0 < i → i ≤ k → shift F i x ∉ S

structure Cuts where
  S : Set X
  measurable : MeasurableSet S
  both : Both F S

variable [StandardBorelSpace X]
    (free : ∀ x (j : ℕ), 0 < j → F^[j] x ≠ x)

include free in
theorem select (k : ℕ) (D : Cuts F) :
    ∃ E : Cuts F, E.S ⊆ D.S ∧ Spaced F k E.S := by
  let J := ↥(Finset.Icc (-(k : ℤ)) k)
  let v : J → X → X := fun i => shift F i.val
  have mv (i) : Measurable (v i) := shift_borel F _
  have sym (x i) : ∃ j, v j (v i x) = x := by
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp i.property
    refine ⟨⟨-i.val, Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩,?_⟩
    change shift F (-i.val) (shift F i.val x) = x
    rw [← shift_add,neg_add_cancel,shift_zero]
  let d := Fintype.card J
  have ht (x) : (Greedy.near v x).card ≤ d :=
    Finset.card_erase_le.trans (Finset.card_image_le.trans (le_of_eq Finset.card_univ))
  obtain ⟨c,mc,hc⟩ := Greedy.color v mv sym ht
  let S := {x | x ∈ D.S ∧ ∀ i, v i x ∈ D.S → (c x).val ≤ (c (v i x)).val}
  have ms : MeasurableSet S := by
    have h : S = D.S ∩ ⋂ i, ((v i ⁻¹' D.S)ᶜ ∪ {x | (c x).val ≤ (c (v i x)).val}) := by
      ext x
      simp only [S,mem_inter_iff,mem_iInter,mem_union,mem_compl_iff,mem_preimage,
        mem_ofPred_eq, or_iff_not_imp_left,not_not]
    rw [h]
    have mm := (measurable_of_finite (Fin.val : Fin (d+1) → ℕ)).comp mc
    exact D.measurable.inter (MeasurableSet.iInter fun i =>
      ((mv i) D.measurable).compl.union (measurableSet_le mm (mm.comp (mv i))))
  have close (a : ℕ) (x : X) (hx : x ∈ D.S) (ha : (c x).val ≤ a) :
      ∃ i : ℤ, -((a*k : ℕ) : ℤ) ≤ i ∧ i ≤ (a*k : ℕ) ∧ shift F i x ∈ S := by
    induction a generalizing x with
    | zero =>
      refine ⟨0,by simp,by simp,?_⟩
      rw [shift_zero]
      exact ⟨hx,fun i _ => by omega⟩
    | succ a ih =>
      by_cases he : ∀ i, v i x ∈ D.S → (c x).val ≤ (c (v i x)).val
      · refine ⟨0,by simp,by simp,?_⟩
        rw [shift_zero]
        exact ⟨hx,he⟩
      push Not at he
      obtain ⟨j,hj,hl⟩ := he
      obtain ⟨i,h₁,h₂,h₃⟩ := ih _ hj (by omega)
      obtain ⟨a₁,a₂⟩ := Finset.mem_Icc.mp j.property
      rw [Nat.succ_mul]
      exact ⟨i+j.val,by omega,by omega,by rw [shift_add]; exact h₃⟩
  have hb : Both F S := by
    intro x a
    constructor
    · obtain ⟨j,hj,hx⟩ := (D.both x (a + (d*k : ℕ))).1
      obtain ⟨i,h₁,h₂,h₃⟩ := close d _ hx (Nat.le_of_lt_succ (c _).isLt)
      exact ⟨i+j,by omega,by rw [shift_add]; exact h₃⟩
    · obtain ⟨j,hj,hx⟩ := (D.both x (a - (d*k : ℕ))).2
      obtain ⟨i,h₁,h₂,h₃⟩ := close d _ hx (Nat.le_of_lt_succ (c _).isLt)
      exact ⟨i+j,by omega,by rw [shift_add]; exact h₃⟩
  refine ⟨⟨S,ms,hb⟩,fun x hx => hx.1,?_⟩
  intro x hx i hi hk hy
  change x ∈ S at hx
  change shift F i x ∈ S at hy
  let j : J := ⟨i,Finset.mem_Icc.mpr ⟨by omega,hk⟩⟩
  obtain ⟨j',hj⟩ := sym x j
  have ne : v j x ≠ x := by
    change shift F i x ≠ x
    rw [show i = (i.toNat : ℤ) by omega,shift_nat]
    exact free _ _ (by omega)
  have h₁ := hx.2 j hy.1
  have h₂ := hy.2 j' (by change v j' (v j x) ∈ D.S; rw [hj]; exact hx.1)
  change (c (v j x)).val ≤ (c (v j' (v j x))).val at h₂
  rw [hj] at h₂
  exact hc x j ne (Fin.ext (le_antisymm h₁ h₂))

end Paper7.Ordering.Markers
