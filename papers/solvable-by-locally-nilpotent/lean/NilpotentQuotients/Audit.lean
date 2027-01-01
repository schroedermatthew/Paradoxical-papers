import NilpotentQuotients.Printed.Examples
import NilpotentQuotients.Printed.Introduction
import NilpotentQuotients.Printed.Merging
import Mathlib.GroupTheory.Perm.Fin

/-! # Examples and axioms

The examples show that the hypotheses of the printed theorems can be satisfied, also in the cases
that the example groups `G` and `Λ` do not reach. Every `#print axioms` line has to name only
`propext`, `Classical.choice` and `Quot.sound`. -/

namespace NilpotentQuotients.Audit
open FiniteSeries Factors Printed
open scoped Classical Pointwise

/-! ### Groups with the hypothesis on the quotient -/

/-- Locally nilpotent groups are locally virtually nilpotent. -/
theorem local_nilpotent {Q : Type} [Group Q]
    (h : ∀ H : Subgroup Q, Group.FG H → Group.IsNilpotent H) : LocalNil Q := fun H fg => by
  have := h H fg
  exact this.isVirtuallyNilpotent

/-- Locally finite groups are locally virtually nilpotent. -/
theorem local_finite {Q : Type} [Group Q] (h : LocallyFiniteGroup Q) : LocalNil Q := fun H fg => by
  have := h H fg
  exact ⟨⊥,inferInstance,inferInstance⟩

/-- The infinite cyclic group. -/
abbrev Z := Multiplicative ℤ

instance : Countable Z := inferInstanceAs (Countable ℤ)

theorem Z_local : LocalNil Z := local_nilpotent fun _ _ => inferInstance

/-! ### A finite kernel that is not solvable -/

/-- The group `Perm (Fin 5) × ℤ`. -/
abbrev H := Equiv.Perm (Fin 5) × Z

/-- The projection to `ℤ`. -/
def π : H →* Z := MonoidHom.snd _ _

theorem π_onto : Function.Surjective π := fun z => ⟨(1,z),rfl⟩

theorem ker_finite : (π.ker : Set H).Finite := by
  refine Set.Finite.subset (Set.finite_range fun p : Equiv.Perm (Fin 5) => ((p,1) : H)) ?_
  rintro ⟨p,z⟩ h
  exact ⟨p,Prod.ext rfl (show z = 1 from h).symm⟩

/-- The kernel is not solvable. So Theorem 1 does not give the examples below. -/
theorem ker_not_solvable : ¬ Group.IsSolvable π.ker := by
  intro h
  have : Group.IsSolvable (Equiv.Perm (Fin 5)) := Group.isSolvable_of_isSolvable_injective
    (f := ((MonoidHom.inl (Equiv.Perm (Fin 5)) Z).codRestrict π.ker fun p => rfl))
    fun p q e => congrArg (fun u : π.ker => u.val.1) e
  exact Equiv.Perm.not_isSolvable_fin_5 this

/-- The chain `ker π ≥ 1`. -/
def terms : ℕ → Subgroup H
  | 0 => π.ker
  | _+1 => ⊥

instance (j : ℕ) : (terms j).Normal := by
  rcases j with _|j
  · exact MonoidHom.normal_ker _
  · exact inferInstanceAs (⊥ : Subgroup H).Normal

instance : Finite (terms 0) := ker_finite.to_subtype

theorem terms_down (j : ℕ) : terms (j+1) ≤ terms j := bot_le

theorem terms_local : LocalNil (H ⧸ terms 0) := Example.local_ker π π_onto Z_local

theorem terms_fc : FCGroup (terms 0) := fun _ => Set.toFinite _

theorem terms_finite : LocallyFiniteGroup (terms 0) := fun _ _ => inferInstance

/-- The series with the terms `1` and `ker π` is slow. -/
theorem terms_slow : SlowSeries (terms 0) := by
  have fc : Paint.FC (terms 1) (terms 0) := (fc_iff _ _).mp (fc_quotient terms_fc _)
  refine ((mild_iff _).mp (mild_fc (π := QuotientGroup.mk' (terms 0)) ?_ ?_)).2
  · rw [FiniteSeries.LocallyFinite,QuotientGroup.ker_mk']
    exact fun _ _ sub => ker_finite.subset ((Subgroup.closure_le _).mpr sub)
  · rw [QuotientGroup.ker_mk']
    exact fc

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]

/-- Theorem 2 with a slow series for the last factor. -/
example [MulAction H X] [MeasurableConstSMul H X] : Hyperfinite H X :=
  theorem2 1 terms terms_down rfl terms_local (fun j hj => by omega)
    fun _ => Or.inr ⟨terms_finite,terms_slow⟩

/-- Theorem 27 for this chain. -/
theorem terms_regular : AllRegular H :=
  theorem27 H 1 terms terms_down rfl terms_local fun j hj => by
    obtain rfl : j = 0 := by omega
    exact Or.inr ⟨fun _ _ => inferInstance,fc_quotient terms_fc _⟩

/-- Theorem 2 for `n = 0`, that is, for locally virtually nilpotent groups. -/
example (Q : Type) [Group Q] [Countable Q] (h : LocalNil Q) [MulAction Q X]
    [MeasurableConstSMul Q X] : Hyperfinite Q X := by
  refine theorem2 0 (fun _ => (⊥ : Subgroup Q)) (fun _ => le_rfl) rfl ?_ (fun j hj => by omega)
    fun h => by omega
  exact h.comap (QuotientGroup.quotientBot (G := Q)).toMonoidHom
    (QuotientGroup.quotientBot (G := Q)).injective

/-- Theorem 1 for solvable groups. -/
example (Q : Type) [Group Q] [Countable Q] [Group.IsSolvable Q] [MulAction Q X]
    [MeasurableConstSMul Q X] : Hyperfinite Q X := by
  refine theorem1 ⊤ inferInstance (local_finite fun _ _ => ?_)
  have : Subsingleton (Q ⧸ (⊤ : Subgroup Q)) := QuotientGroup.subsingleton_quotient_top
  exact inferInstance

/-- The version of Theorem 2 for free actions, for the action of the group on itself. -/
example [MeasurableSpace H] [DiscreteMeasurableSpace H] : Hyperfinite H H := by
  have : MeasurableConstSMul H H := ⟨fun _ => Measurable.of_discrete⟩
  refine theorem2_free 1 terms terms_down rfl terms_local (fun g x h => mul_eq_right.mp h)
    fun j hj => ?_
  obtain rfl : j = 0 := by omega
  exact Or.inl (fc_quotient terms_fc _)

/-! ### Rules and charts -/

theorem top_fg : Group.FG (⊤ : Subgroup Z) := Group.fg_def.mp inferInstance

theorem top_virtual : Group.IsVirtuallyNilpotent (⊤ : Subgroup Z) := Z_local ⊤ top_fg

/-- The rule in Lemma 6 for the group `ℤ`. -/
example := have := top_fg; lemma6 top_virtual

/-- A chart for `ℤ` with the moves `P`, and the chart for `Perm (Fin 5) × ℤ` that Lemma 23 makes
from it, with the moves `P'` for the new type. -/
example (P : Finset Z) (P' : Finset H) : ∃ (k d : ℕ) (R : Option Unit → Finset H)
    (M : Set (Subgroup H)) (T : Finset H), IsChart ⊤ (fun i : Option Unit => i.elim d fun _ => k)
      (fun i : Option Unit => i.elim P' fun _ => ∅) R M T := by
  have := top_fg
  obtain ⟨k,h⟩ := chart_from_rule (⊤ : Subgroup Z) top_virtual
  obtain ⟨R,T,c⟩ := h P fun g _ => Subgroup.mem_top g
  have tract : Tractable π.ker := proposition11 (terms 0) terms_finite terms_slow
  obtain ⟨C,hC⟩ := lemma23 π π_onto tract (length_exists H).some c
  obtain ⟨d,b,hd⟩ := hC 0
  obtain ⟨R',T',c',-⟩ := hd (fun i => i.elim P' fun _ => ∅) fun _ _ h => by simp at h
  exact ⟨k,d,R',_,T',c'⟩

/-! ### Records -/

/-- The records of an action in Lemma 14 satisfy the hypotheses of Lemma 15.4. -/
example [MulAction H X] [MeasurableConstSMul H X] : Hyperfinite H X := by
  obtain ⟨D,-,act,-⟩ := lemma14 H X
  exact lemma15_4 D act ((regular_iff D).mp (terms_regular X D))

/-! ### Axioms -/

#print axioms Printed.hyperfinite_iff
#print axioms Printed.local_iff
#print axioms Printed.tower_iff
#print axioms Printed.star_iff
#print axioms Printed.condition1_fc
#print axioms Printed.condition1_bound
#print axioms Printed.admissible_iff
#print axioms Printed.word_ring
#print axioms Printed.group_U
#print axioms Printed.U_union
#print axioms Printed.U_properties
#print axioms Printed.lemma3
#print axioms Printed.lemma3_solvable
#print axioms Printed.proposition4_1
#print axioms Printed.proposition4_2
#print axioms Printed.proposition4_3
#print axioms Printed.proposition4_4
#print axioms Printed.proposition4_5
#print axioms Printed.proposition4_6
#print axioms Printed.G_locallyFinite
#print axioms Printed.G_union
#print axioms Printed.proposition5_1
#print axioms Printed.proposition5_2
#print axioms Printed.proposition5_3
#print axioms Printed.proposition5_4
#print axioms Printed.lemma6
#print axioms Printed.name_smul
#print axioms Printed.valid_iff
#print axioms Printed.extend_names
#print axioms Printed.chart_from_rule
#print axioms Printed.reads_iff
#print axioms Printed.word_iff
#print axioms Printed.rho_eq
#print axioms Printed.shorter_colors
#print axioms Printed.band_eq
#print axioms Printed.equation5
#print axioms Printed.length_iff
#print axioms Printed.length_exists
#print axioms Printed.k1_iff
#print axioms Printed.colors_iff
#print axioms Printed.tractable_iff
#print axioms Printed.theorem7
#print axioms Printed.proposition8
#print axioms Printed.lemma9
#print axioms Printed.F_eq
#print axioms Printed.lemma10
#print axioms Printed.proposition11
#print axioms Printed.lemma12
#print axioms Printed.system_iff
#print axioms Printed.opening_iff
#print axioms Printed.reach_least
#print axioms Printed.approx_iff
#print axioms Printed.cost_iff
#print axioms Printed.cost_zero
#print axioms Printed.lemma13
#print axioms Printed.relation_E
#print axioms Printed.relation_E_borel
#print axioms Printed.lemma14
#print axioms Printed.small_iff
#print axioms Printed.lemma15_1_2
#print axioms Printed.lemma15_3
#print axioms Printed.lemma15_4
#print axioms Printed.regular_iff
#print axioms Printed.theorem16
#print axioms Printed.family_iff
#print axioms Printed.proposition17
#print axioms Printed.home_iff
#print axioms Printed.ball_iff
#print axioms Printed.test_iff
#print axioms Printed.equation11
#print axioms Printed.controls_iff
#print axioms Printed.proposition18
#print axioms Printed.number_least
#print axioms Printed.lemma19
#print axioms Printed.lemma20
#print axioms Printed.allRegular_iff
#print axioms Printed.proposition21
#print axioms Printed.proposition22
#print axioms Printed.sigma_mul
#print axioms Printed.bounded_over
#print axioms Printed.lemma23
#print axioms Printed.marks_iff
#print axioms Printed.task_iff
#print axioms Printed.solution_iff
#print axioms Printed.covers_iff
#print axioms Printed.separates_iff
#print axioms Printed.cut_task
#print axioms Printed.more_task
#print axioms Printed.tag_iff
#print axioms Printed.maximum_tag
#print axioms Printed.bornology_iff
#print axioms Printed.playable_zero
#print axioms Printed.playable_succ
#print axioms Printed.path_iff
#print axioms Printed.enumeration_iff
#print axioms Printed.proposition24
#print axioms Printed.proposition25
#print axioms Printed.proposition26
#print axioms Printed.theorem27
#print axioms Printed.theorem1
#print axioms Printed.theorem2
#print axioms Printed.theorem2_free

end NilpotentQuotients.Audit
