import PolycyclicQuotients.Printed.Examples
import PolycyclicQuotients.Printed.Introduction
import PolycyclicQuotients.Printed.Merging
import FiniteSeries.Subgroups
import Mathlib.GroupTheory.Perm.Fin

/-! # Examples and axioms

The examples show that the hypotheses of the printed theorems can be satisfied, also in the cases
that the example groups `G` and `Λ` do not reach. Every `#print axioms` line has to name only
`propext`, `Classical.choice` and `Quot.sound`. -/

namespace PolycyclicQuotients.Audit
open FiniteSeries Factors Printed
open scoped Classical Pointwise
open scoped commutatorElement

/-! ### Groups with the hypothesis on the quotient -/

/-- Finitely generated abelian groups are polycyclic. -/
theorem polycyclic_abelian (A : Type) [g : Group A] [Group.FG A] (comm : ∀ a b : A, a*b = b*a) :
    Polycyclic A := by
  let _ : CommGroup A := { g with mul_comm := comm }
  have : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' ℤ (Additive A)
  exact (Polycyclic.functions (Fin n)).map
    (AddMonoidHom.toMultiplicativeLeft f.toAddMonoidHom) hf

/-- Finitely generated nilpotent groups are polycyclic. -/
theorem polycyclic_nilpotent (G : Type) [Group G] [nil : Group.IsNilpotent G] (fg : Group.FG G) :
    Polycyclic G := by
  refine Group.nilpotent_center_quotient_ind (P := fun G _ _ => Group.FG G → Polycyclic G) G
    (fun G _ _ _ => .trivial G) (fun G _ _ ih fg => ?_) fg
  have q := ih (Group.fg_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center G)))
  have c : Group.FG (Subgroup.center G) :=
    FiniteSeries.Growth.virtual_subgroups (Group.IsNilpotent.isVirtuallyNilpotent inferInstance) _
  refine q.of_hom (QuotientGroup.mk' (Subgroup.center G)) ?_
  rw [QuotientGroup.ker_mk']
  exact polycyclic_abelian _ fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a)

/-- Locally virtually nilpotent groups are locally virtually polycyclic. So Theorem 1 contains the
case of these quotients. -/
theorem local_nil {Q : Type} [Group Q] (h : Example.LocalNil Q) : LocalPoly Q := fun H fg => by
  obtain ⟨K,nil,fin⟩ := h H fg
  have : Group.FG K := Subgroup.fg_of_index_ne_zero K
  exact ⟨K,fin,polycyclic_nilpotent K this⟩

/-- Locally nilpotent groups are locally virtually polycyclic. -/
theorem local_nilpotent {Q : Type} [Group Q]
    (h : ∀ H : Subgroup Q, Group.FG H → Group.IsNilpotent H) : LocalPoly Q :=
  local_nil fun H fg => by
    have := h H fg
    exact this.isVirtuallyNilpotent

/-- Locally finite groups are locally virtually polycyclic. -/
theorem local_finite {Q : Type} [Group Q] (h : LocallyFiniteGroup Q) : LocalPoly Q := fun H fg => by
  have := h H fg
  exact ⟨⊥,inferInstance,.trivial _⟩

/-- The infinite cyclic group. -/
abbrev Z := Multiplicative ℤ

instance : Countable Z := inferInstanceAs (Countable ℤ)

theorem Z_local : LocalPoly Z := local_nilpotent fun _ _ => inferInstance

/-! ### A group of finite Hirsch length that is not virtually polycyclic -/

theorem hirsch_comap {G K : Type} [Group G] [Group K] (h : FiniteHirsch G) (f : K →* G)
    (inj : Function.Injective f) : FiniteHirsch K := by
  obtain ⟨n,M,nm,d,fin,bot,down,fac⟩ := h
  refine ⟨n,fun i => (M i).comap f,fun i => (nm i).comap f,d,?_,?_,
    fun i => Subgroup.comap_mono (down i),fun i hi => ⟨fun a ha b hb => ?_,fun x hx => ?_⟩⟩
  · refine Finite.of_injective (QuotientGroup.map ((M 0).comap f) (M 0) f le_rfl) ?_
    intro x y e
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective _ y
    change (f a : G ⧸ M 0) = (f b : G ⧸ M 0) at e
    have m := QuotientGroup.eq.mp e
    rw [← map_inv,← map_mul] at m
    exact QuotientGroup.eq.mpr (show a⁻¹*b ∈ (M 0).comap f from m)
  · change (M n).comap f = ⊥
    rw [bot]
    exact (MonoidHom.ker_eq_bot_iff f).mpr inj
  · change f _ ∈ M (i+1)
    rw [map_commutatorElement]
    exact (fac i hi).1 _ ha _ hb
  · obtain ⟨m,ne,hm⟩ := (fac i hi).2 (fun j => f (x j)) hx
    refine ⟨m,ne,?_⟩
    change f _ ∈ M (i+1)
    rw [map_powers]
    exact hm

/-- The group `ℤ/2 ≀ ℤ`. -/
abbrev Lamplighter := Lamps.Wr (Multiplicative (ZMod 2)) Z

open Lamps in
/-- Every finitely generated subgroup of `ℤ/2 ≀ ℤ` is of finite Hirsch length. -/
theorem lamplighter_hirsch : LocalHirsch Lamplighter := by
  let r : Lamplighter →* Z := right
  have main : FiniteHirsch Lamplighter := by
    refine ⟨2,fun i => match i with | 0 => ⊤ | 1 => r.ker | _ => ⊥,?_,
      fun i => match i with | 0 => 1 | _ => 0,?_,rfl,?_,?_⟩
    · rintro (_|_|i)
      · exact inferInstanceAs (⊤ : Subgroup Lamplighter).Normal
      · exact MonoidHom.normal_ker _
      · exact inferInstanceAs (⊥ : Subgroup Lamplighter).Normal
    · have : Subsingleton (Lamplighter ⧸ (⊤ : Subgroup Lamplighter)) :=
        QuotientGroup.subsingleton_quotient_top
      exact inferInstanceAs (Finite (Lamplighter ⧸ (⊤ : Subgroup Lamplighter)))
    · rintro (_|_|i)
      · exact le_top
      · exact bot_le
      · exact le_rfl
    · rintro (_|_|i) hi
      · refine ⟨fun a _ b _ => ?_,fun x _ => ?_⟩
        · change r ⁅a,b⁆ = 1
          rw [map_commutatorElement]
          exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
        · change ∃ m : Fin 2 → ℤ, m ≠ 0 ∧ r (List.ofFn fun j => x j ^ m j).prod = 1
          let u : ℤ := (r (x 0)).toAdd
          let v : ℤ := (r (x 1)).toAdd
          have key (m : Fin 2 → ℤ) (h : m 0 * u + m 1 * v = 0) :
              r (List.ofFn fun j => x j ^ m j).prod = 1 := by
            rw [map_powers]
            simp only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one]
            exact h
          by_cases z : v = 0
          · exact ⟨![0,1],fun e => by simpa using congrFun e 1,key _ (by simp [z])⟩
          · refine ⟨![v,-u],fun e => z (by simpa using congrFun e 0),key _ ?_⟩
            simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
            ring
      · refine ⟨fun a ha b hb => ?_,fun x hx => ⟨fun _ => 2,fun e => ?_,?_⟩⟩
        · exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
            (ker_comm mul_comm ha hb))
        · exact absurd (congrFun e 0) (by decide)
        · refine Subgroup.mem_bot.mpr ?_
          have h : x 0 ∈ (right : Lamplighter →* Z).ker := hx 0
          have sq : x 0 ^ (2 : ℕ) = 1 := ker_ext (pow_mem h 2) (one_mem _) fun j => by
            rw [coord_pow h,coord_one]
            generalize coord (x 0) j = c
            revert c
            decide
          simp only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one]
          exact_mod_cast sq
      · omega
  exact fun B _ => hirsch_comap main B.subtype B.subtype_injective

open Lamps in
/-- The group `ℤ/2 ≀ ℤ` is not locally virtually polycyclic. -/
theorem lamplighter_not_local : ¬ LocalPoly Lamplighter := by
  intro h
  have : Infinite Z := inferInstanceAs (Infinite ℤ)
  have : Nontrivial (Multiplicative (ZMod 2)) := inferInstanceAs (Nontrivial (ZMod 2))
  have : Group.FG Z := Group.fg_of_surjective (f := MonoidHom.id Z) Function.surjective_id
  have : Group.FG Lamplighter := Lamps.fg
  have top : Group.FG (⊤ : Subgroup Lamplighter) := Group.fg_def.mp this
  obtain ⟨E,hE⟩ := fg_below ⊤ (h ⊤ top) (right (F := Multiplicative (ZMod 2)) (J := Z)).ker le_top
  exact ker_not_fg E hE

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

theorem terms_local : LocalPoly (H ⧸ terms 0) := Z_local.ker π π_onto

theorem terms_fc : FCGroup (terms 0) := fun _ => Set.toFinite _

theorem terms_finite : LocallyFiniteGroup (terms 0) := fun _ _ => inferInstance

/-- The series with the terms `1` and `ker π` is slow. -/
theorem terms_slow : SlowSeries (terms 0) :=
  slow_one (growth_fc terms_finite le_rfl _ (fc_quotient terms_fc _))

/-- The same for the factor `terms 0/terms 1` in the quotient by `terms 1`. -/
theorem factor_slow : LocallyFiniteGroup (Factor (terms 1) (terms 0)) ∧
    SlowSeries ((terms 0).map (QuotientGroup.mk' (terms 1))) := by
  have loc : LocallyFiniteGroup (Factor (terms 1) (terms 0)) := fun _ _ => inferInstance
  refine ⟨loc,((mild_iff _).mp (mild_basic ((locFin_iff _ _).mp loc) ?_)).2⟩
  exact (fc_iff _ _).mp (fc_quotient terms_fc _)

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]

/-- Theorem 2 with a slow series. -/
example [MulAction H X] [MeasurableConstSMul H X] : Hyperfinite H X :=
  theorem2 1 terms terms_down rfl terms_local fun j hj => by
    obtain rfl : j = 0 := by omega
    exact Or.inr factor_slow

/-- Theorem 30 for this chain. -/
theorem terms_regular : AllRegular H :=
  theorem30 H 1 terms terms_down rfl terms_local fun j hj => by
    obtain rfl : j = 0 := by omega
    exact proposition10 _ ((locallyFinite_factor _ _).mp factor_slow.1) factor_slow.2

/-- Corollary 31 for the group `ℤ ≀ (Perm (Fin 5) ≀ (ℤ ≀ ℤ))`. -/
example : let G := Lamps.Wr Z (Lamps.Wr (Equiv.Perm (Fin 5)) (Lamps.Wr Z Z))
    ∀ [MulAction G X] [MeasurableConstSMul G X], Hyperfinite G X := by
  intro G _ _
  have solvable : Group.IsSolvable Z := Group.isSolvable_of_comm mul_comm
  exact corollary31 (.wreath _ _ (Or.inl solvable) (.wreath _ _ (Or.inr fun _ _ => inferInstance)
    (.wreath _ _ (Or.inl solvable) (.base _ Z_local))))

/-- Theorem 2 for `n = 0`, that is, for locally virtually polycyclic groups. -/
example (Q : Type) [Group Q] [Countable Q] (h : LocalPoly Q) [MulAction Q X]
    [MeasurableConstSMul Q X] : Hyperfinite Q X := by
  refine theorem2 0 (fun _ => (⊥ : Subgroup Q)) (fun _ => le_rfl) rfl ?_ fun j hj => by omega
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
  refine theorem2_free 1 terms terms_down rfl (fun g x h => mul_eq_right.mp h) terms_local.hirsch
    fun j hj => ?_
  obtain rfl : j = 0 := by omega
  exact Or.inl (fc_quotient terms_fc _)

/-- The version of Theorem 2 for free actions reaches `ℤ/2 ≀ ℤ` as the quotient `G/N 0`. Here the
group acts on itself, and `n = 0`. -/
example [MeasurableSpace Lamplighter] [DiscreteMeasurableSpace Lamplighter] :
    Hyperfinite Lamplighter Lamplighter := by
  have : MeasurableConstSMul Lamplighter Lamplighter := ⟨fun _ => Measurable.of_discrete⟩
  refine theorem2_free 0 (fun _ => (⊥ : Subgroup Lamplighter)) (fun _ => le_rfl) rfl
    (fun g x h => mul_eq_right.mp h) (fun B fg => ?_) fun j hj => by omega
  let e := (QuotientGroup.quotientBot (G := Lamplighter)).toMonoidHom
  have inj : Function.Injective e := (QuotientGroup.quotientBot (G := Lamplighter)).injective
  have s := lamplighter_hirsch (B.map e) (Group.fg_of_surjective (e.subgroupMap_surjective B))
  exact hirsch_comap s (e.subgroupMap B) fun a b h => Subtype.ext (inj (congrArg Subtype.val h))

/-! ### Charts -/

theorem top_fg : Group.FG (⊤ : Subgroup Z) := Group.fg_def.mp inferInstance

theorem top_virtual : VirtuallyPolycyclic (⊤ : Subgroup Z) := Z_local ⊤ top_fg

/-- The chart in Theorem 12 for the group `ℤ`. -/
example := theorem12 (⊤ : Subgroup Z) top_virtual

/-- A chart for `ℤ` with the moves `P`, and the chart for `Perm (Fin 5) × ℤ` that Lemma 13 makes
from it, with the moves `P'` for the new type. -/
example (P : Finset Z) (P' : Finset H) : ∃ (k d : ℕ) (R : Option Unit → Finset H)
    (M : Set (Subgroup H × Subgroup H)) (T : Finset H),
      IsChart ⊤ (fun i : Option Unit => i.elim d fun _ => k)
      (fun i : Option Unit => i.elim P' fun _ => ∅) R M T := by
  obtain ⟨k,h⟩ := theorem12 (⊤ : Subgroup Z) top_virtual
  obtain ⟨R,T,c⟩ := h P fun g _ => Subgroup.mem_top g
  have tract : Tractable π.ker := proposition10 (terms 0) terms_finite terms_slow
  obtain ⟨C,hC⟩ := lemma13 π π_onto tract (length_exists H).some c
  obtain ⟨D,-,-,b,hd⟩ := hC 0
  obtain ⟨R',T',c',-⟩ := hd (fun i => i.elim P' fun _ => ∅) fun _ _ h => by simp at h
  exact ⟨k,_,R',_,T',c'⟩

/-! ### Records -/

/-- The records of an action in Lemma 18 satisfy the hypotheses of Lemma 19.4. -/
example [MulAction H X] [MeasurableConstSMul H X] : Hyperfinite H X := by
  obtain ⟨D,-,act,-⟩ := lemma18 H X
  exact lemma19_4 D act ((regular_iff D).mp (terms_regular X D))

/-! ### Axioms -/

#print axioms Printed.hyperfinite_iff
#print axioms Printed.polycyclic_iff
#print axioms Printed.virtually_polycyclic_iff
#print axioms Printed.local_iff
#print axioms Printed.independent_tail
#print axioms Printed.independent_le
#print axioms Printed.rankLE_iff
#print axioms Printed.rank_exists
#print axioms Printed.finite_hirsch_iff
#print axioms Printed.local_hirsch_iff
#print axioms Printed.polycyclic_hirsch
#print axioms Printed.tower_iff
#print axioms Printed.star_iff
#print axioms Printed.condition1_fc
#print axioms Printed.condition1_bound
#print axioms Printed.admissible_iff
#print axioms Printed.word_ring
#print axioms Printed.group_U
#print axioms Printed.U_union
#print axioms Printed.epsilon
#print axioms Printed.group_V
#print axioms Printed.V_properties
#print axioms Printed.local_nil_iff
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
#print axioms Printed.finitary_iff
#print axioms Printed.middle_factor
#print axioms Printed.name_smul
#print axioms Printed.valid_iff
#print axioms Printed.detects_iff
#print axioms Printed.names_of_points
#print axioms Printed.names_from_cosets
#print axioms Printed.extend_names
#print axioms Printed.same_center
#print axioms Printed.chart_smaller
#print axioms Printed.chart_tests
#print axioms Printed.chart_join
#print axioms Printed.chart_restrict
#print axioms Printed.reads_iff
#print axioms Printed.word_iff
#print axioms Printed.rho_eq
#print axioms Printed.shorter_colors
#print axioms Printed.band_eq
#print axioms Printed.equation4
#print axioms Printed.length_iff
#print axioms Printed.length_exists
#print axioms Printed.k1_iff
#print axioms Printed.colors_iff
#print axioms Printed.size_least
#print axioms Printed.tractable_iff
#print axioms Printed.theorem6
#print axioms Printed.proposition7
#print axioms Printed.lemma8
#print axioms Printed.F_eq
#print axioms Printed.lemma9
#print axioms Printed.proposition10
#print axioms Printed.lemma11
#print axioms Printed.theorem12
#print axioms Printed.sigma_mul
#print axioms Printed.bounded_over
#print axioms Printed.lemma13
#print axioms Printed.proposition14
#print axioms Printed.free_remark
#print axioms Printed.rule_iff
#print axioms Printed.lemma15
#print axioms Printed.lemma16
#print axioms Printed.system_iff
#print axioms Printed.opening_iff
#print axioms Printed.reach_least
#print axioms Printed.approx_iff
#print axioms Printed.cost_iff
#print axioms Printed.cost_zero
#print axioms Printed.lemma17
#print axioms Printed.relation_E
#print axioms Printed.relation_E_borel
#print axioms Printed.lemma18
#print axioms Printed.small_iff
#print axioms Printed.lemma19_1_2
#print axioms Printed.lemma19_3
#print axioms Printed.lemma19_4
#print axioms Printed.regular_iff
#print axioms Printed.theorem20
#print axioms Printed.family_iff
#print axioms Printed.proposition21
#print axioms Printed.home_iff
#print axioms Printed.ball_iff
#print axioms Printed.test_iff
#print axioms Printed.equation13
#print axioms Printed.controls_iff
#print axioms Printed.proposition22
#print axioms Printed.number_least
#print axioms Printed.lemma23
#print axioms Printed.lemma24
#print axioms Printed.allRegular_iff
#print axioms Printed.proposition25
#print axioms Printed.proposition26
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
#print axioms Printed.proposition27
#print axioms Printed.ChartsFor.charts
#print axioms Printed.charts_polycyclic
#print axioms Printed.charts_hirsch
#print axioms Printed.proposition28
#print axioms Printed.proposition29
#print axioms Printed.theorem30
#print axioms Printed.theorem1
#print axioms Printed.theorem2
#print axioms Printed.theorem2_free
#print axioms Printed.corollary31

end PolycyclicQuotients.Audit
