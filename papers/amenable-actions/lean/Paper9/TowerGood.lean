import Paper9.TowerBand

/-! §7.2. Find good classes and slots. Every action-invariant
probability gives the slots more mass than the exceptional part.
Every tower-invariant probability on the good part passes the test. -/
open Set Filter Topology MeasureTheory
namespace Paper9.Tower
open Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    {R T : X → X → Prop} {A B C D : Set X}

variable {G : Type} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] {μ : Measure X}

variable {L : ℕ} {e : ℝ} {P : Set X}

omit [Nonempty X] in
lemma good_bound [IsFiniteMeasure μ] (t : AFTower T) (hi : Invariant T μ)
    (a : IsClopen A) (b : IsClopen B) (d : IsClopen D) (s : Stable T D)
    (sub : ∀ x ∈ D, x ∉ Excess T A B e) :
    μ.real (A ∩ D) - μ.real (B ∩ D) ≤ e * μ.real D := by
  have l := real_counts t hi (isClopen_univ.inter d) (a.inter d) (b.inter d) (-e) 1 (-1)
    (fun x => by
      rw [cut_qty s,cut_qty s,cut_qty s]
      by_cases hx : x ∈ D
      · have k : (qty T x A : ℝ) - qty T x B ≤ e * (fiber T x).ncard := le_of_not_gt (sub x hx)
        simp only [qty,inter_univ,ite_eq_left hx] at *
        linarith only [k]
      simp [hx])
  rw [univ_inter] at l
  linarith only [l]

variable [Countable G] [PerfectSpace X]

lemma good_slots (hm : MulAction.IsMinimal G X) (cap : Capture G X)
    (hr : GTower G R) (g : G) (a : IsClopen A) (ep : 0 < e) (lp : 0 < L) :
    ∃ (T : X → X → Prop) (D P : Set X), GTower G T ∧ R ≤ T ∧
      IsClopen D ∧ Stable T D ∧ IsClopen P ∧ P ⊆ D ∧
      (∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
        μ.real Dᶜ < μ.real P) ∧
      ∀ ν : Measure X, IsFiniteMeasure ν → Invariant T ν →
        L * ν.real P ≤ ν.real D ∧
          |ν.real (((fun z => g • z) ⁻¹' A) ∩ D) - ν.real (A ∩ D)| ≤ e * ν.real D := by
  classical
  let V := (fun z => g • z) ⁻¹' A
  have v : IsClopen V := a.preimage (continuous_const_smul g)
  obtain ⟨F,hF⟩ := large hm L
  let H := insert g (insert g⁻¹ F)
  obtain ⟨η,ηp,limit⟩ := threshold ep L
  obtain ⟨T,t,le,m⟩ := lemma18 cap hr H ηp
  let M := {x | ¬ Captures T H x}
  let D := (Bad T V A e L)ᶜ
  have d : IsClopen D := (bad_clopen t.tower v a).compl
  have s : Stable T D := fun _ _ r => not_congr (bad_stable t.tower r)
  have l (x) (hx : x ∈ D) : L ≤ (fiber T x).ncard :=
    le_of_not_gt fun lt => hx (Or.inl (Or.inl lt))
  obtain ⟨P,h,q⟩ := select_qty t.tower (fun n => n / L) (fun _ => Nat.div_le_self _ _)
  refine ⟨T,D,P ∩ D,t,le,d,s,h.inter d,inter_subset_right,?_,?_⟩
  · intro μ prob inv
    have hi := inv_gtower t inv
    have bound := (slot_bounds t.tower hi d s h q l lp).1
    have mlt : μ.real M < η := ENNReal.toReal_lt_of_lt_ofReal (m μ prob inv)
    have b := excess_bound t.tower v a ep hi inv g (fun _ u => u)
      (show g ∈ H from Finset.mem_insert_self _ _)
    have b' := excess_bound t.tower a v ep hi inv g⁻¹
      (fun x u => show g • g⁻¹ • x ∈ A by rwa [smul_inv_smul])
      (show g⁻¹ ∈ H from Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have small : {x | (fiber T x).ncard < L} ⊆ M := by
      intro x u ok
      exact (hF T t.tower x (fun h a => ok h
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem a)))).not_gt u
    have union := ((measureReal_union_le (μ := μ) _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_mono small) b)) b'))
    have dc : Dᶜ = Bad T V A e L := compl_compl _
    apply limit _ _ _ mlt (by rw [dc]; exact union)
    rw [measureReal_compl d.isOpen.measurableSet,probReal_univ,sub_sub_cancel]
    exact bound
  intro ν finν hi
  refine ⟨(slot_bounds t.tower hi d s h q l lp).2,abs_le.mpr ⟨?_,?_⟩⟩
  · have r := good_bound (e := e) t.tower hi a v d s (fun _ hx h => hx (Or.inr h))
    linarith only [r]
  exact good_bound t.tower hi v a d s (fun _ hx h => hx (Or.inl (Or.inr h)))

end Paper9.Tower
