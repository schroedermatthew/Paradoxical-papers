import InvariantSampling.Sides

/-! Polish realization of countably many Borel self-maps. -/
open TopologicalSpace MeasureTheory Set Topology
namespace InvariantSampling
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

theorem Enumeration.realize [StandardBorelSpace X] (a : Enumeration E) :
    ∃ t : TopologicalSpace X, @PolishSpace X t ∧ @BorelSpace X t _ ∧
      ∀ i, @Continuous X X t t (a.T i) := by
  let D := {t : TopologicalSpace X // @PolishSpace X t ∧ @BorelSpace X t _}
  let d : D := by
    let := upgradeStandardBorel X
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  have next (s : D) : ∃ t : D, t.val ≤ s.val ∧ ∀ i, @Continuous X X t.val s.val (a.T i) := by
    let : TopologicalSpace X := s.val
    have : PolishSpace X := s.prop.1
    have : BorelSpace X := s.prop.2
    have m : Measurable (fun x i => a.T i x) := Measurable.of_eval a.meas
    obtain ⟨t,le,cf,pt⟩ := m.exists_continuous
    have bt : @BorelSpace X t _ :=
      ⟨(s.prop.2.measurable_eq).trans (borel_eq_borel_of_le pt s.prop.1 le).symm⟩
    exact ⟨⟨t,pt,bt⟩,le,(@continuous_pi_iff X ℕ (fun _ => X) t (fun _ => s.val) _).mp cf⟩
  choose step le cont using next
  let u : ℕ → D := Nat.rec d fun _ s => step s
  have dec : Antitone (fun n => (u n).val) :=
    antitone_nat_of_succ_le fun n => le (u n)
  let v (n) := (u n).val
  let t := ⨅ n, v n
  have pt : @PolishSpace X t := PolishSpace.iInf ⟨0,fun n => dec (Nat.zero_le n)⟩
    (fun n => (u n).prop.1)
  have bt : @BorelSpace X t _ := ⟨(d.prop.2.measurable_eq).trans
    (borel_eq_borel_of_le pt d.prop.1 (iInf_le v 0)).symm⟩
  exact ⟨t,pt,bt,fun i => continuous_iInf_rng.mpr fun n =>
    continuous_iInf_dom (i := n+1) (cont (u n) i)⟩

end InvariantSampling
