import Paper9.TowerLeak

/-! §7.2. Clopen smoothing in a single extension from the
capture and comparison inputs. -/
open Set Filter Topology MeasureTheory
namespace Paper9.Tower
open Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    {R T : X → X → Prop} {A B C D : Set X}

variable {G : Type} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] {μ : Measure X}

variable [PerfectSpace X] [Countable G]

def Strict (G X : Type) [Group G] [MetricSpace X] [MulAction G X] [MeasurableSpace X] :=
  ∀ A B : Set X, IsClopen A → IsClopen B →
    (∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
      μ.real A < μ.real B) → Cut.Fits G A B 1 1

lemma smooth_of_strict (hm : MulAction.IsMinimal G X) (cap : Capture G X)
    (cmp : Strict G X) : Smoothing G X := by
  intro R hr g A a δ p _
  let e := δ / 2
  have ep : 0 < e := half_pos p
  obtain ⟨N,hN⟩ := class_bound hr.tower
  obtain ⟨L,hL⟩ := exists_nat_gt (N / e)
  have lp : 0 < L := Nat.cast_pos (α := ℝ) |>.mp ((div_nonneg (Nat.cast_nonneg _) ep.le).trans_lt hL)
  obtain ⟨T,D,P,t,le,d,s,u,sub,small,bounds⟩ := good_slots hm cap hr g a ep lp
  obtain ⟨q⟩ := cmp _ _ d.compl u small
  obtain ⟨b⟩ := base_map hr
  obtain ⟨S,w,i,j,k⟩ := reseat t le b d s sub q
  refine ⟨S,w,i,?_⟩
  intro ν prob inv
  have r := inv_restrict t.tower inv s d j
  obtain ⟨slots,bal⟩ := bounds _ inferInstance r
  have y : P ∩ D = P := inter_eq_left.mpr sub
  let V := (fun x => g • x) ⁻¹' A
  have v : IsClopen V := a.preimage (continuous_const_smul g)
  rw [measureReal_restrict_apply u.isOpen.measurableSet,y,
    measureReal_restrict_apply d.isOpen.measurableSet,inter_self] at slots
  rw [measureReal_restrict_apply (v.inter d).isOpen.measurableSet,
    measureReal_restrict_apply (a.inter d).isOpen.measurableSet,
    measureReal_restrict_apply d.isOpen.measurableSet,inter_assoc,inter_assoc,
    inter_self] at bal
  have bound := leak hr.tower i b d (fun _ _ z => s (le _ _ z)) inv (fun x => (hN x).2) q k
  have z : ν.real Dᶜ ≤ e := by
    apply bound.trans
    have n := (div_lt_iff₀ ep).mp hL
    calc
      (N : ℝ) * ν.real P ≤ (L * e) * ν.real P :=
        mul_le_mul_of_nonneg_right n.le measureReal_nonneg
      _ = e * (L * ν.real P) := by rw [mul_comm (L : ℝ),mul_assoc]
      _ ≤ e * 1 := mul_le_mul_of_nonneg_left (slots.trans measureReal_le_one) ep.le
      _ = e := mul_one _
  simpa only [e,add_halves] using full_error ep z bal

end Paper9.Tower
