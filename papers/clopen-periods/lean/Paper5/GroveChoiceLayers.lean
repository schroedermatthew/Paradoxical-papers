import Paper5.GroveChoice
import Paper5.GroveLayers

/-!
# Invariant sets of layers, equation (9) and exact periods after Proposition 8
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical Finset

variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {k : ℤ}

def ClosedLayers (F : Family Γ X L) (P : Finset L) :=
  ∀ x v w, F.edge x v w → (v.layer ∈ P ↔ w.layer ∈ P)

variable [ContinuousConstSMul Γ X] [Fintype L]

theorem layers_upper (ht : F.TypeK k) {P : Finset L} (hc : F.ClosedLayers P) :
    (P.card * k) • (1 : C(F.Whole,ℤ)) ∈ differences Γ _ := by
  exact F.equation9 k (fun x v => (ht x v).2) P hc

theorem layers_dvd {n : ℕ} (ht : F.TypeK n) {P : Finset L} (hc : F.ClosedLayers P) :
    period Γ F.Whole ∣ P.card * n := by
  apply Int.natCast_dvd_natCast.mp
  rw [Int.natCast_mul,period_dvd_iff]
  exact layers_upper ht hc

variable {Y : Type} [TopologicalSpace Y] [MulAction Γ Y] [ContinuousConstSMul Γ Y]
  [CompactSpace X] [CompactSpace Y] [Nonempty Y]

theorem layers_period {n : ℕ} (ht : F.TypeK n) (μ : Charge Γ X ℤ) (mix : Mixing Γ Y)
    (hy : period Γ Y = 0) (hd : (F.lift Y).Descends)
    {P Q : Finset L} (hp : F.ClosedLayers P) (hq : F.ClosedLayers Q)
    (hc : P.card.Coprime Q.card) :
    period Γ (F.Whole × Y) = n ∧ period Γ F.Whole = n := by
  have hu := Nat.dvd_gcd (layers_dvd ht hp) (layers_dvd ht hq)
  rw [Nat.gcd_mul_right,hc.gcd_eq_one,one_mul] at hu
  have map : period Γ (F.Whole × Y) ∣ period Γ F.Whole :=
    period_dvd_of_map ⟨Prod.fst,continuous_fst⟩ (fun _ _ => rfl)
  have hl : n ∣ period Γ (F.Whole × Y) := Int.natCast_dvd_natCast.mp
    (choice_of_descent ht μ mix hy hd ((period_dvd_iff Γ _ _).mp dvd_rfl))
  exact ⟨Nat.dvd_antisymm (map.trans hu) hl,Nat.dvd_antisymm hu (hl.trans map)⟩

theorem single_period [Unique L] {n : ℕ} (ht : F.TypeK n) (μ : Charge Γ X ℤ)
    (mix : Mixing Γ Y) (hy : period Γ Y = 0) (hd : (F.lift Y).Descends) :
    period Γ (F.Whole × Y) = n ∧ period Γ F.Whole = n := by
  have cl : F.ClosedLayers univ := fun _ _ _ _ => iff_of_true (mem_univ _) (mem_univ _)
  exact layers_period ht μ mix hy hd cl cl (by simp)

end Paper5.Grove.Family
