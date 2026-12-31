import Paper8.Comparison

/-! A special case of Theorem A(a) obtained directly from §9.
A finite kernel bounds the number of lifts in every quotient fiber,
independently of the size of the target. -/

open Finset
open scoped Classical
namespace Paper8
variable {G Q X : Type} [Group G] [Group Q] (π : G →* Q) (hsurj : Function.Surjective π)

include hsurj

theorem repetitions_le_kernel [Finite π.ker] (F : Finset G) :
    repetitions π F ≤ Nat.card π.ker := by
  rw [repetitions_le_iff]
  intro q
  obtain ⟨a,ha⟩ := hsurj q
  let S := F.filter (fun g => π g = q)
  let f : S → π.ker := fun x => ⟨a⁻¹ * x.val,by
    simp [MonoidHom.mem_ker,ha,(mem_filter.mp x.property).2]⟩
  have inj : Function.Injective f := fun x y e =>
    Subtype.ext (mul_left_cancel (show a⁻¹ * x.val = a⁻¹ * y.val from congrArg Subtype.val e))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, S] using
    (Nat.card_le_card_of_injective f inj)

variable [MetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hmin : MulAction.IsMinimal G X)

include hmin

theorem finite_kernel_single [Finite π.ker] (hex : Expansion Q)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : mπ π V = 1 := by
  have hm := (minimal_iff_hits G X).mp hmin
  obtain ⟨η,hη,step⟩ := remove_repetitions π hsurj hex hm (Nat.card π.ker) hv hne
  obtain ⟨x,_⟩ := hne
  have hp : 0 < η/3 := by positivity
  have hn : (Metric.ball x (η/3)).Nonempty := Metric.nonempty_ball.mpr hp
  obtain ⟨F,hF⟩ := exists_return_cover hm Metric.isOpen_ball hn
  apply step _ Metric.isOpen_ball hn ((Metric.diam_ball hp.le).trans_lt (by linarith))
  exact (mπ_le π hF).trans (repetitions_le_kernel π hsurj F)

theorem theoremA_finite_kernel [Finite π.ker] [Infinite Q] [Infinite X]
    (ha : TopologicallyAmenable G X) {p : ℕ} (hp : 0 < p) (ht : Towers Q p)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V :=
  comparison_of_single π hsurj hmin
    (fun _ => finite_kernel_single π hsurj hmin ht.expansion) ha hp ht hv hne

end Paper8
