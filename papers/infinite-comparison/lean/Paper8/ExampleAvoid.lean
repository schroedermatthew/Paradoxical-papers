import Paper8.ExampleLamps

/-! §§10.1 and 11.1. A coordinate assigned to each quotient label
can block every move with that label at once. -/

open Finset
open scoped Classical
namespace Paper8.Rotate
variable {Q X I C : Type} [Group Q] [MulAction Q X] [MulAction Q I] [AddCommGroup C]

/-- Assign coordinates globally. A counterexample to any proposed finite
cover is built by extending the independent choices by zero. -/
theorem avoid (θ : C) {A : Set C} (r : ℕ)
    (out : ∀ F : Finset ℤ, F.card ≤ r → ∃ z : C, ∀ n ∈ F, z + n • θ ∉ A)
    (v : Q → I) (inj : Function.Injective fun q => q⁻¹ • v q)
    {O : Set (X × (I → C))} (inside : ∀ y ∈ O, ∀ q, y.2 (v q) ∈ A)
    (x : X) :
    let _ := action X I θ (MonoidHom.id Q)
    ∀ F : Finset (Wreath Z Q I), ReturnCover F O →
      r < repetitions (label (MonoidHom.id Q) I) F := by
  let _ := action X I θ (MonoidHom.id Q)
  let π := label (MonoidHom.id Q) I
  intro _ F hF
  by_contra! le
  let T (q : Q) := F.filter fun g => π g = q
  let lamp (q : Q) (g : Wreath Z Q I) := (g.left.val (v q)).toAdd
  have small (q : Q) : ((T q).image (lamp q)).card ≤ r :=
    card_image_le.trans ((repetitions_le_iff π F _).mp le q)
  choose value defeats using fun q => out _ (small q)
  let z := Function.extend (fun q => q⁻¹ • v q) value (fun _ => 0)
  obtain ⟨g,hg,hit⟩ := hF (x,z)
  have he := inside _ hit (π g)
  have hz : z ((π g)⁻¹ • v (π g)) = value (π g) :=
    inj.extend_apply value (fun _ => 0) _
  change z ((π g)⁻¹ • v (π g)) + lamp (π g) g • θ ∈ A at he
  rw [hz] at he
  exact defeats (π g) _ (mem_image_of_mem _ (mem_filter.mpr ⟨hg,rfl⟩)) he

variable [TopologicalSpace X] [CompactSpace X] [ContinuousConstSMul Q X]
    [TopologicalSpace C] [CompactSpace C] [IsTopologicalAddGroup C]

theorem lower (θ : C) (ht : DenseRange fun n : ℤ => n • θ)
    (hm : MulAction.IsMinimal Q X) {A : Set C} (r : ℕ)
    (out : ∀ F : Finset ℤ, F.card ≤ r → ∃ z : C, ∀ n ∈ F, z + n • θ ∉ A)
    (v : Q → I) (inj : Function.Injective fun q => q⁻¹ • v q)
    {O : Set (X × (I → C))} (ho : IsOpen O) (hn : O.Nonempty)
    (inside : ∀ y ∈ O, ∀ q, y.2 (v q) ∈ A) :
    let _ := action X I θ (MonoidHom.id Q)
    r < mπ (label (MonoidHom.id Q) I) O := by
  let ρ := MonoidHom.id Q
  let _ := action X I θ ρ
  let : ContinuousConstSMul (Wreath Z Q I) (X × (I → C)) := continuous θ ρ
  have hmin := minimal (I := I) θ ht ρ Function.surjective_id hm
  obtain ⟨F,hF,he⟩ := mπ_attained (label ρ I) ((minimal_iff_hits _ _).mp hmin) ho hn
  change r < mπ (label ρ I) O
  rw [← he]
  exact avoid θ r out v inj inside hn.choose.1 F hF

end Paper8.Rotate
