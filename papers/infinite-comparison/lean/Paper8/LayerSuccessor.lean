import Paper8.LayerFinite

/-! §7.1 over a finite-orbit normal subgroup M. Read the quotient class
and the actual point at the same time. Passing to a topological quotient
is unnecessary for the comparison conclusion. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8.Layer
variable {G R Q X : Type} [Group G] [Group R] [Group Q] [MulAction G X]

/-- The precise finite-set estimate needed at a successor step. -/
def SumBound (A : Subgroup R) (S : Finset R) (J : ℕ) : Prop :=
  ∀ Z : Finset R, (∀ z ∈ Z, z ∈ A) →
    ∃ B : Finset R, B.Nonempty ∧ (∀ b ∈ B, b ∈ A) ∧
      ∀ s ∈ S, (Z * B⁻¹ * {s} * B).card ≤ J * B.card

/-- Lift the test moves individually. Distinct quotient classes still
give distinct records, regardless of their values at x. -/
lemma lift_moves (ρ : G →* R) (hρ : Function.Surjective ρ) (B : Finset R) :
    ∃ T : Finset G, T.image ρ = B ∧
      ∀ x : X, B.card ≤ (readings ρ T Set.univ x).card := by
  choose t ht using hρ
  let T := B.image t
  have hT : T.image ρ = B := by simp [T,image_image,Function.comp_def,ht]
  refine ⟨T,hT,fun x => ?_⟩
  apply le_trans _ (card_image_le (f := Prod.fst) (s := readings ρ T Set.univ x))
  apply card_le_card
  intro r hr
  exact mem_image.mpr ⟨_,mem_readings.mpr ⟨⟨_,mem_image_of_mem t hr,rfl⟩,trivial⟩,ht r⟩

lemma lift_bound (ρ : G →* R) {m : ℕ} (hm : OrbitSize ρ.ker X m)
    {Z T : Finset G} {B : Finset R} (hT : T.image ρ = B) {J : ℕ} {s : G}
    (h : (Z.image ρ * B⁻¹ * {ρ s} * B).card ≤ J * B.card) (x : X) :
    (readings ρ (Z * (T⁻¹ * {s} * T)) Set.univ x).card ≤ J * B.card * m := by
  refine (reading_bound ρ hm _ x).trans (Nat.mul_le_mul_right _ ?_)
  rw [image_mul,image_mul,image_mul,image_inv,image_singleton,hT]
  simpa only [mul_assoc] using h

variable [MetricSpace X] [CompactSpace X] [ContinuousConstSMul G X]

/-- The successor case, with any finite orbit size m below the layer.
The constant J is fixed before choosing the witnesses of large orbits. -/
theorem successor (ρ : G →* R) (hρ : Function.Surjective ρ)
    (ψ : R →* Q) (hs : Function.Surjective ψ)
    (H : Subgroup Q) [Infinite H] {p : ℕ} (hp : 0 < p) (tw : Towers H p)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    {V C : Set X} (hc : IsCompact C) (hv : IsOpen V) (sub : C ⊆ V)
    {F : Finset G} (hf : ReturnCover F C)
    {m : ℕ} (base : OrbitSize ρ.ker X m)
    (A : Subgroup R) [A.Normal] (ker : A ≤ ψ.ker)
    (large : ∀ x : X, (MulAction.orbit (A.comap ρ) x).Infinite)
    (x₀ : X) {J : ℕ} (bound : SumBound A ((F⁻¹ * F).image ρ) J) :
    Compares G V := by
  let l := F.card * ((F⁻¹ * F).card * (p * (J * m))) + 1
  obtain ⟨w,hw,hi⟩ := orbit_list (A.comap ρ) x₀ l
    (by rw [(large x₀).encard_eq]; exact le_top)
  refine apply_count (ψ.comp ρ) (hs.comp hρ) H hp tw hm ha hc hv sub hf
    (A.comap ρ) w hw hi ρ ?_
  intro Z hz
  have hz' (z) (he : z ∈ Z.image ρ) : z ∈ A := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp he
    exact hz _ hg
  obtain ⟨B,hb,hA,upper⟩ := bound _ hz'
  obtain ⟨T,ht,lower⟩ := lift_moves (X := X) ρ hρ B
  refine ⟨T,B.card,J * B.card * m,?_,lower,?_,?_⟩
  · exact fun t he => ker (hA _ (ht ▸ mem_image_of_mem ρ he))
  · exact fun x s he => lift_bound ρ base ht (upper _ (mem_image_of_mem ρ he)) x
  · have e := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self
      (F.card * ((F⁻¹ * F).card * (p * (J * m))))) (card_pos.mpr hb)
    apply lt_of_eq_of_lt _ e
    ac_rfl

end Paper8.Layer
