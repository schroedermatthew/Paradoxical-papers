import Paper8.LayerPack

/-! §§7.1–7.3. One comparison criterion with a finite return set F.
All lifts are chosen before T. The probabilities are chosen last. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8.Layer
variable {G Q R X : Type} [Group G] [Group Q] [Group R] [MulAction G X]
    [MetricSpace X] [CompactSpace X] [ContinuousConstSMul G X]

/-- Both cases need the same estimate, with a different finite set T.
In the finite-orbit case T also depends on the chosen orbit charts. -/
theorem apply_count (π : G →* Q) (hs : Function.Surjective π)
    (H : Subgroup Q) [Infinite H] {p : ℕ} (hp : 0 < p) (tw : Towers H p)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    {V C : Set X} (hc : IsCompact C) (hv : IsOpen V) (sub : C ⊆ V)
    {F : Finset G} (hf : ReturnCover F C)
    (A : Subgroup G) [hA : A.Normal] {l : ℕ} (w : Fin l → G) (hw : ∀ i, w i ∈ A)
    {x₀ : X} (hi : Function.Injective (fun i => w i • x₀))
    (ρ : G →* R)
    (supply : ∀ Z : Finset G, (∀ z ∈ Z, z ∈ A) →
      ∃ (T : Finset G) (b n : ℕ), (∀ t ∈ T, π t = 1) ∧
        (∀ x : X, b ≤ (readings ρ T Set.univ x).card) ∧
        (∀ x : X, ∀ s ∈ F⁻¹ * F,
          (readings ρ (Z * (T⁻¹ * {s} * T)) Set.univ x).card ≤ n) ∧
        F.card * ((F⁻¹ * F).card * (p * n)) < l * b) :
    Compares G V := by
  obtain ⟨J,fin,P,U,a,cover,_,ho,hu,sep⟩ := large_orbit_cover hm w hi
  obtain ⟨u,B,hB,dis⟩ := levels π hs H tw J
  let c (i : J × Fin p) (k : Fin l) := MulAut.conj (u i * a i.1) (w k)
  let Z := univ.image fun z : (J × Fin p) × Fin l => c z.1 z.2
  have hz : ∀ z ∈ Z, z ∈ A := by
    intro z he
    obtain ⟨⟨i,k⟩,_,rfl⟩ := mem_image.mp he
    exact hA.conj_mem _ (hw k) _
  obtain ⟨T,b,n,hT,lower,upper,strict⟩ := supply Z hz
  have coverU (x : X) : ∃ j, x ∈ U j := by
    obtain ⟨j,hj⟩ := cover x
    exact ⟨j,hu j hj⟩
  obtain ⟨W,active,op,cov,sm,size,hits⟩ :=
    sources π ha hp u B hB dis U ho coverU ((F * T)⁻¹ * (F * T))
  refine finish ρ (F * T) W u op cov hc hv sub (fun x =>
    budget hf hT W x (active x) (size x) (hits x) ?_ (lower x) strict)
  intro i s he
  refine (packing ρ x (W i) _ Z (c i) (fun k => mem_image_of_mem _ (mem_univ (i,k)))
    ?_).trans (upper x s he)
  intro k k' y hy z hz'
  exact translate_separation (a i.1) (u i) w (sep i.1) k k' y (sm i hy) z (sm i hz')

end Paper8.Layer
