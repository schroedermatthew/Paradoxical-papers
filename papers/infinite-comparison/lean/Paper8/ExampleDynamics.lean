import Paper8.ExampleProposition
import Paper8.Invariant

/-! §§10.1 and 11. Faithful permutations of the sites and irrational
lamps give topological freeness even without a free first factor.
An invariant probability would project to one on the first factor. -/

noncomputable section
open MeasureTheory
namespace Paper8.Rotate

variable {Q R X I : Type} [Group Q] [Group R] [MulAction Q X] [MulAction R I]
    [TopologicalSpace X]

private theorem vary {O : Set (X × (I → Circle))} (ho : IsOpen O)
    {x : X} {z : I → Circle} (hz : (x,z) ∈ O) (i : I) :
    ∃ w : I → Circle, (x,w) ∈ O ∧ w i ≠ z i ∧ ∀ j, j ≠ i → w j = z j := by
  classical
  let u (a : Circle) := Function.update z i a
  have hc : Continuous u := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j; simp only [u,Function.update_self]; exact continuous_id
    · simpa [u,Function.update_of_ne hj] using
        (continuous_const : Continuous (fun _ : Circle => z j))
  let S := {a : Circle | (x,u a) ∈ O}
  have hop : IsOpen S := ho.preimage (continuous_const.prodMk hc)
  have hz' : z i ∈ S := by simpa [S,u] using hz
  have ex : ∃ a ∈ S, a ≠ z i := by
    by_contra! hn
    have eq : S = {z i} := Set.eq_singleton_iff_unique_mem.mpr ⟨hz',hn⟩
    rw [eq] at hop
    obtain ⟨b,hb⟩ := exists_ne (z i)
    have all := (isClopen_iff.mp ⟨isClosed_singleton,hop⟩).resolve_left (Set.singleton_nonempty _).ne_empty
    exact hb (Set.mem_singleton_iff.mp (all.symm ▸ Set.mem_univ b : b ∈ ({z i} : Set Circle)))
  obtain ⟨a,ha,ne⟩ := ex
  exact ⟨u a,ha,by simpa [u] using ne,fun j hj => Function.update_of_ne hj _ _⟩

theorem topologically_free (θ : Circle) (ht : DenseRange fun n : ℤ => n • θ)
    (ρ : R →* Q) (faith : ∀ r : R, (∀ i : I, r • i = i) → r = 1) :
    let _ := action X I θ ρ
    ∀ g : Wreath Z R I, g ≠ 1 → ∀ O : Set (X × (I → Circle)), IsOpen O → O.Nonempty →
      ∃ y ∈ O, g • y ≠ y := by
  intro _ g ne O ho hn
  by_contra! fixed
  obtain ⟨⟨x,z⟩,hz⟩ := hn
  have eq (w) (hw : (x,w) ∈ O) (i : I) :
      w (g.right⁻¹ • i) + (g.left.val i).toAdd • θ = w i :=
    congrArg (fun y => y.2 i) (fixed (x,w) hw)
  have h : ∀ i : I, g.right⁻¹ • i = i := by
    intro i
    by_contra hi
    obtain ⟨w,hw,ne',same⟩ := vary ho hz i
    exact ne' (by rw [← eq w hw i,same _ hi,eq z hz i])
  have hn' : g.right = 1 := inv_eq_one.mp (faith _ h)
  have hl : g.left = 1 := by
    apply Subtype.ext
    funext i
    have he := eq z hz i
    rw [h i,add_eq_left] at he
    have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr he
    rw [AddCircle.denseRange_zsmul_iff.mp ht,Nat.cast_zero,zero_dvd_iff] at hd
    exact hd
  exact ne (SemidirectProduct.ext hl hn')

omit [TopologicalSpace X] in
theorem no_invariant [MeasurableSpace X] [MeasurableConstSMul Q X]
    (θ : Circle) (ρ : R →* Q) (hs : Function.Surjective ρ)
    (hn : NoInvariantProbability Q X) :
    let _ := action X I θ ρ
    NoInvariantProbability (Wreath Z R I) (X × (I → Circle)) := by
  rintro _ ⟨μ,hp,hi⟩
  refine hn ⟨μ.map Prod.fst,⟨?_⟩,⟨?_⟩⟩
  · rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,measure_univ]
  · intro q A hA
    obtain ⟨r,rfl⟩ := hs q
    rw [Measure.map_apply measurable_fst ((measurable_const_smul _) hA),
      Measure.map_apply measurable_fst hA]
    exact measure_preimage_smul μ (⟨1,r⟩ : Wreath Z R I) (Prod.fst ⁻¹' A)

end Paper8.Rotate
