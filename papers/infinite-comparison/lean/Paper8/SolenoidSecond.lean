import Paper8.SolenoidAction
import Paper8.ExampleActs
import Paper8.RankExamples

/-! The second solenoid action in §10.4. Its full dynamical conclusion
and the exclusions of the two earlier comparison criteria. -/

open Paper8.Dyadic Paper8.Plane SemidirectProduct
noncomputable section
namespace Paper8.Solenoid
variable {θ : ℕ → ℝ} (hθ : Independent θ)

theorem second_minimal :
    let _ := second θ hθ
    MulAction.IsMinimal Second K₂ := by
  let _ := second θ hθ
  apply (minimal_iff_hits _ _).mpr
  intro x O ho ne
  obtain ⟨⟨b,y⟩,hy⟩ := ne
  obtain ⟨U,V,hu,hv,hb,hy',sub⟩ := isOpen_prod_iff.mp ho b y hy
  obtain ⟨q,hq⟩ := (minimal_iff_hits Q Ends.Space).mp Ends.minimal x.1 U hu ⟨b,hb⟩
  let w := push q x.2
  let W := (fun z : Pair => z+w) ⁻¹' V
  have hw : IsOpen W := hv.preimage (continuous_id.add continuous_const)
  have hw' : W.Nonempty := ⟨y-w,by simpa [W] using hy'⟩
  obtain ⟨a,ha⟩ := (embed_dense hθ).exists_mem_open hw hw'
  refine ⟨⟨⟨Multiplicative.ofAdd a,1⟩,q⟩,sub ⟨hq,?_⟩⟩
  change embed θ a + zoom 1 (push q x.2) ∈ V
  rw [zoom_one]
  exact ha

theorem second_free :
    let _ := second θ hθ
    ∀ g : Second, g ≠ 1 → ∀ O : Set K₂, IsOpen O → O.Nonempty → ∃ x ∈ O, g • x ≠ x := by
  intro inst g ng O ho ne
  by_contra! fixed
  obtain ⟨⟨b,y⟩,hy⟩ := ne
  obtain ⟨U,V,hu,hv,hb,hy',sub⟩ := isOpen_prod_iff.mp ho b y hy
  have hq : g.right = 1 := by
    by_contra hn
    obtain ⟨a,ha,bad⟩ := Ends.topologically_free _ hn U hu ⟨b,hb⟩
    exact bad (congrArg Prod.fst (fixed (a,y) (sub ⟨ha,hy'⟩)))
  let a := embed θ g.left.left.toAdd
  have fix (w) (hw : w ∈ V) : a + zoom g.left.right w = w := by
    have eq : transform θ g w = w := congrArg Prod.snd (fixed (b,w) (sub ⟨hb,hw⟩))
    rw [transform,hq,push_one] at eq
    exact eq
  let f (w : Pair) := w.1 0
  have hop : IsOpenMap f := (isOpenMap_eval 0).comp isOpenMap_fst
  have hk : g.left.right = 1 := by
    refine (affine_fixed (a := a.1 0) (k := g.left.right) (hop V hv)
      ⟨_,Set.mem_image_of_mem f hy'⟩ ?_).1
    rintro _ ⟨w,hw,rfl⟩
    exact congrArg f (fix _ hw)
  have eq := fix y hy'
  rw [hk,zoom_one] at eq
  have hz : a = 0 := add_right_cancel (eq.trans (zero_add y).symm)
  exact ng (SemidirectProduct.ext (SemidirectProduct.ext
    (embed_injective hθ (hz.trans (map_zero (embed θ)).symm)) hk) hq)

theorem second_properties :
    let _ := second θ hθ
    Properties Second K₂ := by
  let _ := second θ hθ
  let : ContinuousConstSMul Second K₂ := second_continuous hθ
  have hm := second_minimal hθ
  obtain ⟨ha,hn⟩ := second_projection (Y := Pair) (fun _ _ => rfl)
  refine ⟨inferInstance,hm,ha,hn,second_free hθ,?_⟩
  let : SecondCountableTopology S := inferInstanceAs (SecondCountableTopology ↥(groupS : Set (ℕ → UnitAddCircle)))
  let : MetricSpace S := TopologicalSpace.metrizableSpaceMetric ↥(groupS : Set (ℕ → UnitAddCircle))
  let : BorelSpace S := inferInstanceAs (BorelSpace ↥(groupS : Set (ℕ → UnitAddCircle)))
  let : BorelSpace Column := inferInstance
  let : BorelSpace Pair := inferInstance
  let : BorelSpace K₂ := inferInstance
  let : MetricSpace K₂ := TopologicalSpace.metrizableSpaceMetric _
  exact second_comparison _ hm ha hn

end Paper8.Solenoid
