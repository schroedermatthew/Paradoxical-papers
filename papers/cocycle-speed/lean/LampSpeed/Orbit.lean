import LampSpeed.Transport

/-! §1. Orbit maps to a free action give a unique measurable displacement
cocycle. In a free source action a finite labeled fiber gives (1). -/

open MeasureTheory
noncomputable section
namespace LampSpeed

variable {G H X Y : Type} [Group G] [Group H] [Countable G] [Countable H]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace H]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    [MulAction G X] [MulAction H Y] [MeasurableConstSMul G X] [MeasurableConstSMul H Y]

/-- The displacement is determined by a countable search. -/
theorem orbit_map (f : X → Y) (hf : Measurable f)
    (orbit : ∀ g : G, ∀ x, ∃ a : H, a • f x = f (g • x))
    (free : ∀ y : Y, Function.Injective (fun a : H => a • y)) :
    ∃! C : G → X → H, (∀ g x, C g x • f x = f (g • x)) ∧
      Measurable (Function.uncurry C) ∧ ∀ g h x, C (g*h) x = C g (h • x) * C h x := by
  choose C hc using orbit
  refine ⟨C, ⟨hc,?_,?_⟩,?_⟩
  · apply measurable_from_prod_countable_right
    intro g
    apply measurable_to_countable
    intro y
    let a := C g y
    have eq : C g ⁻¹' {a} = {x | f (g • x) = a • f x} := by
      ext x
      change C g x = a ↔ f (g • x) = a • f x
      rw [← hc]
      exact (free _).eq_iff.symm
    change MeasurableSet (C g ⁻¹' {a})
    rw [eq]
    exact measurableSet_eq_fun (hf.comp (measurable_const_smul g)) (hf.const_smul a)
  · intro g h x
    apply free (f x)
    simp only [hc, mul_smul]
  · intro D hd
    funext g x
    exact free (f x) ((hd.1 g x).trans (hc g x).symm)

omit [Countable G] [Countable H] [MeasurableSpace G] [MeasurableSingletonClass G]
    [MeasurableSpace H] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableEq Y] [MeasurableConstSMul G X] [MeasurableConstSMul H Y] in
theorem orbit_kernel (C : G → X → H) (f : X → Y) (ℓ : X → ℕ)
    (hc : ∀ g x, C g x • f x = f (g • x)) (x : X)
    (free : Function.Injective (fun g : G => g • x))
    (finite : {y | (∃ g : G, g • x = y) ∧ f y = f x ∧ ℓ y = ℓ x}.Finite) :
    {g | C g x = 1 ∧ ℓ (g • x) = ℓ x}.Finite := by
  refine (finite.preimage free.injOn).subset ?_
  exact fun g h => ⟨⟨g,rfl⟩, by rw [← hc, h.1, one_smul], h.2⟩

end LampSpeed
