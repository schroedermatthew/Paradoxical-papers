import Mathlib.Topology.Baire.BaireMeasurable
import Paper7.Packing

/-! # Paper 7, §13.3. Restricting a partial matching to relatively clopen pieces

The unmatched sets may be different on all three copies. Choose open
representatives of the Borel move domains before taking one invariant
dense Gδ core. All endpoints of the matching above that core remain there.
-/

open Set Function Filter
namespace Paper7.Comeager

variable {G I Y : Type} [Group G] [Countable G] [Fintype I] [MulAction G Y]
    [TopologicalSpace Y] [ContinuousConstSMul G Y] [BaireSpace Y]

/-- A countable group action by homeomorphisms admits invariant residual cores. -/
theorem invariant_core (G : Type) [Group G] [Countable G] [MulAction G Y]
    [ContinuousConstSMul G Y] {B : Set Y} (hb : B ∈ residual Y) :
    ∃ C : Set Y, C ⊆ B ∧ (∀ g : G, ∀ x : Y, x ∈ C → g • x ∈ C) ∧
      IsGδ C ∧ IsMeagre Cᶜ := by
  obtain ⟨Z,hz,hg,hd⟩ := mem_residual.mp hb
  let C := ⋂ g : G, (fun y : Y => g • y) ⁻¹' Z
  have hc : IsGδ C := IsGδ.iInter fun g => hg.preimage (continuous_const_smul g)
  have dc : Dense C := dense_iInter_of_Gδ (fun g => hg.preimage (continuous_const_smul g))
    (fun g => hd.preimage (isOpenMap_smul g))
  refine ⟨C,?_,?_,hc,?_⟩
  · intro x hx
    have h : (1 : G) • x ∈ Z := mem_iInter.mp hx 1
    exact hz (by rwa [one_smul] at h)
  · intro g x hx
    exact mem_iInter.mpr fun t => show t • g • x ∈ Z from
      by rw [← mul_smul]; exact mem_iInter.mp hx (t*g)
  · rw [IsMeagre,compl_compl]
    exact residual_of_dense_Gδ hc dc

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The core retains every selected label, and is contained in all three matched sets. -/
theorem regularize (G : Type) [Group G] [Countable G] [MulAction G Y]
    [ContinuousConstSMul G Y] (P : Bool → Set Y) (Q : Set Y)
    (hp : ∀ b, IsMeagre (P b)ᶜ) (hq : IsMeagre Qᶜ)
    (a : Bool → Y → I) (ha : ∀ b i, MeasurableSet {x | x ∈ P b ∧ a b x = i}) :
    ∃ C : Set Y, (∀ g : G, ∀ x : Y, x ∈ C → g • x ∈ C) ∧ IsGδ C ∧ IsMeagre Cᶜ ∧
      (∀ b, C ⊆ P b) ∧ C ⊆ Q ∧ ∀ b, IsLocallyConstant (fun x : C => a b x.val) := by
  choose U hu he using fun b i => (ha b i).residualEq_isOpen
  have h₁ : ∀ᶠ x in residual Y, ∀ b, x ∈ P b :=
    eventually_all.mpr fun b => by simpa [IsMeagre] using hp b
  have h₂ : ∀ᶠ x in residual Y, x ∈ Q := by simpa [IsMeagre] using hq
  have h₃ : ∀ᶠ x in residual Y, ∀ b i, x ∈ P b ∧ a b x = i ↔ x ∈ U b i :=
    eventually_all.mpr fun b => eventually_all.mpr fun i => (he b i).mem_iff
  obtain ⟨C,hc,inv,hg,hm⟩ := invariant_core G (h₁.and (h₂.and h₃))
  refine ⟨C,inv,hg,hm,fun b _ hx => (hc hx).1 b,fun _ hx => (hc hx).2.1,fun b => ?_⟩
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro i
  have e : (fun x : C => a b x.val) ⁻¹' {i} = Subtype.val ⁻¹' U b i := by
    ext x
    have h := hc x.property
    exact ⟨fun hx => (h.2.2 b i).mp ⟨h.1 b,hx⟩,fun hx => ((h.2.2 b i).mpr hx).2⟩
  rw [e]
  exact (hu b i).preimage continuous_subtypeVal

/-- Restrict a partial Borel matching to a full doubling on an invariant core. -/
theorem refine_matching (gen : I → G)
    (P : Bool → Set Y) (Q : Set Y) (hp : ∀ b, IsMeagre (P b)ᶜ) (hq : IsMeagre Qᶜ)
    (a : Bool → Y → I) (ha : ∀ b i, MeasurableSet {x | x ∈ P b ∧ a b x = i})
    (hi : InjOn (fun p : Bool × Y => gen (a p.1 p.2) • p.2) {p | p.2 ∈ P p.1})
    (hs : ∀ y ∈ Q, ∃ b x, x ∈ P b ∧ gen (a b x) • x = y) :
    ∃ C : Set Y, (∀ g : G, ∀ x : Y, x ∈ C → g • x ∈ C) ∧ IsGδ C ∧ IsMeagre Cᶜ ∧
      ∃ d : Bool → C → I, (∀ b i, IsOpen {x | d b x = i}) ∧
        Injective (fun p : Bool × C => gen (d p.1 p.2) • p.2.val) ∧
        ∀ y ∈ C, ∃ b x, gen (d b x) • x.val = y := by
  obtain ⟨C,inv,hg,hm,hp',hq',lc⟩ := regularize G P Q hp hq a ha
  refine ⟨C,inv,hg,hm,fun b x => a b x.val,fun b i => ((lc b).isClopen_fiber i).2,?_,?_⟩
  · rintro ⟨b,x⟩ ⟨c,z⟩ he
    have eq := hi (x₁ := (b,x.val)) (x₂ := (c,z.val))
      (hp' b x.property) (hp' c z.property) he
    exact Prod.ext (Prod.mk.inj eq).1 (Subtype.ext (Prod.mk.inj eq).2)
  · intro y hy
    obtain ⟨b,x,_,e⟩ := hs y (hq' hy)
    have hx := inv (gen (a b x))⁻¹ _ hy
    rw [← e,inv_smul_smul] at hx
    exact ⟨b,⟨x,hx⟩,e⟩

end Paper7.Comeager
