import SparseErrors.Tiles
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! # §3.1. A single shift suffices for all the actions -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Tiles
open Accounting

abbrev Config (G : Type) := G → ℕ → Bool

scoped instance : MulAction G (Config G) where
  smul g w i := w (g⁻¹ * i)
  one_smul w := by funext i; change w ((1 : G)⁻¹ * i) = w i; simp
  mul_smul g h w := by funext i; change w ((g*h)⁻¹ * i) = w (h⁻¹ * (g⁻¹ * i)); simp [mul_assoc]

theorem coding [StandardBorelSpace X] [MeasurableConstSMul G X] :
    ∃ f : X → Config G, Measurable f ∧ Function.Injective f ∧
      ∀ g : G, ∀ x, f (g • x) = g • f x := by
  obtain ⟨c,m,inj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let f (x : X) (i : G) := c (i⁻¹ • x)
  refine ⟨f,Measurable.of_eval (fun i => m.comp (measurable_const_smul i⁻¹)),?_,?_⟩
  · intro x y e
    have a := congrFun e 1
    simp only [f,inv_one,one_smul] at a
    exact inj a
  · intro g x
    funext i
    change c (i⁻¹ • g • x) = c ((g⁻¹ * i)⁻¹ • x)
    simp [mul_smul]

variable {Y : Type} [MulAction G Y] [MeasurableSpace Y]
variable {L : Finset G} {f : X → Y}

def pull (u : Approximation Y L) (mf : Measurable f) (inj : Function.Injective f)
    (eq : ∀ g : G, ∀ x, f (g • x) = g • f x) : Approximation X L where
  rel x y := u.rel (f x) (f y)
  eqv := ⟨fun x => u.eqv.refl _,u.eqv.symm,u.eqv.trans⟩
  borel := u.borel.preimage ((mf.comp measurable_fst).prodMk (mf.comp measurable_snd))
  moves := by
    intro x y h
    obtain ⟨g,hg,d⟩ := u.moves _ _ h
    exact ⟨_,hg,inj ((eq _ _).trans d)⟩
  one := u.one
  symm := u.symm

theorem pull_bound (u : Approximation Y L) (mf : Measurable f) (inj : Function.Injective f)
    (eq : ∀ g : G, ∀ x, f (g • x) = g • f x) (S : Finset G) (k : ℕ)
    (small : ∀ z, k * (edge S u z).card ≤ (block u z).card) (x : X) :
    k * (edge S (pull u mf inj eq) x).card ≤ (block (pull u mf inj eq) x).card := by
  have part : (block (pull u mf inj eq) x).image f = block u (f x) := by
    ext z
    rw [Finset.mem_image,mem_block]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (mem_block (pull u mf inj eq) x _).mp hy
    intro h
    obtain ⟨g,_,e⟩ := u.moves _ _ h
    have v := (eq g x).trans e
    refine ⟨_,(mem_block _ _ _).mpr ?_,v⟩
    change u.rel (f x) (f (g • x))
    rwa [v]
  have sub : (edge S (pull u mf inj eq) x).image f ⊆ edge S u (f x) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b,g,hg,miss⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨(mem_block _ _ _).mpr ((mem_block (pull u mf inj eq) x _).mp b),g,hg,?_⟩
    rw [← eq]
    exact miss
  rw [← Finset.card_image_of_injective _ inj,← Finset.card_image_of_injective
    (block (pull u mf inj eq) x) inj,part]
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card sub)).trans (small _)

/-- The conclusion of ET2 specialized to this shift. A proof from the
finite priority construction and comparison is in TileExistence. -/
def ET2 (G : Type) [Group G] : Prop :=
  ∀ S : Finset G, (∀ g ∈ S, g⁻¹ ∈ S) → ∀ k : ℕ, 0 < k →
    ∃ L : Finset G, ∃ u : Approximation (Config G) L,
      ∀ z, k * (edge S u z).card < (block u z).card

end Tiles
end SparseErrors
