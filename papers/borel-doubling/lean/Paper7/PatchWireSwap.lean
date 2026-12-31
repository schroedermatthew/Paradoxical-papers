import Paper7.AutoRelative
import Paper7.GreedyAction

/-!
# Paper 7, §11. Exchanges of two measurable families of target slots

A family of slots is addressed by a point in an auxiliary parameter space.
All exchanges have finite movement in the original acting group.
-/

noncomputable section
open Function Set Classical

namespace Paper7.Patch

variable {G Y D : Type} [Group G] [MulAction G Y] {i j k : ℕ}

/-- One finite list of group moves suffices for the entire map. -/
def Moves (G : Type) [Group G] [MulAction G Y] (r : D → Y) (f : D → Y × Fin j) : Prop :=
  ∃ S : Finset G, ∀ d, Lists.Allowed S (r d) (f d).1

theorem Moves.comp {r : D → Y} {f : D → Y × Fin i}
    {g : Y × Fin i → Y × Fin j} (hg : Moves G Prod.fst g) (hf : Moves G r f) :
    Moves G r (g ∘ f) := by
  obtain ⟨S,hS⟩ := hg
  obtain ⟨T,hT⟩ := hf
  refine ⟨Finset.image₂ (· * ·) S T,fun x => ?_⟩
  obtain ⟨u,hu,eu⟩ := hS (f x)
  obtain ⟨v,hv,ev⟩ := hT x
  exact ⟨u*v,Finset.mem_image₂.mpr ⟨u,hu,v,hv,rfl⟩,by rw [mul_smul,ev]; exact eu⟩

theorem Moves.inverse_pair {r : D → Y} {f g : D → Y × Fin j}
    (hf : Moves G r f) (hg : Moves G r g) :
    ∃ S : Finset G, ∀ x, Lists.Allowed S (f x).1 (g x).1 := by
  obtain ⟨S,hS⟩ := hg
  obtain ⟨T,hT⟩ := hf
  refine ⟨Finset.image₂ (fun u v => u * v⁻¹) S T,fun x => ?_⟩
  obtain ⟨u,hu,eu⟩ := hS x
  obtain ⟨v,hv,ev⟩ := hT x
  exact ⟨u*v⁻¹,Finset.mem_image₂.mpr ⟨u,hu,v,hv,rfl⟩,
    by rw [mul_smul,← ev,inv_smul_smul,eu]⟩

variable [MeasurableSpace Y] [MeasurableSpace D]

/-- Extend the exchange to the whole target by the identity off the two
disjoint images. No measurable choice of preimages is needed. -/
theorem exchange {r : D → Y} {f g : D → Y × Fin j}
    (ef : MeasurableEmbedding f) (eg : MeasurableEmbedding g)
    (sep : ∀ a b, f a ≠ g b) (hf : Moves G r f) (hg : Moves G r g) :
    ∃ w : (Y × Fin j) ≃ᵐ (Y × Fin j), Moves G Prod.fst w ∧ ∀ a, w (f a) = g a := by
  let w := Function.extend f g (Function.extend g f id)
  have mw : Measurable w := ef.measurable_extend eg.measurable
    (eg.measurable_extend ef.measurable measurable_id)
  have forward (a) : w (f a) = g a := ef.injective.extend_apply _ _ a
  have backward (a) : w (g a) = f a := by
    unfold w
    rw [Function.extend_apply' _ _ _ (show ¬ ∃ b, f b = g a from
      fun ⟨b,h⟩ => sep b a h),eg.injective.extend_apply]
  have outside (z) (a : z ∉ range f) (b : z ∉ range g) : w z = z := by
    unfold w
    rw [Function.extend_apply' _ _ _ a,Function.extend_apply' _ _ _ b]
    rfl
  have inv : Involutive w := by
    intro z
    by_cases a : z ∈ range f
    · obtain ⟨x,rfl⟩ := a
      rw [forward,backward]
    by_cases b : z ∈ range g
    · obtain ⟨x,rfl⟩ := b
      rw [backward,forward]
    rw [outside z a b,outside z a b]
  refine ⟨⟨⟨w,w,inv,inv⟩,mw,mw⟩,?_,forward⟩
  change Moves G Prod.fst w
  obtain ⟨S,hS⟩ := hf.inverse_pair hg
  obtain ⟨T,hT⟩ := hg.inverse_pair hf
  refine ⟨insert 1 (S ∪ T),fun z => ?_⟩
  by_cases a : z ∈ range f
  · obtain ⟨x,rfl⟩ := a
    obtain ⟨u,hu,eu⟩ := hS x
    rw [forward]
    exact ⟨u,Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inl hu)),eu⟩
  by_cases b : z ∈ range g
  · obtain ⟨x,rfl⟩ := b
    obtain ⟨u,hu,eu⟩ := hT x
    rw [backward]
    exact ⟨u,Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inr hu)),eu⟩
  exact ⟨1,Finset.mem_insert_self _ _,by rw [one_smul,outside z a b]⟩

end Paper7.Patch
