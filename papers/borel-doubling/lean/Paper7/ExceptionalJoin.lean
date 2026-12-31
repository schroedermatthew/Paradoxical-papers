import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Paper 7 §13.3. Restricting and joining compressions

This reduction works for an arbitrary group action. The compression on
an invariant subset is a genuine Borel map of the subtype, with distances
measured by the very same words in the ambient action.
-/

noncomputable section
open Set Function Classical

namespace Paper7.Exceptional

variable {G I Y : Type} [Group G] [MulAction G Y]

def Compresses (gen : I → G) (Y : Type) [MeasurableSpace Y]
    [MulAction G Y] (r : ℕ) : Prop :=
  ∃ f : Y → Y, Measurable f ∧ Injective f ∧ (∀ x, ∃ g : G, g • x ∉ range f) ∧
    ∀ x, ∃ w : List I, w.length ≤ r ∧ (w.map gen).prod • x = f x

def CompressesOn [MeasurableSpace Y] (gen : I → G) (M : Set Y) (r : ℕ) : Prop :=
  ∃ f : M → M, Measurable f ∧ Injective f ∧
    (∀ x : M, ∃ g : G, g • x.val ∉ range (fun t => (f t).val)) ∧
    ∀ x : M, ∃ w : List I, w.length ≤ r ∧ (w.map gen).prod • x.val = (f x).val

variable {gen : I → G} {C : Set Y} {d : Bool → C → I}

/-- Conditions on the matching after the category refinement. -/
structure Core [TopologicalSpace Y] (gen : I → G) (C : Set Y) (d : Bool → C → I) : Prop where
  inv : ∀ g : G, ∀ x : Y, x ∈ C → g • x ∈ C
  gd : IsGδ C
  small : IsMeagre Cᶜ
  pieces : ∀ b i, IsOpen {x | d b x = i}
  inj : Injective (fun p : Bool × C => gen (d p.1 p.2) • p.2.val)
  onto : ∀ y ∈ C, ∃ b x, gen (d b x) • x.val = y

def send (gen : I → G) (d : Bool → C → I) (b : Bool) (x : C) : Y := gen (d b x) • x.val

def join (gen : I → G) (d : Bool → C → I) (f : ↥Cᶜ → ↥Cᶜ) (x : Y) : Y :=
  if hx : x ∈ C then send gen d false ⟨x,hx⟩ else (f ⟨x,hx⟩).val

namespace Core

variable [TopologicalSpace Y] (h : Core gen C d)
include h

theorem send_mem (b : Bool) (x : C) : send gen d b x ∈ C := h.inv _ _ x.property

theorem exterior (g : G) (x : Y) (hx : x ∈ Cᶜ) : g • x ∈ Cᶜ := by
  intro hm
  exact hx (by simpa using h.inv g⁻¹ _ hm)

theorem join_injective {f : ↥Cᶜ → ↥Cᶜ} (hf : Injective f) :
    Injective (join gen d f) := by
  intro x y e
  unfold join at e
  split at e <;> split at e
  · rename_i hx hy
    have ep : (false,(⟨x,hx⟩ : C)) = (false,(⟨y,hy⟩ : C)) := h.inj e
    exact congrArg (fun p : Bool × C => p.2.val) ep
  · rename_i hx hy
    exact ((f ⟨y,hy⟩).property (e ▸ h.send_mem false ⟨x,hx⟩)).elim
  · rename_i hx hy
    exact ((f ⟨x,hx⟩).property (e.symm ▸ h.send_mem false ⟨y,hy⟩)).elim
  · exact congrArg Subtype.val (hf (Subtype.ext e))

theorem omitted (f : ↥Cᶜ → ↥Cᶜ) (x : C) : send gen d true x ∉ range (join gen d f) := by
  rintro ⟨y,hy⟩
  unfold join at hy
  split at hy
  · rename_i hm
    have e : (false,(⟨y,hm⟩ : C)) = (true,x) := h.inj hy
    exact Bool.false_ne_true (congrArg Prod.fst e)
  · rename_i hm
    exact (f ⟨y,hm⟩).property (hy.symm ▸ h.send_mem true x)

theorem complement : (range (join gen d id))ᶜ = range (send gen d true) := by
  ext y
  constructor
  · intro hy
    by_cases hc : y ∈ C
    · obtain ⟨b,x,rfl⟩ := h.onto y hc
      cases b
      · exact (hy ⟨x.val,by rw [join,dite_eq_left x.property]; rfl⟩).elim
      · exact ⟨x,rfl⟩
    exact (hy ⟨y,by rw [join,dite_eq_right hc]; rfl⟩).elim
  · rintro ⟨x,rfl⟩
    exact h.omitted _ x

variable [MeasurableSpace Y] [BorelSpace Y] [Fintype I] [ContinuousConstSMul G Y]

theorem measurable_send (b : Bool) : Measurable (send gen d b) := by
  intro S hS
  have eq : send gen d b ⁻¹' S =
      ⋃ i, {x : C | d b x = i} ∩ (fun x : C => gen i • x.val) ⁻¹' S := by
    ext x
    simp [send]
  rw [eq]
  exact MeasurableSet.iUnion fun i => (h.pieces b i).measurableSet.inter
    (hS.preimage ((continuous_const_smul (gen i)).comp continuous_subtypeVal).measurable)

theorem measurable_join {f : ↥Cᶜ → ↥Cᶜ} (hf : Measurable f) :
    Measurable (join gen d f) :=
  (h.measurable_send false).dite (measurable_subtypeVal.comp hf) h.gd.measurableSet

/-- Invariance lets us restrict a compression or glue one back using
the first copy. A point in the second copy witnesses every required
omission on C. -/
theorem reduction (r : ℕ) (hr : 1 ≤ r) :
    Compresses gen Y r ↔ CompressesOn gen Cᶜ r := by
  constructor
  · rintro ⟨f,mf,hf,miss,step⟩
    have mem (x : ↥Cᶜ) : f x.val ∈ Cᶜ := by
      obtain ⟨w,_,e⟩ := step x.val
      rw [← e]
      exact h.exterior _ _ x.property
    let g (x : ↥Cᶜ) : ↥Cᶜ := ⟨f x.val,mem x⟩
    refine ⟨g,(mf.comp measurable_subtypeVal).subtype_mk,?_,?_,fun x => step x.val⟩
    · exact fun _ _ e => Subtype.ext (hf (congrArg Subtype.val e))
    · intro x
      obtain ⟨a,ha⟩ := miss x.val
      exact ⟨a,by rintro ⟨y,e⟩; exact ha ⟨y.val,e⟩⟩
  · rintro ⟨f,mf,hf,miss,step⟩
    refine ⟨join gen d f,h.measurable_join mf,h.join_injective hf,?_,?_⟩
    · intro x
      by_cases hx : x ∈ C
      · exact ⟨gen (d true ⟨x,hx⟩),h.omitted f ⟨x,hx⟩⟩
      obtain ⟨a,ha⟩ := miss ⟨x,hx⟩
      refine ⟨a,?_⟩
      rintro ⟨z,hz⟩
      unfold join at hz
      split at hz
      · rename_i hmem
        exact h.exterior a x hx (hz ▸ h.send_mem false ⟨z,hmem⟩)
      · rename_i hmem
        exact ha ⟨⟨z,hmem⟩,hz⟩
    · intro x
      by_cases hx : x ∈ C
      · refine ⟨[d false ⟨x,hx⟩],hr,?_⟩
        simp [join,hx,send]
      rw [join,dite_eq_right hx]
      exact step ⟨x,hx⟩

end Core
end Paper7.Exceptional
