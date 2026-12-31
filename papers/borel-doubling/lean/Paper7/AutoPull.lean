import Paper7.AutoCompression

/-!
# Paper 7, §§4.1–4.3. Transport of finite Borel compression

A factor map need not be injective. On each fibre the selected group
element is fixed, hence acts injectively. The second step realizes words
in auxiliary generators by finite Borel pieces of the original action.
-/

open Function Set
namespace Paper7.Auto
open Pairing Paper7.Ordering

variable {G H X Y I : Type} [Group G] [Group H] [MulAction G X]
  [MulAction H X] [MulAction H Y] [MeasurableSpace X] [MeasurableSpace Y]

theorem FiniteCompression.pullback (c : FiniteCompression H Y) (φ : X → Y)
    (hm : Measurable φ) (eqv : ∀ (h : H) x, φ (h • x) = h • φ x) :
    FiniteCompression H X := by
  obtain ⟨w,hf,hw,hi,ho⟩ := c
  refine ⟨w ∘ φ,hf.subset (range_comp_subset_range _ _),fun t => hm (hw t),?_,?_⟩
  · intro x y e
    change w (φ x) • x = w (φ y) • y at e
    have he : φ x = φ y := hi (by simpa only [eqv] using congrArg φ e)
    rw [he] at e
    exact MulAction.injective _ e
  · intro x
    obtain ⟨h,hh⟩ := ho (φ x)
    refine ⟨h,?_⟩
    rintro ⟨y,hy⟩
    change w (φ y) • y = h • x at hy
    exact hh ⟨φ y,by simpa only [eqv] using congrArg φ hy⟩

omit [MeasurableSpace X] in
theorem finite_moves_of_generators (s : I → H)
    (hgen : ∀ h : H, ∃ l : List I, (l.map s).prod = h)
    (step : ∀ i, ∃ S : Finset G, ∀ x : X, Lists.Allowed S x (s i • x)) :
    ∀ h : H, ∃ S : Finset G, ∀ x : X, Lists.Allowed S x (h • x) := by
  classical
  intro h
  obtain ⟨l,rfl⟩ := hgen h
  induction l with
  | nil => exact ⟨{1},fun x => ⟨1,Finset.mem_singleton_self _,by simp⟩⟩
  | cons i l ih =>
    obtain ⟨S,hS⟩ := step i
    obtain ⟨T,hT⟩ := ih
    refine ⟨Finset.image₂ (· * ·) S T,fun x => ?_⟩
    obtain ⟨t,ht,et⟩ := hT x
    obtain ⟨u,hu,eu⟩ := hS (t • x)
    refine ⟨u*t,Finset.mem_image₂.mpr ⟨u,hu,t,ht,rfl⟩,?_⟩
    rw [mul_smul,eu,et,List.map_cons,List.prod_cons,mul_smul]

/-- Realize a compression for the auxiliary action in the original group.
The original orbits may be strictly larger. -/
theorem FiniteCompression.realize [Countable H] [MeasurableEq X] (c : FiniteCompression H X)
    (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (hh : ∀ h : H, Measurable (fun x : X => h • x))
    (step : ∀ h : H, ∃ S : Finset G, ∀ x : X, Lists.Allowed S x (h • x)) :
    FiniteCompression G X := by
  classical
  obtain ⟨w,hf,hw,hi,ho⟩ := c
  choose S hS using step
  have hm : Measurable (fun x => w x • x) :=
    measurable_switch (a := w) hw (fun h x => h • x) hh
  have hs : ∀ x, Lists.Allowed (hf.toFinset.biUnion S) x (w x • x) := by
    intro x
    obtain ⟨g,hg',e⟩ := hS (w x) x
    exact ⟨g,Finset.mem_biUnion.mpr ⟨_,hf.mem_toFinset.mpr (mem_range_self x),hg'⟩,e⟩
  obtain ⟨v,hv,hb,_,e⟩ := Lists.first_move hg hm hs
  refine ⟨v,hv,hb,?_⟩
  rw [show (fun x => v x • x) = (fun x => w x • x) from funext e]
  refine ⟨hi,fun x => ?_⟩
  obtain ⟨h,omitted⟩ := ho x
  obtain ⟨g,_,he⟩ := hS h x
  exact ⟨g,by rw [he]; exact omitted⟩

theorem FiniteCompression.transfer [Countable H] [MeasurableEq X]
    (c : FiniteCompression H Y) (φ : X → Y)
    (hm : Measurable φ) (eqv : ∀ (h : H) x, φ (h • x) = h • φ x)
    (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (hh : ∀ h : H, Measurable (fun x : X => h • x))
    (s : I → H) (hgen : ∀ h : H, ∃ l : List I, (l.map s).prod = h)
    (step : ∀ i, ∃ S : Finset G, ∀ x : X, Lists.Allowed S x (s i • x)) :
    FiniteCompression G X :=
  (c.pullback φ hm eqv).realize hg hh (finite_moves_of_generators s hgen step)

end Paper7.Auto
