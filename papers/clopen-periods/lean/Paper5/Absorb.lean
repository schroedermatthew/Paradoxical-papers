import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Paper1.Cantor

/-!
# Equivariant Borel absorption (Lemma 10)

The measurable Schröder–Bernstein construction must also respect the action.
We retain the invariant set deciding which branch to use. In the reverse
embedding we encode a pair in `C × W` directly using Paper 1's Cantor theorem.
-/

namespace Paper5

open Set Function TopologicalSpace

variable {Γ : Type*} [Group Γ]

/-- Schröder–Bernstein with the same group acting on both measurable spaces.
No regularity of the group operations is needed for this step. -/
theorem equivariant_schroederBernstein {A B : Type*} [Nonempty A] [Nonempty B]
    [MulAction Γ A] [MulAction Γ B] [MeasurableSpace A] [MeasurableSpace B]
    {f : A → B} {g : B → A} (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    (ef : ∀ (h : Γ) x, f (h • x) = h • f x)
    (eg : ∀ (h : Γ) y, g (h • y) = h • g y) :
    ∃ e : A ≃ᵐ B, ∀ (h : Γ) x, e (h • x) = h • e x := by
  classical
  let D : ℕ → Set A := fun n => (Set.image (g ∘ f))^[n] (range g)ᶜ
  have Dsucc (n : ℕ) : D (n + 1) = (g ∘ f) '' D n := by
    simp only [D, iterate_succ', comp_apply]
  let E := ⋃ n, D n
  have Em : MeasurableSet E := by
    apply MeasurableSet.iUnion
    intro n
    induction n with
    | zero => exact hg.measurableSet_range.compl
    | succ n ih => rw [Dsucc]; exact (hg.comp hf).measurableSet_image' ih
  have stable (h : Γ) {x : A} (hx : x ∈ E) : h • x ∈ E := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    clear hx
    induction n generalizing x with
    | zero =>
      rintro ⟨y, hy⟩
      apply hn
      exact ⟨h⁻¹ • y, by rw [eg, hy, inv_smul_smul]⟩
    | succ n ih =>
      rw [Dsucc] at hn ⊢
      obtain ⟨z, hz, rfl⟩ := hn
      exact ⟨h • z, ih hz, by simp only [comp_apply, ef, eg]⟩
  have criterion (y : B) : g y ∈ E ↔ y ∈ f '' E := by
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      cases n with
      | zero => exact (hn ⟨y, rfl⟩).elim
      | succ n =>
        rw [Dsucc] at hn
        obtain ⟨x, hx, hxy⟩ := hn
        exact ⟨x, mem_iUnion.mpr ⟨n, hx⟩, hg.injective hxy⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨n + 1, by rw [Dsucc]; exact ⟨x, hn, rfl⟩⟩
  have covered (x : A) (hx : x ∉ E) : x ∈ range g := by
    by_contra hn
    exact hx (mem_iUnion.mpr ⟨0, hn⟩)
  let u : A → B := E.piecewise f hg.invFun
  let v : B → A := (f '' E).piecewise hf.invFun g
  have pos {x} (hx : x ∈ E) : u x = f x := piecewise_eq_of_mem _ _ _ hx
  have neg {y} (hy : g y ∉ E) : u (g y) = y := by
    rw [show u (g y) = hg.invFun (g y) from piecewise_eq_of_notMem _ _ _ hy]
    exact hg.leftInverse_invFun y
  have vu : LeftInverse v u := by
    intro x
    by_cases hx : x ∈ E
    · rw [pos hx]
      change (f '' E).piecewise hf.invFun g (f x) = x
      rw [piecewise_eq_of_mem _ _ _ (mem_image_of_mem f hx)]
      exact hf.leftInverse_invFun x
    · obtain ⟨y, rfl⟩ := covered x hx
      rw [neg hx]
      exact piecewise_eq_of_notMem _ _ _ (mt (criterion y).mpr hx)
  have uv : LeftInverse u v := by
    intro y
    by_cases hy : y ∈ f '' E
    · obtain ⟨x, hx, rfl⟩ := hy
      change u ((f '' E).piecewise hf.invFun g (f x)) = f x
      rw [piecewise_eq_of_mem _ _ _ (mem_image_of_mem f hx), hf.leftInverse_invFun x, pos hx]
    · rw [show v y = g y from piecewise_eq_of_notMem _ _ _ hy]
      exact neg (mt (criterion y).mp hy)
  let e : A ≃ᵐ B :=
    { toEquiv := ⟨u, v, vu, uv⟩
      measurable_toFun := Measurable.piecewise Em hf.measurable hg.measurable_invFun
      measurable_invFun := Measurable.piecewise (hf.measurableSet_image' Em)
        hf.measurable_invFun hg.measurable }
  refine ⟨e, ?_⟩
  intro h x
  change u (h • x) = h • u x
  by_cases hx : x ∈ E
  · rw [pos (stable h hx), pos hx, ef]
  · obtain ⟨y, rfl⟩ := covered x hx
    rw [neg hx, ← eg]
    apply neg
    intro hm
    apply hx
    simpa only [eg, inv_smul_smul] using stable h⁻¹ hm

/-- The shift convention of §§8–10. This action is used locally, so it
does not interfere with pointwise actions on functions. -/
@[instance_reducible] def shiftAction (Γ C : Type*) [Group Γ] : MulAction Γ (Γ → C) where
  smul h b t := b (h⁻¹ * t)
  one_smul b := by funext t; change b ((1 : Γ)⁻¹ * t) = b t; simp
  mul_smul h k b := by
    funext t
    change b ((h * k)⁻¹ * t) = b (k⁻¹ * (h⁻¹ * t))
    simp only [mul_inv_rev, mul_assoc]

def shiftPair {X C : Type*} [MulAction Γ X] (h : Γ) (z : X × (Γ → C)) :
    X × (Γ → C) := (h • z.1, fun t => z.2 (h⁻¹ * t))

/-- A product with a Cantor factor is again Cantor. -/
theorem isCantor_prod_left (C W : Type*) [TopologicalSpace C] [Paper1.IsCantor C]
    [TopologicalSpace W] [Nonempty W] [CompactSpace W] [MetrizableSpace W]
    [ZeroDimensionalSpace W] : Paper1.IsCantor (C × W) where
  nonempty := inferInstance
  compact := inferInstance
  metrizable := inferInstance
  zeroDimensional := inferInstance
  not_isOpen_singleton z hz := by
    apply Paper1.IsCantor.not_isOpen_singleton z.1
    simpa only [image_singleton] using isOpenMap_fst _ hz

/-- The Cantor factor in the products in Theorems B and C. -/
theorem isCantor_prod_shift (Γ X C : Type*) [Group Γ] [Countable Γ]
    [TopologicalSpace C] [Paper1.IsCantor C] [TopologicalSpace X]
    [Nonempty X] [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X] :
    Paper1.IsCantor (X × (Γ → C)) where
  nonempty := inferInstance
  compact := inferInstance
  metrizable := inferInstance
  zeroDimensional := inferInstance
  not_isOpen_singleton z hz := by
    apply Paper1.IsCantor.not_isOpen_singleton (z.2 1)
    simpa only [image_singleton] using isOpenMap_eval (1 : Γ) _ (isOpenMap_snd _ hz)

variable {X W : Type*} [MulAction Γ X] [TopologicalSpace W] [MulAction Γ W]
  [ContinuousConstSMul Γ W] [Nonempty W] [CompactSpace W] [MetrizableSpace W]
  [ZeroDimensionalSpace W] [MeasurableSpace W] [BorelSpace W]
  [TopologicalSpace X] [Nonempty X] [CompactSpace X] [MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X] [Countable Γ]

/-- Lemma 10. The isomorphism and its inverse are measurable on the entire
products. The proof works without zero-dimensionality of the first factor. -/
theorem absorb_factor (C : Type*) [TopologicalSpace C] [Paper1.IsCantor C]
    [MeasurableSpace C] [BorelSpace C] (φ : X → W) (hφ : Measurable φ)
    (hcomm : ∀ (g : Γ) x, φ (g • x) = g • φ x) :
    ∃ e : (X × (Γ → C)) ≃ᵐ ((X × (Γ → C)) × W),
      ∀ (g : Γ) z, e (shiftPair g z) = (shiftPair g (e z).1, g • (e z).2) := by
  let _ : MulAction Γ (Γ → C) := shiftAction Γ C
  let _ := isCantor_prod_left C W
  obtain ⟨θ⟩ := Paper1.nonempty_homeomorph (C × W) C
  let f : X × (Γ → C) → (X × (Γ → C)) × W := fun z => (z, φ z.1)
  have hf : MeasurableEmbedding f := by
    refine MeasurableEmbedding.of_measurable_inverse
      (measurable_id.prodMk (hφ.comp measurable_fst)) ?_ measurable_fst (fun _ => rfl)
    have hr : range f = {z | z.2 = φ z.1.1} := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩; rfl
      · intro hz; exact ⟨z.1, Prod.ext rfl (Eq.symm hz)⟩
    rw [hr]
    exact measurableSet_eq_fun measurable_snd (hφ.comp (measurable_fst.comp measurable_fst))
  let p : (X × (Γ → C)) × W → X × (Γ → C) :=
    fun z => (z.1.1, fun t => θ (z.1.2 t, t⁻¹ • z.2))
  have hp : MeasurableEmbedding p := by
    have hc : Continuous p := by
      refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun t => ?_)
      exact θ.continuous.comp (((continuous_apply t).comp
        (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_const_smul t⁻¹).comp continuous_snd))
    have hi : Injective p := by
      intro z v h
      have he (t : Γ) : (z.1.2 t, t⁻¹ • z.2) = (v.1.2 t, t⁻¹ • v.2) :=
        θ.injective (congrFun (congrArg Prod.snd h) t)
      have hfst := congrArg Prod.fst h
      refine Prod.ext (Prod.ext hfst
        (funext fun t => congrArg Prod.fst (he t))) ?_
      simpa only [inv_one, one_smul] using congrArg Prod.snd (he 1)
    exact (hc.isClosedEmbedding hi).measurableEmbedding
  apply equivariant_schroederBernstein (Γ := Γ) hf hp
  · intro h z
    exact Prod.ext rfl (hcomm h z.1)
  · intro h z
    refine Prod.ext rfl (funext fun t => ?_)
    change θ (z.1.2 (h⁻¹ * t), t⁻¹ • h • z.2) =
      θ (z.1.2 (h⁻¹ * t), (h⁻¹ * t)⁻¹ • z.2)
    rw [mul_inv_rev, inv_inv, mul_smul]

/-- Lemma 10 for actions by homeomorphisms on both factors. -/
theorem lemma10 [ContinuousConstSMul Γ X] (C : Type*) [TopologicalSpace C] [Paper1.IsCantor C]
    [MeasurableSpace C] [BorelSpace C] (φ : X → W) (hφ : Measurable φ)
    (hcomm : ∀ (g : Γ) x, φ (g • x) = g • φ x) :
    ∃ e : (X × (Γ → C)) ≃ᵐ ((X × (Γ → C)) × W),
      ∀ (g : Γ) z, e (shiftPair g z) = (shiftPair g (e z).1, g • (e z).2) :=
  absorb_factor C φ hφ hcomm

/-- The last step of §8.4. The two maps may each use the auxiliary factor
`Y`. No choice of compatible inverses for these maps is required. -/
theorem absorb_mutually (C : Type*) [TopologicalSpace C] [Paper1.IsCantor C]
    [MeasurableSpace C] [BorelSpace C] [ZeroDimensionalSpace X] [ContinuousConstSMul Γ X]
    {Y : Type*} [TopologicalSpace Y] [Nonempty Y] [CompactSpace Y] [MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [MulAction Γ Y]
    (φ : X × Y → W) (ψ : W × Y → X) (hφ : Measurable φ) (hψ : Measurable ψ)
    (cφ : ∀ (g : Γ) z, φ (g • z) = g • φ z)
    (cψ : ∀ (g : Γ) z, ψ (g • z) = g • ψ z) :
    ∃ e : ((X × Y) × (Γ → C)) ≃ᵐ ((W × Y) × (Γ → C)),
      ∀ (g : Γ) z, e (shiftPair g z) = shiftPair g (e z) := by
  obtain ⟨a, ha⟩ := absorb_factor C φ hφ cφ
  obtain ⟨b, hb⟩ := absorb_factor C ψ hψ cψ
  let swap : (((X × Y) × (Γ → C)) × W) ≃ᵐ (((W × Y) × (Γ → C)) × X) :=
    { toFun := fun z => (((z.2, z.1.1.2), z.1.2), z.1.1.1)
      invFun := fun z => (((z.2, z.1.1.2), z.1.2), z.1.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun :=
        ((measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
          (measurable_snd.comp measurable_fst)).prodMk
            (measurable_fst.comp (measurable_fst.comp measurable_fst))
      measurable_invFun :=
        ((measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
          (measurable_snd.comp measurable_fst)).prodMk
            (measurable_fst.comp (measurable_fst.comp measurable_fst)) }
  refine ⟨(a.trans swap).trans b.symm, ?_⟩
  intro h z
  change b.symm (swap (a (shiftPair h z))) = shiftPair h (b.symm (swap (a z)))
  apply b.injective
  rw [b.apply_symm_apply, ha, hb, b.apply_symm_apply]
  rfl

end Paper5
