import Paper6.InsertActualShift

/-! # §9.4. Pasting the values by the sources of the traversals

Pointwise pasting uses the source of each traversal. In particular
the location of a backwards arrow is read from the base point. Only
a locally constant test is needed to use that location.
-/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Filter Topology Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B Z : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {m ℓ : ℕ} {S : Finset Γ} (A : Graph Γ B m ℓ)
  (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
  (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H)
  (D : Proper (S ∪ A.T.image Inv.inv)) [ContinuousConstSMul Γ B]
  [TopologicalSpace Z] [MulAction Γ Z] [ContinuousConstSMul Γ Z]
  {s ρ : ℕ} (F : Sites (B := B) D s)
  (base : C(Z,B)) (eb : ∀ (g : Γ) z, base (g • z) = g • base z)
  (f u : C(Z,Traversal Γ S m → ℤ))

local notation "G" => A.network S hs H inc stay

include eb in
/-- Apply the root observation lemma to entire functions on traversal
names, then read the required entry at the actual source. -/
theorem paste_values (room : 2*ρ ≤ s)
    (ef : ∀ (g : Γ) z e, f (g • z) (move g e) = f z e) :
    ∃ g : C(Z,Traversal Γ S m → ℤ), (∀ (a : Γ) z e, g (a • z) (move a e) = g z e) ∧
    (∀ z x, (∀ i ∈ F.N (base z), ρ < D.d x i) → ∀ e, (G (base z)).src e = x →
      g z e = f z e) ∧
    ∀ z x i, i ∈ F.N (base z) → D.d x i ≤ ρ → ∀ e, (G (base z)).src e = x →
      g z e = u (i⁻¹ • z) (move i⁻¹ e) := by
  let ins : C(Z,Γ → Traversal Γ S m → ℤ) :=
    ⟨fun z v e => u z (move v e),
      continuous_pi fun v => continuous_pi fun e => (continuous_apply _).comp u.continuous⟩
  obtain ⟨a,ea,far,near⟩ := F.paste ρ room base eb f ins
  let v := fun (z : Z) (e : Traversal Γ S m) => (G (base z)).src e
  let g := fun z e => a z (v z e) (move (v z e)⁻¹ e)
  have cg : Continuous g := by
    refine continuous_pi fun e => continuous_iff_continuousAt.mpr fun z => ?_
    have loc : IsLocallyConstant (fun y => v y e) :=
      (A.tail_local S e).comp_continuous base.continuous
    let x := v z e
    apply ((continuous_apply (move x⁻¹ e)).comp
      ((continuous_apply x).comp a.continuous)).continuousAt.congr
    filter_upwards [loc.eventually_eq z] with y he
    change v y e = x at he
    simp only [g,he,Function.comp_apply]
  refine ⟨⟨g,cg⟩,?_,?_,?_⟩
  · intro b z e
    have mv : v (b • z) (move b e) = b * v z e := by
      unfold v
      rw [eb,A.src_move hs H inc stay]
    simp only [ContinuousMap.coe_mk,g,mv,ea,mul_inv_rev,move_mul,inv_mul_cancel_right]
  · rintro z _ h e rfl
    have eq := ef ((G (base z)).src e) (((G (base z)).src e)⁻¹ • z)
      (move ((G (base z)).src e)⁻¹ e)
    simpa [g,v,far _ _ h] using eq.symm
  rintro z _ i hi d e rfl
  change a z ((G (base z)).src e) _ = _
  rw [near _ i hi _ d]
  simp only [ins,ContinuousMap.coe_mk,v,move_mul,mul_inv_cancel_right]

end Paper6.Flow.Graph
