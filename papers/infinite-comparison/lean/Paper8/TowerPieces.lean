import Paper8.Tower
import Paper8.TowerFamilies

/-! Section 3. Finite open covers with prescribed quotient labels.
The piece index can depend on the lift, and moves with the same quotient
label may occur on several pieces. -/

noncomputable section
namespace Paper8

variable {Γ Q X : Type} [Group Γ] [Group Q] [TopologicalSpace X] [MulAction Γ X]

structure LabeledCover (π : Γ →* Q) (E : Finset Q) (P O : Set X) where
  I : Type
  finite : Fintype I
  U : I → Set X
  d : I → Γ
  opened : ∀ i, IsOpen (U i)
  covers : ∀ x ∈ P, ∃ i, x ∈ U i
  inside : ∀ i x, x ∈ U i → d i • x ∈ O
  label : ∀ i, π (d i) ∈ E
  separates : ∀ i j x y, x ∈ U i → y ∈ U j → π (d i) = π (d j) →
    d i • x = d j • y → i = j

def HasLabeledCover (π : Γ →* Q) (E : Finset Q) (P O : Set X) : Prop :=
  Nonempty (LabeledCover π E P O)

namespace Tower

variable [ContinuousConstSMul Γ X]

/-- The common step after choosing lifts in the two alternatives of
Proposition 2. No regularity of P is needed once the covers are supplied. -/
theorem assemble (π : Γ →* Q) {p : ℕ} (hp : 0 < p)
    (a : TopologicallyAmenable Γ X) {O V : Set X} (v : Fin p → Γ)
    (hv : ∀ i x, x ∈ O → v i • x ∈ V)
    (hd : ∀ i j x y, x ∈ O → y ∈ O → v i • x = v j • y → i = j)
    (E : Finset Q) {J : Type} [Fintype J] (P : J → Set X) (hc : ∀ x, ∃ j, x ∈ P j)
    (B : J × Fin p → Set Q)
    (sep : ∀ i j (e f : E) x y, x ∈ B i → y ∈ B j →
      e.val * x = f.val * y → i = j ∧ e = f)
    (u : J × Fin p → Γ)
    (hu : ∀ j z, ∃ i, π (u (j,i)) * z ∈ B (j,i))
    (load : ∀ s, HasLabeledCover π E ((fun x : X => u s • x) '' P s.1) O) :
    Compares Γ V := by
  classical
  let c := fun s => Classical.choice (load s)
  let : ∀ s, Fintype (c s).I := fun s => (c s).finite
  let I := Σ s, (c s).I
  let g (i : I) := (c i.1).d i.2 * u i.1
  let U (i : I) := (fun x : X => u i.1 • x) ⁻¹' (c i.1).U i.2
  let ℓ (i : I) : (J × Fin p) × E :=
    (i.1, ⟨π ((c i.1).d i.2), (c i.1).label i.2⟩)
  let H (s : (J × Fin p) × E) := {z : Γ | s.2.val⁻¹ * π z ∈ B s.1}
  refine compress_labels hp a v hv hd g U ℓ ?_ ?_ ?_ H ?_ ?_
  · exact fun i => ((c i.1).opened i.2).preimage (continuous_const_smul (u i.1))
  · intro i x hx
    rw [show g i = _ from rfl, mul_smul]
    exact (c i.1).inside i.2 _ hx
  · rintro ⟨s,i⟩ ⟨t,j⟩ x y hx hy hl he
    obtain rfl : s = t := congrArg Prod.fst hl
    have hq : π ((c s).d i) = π ((c s).d j) := congrArg (fun z => z.2.val) hl
    change ((c s).d i * u s) • x = ((c s).d j * u s) • y at he
    rw [mul_smul, mul_smul] at he
    exact congrArg (Sigma.mk s) ((c s).separates i j _ _ hx hy hq he)
  · rintro ⟨s,e⟩ ⟨t,f⟩ z hz hz'
    obtain ⟨h₁,h₂⟩ := sep s t e f _ _ hz hz'
      ((mul_inv_cancel_left _ _).trans (mul_inv_cancel_left _ _).symm)
    exact Prod.ext h₁ h₂
  · intro x
    obtain ⟨j, hj⟩ := hc x
    refine ⟨fun i => {z : Γ | π (u (j,i)) * π z ∈ B (j,i)}, fun z => hu j (π z), ?_⟩
    intro i
    obtain ⟨k, hk⟩ := (c (j,i)).covers (u (j,i) • x) ⟨x,hj,rfl⟩
    refine ⟨⟨(j,i),k⟩, hk, ?_⟩
    intro z
    change π (u (j,i)) * π z ∈ B (j,i) ↔
      (π ((c (j,i)).d k))⁻¹ * π ((c (j,i)).d k * u (j,i) * z) ∈ B (j,i)
    rw [map_mul, map_mul, mul_assoc (π _), inv_mul_cancel_left]

end Tower
end Paper8
