import Paper8.TowerMass
import Paper8.TowerTags

/-! Section 3, Proposition 2 with one source and a return cover having
distinct quotient labels. Apply amenability to the finite list of composite
moves. The resulting mass estimate is needed only at the destination. -/

open Finset
noncomputable section
namespace Paper8

variable {Γ Q X : Type} [Group Γ] [Group Q] [TopologicalSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X]

namespace Tower

/-- Open pieces with equal labels already have disjoint images. For
each source point, a cover of the group by p sets links the available
pieces to disjoint destination sets indexed by the labels. -/
theorem compress_labels {p : ℕ} (hp : 0 < p) (a : TopologicallyAmenable Γ X)
    {O V : Set X} (v : Fin p → Γ)
    (hv : ∀ i x, x ∈ O → v i • x ∈ V)
    (hd : ∀ i j x y, x ∈ O → y ∈ O → v i • x = v j • y → i = j)
    {I D : Type} [Fintype I] [Fintype D] (g : I → Γ) (U : I → Set X) (ℓ : I → D)
    (ho : ∀ j, IsOpen (U j)) (hin : ∀ j x, x ∈ U j → g j • x ∈ O)
    (hsep : ∀ i j x y, x ∈ U i → y ∈ U j → ℓ i = ℓ j → g i • x = g j • y → i = j)
    (B : D → Set Γ) (hb : ∀ i j z, z ∈ B i → z ∈ B j → i = j)
    (move : ∀ x : X, ∃ A : Fin p → Set Γ, (∀ z, ∃ i, z ∈ A i) ∧
      ∀ i, ∃ j, x ∈ U j ∧ (∀ z, z ∈ A i ↔ g j * z ∈ B (ℓ j))) :
    Compares Γ V := by
  classical
  let δ := 1 / (p:ℝ) - 1 / ((p:ℝ)+1)
  have hδ : 0 < δ := sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  obtain ⟨μ, hμ, hn, ht, he⟩ := a (univ.image g) δ hδ
  let w (j : D) (y : X) := mass (B j) (μ y)
  obtain ⟨W, hW, tag, uniq⟩ := tags p w
    (fun j => (continuous_mass _).comp hμ)
    (fun j y => mass_nonneg _ (hn y) (B j))
    (fun y => sum_mass_le_one _ (hn y) (ht y) B hb)
  let D' (s : I × Fin p) := U s.1 ∩ (fun x : X => g s.1 • x) ⁻¹' W (ℓ s.1) s.2
  refine ⟨I × Fin p, inferInstance, D', fun s => v s.2 * g s.1, ?_, ?_, ?_, ?_⟩
  · exact fun s => (ho _).inter ((hW _ _).preimage (continuous_const_smul (g s.1)))
  · intro x
    obtain ⟨A, hc, hmove⟩ := move x
    obtain ⟨i, hi⟩ := large_member hp (μ x) (hn x) (ht x) A hc
    obtain ⟨j, hj, hm⟩ := hmove i
    have eq := (move_estimate (A i) (B (ℓ j)) (g j) (μ x) (μ (g j • x)) hm).trans_lt
      (he (g j) (mem_image_of_mem _ (mem_univ j)) x)
    have hw : 1 / ((p:ℝ)+1) < w (ℓ j) (g j • x) := by
      unfold w
      unfold δ at eq
      linarith only [hi, (abs_lt.mp eq).1]
    obtain ⟨k, hk⟩ := tag (ℓ j) _ hw
    exact ⟨(j,k), hj, hk⟩
  · intro s x hx
    rw [mul_smul]
    exact hv _ _ (hin _ _ hx.1)
  · rintro ⟨i,k⟩ ⟨j,l⟩ x y hx hy h
    change (v k * g i) • x = (v l * g j) • y at h
    rw [mul_smul, mul_smul] at h
    obtain rfl := hd k l _ _ (hin i x hx.1) (hin j y hy.1) h
    have eq := MulAction.injective (v k) h
    have hy' : g i • x ∈ W (ℓ j) k := eq.symm ▸ (show g j • y ∈ W (ℓ j) k from hy.2)
    exact Prod.ext (hsep i j x y hx.1 hy.1 (uniq _ _ k _ hx.2 hy') eq) rfl

/-- With one piece per label, disjointness at a fixed label is automatic. -/
theorem compress {p : ℕ} (hp : 0 < p) (a : TopologicallyAmenable Γ X)
    {O V : Set X} (ho : IsOpen O) (v : Fin p → Γ)
    (hv : ∀ i x, x ∈ O → v i • x ∈ V)
    (hd : ∀ i j x y, x ∈ O → y ∈ O → v i • x = v j • y → i = j)
    {I : Type} [Fintype I] (g : I → Γ)
    (A : Fin p → Set Γ) (hc : ∀ z, ∃ i, z ∈ A i)
    (B : I → Set Γ) (hb : ∀ i j z, z ∈ B i → z ∈ B j → i = j)
    (move : ∀ x : X, ∀ i, ∃ j, g j • x ∈ O ∧ (∀ z, z ∈ A i ↔ g j * z ∈ B j)) :
    Compares Γ V :=
  compress_labels hp a v hv hd g (fun j => (fun x : X => g j • x) ⁻¹' O) id
    (fun j => ho.preimage (continuous_const_smul (g j))) (fun _ _ h => h)
    (fun _ _ _ _ _ _ h _ => h) B hb (fun x => ⟨A, hc, move x⟩)

end Tower

/-- Proposition 2(a), the return-cover case used by Theorem C.
Lift the inverses of the covering translates qᵢ, then use f aᵢ as one
move. Injectivity on F separates the destination sets π(f) Bᵢ. -/
theorem tower_comparison (π : Γ →* Q) (hπ : Function.Surjective π)
    {p : ℕ} (hp : 0 < p) (t : Towers Q p) (a : TopologicallyAmenable Γ X)
    {O V : Set X} (ho : IsOpen O) (v : Fin p → Γ)
    (hv : ∀ i x, x ∈ O → v i • x ∈ V)
    (hd : ∀ i j x y, x ∈ O → y ∈ O → v i • x = v j • y → i = j)
    (F : Finset Γ) (hc : ∀ x : X, ∃ f ∈ F, f • x ∈ O)
    (hi : Set.InjOn π ↑F) : Compares Γ V := by
  classical
  obtain ⟨B, q, sep, cov⟩ := t (F.image π)
  choose u hu using (fun i => hπ (q i)⁻¹)
  let g (j : Fin p × F) : Γ := j.2.val * u j.1
  let A (i : Fin p) := {z : Γ | (q i)⁻¹ * π z ∈ B i}
  let H (j : Fin p × F) := {z : Γ | (π j.2.val)⁻¹ * π z ∈ B j.1}
  apply Tower.compress hp a ho v hv hd g A _ H
  · rintro ⟨i,f⟩ ⟨j,k⟩ z hx hy
    obtain ⟨e, e'⟩ := sep _ (mem_image_of_mem π f.property) _ (mem_image_of_mem π k.property)
      i j _ hx _ hy ((mul_inv_cancel_left _ _).trans (mul_inv_cancel_left _ _).symm)
    exact Prod.ext e' (Subtype.ext (hi f.property k.property e))
  · intro x i
    obtain ⟨f, hf, h⟩ := hc (u i • x)
    refine ⟨(i,⟨f,hf⟩), ?_, ?_⟩
    · exact (mul_smul f (u i) x).symm ▸ h
    · intro z
      change (q i)⁻¹ * π z ∈ B i ↔ (π f)⁻¹ * π (f * u i * z) ∈ B i
      rw [map_mul, map_mul, mul_assoc (π f), inv_mul_cancel_left, hu]
  · intro z
    obtain ⟨i,y,hy,hz⟩ := cov (π z)
    exact ⟨i, by change (q i)⁻¹ * π z ∈ B i; rwa [← hz, inv_mul_cancel_left]⟩

end Paper8
