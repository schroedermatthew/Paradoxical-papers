import Paper8.TowerPieces
import Paper8.LabelsDefs

/-! Proposition 2. A single right correction of each list of quotient
labels gives a common left translation of the corresponding tower cover.
The finite set of target labels is fixed before requesting these lifts. -/

noncomputable section
namespace Paper8

variable {Γ Q X : Type} [Group Γ] [Group Q] [Infinite Q] [TopologicalSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X] (π : Γ →* Q)
    (hπ : Function.Surjective π) {p : ℕ} (hp : 0 < p) (t : Towers Q p)
    (a : TopologicallyAmenable Γ X) {O V : Set X} (v : Fin p → Γ)
    (hv : ∀ i x, x ∈ O → v i • x ∈ V)
    (hd : ∀ i j x y, x ∈ O → y ∈ O → v i • x = v j • y → i = j)
    (E : Finset Q)

include hπ hp t a hv hd

/-- The two alternatives have a common generalization. A right correction r
may depend on the source and the list of p lifts, but is common to all
lifts in that list. -/
theorem proposition2 {J : Type} [Fintype J] (P : J → Set X) (hc : ∀ x, ∃ j, x ∈ P j)
    (lift : ∀ j (h : Fin p → Γ), ∃ (r : Q) (u : Fin p → Γ), ∀ i,
      π (u i) = π (h i) * r ∧ HasLabeledCover π E ((fun x : X => u i • x) '' P j) O) :
    Compares Γ V := by
  obtain ⟨B,q,sep,cov⟩ := t.families E J
  choose h hh using (fun (j : J) (i : Fin p) => hπ (q (j,i))⁻¹)
  choose r u hu using fun j => lift j (h j)
  refine Tower.assemble π hp a v hv hd E P hc B sep (fun s => u s.1 s.2) ?_
    (fun s => (hu s.1 s.2).2)
  intro j z
  obtain ⟨i, hi⟩ := cov j (r j * z)
  exact ⟨i, by simpa only [(hu j i).1, hh, mul_assoc] using hi⟩

/-- Proposition 2(a). In particular this applies to any finite compact
cover. The proof uses only the covering property of the sources. -/
theorem proposition2a {J : Type} [Fintype J] (P : J → Set X) (hc : ∀ x, ∃ j, x ∈ P j)
    (all : ∀ j (u : Γ), HasLabeledCover π E ((fun x : X => u • x) '' P j) O) :
    Compares Γ V := by
  apply proposition2 π hπ hp t a v hv hd E P hc
  exact fun j h => ⟨1, h, fun i => ⟨(mul_one _).symm, all j (h i)⟩⟩

/-- Proposition 2(b). A neighborhood P with nonempty interior suffices.
Minimality and compactness of the space provide a finite family of
translates covering the space. -/
theorem proposition2b [CompactSpace X]
    (hmin : ∀ (x : X) (W : Set X), IsOpen W → W.Nonempty → ∃ g : Γ, g • x ∈ W)
    (P : Set X) (hint : (interior P).Nonempty)
    (lift : ∀ h : Fin p → Γ, ∃ (r : Q) (u : Fin p → Γ), ∀ i,
      π (u i) = π (h i) * r ∧ HasLabeledCover π E ((fun x : X => u i • x) '' P) O) :
    Compares Γ V := by
  obtain ⟨F,hF⟩ := exists_return_cover hmin isOpen_interior hint
  let S (f : F) := (fun x : X => f.val • x) ⁻¹' P
  refine proposition2 π hπ hp t a v hv hd E S ?_ ?_
  · intro x
    obtain ⟨g,hg,hx⟩ := hF x
    exact ⟨⟨g,hg⟩, show g • x ∈ P from interior_subset hx⟩
  · intro f h
    obtain ⟨r,u,hu⟩ := lift h
    refine ⟨r * π f.val, fun i => u i * f.val, fun i => ?_⟩
    refine ⟨by rw [map_mul, (hu i).1, mul_assoc], ?_⟩
    have he : (fun x : X => (u i * f.val) • x) '' S f =
        (fun x : X => u i • x) '' P := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨f.val • x,hx,(mul_smul _ _ _).symm⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨f.val⁻¹ • x, by simpa [S] using hx, by simp [mul_smul]⟩
    rw [he]
    exact (hu i).2

end Paper8
