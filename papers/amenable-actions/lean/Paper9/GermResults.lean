import Paper9.GermInput

/-! §4.1–2. Numbered statements on the locally compact space U. -/
open Set TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [ZeroDimensionalSpace X] {r : X → X → Prop}

theorem lemma5 (h : TameInput r) :
    (IsClosed {p : X × X | r p.1 p.2} ∧ ∀ k : ℕ, IsOpen {x | k ≤ {y | r x y}.ncard}) ∧
    ((∀ s, IsClopen s → IsClopen (saturation h.tame s)) ∧
      (∀ s, IsCompact s → IsOpen s →
        IsCompact (saturation h.tame s) ∧ IsOpen (saturation h.tame s))) ∧
    (∀ s u, IsCompact s → Sat h.tame univ s → IsOpen u → s ⊆ u →
      ∃ w, IsCompact w ∧ IsOpen w ∧ Sat h.tame univ w ∧ s ⊆ w ∧ w ⊆ u) ∧
    (∀ s, IsClopen s → TameInput (fun x y : s => r x.val y.val)) ∧
    (∀ s, IsOpen s → Sat h.tame univ s → TameInput (fun x y : s => r x.val y.val)) :=
  ⟨⟨h.tame.closed,h.tame.open_card⟩,
    ⟨fun _ => clopen_sat _,fun _ => compact_open_sat _⟩,
    fun _ _ => saturated_between,fun _ => h.clopen,
    fun _ o sat => h.saturated o (fun _ hx _ e => sat hx (mem_univ _) e)⟩

variable [SecondCountableTopology X]

theorem proposition7a {E D : Tame X} [E.Proper] (A : Atlas D univ)
    (le : ∀ x y, D.r x y → E.r x y) :
    ∃ B : Atlas E univ, B.Full ∧ ∀ {f x}, A.has f x → B.has f x :=
  extension A le

theorem proposition7b {E : Tame X} [E.Proper] {A B : Atlas E univ}
    (ha : A.Full) (hb : B.Full) :
    ∃ σ : H X, (∀ x, E.r x (σ x)) ∧
      ∀ (f : H X) (x : X), A.has f x ↔ B.has (adjust σ.symm f) (σ x) :=
  conjugacy ha hb

end Paper9.Germ
