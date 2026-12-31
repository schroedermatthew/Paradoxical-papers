import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Paper7.LayerShiftCompact

/-! # Paper 7, §14.4. Embedding a shift into the shift of a factor

The formula `(b,h) ↦ (b,z(h))` works for every countable first factor.
The first component has a one-hot binary code, disjoint from the bits
of the old label. Even the translates by distinct first coordinates
have disjoint images.
-/

noncomputable section
open Function Set Topology Classical
namespace Paper7.Layer

variable {G H : Type} [Group G] [Group H] [Countable H]

private def pairBits {H : Type} (b : H) (c : Cantor) : ℕ ⊕ H → Bool
  | .inl k => c k
  | .inr a => decide (b = a)

private def pairLabel {H : Type} [Countable H] (b : H) (c : Cantor) : Cantor :=
  encode (pairBits b c)

omit [Group H] in
private theorem pairLabel_eq {a b : H} {c d : Cantor} (e : pairLabel a c = pairLabel b d) :
    a = b ∧ c = d := by
  have s : pairBits a c = pairBits b d := encode_injective e
  exact ⟨by simpa [pairBits] using congrFun s (.inr b),funext fun k => congrFun s (.inl k)⟩

omit [Group H] in
private theorem continuous_pairLabel (b : H) : Continuous (pairLabel b) := by
  apply continuous_encode.comp
  apply continuous_pi
  rintro (k | a)
  · exact continuous_apply k
  · exact continuous_const

private def factorName (H : Type) [Countable H] (z : free G) (p : H × G) : Cantor :=
  pairLabel p.1 (z.val p.2)

private theorem factorName_free (z : free G) : factorName H z ∈ free (H × G) := by
  rintro ⟨a,g⟩ ne eq
  have e (h : G) : a⁻¹ * 1 = (1 : H) ∧ z.val (g⁻¹ * h) = z.val h :=
    pairLabel_eq (congrFun eq (1,h))
  have ea : a = 1 := by simpa using (e 1).1
  have eg : g = 1 := by
    by_contra ng
    exact z.property g ng (funext fun h => (e h).2)
  exact ne (Prod.ext ea eg)

/-- The factor injection before specializing the first factor to a cyclic group. -/
def factor (H : Type) [Group H] [Countable H] (z : free G) : free (H × G) :=
  ⟨factorName H z,factorName_free z⟩

theorem continuous_factor (H : Type) [Group H] [Countable H] :
    Continuous (factor H (G := G)) :=
  (continuous_pi fun p : H × G => (continuous_pairLabel p.1).comp
    ((continuous_apply p.2).comp (continuous_subtypeVal (p := fun x => x ∈ free G)))).subtype_mk _

theorem factor_smul (H : Type) [Group H] [Countable H] (g : G) (z : free G) :
    factor H (g • z) = ((1 : H),g) • factor H z := by
  apply Subtype.ext
  funext p
  change pairLabel p.1 (z.val (g⁻¹ * p.2)) =
    pairLabel ((1 : H)⁻¹ * p.1) (z.val (g⁻¹ * p.2))
  simp

/-- Each cyclic translate keeps the original labels. The bit block at
the identity also determines which translate was used. -/
theorem translate_eq {a b : H} {z w : free G}
    (eq : (a,(1 : G)) • factor H z = (b,(1 : G)) • factor H w) : a = b ∧ z = w := by
  have e (h : G) : a⁻¹ * 1 = b⁻¹ * 1 ∧
      z.val ((1 : G)⁻¹ * h) = w.val ((1 : G)⁻¹ * h) :=
    pairLabel_eq (congrFun (congrArg Subtype.val eq) (1,h))
  exact ⟨by simpa using (e 1).1,Subtype.ext (funext fun h => by simpa using (e h).2)⟩

theorem injective_factor (H : Type) [Group H] [Countable H] :
    Injective (factor H (G := G)) :=
  fun _ _ e => (translate_eq (a := (1 : H)) (b := 1) (congrArg (((1 : H),(1 : G)) • ·) e)).2

private def recover (y : free (H × G)) (g : G) (k : ℕ) : Bool :=
  y.val (1,g) (place (ℕ ⊕ H) (.inl k))

theorem embedding_factor (H : Type) [Group H] [Countable H] :
    IsEmbedding (factor H (G := G)) := by
  have hr : Continuous (recover (H := H) (G := G)) :=
    continuous_pi fun g => continuous_pi fun k =>
      (continuous_apply _).comp ((continuous_apply (1,g)).comp continuous_subtypeVal)
  apply IsEmbedding.of_comp (continuous_factor H) hr
  have e : recover ∘ factor H = (Subtype.val : free G → G → Cantor) := by
    funext z g k
    change encode (pairBits (1 : H) (z.val g)) (place (ℕ ⊕ H) (.inl k)) = z.val g k
    rw [encode_apply]
    rfl
  rw [e]
  exact IsEmbedding.subtypeVal

abbrev Cyclic (n : ℕ) := Multiplicative (ZMod n)

/-- Cyclic specialization in the layer construction. -/
abbrev ι (n : ℕ) [NeZero n] (z : free G) : free (Cyclic n × G) := factor (Cyclic n) z

theorem factor_shift (n : ℕ) [NeZero n] (G : Type) [Group G] :
    Continuous (ι n (G := G)) ∧ IsEmbedding (ι n (G := G)) ∧
    (∀ g : G, ∀ z : free G, ι n (g • z) = ((1 : Cyclic n),g) • ι n z) ∧
    Injective (fun p : Cyclic n × free G => (p.1,(1 : G)) • ι n p.2) :=
  ⟨continuous_factor _,embedding_factor _,factor_smul _,fun _ _ e =>
    Prod.ext (translate_eq e).1 (translate_eq e).2⟩

/-- The step following the application of the partition theorem. Use
`P` for the assertion that the chosen child has the specified index.
Every cyclic parent is in the compact set and has the same choice. -/
theorem select_factor [Countable G] (j : H × G →* G)
    (φ : free (H × G) → free G) (hc : Continuous φ) (hi : Injective φ)
    (he : ∀ a : H × G, ∀ z, φ (a • z) = j a • φ z)
    (P : free G → Prop) (cell : ∀ z, P (ψ (φ z))) :
    ∃ F : free G → free G, Continuous F ∧ Injective F ∧
      (∀ g : G, ∀ z, F (g • z) = j (1,g) • F z) ∧ range F ⊆ K G ∧
      (∀ b : H, ∀ z, j (b,1) • F z ∈ K G ∧ P (j (b,1) • F z)) ∧
      Injective (fun p : H × free G => j (p.1,1) • F p.2) := by
  let F := ψ ∘ φ ∘ factor H
  have eq (b : H) (z : free G) :
      j (b,1) • F z = ψ (φ ((b,(1 : G)) • factor H z)) := by
    rw [he,ψ_smul]
    rfl
  refine ⟨F,continuous_ψ.comp (hc.comp (continuous_factor H)),
    injective_ψ.comp (hi.comp (injective_factor H)),?_,?_,?_,?_⟩
  · intro g z
    simp only [F,comp_apply,factor_smul,he,ψ_smul]
  · rintro _ ⟨z,rfl⟩
    exact ψ_mem_K _
  · intro b z
    rw [eq]
    exact ⟨ψ_mem_K _,cell _⟩
  · rintro ⟨a,z⟩ ⟨b,w⟩ e
    change j (a,1) • F z = j (b,1) • F w at e
    rw [eq,eq] at e
    have h := translate_eq (hi (injective_ψ e))
    exact Prod.ext h.1 h.2

end Paper7.Layer
