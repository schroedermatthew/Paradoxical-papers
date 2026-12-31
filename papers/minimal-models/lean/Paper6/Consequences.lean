import Paper6.BaseExamples
import Paper6.MinimalImage

/-! # The opening example and the topology at a unique lift (§§1 and 7.4) -/

namespace Paper6.Examples
open Set Topology Paper5

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]

/-- §1. Use the first rearrangement once more in one of the seven
copies. Undo the second rearrangement in eleven of the thirteen. -/
theorem three_from_two [CompactSpace X] [ZeroDimensionalSpace X] [ContinuousConstSMul Γ X] (a : Equidecomp Γ X 1 7) (b : Equidecomp Γ X 1 11) :
    Equidecomp Γ X 1 3 :=
  (a.trans (a.add_right 6)).trans (b.symm.add_right 2)

/-- Figure 1. Both gains are possible at the top of the diagram.
Neither is possible in the empty model. The other two models each
allow just the indicated gain out of these two choices. -/
theorem diamond {L : Rows → Type} [∀ I, TopologicalSpace (L I)]
    [∀ I, CompactSpace (L I)]
    [∀ I, ZeroDimensionalSpace (L I)]
    [∀ I, MulAction Γ (L I)] [∀ I, ContinuousConstSMul Γ (L I)]
    (per : ∀ I, period Γ (L I) = rowGcd I)
    (amen : ∀ I, TopologicallyAmenable Γ (L I)) :
    Equidecomp Γ (L {6,10}) 1 7 ∧ Equidecomp Γ (L {6,10}) 1 11 ∧
    Equidecomp Γ (L {6,10}) 1 3 ∧
    Equidecomp Γ (L {6}) 1 7 ∧ ¬Equidecomp Γ (L {6}) 1 11 ∧
    Equidecomp Γ (L {10}) 1 11 ∧ ¬Equidecomp Γ (L {10}) 1 7 ∧
    ∀ i j, Equidecomp Γ (L ∅) i j → i = j := by
  have counts (I : Rows) (n : ℕ) (hn : 1 ≤ n) :
      Equidecomp Γ (L I) 1 n ↔ (rowGcd I : ℤ) ∣ (n : ℤ) - 1 := by
    rw [(amen I).equidecomp_iff le_rfl hn, per]
    simp
  have a : Equidecomp Γ (L {6,10}) 1 7 := by
    rw [counts _ _ (by decide), six_ten]
    decide
  have b : Equidecomp Γ (L {6,10}) 1 11 := by
    rw [counts _ _ (by decide), six_ten]
    decide
  refine ⟨a,b,three_from_two a b,?_,?_,?_,?_,?_⟩
  · rw [counts _ _ (by decide),rowGcd_singleton]
    decide
  · rw [counts _ _ (by decide),rowGcd_singleton]
    decide
  · rw [counts _ _ (by decide),rowGcd_singleton]
    decide
  · rw [counts _ _ (by decide),rowGcd_singleton]
    decide
  intro i j h
  have dvd := h.dvd
  rw [per,rowGcd_empty,Nat.cast_zero,zero_dvd_iff] at dvd
  omega

variable {T R : Type} [TopologicalSpace T] [TopologicalSpace R] [T2Space R]

/-- §7.4. A neighborhood of a unique lift contains the full preimage of
a neighborhood in the base, including the fibers outside the dense set. -/
theorem full_neighborhood [CompactSpace T] (p : C(T,R)) (x : T)
    (u : ∀ y, p y = p x → y = x) {O : Set T} (ho : IsOpen O) (hx : x ∈ O) :
    ∃ V : Set R, IsOpen V ∧ p x ∈ V ∧ p ⁻¹' V ⊆ O := by
  refine ⟨(p '' Oᶜ)ᶜ,(p.continuous.isClosedMap _ ho.isClosed_compl).isOpen_compl,?_,?_⟩
  · rintro ⟨y,hy,e⟩
    exact hy (u y e ▸ hx)
  intro y hy
  exact Classical.byContradiction fun no => hy ⟨y,no,rfl⟩

/-- An identification over the base is continuous at a singleton fiber.
Applying this also to the inverse identifies both neighborhood filters. -/
theorem continuous_at_lift [CompactSpace T] (p : C(X,R)) (q : C(T,R))
    (e : X → T) (over : ∀ y, q (e y) = p y) (x : X)
    (u : ∀ y, q y = q (e x) → y = e x) : ContinuousAt e x := by
  rw [continuousAt_def]
  intro O hO
  obtain ⟨U,sub,op,hx⟩ := mem_nhds_iff.mp hO
  obtain ⟨V,ov,mem,small⟩ := full_neighborhood q _ u op hx
  rw [over] at mem
  refine mem_nhds_iff.mpr ⟨p ⁻¹' V,?_,ov.preimage p.continuous,mem⟩
  intro y hy
  exact sub (small (show q (e y) ∈ V by rw [over]; exact hy))

end Paper6.Examples
