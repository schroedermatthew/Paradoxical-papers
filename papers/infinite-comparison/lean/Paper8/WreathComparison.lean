import Paper8.FiniteSets
import Paper8.NormalOrbits
import Paper8.FiniteOrbitCover
import Paper8.Wreath
import Paper8.WreathTransport
import Paper8.IndexTransfer

/-! §5. The kernel-orbit alternatives prove comparison. In the wreath
product case no finiteness, growth or commutativity assumption on the
individual lamp group is needed beyond countability. -/

namespace Paper8

variable {Q : Type} [Group Q] [Infinite Q]

/-- For the whole kernel, finite conjugation in the sense of §5.1
gives comparison whether or not the kernel orbits are infinite. -/
theorem comparison_of_finite_conjugation {Γ : Type} [Group Γ] [Countable Γ]
    (π : Γ →* Q) (hs : Function.Surjective π) (conj : FiniteConjugation π π.ker)
    (ht : ∃ p, 0 < p ∧ Towers Q p) : ComparisonProperty Γ := by
  intro X _ _ _ _ _ _ _ hm ha hn V hv hne
  rcases normal_orbit_dichotomy π.ker hm with horb | ⟨b,hb⟩
  · exact lemma3 π hs π.ker le_rfl conj horb hm ha hn ht hv hne
  · let : Infinite X := hn.infinite
    refine compare_uniform π hs hm ha ht (fun O ho ne => ?_) hv hne
    refine finite_orbit_cover π hs (b := b) ?_ hm ho ne
    intro x
    obtain ⟨R,he,hc⟩ := hb x
    exact ⟨R,he,hc.le⟩

variable {G I : Type} [Group G] [MulAction Q I]
    [Countable G] [Countable Q] [Countable I]

/-- Theorem A(c). All coordinate orbits are infinite. No assumption
on the orbits of the lamps in the compact space is necessary. -/
theorem theoremA_c (G : Type) [Group G] [Countable G]
    (horb : ∀ i : I, (MulAction.orbit Q i).Infinite)
    (ht : ∃ p, 0 < p ∧ Towers Q p) : ComparisonProperty (Wreath G Q I) :=
  comparison_of_finite_conjugation _ (Wreath.onto G Q I)
    (Wreath.finiteConjugation G horb) ht

/-- In particular this applies to the ordinary restricted wreath product. -/
theorem theoremA_c_regular (G : Type) [Group G] [Countable G]
    (ht : ∃ p, 0 < p ∧ Towers Q p) : ComparisonProperty (Wreath G Q Q) := by
  apply theoremA_c G _ ht
  intro i
  rw [MulAction.orbit_eq_univ]
  exact Set.infinite_univ

omit [Countable G] [Countable Q] [Countable I] in
/-- The last sentence of Theorem A for (c). The finite-index subgroup
may be given in any presentation isomorphic to the wreath product. -/
theorem theoremA_c_index {Γ : Type} [Group Γ] [Countable Γ] (H : Subgroup Γ) [H.FiniteIndex]
    (e : H ≃* Wreath G Q I)
    (horb : ∀ i : I, (MulAction.orbit Q i).Infinite)
    (ht : ∃ p, 0 < p ∧ Towers Q p) : ComparisonProperty Γ :=
  finiteIndex_comparison H (comparison_of_finite_conjugation _
    (surjective_transport (Wreath.onto G Q I) e)
    ((Wreath.finiteConjugation G horb).transport e) ht)

end Paper8
