import Paper9.Dynamics
import Paper9.Primary
import Paper9.Concrete

/-! Theorem C and Lemma 11. No structure theorem for abelian groups
with the descending chain condition is assumed. A finite direct product
is the finite direct sum in the statement. -/

open Filter
namespace Paper9

variable {G : Type} [Group G]

theorem CentralPruefer.conditions (h : CentralPruefer G) :
    LocallyFiniteGroup G ∧ ConditionI G := by
  obtain ⟨A, cen, hA, hp⟩ := h
  exact central_finiteIndex A cen hp.properties.1 hp.properties.2

/-- Lemma 11, including stabilization at the intersection of the chain. -/
theorem lemma11 :
    (LocallyFiniteGroup G ∧ ConditionI G ↔ CentralPruefer G) ∧
    ((LocallyFiniteGroup G ∧ ConditionI G) → ∀ L : ℕ → Subgroup G,
      Antitone L → ∀ᶠ n in atTop, L n = ⨅ j, L j) :=
  ⟨⟨fun h => central_pruefer h.1 h.2, CentralPruefer.conditions⟩,fun h => h.2.stationary⟩

variable [Countable G]

theorem CentralPruefer.universal (h : CentralPruefer G) : Universal G :=
  universal_of_conditions h.conditions.1 h.conditions.2

theorem binary_iff_central : Binary G ↔ CentralPruefer G :=
  binary_iff_conditions.trans lemma11.1

/-- Theorem C. The items are in manuscript order. The empty product also
handles finite groups, so no infinitude assumption is needed. -/
theorem theoremC (G : Type) [Group G] [Countable G] :
    List.TFAE [Binary G, LocalTest G, CentralPruefer G, Universal G] := by
  tfae_have 1 → 2 := Binary.localTest
  tfae_have 2 → 3 := fun h => lemma11.1.mp (LocalTest.necessary h)
  tfae_have 3 → 4 := CentralPruefer.universal
  tfae_have 4 → 1 := Universal.binary
  tfae_finish

/-- For every prime, the p-primary component of the unit circle gives
a countably infinite example with continuously hyperfinite binary shift. -/
theorem pruefer_example {p : ℕ} (hp : p.Prime) :
    Countable (Pruefer p) ∧ Infinite (Pruefer p) ∧ Binary (Pruefer p) ∧ Universal (Pruefer p) := by
  have h := isPruefer hp
  have : Countable (Pruefer p) := h.countable
  have all := h.central.universal
  exact ⟨this,h.infinite,all.binary,all⟩

theorem kang_jackson_counterexample :
    ∃ (A : Type) (_ : Group A), Countable A ∧ Infinite A ∧ Binary A :=
  ⟨Pruefer 2,inferInstance,(pruefer_example Nat.prime_two).1,
    (pruefer_example Nat.prime_two).2.1,(pruefer_example Nat.prime_two).2.2.1⟩

end Paper9
