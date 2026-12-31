import FiniteDeadlines.Generic

/-! §3.2. Theorem B, with countably many samples and equality on a
single invariant comeager Borel set for both scores. -/
noncomputable section
open Set Filter Topology MulAction
open scoped Classical
namespace FiniteDeadlines

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [Countable G] [PolishSpace X]
    [ContinuousConstSMul G X] [Nonempty X] {B : Balls G}

def Attained (B : Balls G) (X : Type*) [MulAction G X] [TopologicalSpace X]
    [MeasurableSpace X] :=
  ∀ (μ : ℕ → ℕ → Sample G), (∀ j, Reiter (μ j)) →
    ∃ P : ℕ → Setoid X, Tower G P ∧ (∀ i, Admissible G (P i)) ∧
      ∃ S : Set X, MeasurableSet S ∧ S ∈ residual X ∧ StableSet G S ∧
        ∀ x ∈ S, ∀ j q, entry q (μ j) P x = optimal B

theorem attain_generic (free : Free G X) (up : Upper B X) : Attained B X := by
  intro μ r
  have lower : ∃ P : ℕ → Setoid X, Tower G P ∧ (∀ i, Admissible G (P i)) ∧
      ∀ᶠ x in residual X, ∀ j q, optimal B ≤ entry q (μ j) P x := by
    unfold optimal
    split
    · rename_i ex
      obtain ⟨S,dim,come,_⟩ := generic_dimension free (Nat.find_spec ex)
      obtain ⟨P,h,adm,good⟩ := attain_cover B (Y := fun _ => S)
        (d := fun _ => Nat.find ex) (fun _ => dim) μ
      exact ⟨P,h,adm,Eventually.mono come fun x hx => (good 0 x hx).2⟩
    let A : Bounded B X := initial B
    have fin (x) : (cell A.H x).Finite :=
      (Set.encard_le_coe_iff_finite_ncard_le.mp ((Bounded.adm B A).size.choose_spec x)).1
    exact ⟨fun _ => A.H,⟨fun _ => A.test,fun _ => fin,fun _ _ _ h => h,
      fun {_ _ _} e => (Bounded.adm B A).inside e⟩,fun _ => Bounded.adm B A,
      Eventually.of_forall fun _ _ _ => (entry_range ..).1⟩
  obtain ⟨P,h,adm,lo⟩ := lower
  obtain ⟨S,_,hi,_,bound⟩ := up μ r (fun _ => P) (fun _ => adm)
    (fun _ n _ => n) (fun _ _ => measurable_const) (fun _ _ _ _ => rfl)
  refine ⟨P,h,adm,invariant_core G ?_⟩
  filter_upwards [hi,lo] with x hx le
  exact fun j q => le_antisymm (bound x hx j q) (le j q)

/-- Theorem B for a free minimal compact metrizable action. -/
theorem theoremB_minimal [CompactSpace X] (B : Balls G)
    (minimal : MinimalOrbits G X) (free : Free G X) :
    Upper B X ∧ Attained B X :=
  ⟨theoremB_upper_minimal B minimal free,
    attain_generic free (theoremB_upper_minimal B minimal free)⟩

/-- Theorem B for the free part of the binary shift. -/
theorem theoremB [Infinite G] (B : Balls G) :
    Upper B (Binary.part G) ∧ Attained B (Binary.part G) :=
  ⟨theoremB_upper_shift B,attain_generic Binary.free (theoremB_upper_shift B)⟩

end FiniteDeadlines
