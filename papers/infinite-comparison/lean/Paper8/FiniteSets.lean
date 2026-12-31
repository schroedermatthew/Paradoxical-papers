import Paper8.FiniteConjugation
import Paper8.FiniteNeighborhood
import Paper8.FiniteMoves
import Paper8.Translates
import Paper8.Labels

/-! §5.1. The neighborhood and the quotient labels are chosen before
the lifts. Proposition 2(b) then uses one right correction per list. -/

open scoped Classical Pointwise
namespace Paper8
variable {G Q X : Type} [Group G] [Group Q] [Infinite Q] [Countable G]
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]

/-- Lemma 3, finite sets. The infinite subgroup orbits already make the
space infinite. Normality and a separate measure hypothesis are unnecessary
once the conjugation and infinite-orbit hypotheses hold. -/
theorem lemma3_of_infinite_orbits (π : G →* Q) (hs : Function.Surjective π) (A : Subgroup G)
    (hA : A ≤ π.ker) (conj : FiniteConjugation π A)
    (horb : ∀ x : X, (MulAction.orbit A x).Infinite)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    (ht : ∃ p, 0 < p ∧ Towers Q p)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  let : Infinite X := ⟨fun _ => horb hne.choose (Set.toFinite _)⟩
  obtain ⟨p,hp,t⟩ := ht
  have hits := (minimal_iff_hits G X).mp hm
  obtain ⟨O,v,ho,hn,inside,disjoint⟩ := disjoint_translates hits p hv hne
  obtain ⟨C,F,hc,hco,hf⟩ := compact_return hm ho hn
  obtain ⟨T,hT,size,shrink⟩ := finite_neighborhood A horb (F.card ^ 3)
  obtain ⟨Z,_,lifts⟩ := conj _ T (kernelDiff_ker π F) hT
  obtain ⟨U,P,hu,hP,sub,hint,sep,uniq⟩ := shrink (T⁻¹ * Z)
  refine proposition2b π hs hp t ha v inside disjoint (F.image π) hits P hint ?_
  intro h
  obtain ⟨r,u,good⟩ := lifts p h
  have hker (a) (he : a ∈ T) : π a = 1 := hA (hT a he)
  exact ⟨r,u,fun i => ⟨(good i).1,FiniteMoves.cover hf hc ho hco hker size
    (good i).2 hu hP sub sep uniq⟩⟩

/-- Lemma 3 with the normality and measure hypotheses of §5.1. -/
theorem lemma3 [MeasurableSpace X] [BorelSpace X]
    (π : G →* Q) (hs : Function.Surjective π) (A : Subgroup G) [A.Normal]
    (hA : A ≤ π.ker) (conj : FiniteConjugation π A)
    (horb : ∀ x : X, (MulAction.orbit A x).Infinite)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    (_hn : NoInvariantProbability G X) (ht : ∃ p, 0 < p ∧ Towers Q p)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V :=
  lemma3_of_infinite_orbits π hs A hA conj horb hm ha ht hv hne

end Paper8
