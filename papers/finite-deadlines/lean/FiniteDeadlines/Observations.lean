import FiniteDeadlines.Place
import FiniteDeadlines.Category

open FiniteDeadlines Filter Topology
namespace FiniteDeadlines.Region.Sequence
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [TopologicalSpace X]
    {B : Balls G} {r : ℕ}

theorem separate (s : Region.Sequence B r X) : Disjoint (s.piece 0) (s.piece 1) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨n,parity,yes,no⟩ := hx.1
  exact no (s.old hy.1 (by omega : n%2 ≠ 1) yes)

theorem components (s : Region.Sequence B r X) (i : ℕ) (x : X) (hx : x ∈ s.piece i) :
    {y | Relation.ReflTransGen (fun u v => u ∈ s.piece i ∧ v ∈ s.piece i ∧
      B.close r u v) x y}.Finite := by
  obtain ⟨n,h⟩ := hx.2
  refine (B.finite (s.D n).m ((s.D n).f x)).subset ?_
  intro y p
  have track : s.guard i n y ∧ (s.D n).f x = (s.D n).f y := by
    induction p with
    | refl => exact ⟨h,rfl⟩
    | tail _ w ih =>
      obtain ⟨guard,eq⟩ := s.adjacent ih.1 w.2.1.1 w.2.2
      exact ⟨guard,ih.2.trans eq⟩
  rw [track.2]
  exact Balls.rev ((s.D n).near y)

theorem dichotomy [Countable G] [Nonempty X] [BaireSpace X] [BorelSpace X]
    [ContinuousConstSMul G X] (tra : TransitiveOpens G X) (A : Set X)
    (m : MeasurableSet A) (st : StableSet G A) :
    IsMeagre A ∨ A ∈ residual X := by
  classical
  let f : X → ℕ := fun x => if x ∈ A then 1 else 0
  have mf : Measurable f := Measurable.ite m measurable_const measurable_const
  have fi (g : G) (x : X) : f (g • x) = f x := by
    have eq : g • x ∈ A ↔ x ∈ A :=
      ⟨fun h => by simpa using st g⁻¹ _ h,st g x⟩
    simp only [f,eq]
  obtain ⟨n,hn⟩ := constant_residual tra mf fi
  by_cases e : n = 1
  · right
    exact hn.mono (fun x h => by simpa [f,e] using h)
  left
  change ∀ᶠ x in residual X, x ∉ A
  exact hn.mono fun x h hx => e (by simpa [f,hx] using h.symm)

end FiniteDeadlines.Region.Sequence
