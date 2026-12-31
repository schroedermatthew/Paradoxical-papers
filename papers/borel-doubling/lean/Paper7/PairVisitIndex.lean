import Paper7.AutoOmissions
import Paper7.OrderActions

/-! # Paper 7, §§8.1–8.2 and 10.1. Recovering a source from an arrival

A visit determines both its launch and its time. The analogous calculation
for a point on an omission ray gives its Borel index.
-/

open Function Set
namespace Paper7.Pairing

/-- §8.1. A slot cannot occur twice, including at equal times. -/
theorem Launch.unique_visit {X I J : Type} {g : I → X ≃ X}
    (L : Launch g J) {x y : X} {m n : ℕ}
    (h : (step g L.d)^[m] (x,L.start) = (step g L.d)^[n] (y,L.start)) :
    m = n ∧ x = y := by
  obtain rfl := L.unique_time h
  exact ⟨rfl,congrArg Prod.fst (L.inj.iterate _ h)⟩

/-- §8.2. The membership test in the past is Borel in the two points. -/
theorem past_borel {I X : Type} [Fintype I] [MeasurableSpace X] [MeasurableEq X]
    (F : Ordering.Forest I X) : MeasurableSet {p : X × X | p.2 ∈ past F.g F.a p.1} := by
  have e : {p : X × X | p.2 ∈ past F.g F.a p.1} =
      ⋃ j : ℕ, {p : X × X | F.up^[j] p.2 = p.1} := by
    ext
    simp [past,Ordering.Forest.up]
  rw [e]
  exact MeasurableSet.iUnion fun j =>
    measurableSet_eq_fun ((F.up_measurable.iterate _).comp measurable_snd) measurable_fst

end Paper7.Pairing

namespace Paper7.Auto

variable {X : Type} [MeasurableSpace X]

/-- §10.1. Shifting the nonnegative halves omits exactly the transversal. -/
theorem Shift.omitted (F : X ≃ᵐ X) (D : Set X) (hi : InfiniteOrbits F)
    (hd : Transversal F D) : (range (shift F D))ᶜ = D := by
  refine Subset.antisymm ?_ (fun _ hx => omits_section F D hi hd hx)
  intro x hx
  by_cases h : x ∈ positive F D
  · obtain ⟨_|n,y,hy,rfl⟩ := mem_iUnion.mp h
    · exact hy
    have hy' : F^[n] y ∈ positive F D := mem_iUnion.mpr ⟨n,y,hy,rfl⟩
    exact (hx ⟨F^[n] y,by rw [shift,ite_eq_left hy',iterate_succ_apply']⟩).elim
  exact (hx ⟨x,by rw [shift,ite_eq_right h]⟩).elim

/-- §10.1. Level j of the omission rays is the difference of two successive
ranges, so the level test is Borel. -/
theorem omission_level [StandardBorelSpace X] (f : X → X) (hm : Measurable f)
    (hi : Injective f) (j : ℕ) :
    f^[j] '' (range f)ᶜ = range f^[j] \ range f^[j+1] ∧
    MeasurableSet (f^[j] '' (range f)ᶜ) := by
  have e : f^[j] '' (range f)ᶜ = range f^[j] \ range f^[j+1] := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨mem_range_self _,?_⟩
      rintro ⟨z,hz⟩
      exact hy ⟨z,hi.iterate j hz⟩
    · rintro ⟨⟨y,rfl⟩,hy⟩
      refine ⟨y,?_,rfl⟩
      rintro ⟨z,rfl⟩
      exact hy ⟨z,rfl⟩
  refine ⟨e,?_⟩
  rw [e]
  exact ((hm.iterate _).measurableEmbedding (hi.iterate _)).measurableSet_range.diff
    ((hm.iterate _).measurableEmbedding (hi.iterate _)).measurableSet_range

end Paper7.Auto
