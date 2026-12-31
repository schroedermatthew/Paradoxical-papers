import OccasionalBounds.Geometry
import Paper1.Involutions

/-! # §§1–2. Removing the enumeration hypothesis for two of the three cases

Apply the finite-section form of Lusin–Novikov from Paper 1 separately
to each finite test relation, extending each partial map by the identity.
-/

open Set
noncomputable section
namespace OccasionalBounds
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}

theorem listed_of_cover {ι : Type} [Countable ι] [Nonempty ι] (P : ι → Set (X × X))
    (m : ∀ i, MeasurableSet (P i)) (fin : ∀ i x, {y | (x,y) ∈ P i}.Finite)
    (ex : ∀ x y, E.r x y ↔ ∃ i, (x,y) ∈ P i) : Nonempty (Listing E) := by
  choose F mf hf uniq using fun i => Paper1.exists_partial_functions (m i) (fin i)
  obtain ⟨a,onto⟩ := exists_surjective_nat (ι × List Bool)
  let f (x : X) : ℕ → X
    | 0 => x
    | n+1 => Paper1.swapAlong (F (a n).1 (a n).2) x
  refine ⟨⟨f,fun _ => rfl,?_,?_⟩⟩
  · rintro (_|n)
    · exact measurable_id
    · exact Paper1.measurable_swapAlong (mf _ _) (uniq _ _)
  · intro x
    ext y
    constructor
    · rintro ⟨(_|n),rfl⟩
      · exact E.refl x
      change E.r x (Paper1.swapAlong (F (a n).1 (a n).2) x)
      by_cases h : ∃ z, (x,z) ∈ F (a n).1 (a n).2
      · obtain ⟨z,hz⟩ := h
        rw [Paper1.swapAlong_eq (uniq _ _) hz]
        exact (ex x z).mpr ⟨(a n).1,by rw [← hf]; exact mem_iUnion.mpr ⟨_,hz⟩⟩
      · rw [Paper1.swapAlong_of_not h]
    · intro h
      obtain ⟨i,hi⟩ := (ex _ _).mp h
      rw [← hf] at hi
      obtain ⟨w,hw⟩ := mem_iUnion.mp hi
      obtain ⟨n,hn⟩ := onto (i,w)
      exact ⟨n+1,by simpa only [f,hn] using Paper1.swapAlong_eq (uniq i w) hw⟩

/-- Every exhaustion stage has finite sections. Enumerate over both levels. -/
theorem IncreasingUnion.listed (h : IncreasingUnion E) : Nonempty (Listing E) := by
  obtain ⟨L,hf,_,ex⟩ := h
  choose H hH using hf
  refine listed_of_cover (fun t : ℕ × ℕ => {p | ((H t.1).stage t.2).r p.1 p.2})
    (fun t => ((H _).stage _).test.setOf) (fun t => ((H _).stage _).fin) ?_
  intro x y
  simp only [ex,hH,Prod.exists,mem_ofPred_eq]

theorem Geometry.listed (B : Geometry E) : Nonempty (Listing E) := by
  refine listed_of_cover (fun n => {p | p.2 ∈ B.W n p.1})
    (fun n => (B.borel n).setOf) B.finite ?_
  exact fun x y => ⟨fun e => (B.large _ _ e).exists,fun ⟨_,h⟩ => B.sub _ _ _ h⟩

end OccasionalBounds
