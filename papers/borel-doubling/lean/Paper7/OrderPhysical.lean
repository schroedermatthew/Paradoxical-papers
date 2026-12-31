import Paper7.OrderRemainder

/-!
# Paper 7, §9.2. The adjusted finite cells in the physical forest

A move label can be available without being chosen by the child. When
transferring the connectivity proof to the actual forest, stop at the first
invalid child step. On every word in the available pool the resulting map
agrees with ordinary evaluation. This also handles graph symmetries.
-/

noncomputable section
open Classical

namespace Paper7.Ordering
open Cells

variable {I X : Type*} [MeasurableSpace X]

namespace Emission

variable {g : I → X ≃ X} (E : Emission g)

/-- The physical adjusted cell. Empty indices are harmless. -/
def points (x : X) := (E.cell x).image (read g x)

theorem mem_points (x y : X) : y ∈ E.points x ↔ E.top y = x := by
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    exact (E.unique x w hw).1
  · rintro rfl
    exact Finset.mem_image.mpr ⟨_,E.here y,E.returns y⟩

theorem points_card (x : X) : (E.points x).card = (E.cell x).card := by
  apply Finset.card_image_of_injOn
  intro u hu v hv e
  have w := congrArg E.word e
  rwa [(E.unique _ _ hu).2,(E.unique _ _ hv).2] at w

end Emission

namespace Forest

variable [Fintype I] (F : Forest I X) {k : ℕ}

def Edge (u v : X) : Prop := F.up u = v

def follow : X → List I → X
  | x, [] => x
  | x, i :: w => if i ∈ F.children x then follow ((F.g i).symm x) w else x

theorem follow_valid (D : Rule I) (x) (w) (hw : w ∈ F.raw D x) :
    F.follow x w = read F.g x w := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [F.raw_eq D,cons_collect] at hw
    rw [follow,ite_eq_left hw.1,read]
    exact ih _ (D.sub _ hw.2)

theorem follow_child (x) (u : List I) (i) :
    Steps F.Edge 1 (F.follow x u) (F.follow x (u ++ [i])) := by
  induction u generalizing x with
  | nil =>
    simp only [List.nil_append,follow]
    split
    · rename_i h
      exact (Steps.edge (R := F.Edge) (F.parent_child h)).rev
    · exact (Steps.stay _).weaken (by decide)
  | cons j u ih =>
    rw [List.cons_append,follow,follow]
    split
    · exact ih _
    · exact (Steps.stay _).weaken (by decide)

theorem follow_steps (x) {u v : List I} {n} (h : Steps Child n u v) :
    Steps F.Edge n (F.follow x u) (F.follow x v) := by
  induction h with
  | stay _ => exact .stay _
  | edge e =>
    obtain ⟨i,rfl⟩ := e
    exact F.follow_child x _ _
  | rev _ ih => exact ih.rev
  | join _ _ h a b => exact a.join b h

theorem raw_length (hk : 2 ≤ k) (x) (w) (hw : w ∈ F.raw (alternates I k hk) x) :
    w.length ≤ 4*k := by
  rw [F.raw_eq] at hw
  cases w with
  | nil => simp
  | cons i w =>
    have hi : Good k ((alternates I k hk).send (F.raw (alternates I k hk) ((F.g i).symm x))) :=
      F.invariant (alternates I k hk) ((F.g i).symm x)
    exact length_limit hi (cons_collect.mp hw).2

/-- The adjusted cells partition the physical space, are connected in the
square of the chosen forest, have cardinality divisible by k, and lie within
4k steps below their index. Their index function is Borel. -/
theorem adjusted (hk : 2 ≤ k) :
    ∃ (B : X → Finset X) (index : X → X), Measurable index ∧
      (∀ x y, y ∈ B x ↔ index y = x) ∧
      ∀ x, k ∣ (B x).card ∧ Connected F.Edge (B x) ∧
        ∀ y ∈ B x, ∃ n ≤ 4*k, F.up^[n] y = x := by
  let D := alternates I k hk
  let E := F.emission D
  refine ⟨E.points,E.top,E.tops,E.mem_points,fun x => ?_⟩
  refine ⟨?_,?_,?_⟩
  · rw [E.points_card]
    exact done_dvd hk (F.raw D x)
  · have hc : Connected Child (E.cell x) := by
      let C := F.children x
      let A := fun i => D.send (F.raw D ((F.g i).symm x))
      have good (i) (_ : i ∈ C) : Good k (A i) := F.invariant D _
      change Connected Child (done k (F.raw D x))
      rw [F.raw_eq]
      change Connected Child (done k (collect C A))
      apply Gaps.connected
      unfold done give
      split
      · rename_i h
        exact delete_gaps h.choose_spec (Nat.mod_lt _ (by omega)) (collect_gaps good)
          (collect_solid good)
      · simp [Gaps]
    have he (w) (hw : w ∈ E.cell x) : F.follow x w = read F.g x w :=
      F.follow_valid D _ _ (Finset.mem_sdiff.mp hw).1
    intro P hp a ha b hb pa
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    refine hc (fun w => P (read F.g x w)) ?_ u hu v hv pa
    intro p h₁ q h₂ h
    have j := F.follow_steps x h
    rw [he _ h₁,he _ h₂] at j
    exact hp _ (Finset.mem_image_of_mem _ h₁) _ (Finset.mem_image_of_mem _ h₂) j
  · intro y hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    have hw' : w ∈ F.raw D x := (Finset.mem_sdiff.mp hw).1
    exact ⟨w.length,F.raw_length hk _ _ hw',(F.path D w x hw').1⟩

end Forest
end Paper7.Ordering
