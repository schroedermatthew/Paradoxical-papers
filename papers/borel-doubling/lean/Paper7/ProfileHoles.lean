import Paper7.RecordArrayJoint
import Paper7.BarrierVolume

/-!
# Paper 7, §13.2. Arbitrarily large holes in the same orbit

Apply the profile a(j) = j to the given base point. A single walk provides
the centers for every radius, even when the complete section has full
exponential growth from that same base point.
-/

open Paper7.Growth

namespace Paper7.Barrier

variable {C Y : Type} {s : C → Y → Y} {A : Set Y} {B : ℕ} {x : Y}

/-- All radii can be realized along one walk from the specified root. -/
theorem ProfilesAt.escaping (hc : Complete s A) (h : ProfilesAt s hc.dist B x) :
    ∃ y : ℕ → Y, y 0 = x ∧ (∀ j, ∃ i, s i (y j) = y (j+1)) ∧
      ∀ r, r + 1 ≤ hc.dist (y r) ∧ hc.dist (y r) ≤ r + B ∧
        ∀ v : List C, v.length ≤ r → v.foldr s (y r) ∉ A := by
  have hp : Profile (fun j => j) := ⟨rfl,fun j => ⟨le_rfl,Nat.le_succ_of_le (Nat.le_succ j)⟩⟩
  obtain ⟨y,hy,step,bounds⟩ := h _ hp
  refine ⟨y,hy,step,fun r => ⟨(bounds r).1,(bounds r).2,?_⟩⟩
  intro v hv hit
  exact (Nat.not_succ_le_self r) ((bounds r).1.trans ((hc.minimal _ v hit).trans hv))

/-- The center of an empty radius-r ball is reached by a word of length r. -/
theorem ProfilesAt.holes (hc : Complete s A) (h : ProfilesAt s hc.dist B x) (r : ℕ) :
    ∃ w : List C, w.length = r ∧
      ∀ v : List C, v.length ≤ r → v.foldr s (w.foldr s x) ∉ A := by
  obtain ⟨y,hy,step,avoid⟩ := h.escaping hc
  obtain ⟨w,hw,he⟩ := word_to step r
  rw [hy] at he
  exact ⟨w,hw,by rw [he]; exact (avoid r).2.2⟩

variable [Fintype C]

/-- Read a word of bounded length from membership in a finite ball. -/
theorem word_in_ball {r : ℕ} {y : Y} (hy : y ∈ reach s {x} r) :
    ∃ v : List C, v.length ≤ r ∧ v.foldr s x = y := by
  classical
  induction r generalizing y with
  | zero => exact ⟨[],le_rfl,by simpa [reach] using (Finset.mem_singleton.mp hy).symm⟩
  | succ r ih =>
    rw [reach] at hy
    rcases Finset.mem_union.mp hy with h|h
    · obtain ⟨v,hv,e⟩ := ih h
      exact ⟨v,hv.trans (Nat.le_succ _),e⟩
    · obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨v,hv,e⟩ := ih hz
      exact ⟨c::v,Nat.succ_le_succ hv,by rw [List.foldr_cons,e]⟩

/-- In the notation of the growth estimates, a center in the radius-r
ball has its own radius-r ball disjoint from the complete section. -/
theorem ProfilesAt.holes_reach (hc : Complete s A) (h : ProfilesAt s hc.dist B x) (r : ℕ) :
    ∃ z ∈ reach s {x} r, Disjoint (↑(reach s {z} r) : Set Y) A := by
  obtain ⟨w,hw,avoid⟩ := h.holes hc r
  refine ⟨w.foldr s x,reachable s (Finset.mem_singleton_self _) w hw.le,?_⟩
  apply Set.disjoint_left.mpr
  intro y hy
  obtain ⟨v,hv,he⟩ := word_in_ball (show y ∈ reach s {w.foldr s x} r from hy)
  rw [← he]
  exact avoid v hv

end Paper7.Barrier

namespace Paper7.TreeGame

open Paper7.Barrier

/-- On the rooted space the same assertion says that the local section
count at the selected center is zero, with no change of base orbit. -/
theorem empty_section_count {n B : ℕ} {x : X n} {A : Set (X n)}
    (hc : Barrier.Complete turn A) (h : ProfilesAt turn hc.dist B x) (r : ℕ) :
    ∃ z ∈ orbit x r, counts A z r = 0 := by
  classical
  obtain ⟨z,hz,dis⟩ := h.holes_reach hc r
  have e : (orbit z r).filter (· ∈ A) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hy
    exact Set.disjoint_left.mp dis h₁ h₂
  exact ⟨z,hz,by simp [counts,e]⟩

end Paper7.TreeGame
