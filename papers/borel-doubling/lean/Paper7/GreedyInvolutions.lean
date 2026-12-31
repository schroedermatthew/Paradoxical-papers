import Paper7.GreedyEdges

/-! # Paper 7, §§4.2–4.3. The involutions of the edge colors -/

noncomputable section
open Function Set Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ gen Factor)
namespace Paper7.Arrows

variable {n : ℕ} {X : Type} [MeasurableSpace X] {u : Rule X n} {c : E X n → Palette n}

structure Painting (u : Rule X n) where
  col : E X n → Palette n
  borel : Measurable col
  proper : Proper u col

namespace Painting
variable (p : Painting u)
def Visible (i : Palette n) (x : X) (a : E X n) := p.col a = i ∧ ∃ b, site u b a = x

def flip (i : Palette n) (x : X) : X :=
  if h : ∃ a, p.Visible i x a then
    let a := h.choose
    if x = a.1 then (u a).1 else a.1
  else x

theorem sends {i x a} (h : p.Visible i x a) :
    p.flip i x = if x = a.1 then (u a).1 else a.1 := by
  have e : ∃ b, p.Visible i x b := ⟨a,h⟩
  obtain ⟨j,hj⟩ := e.choose_spec.2
  obtain ⟨k,hk⟩ := h.2
  have eq := p.proper _ _ j k (hj.trans hk.symm) (e.choose_spec.1.trans h.1.symm)
  rw [flip,dite_eq_left e]
  simp only [eq]

theorem swaps (a : E X n) (b : Bool) :
    p.flip (p.col a) (site u b a) = site u (!b) a := by
  rw [p.sends (a := a) ⟨rfl,b,rfl⟩]
  cases b
  · exact ite_eq_left rfl
  · change (if (u a).1 = a.1 then (u a).1 else a.1) = a.1
    split <;> simp_all

theorem cases_flip (i : Palette n) (x : X) :
    p.flip i x = x ∨ ∃ a b, p.col a = i ∧ site u b a = x ∧ site u (!b) a = p.flip i x := by
  by_cases h : ∃ a, p.Visible i x a
  · obtain ⟨a,rfl,b,rfl⟩ := h
    exact .inr ⟨a,b,rfl,rfl,(p.swaps a b).symm⟩
  exact .inl (by rw [flip,dite_eq_right h])

theorem involution (i : Palette n) : Involutive (p.flip i) := by
  intro x
  rcases p.cases_flip i x with h|⟨a,b,rfl,rfl,h⟩
  · rw [h,h]
  · rw [← h,p.swaps,Bool.not_not]

theorem measurable_flip [MeasurableEq X] (i : Palette n) : Measurable (p.flip i) := by
  let A (k) := {x | p.col (atSlot u k x) = i}
  have ma (k) : MeasurableSet (A k) :=
    (p.borel.comp (measurable_slot u k)) (measurableSet_singleton _)
  intro T ht
  have e : p.flip i ⁻¹' T = (T \ ⋃ k, A k) ∪
      ⋃ k, ⋃ b, A k ∩ {x | site u b (atSlot u k x) = x} ∩
        ((site u (!b) ∘ atSlot u k) ⁻¹' T) := by
    ext x
    by_cases h : x ∈ ⋃ k, A k
    · obtain ⟨k,hk⟩ := mem_iUnion.mp h
      obtain ⟨b,hb⟩ := slot_site u x k
      have eq (k b) (hc : x ∈ A k) (he : site u b (atSlot u k x) = x) :
          site u (!b) (atSlot u k x) = p.flip i x := by
        rw [← p.swaps,show p.col (atSlot u k x) = i from hc,he]
      constructor
      · intro a
        exact .inr (mem_iUnion₂.mpr ⟨k,b,⟨hk,hb⟩,by
          rw [mem_preimage,comp_apply,eq k b hk hb]; exact a⟩)
      · rintro (a|a)
        · exact (a.2 h).elim
        obtain ⟨j,r,⟨hj,hr⟩,hy⟩ := mem_iUnion₂.mp a
        rw [mem_preimage,← eq j r hj hr]
        exact hy
    · have no : ¬ ∃ a, p.Visible i x a := by
        rintro ⟨a,ha,b,rfl⟩
        obtain ⟨k,hk⟩ := at_site u a b
        apply h
        exact mem_iUnion.mpr ⟨k,show p.col (atSlot u k _) = i by rw [hk,ha]⟩
      rw [mem_preimage,flip,dite_eq_right no]
      refine ⟨fun a => .inl ⟨a,h⟩,?_⟩
      rintro (a|a)
      · exact a.1
      obtain ⟨k,b,⟨hk,_⟩,_⟩ := mem_iUnion₂.mp a
      exact (h (mem_iUnion.mpr ⟨k,hk⟩)).elim
  rw [e]
  exact (ht.diff (MeasurableSet.iUnion ma)).union (MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun b => ((ma k).inter (measurableSet_eq_fun
      ((measurable_site u b).comp (measurable_slot u k)) measurable_id)).inter
        (ht.preimage ((measurable_site u _).comp (measurable_slot u k))))

end Painting
end Paper7.Arrows
