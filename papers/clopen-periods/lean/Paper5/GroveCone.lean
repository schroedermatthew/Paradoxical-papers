import Paper5.GroveLines

/-! # Descendant cones in a reference orientation -/

noncomputable section
namespace Paper5.Grove.Family
open Classical
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {x : X} {a b : V Γ L → Option (V Γ L)}
  {D E : V Γ L → Prop} {u v w p i j : V Γ L} {z : F.Stopped}
local notation "W" => V Γ L
inductive Below (F : Family Γ X L) (x : X) (a : W → Option W) (u : W) : W → Prop
  | self : Below F x a u u
  | step {v : W} {i : W} : F.Step x a v i → Below F x a u v → Below F x a u i

namespace Below
theorem chain (ha : ∀ v, F.ClosedAt x a v) (h : F.Below x a u v) :
    ∃ T : Finset W, u ∈ T ∧ v ∈ T ∧
      (∀ w ∈ T, w ≠ v → ∃ i, F.Step x a w i ∧ i ∈ T) ∧
      (∀ w ∈ T, w ≠ u → ∃ i, a w = some i ∧ i ∈ T) := by
  induction h with
  | self => exact ⟨{u},by simp⟩
  | @step v i e h ih =>
    obtain ⟨T,hu,hv,ho,hi⟩ := ih
    refine ⟨insert i T,Finset.mem_insert_of_mem hu,Finset.mem_insert_self _ _,
      fun w hw hn => ?_,fun w hw hn => ?_⟩
    · by_cases h : w = v
      · subst w
        exact ⟨i,e,by simp⟩
      obtain ⟨j,hj,m⟩ := ho w ((Finset.mem_insert.mp hw).resolve_left hn) h
      exact ⟨j,hj,Finset.mem_insert_of_mem m⟩
    · rcases Finset.mem_insert.mp hw with rfl|hm
      · exact ⟨v,e.head ha,Finset.mem_insert_of_mem hv⟩
      obtain ⟨j,hj,m⟩ := hi w hm hn
      exact ⟨j,hj,Finset.mem_insert_of_mem m⟩

theorem cycle (ha : ∀ v, F.ClosedAt x a v) (e : F.Step x a v i)
    (h : F.Below x a i v) : False := by
  obtain ⟨T,hu,hv,ho,hi⟩ := h.chain ha
  obtain ⟨w,hw,_,h⟩ := F.leaf_away x T v ⟨_,hu,(F.adj_ne e.1).symm⟩
  obtain ⟨j,hj,mj⟩ : ∃ j, F.Step x a w j ∧ j ∈ T := by
    by_cases eq : w = v
    · subst w; exact ⟨_,e,hu⟩
    exact ho w hw eq
  obtain ⟨l,hl,ml⟩ : ∃ l, a w = some l ∧ l ∈ T := by
    by_cases eq : w = i
    · subst w;exact ⟨_,e.head ha,hv⟩
    exact hi w hw eq
  exact hj.2 ((h _ _ ml mj ((ha _).1 _ hl) hj.1) ▸ hl)

theorem join (h : F.Below x a u v) (e : F.Below x a v w) : F.Below x a u w := by
  induction e with
  | self => exact h
  | step h _ ih => exact .step h ih

theorem compare (ha : ∀ v, F.ClosedAt x a v) (h : F.Below x a u w) (e : F.Below x a v w) :
    F.Below x a u v ∨ F.Below x a v u := by
  induction h with
  | self => exact .inr e
  | @step p i hp h ih =>
    cases e with
    | self => exact .inl (.step hp h)
    | step hv e =>
      obtain rfl := hp.inject ha hv
      exact ih e

theorem back (ha : ∀ v, F.ClosedAt x a v) (h : F.Below x a u i) (e : F.Step x a v i) :
    u = i ∨ F.Below x a u v := by
  cases h with
  | self => exact .inl rfl
  | step hj h =>
    obtain rfl := e.inject ha hj
    exact .inr h

theorem unique (ha : ∀ v, F.ClosedAt x a v) (h : F.Below x a i w)
    (e : F.Below x a j w) (hi : F.Step x a u i) (hj : F.Step x a u j) : i = j := by
  rcases h.compare ha e with he|he
  · exact (he.back ha hj).resolve_right (cycle ha hi)
  · exact ((he.back ha hi).resolve_right (cycle ha hj)).symm

theorem first (h : F.Below x a u v) (hn : u ≠ v) :
    ∃ i, F.Step x a u i ∧ F.Below x a i v := by
  induction h with
  | self => contradiction
  | @step w i e h ih =>
    by_cases he : u = w
    · subst w; exact ⟨i,e,.self⟩
    obtain ⟨j,hj,he⟩ := ih he
    exact ⟨j,hj,.step e he⟩

theorem antisymm (ha : ∀ v, F.ClosedAt x a v) (h : F.Below x a u v) (e : F.Below x a v u) : u = v := by
  by_contra hn
  obtain ⟨i,hi,he⟩ := h.first hn
  exact (he.join e).cycle ha hi

theorem interval (ha : ∀ v, F.ClosedAt x a v) (h : F.Below x a u w) :
    {v | F.Below x a u v ∧ F.Below x a v w}.Finite := by
  induction h with
  | self =>
    apply (Set.finite_singleton u).subset
    exact fun v hv => hv.2.antisymm ha hv.1
  | @step w i e h ih =>
    apply (ih.insert i).subset
    intro v hv
    exact (hv.2.back ha e).imp id (fun e => ⟨hv.1,e⟩)

end Below

theorem Lines.ancestor (h : F.Lines x a D) (e : F.Below x a u v) (hv : D v) : D u := by
  induction e with
  | self => exact hv
  | step hi _ ih => exact ih (h.up _ _ hi hv)

theorem Lines.compare (h : F.Lines x a D) (hu : F.Below x a u v) (hw : F.Below x a u w)
    (hv : D v) (he : D w) : F.Below x a v w ∨ F.Below x a w v := by
  induction hu with
  | self => exact .inl hw
  | @step t i hi ht ih =>
    have hb := h.up _ _ hi hv
    rcases ih hb with e|e
    · by_cases et : t = w
      · subst w; exact .inr (.step hi .self)
      obtain ⟨j,hj,he'⟩ := e.first et
      obtain rfl := (h.down _ hb).unique (show F.Step x a t j ∧ _ from ⟨hj,h.ancestor he' he⟩)
        (show F.Step x a t i ∧ _ from ⟨hi,hv⟩)
      exact .inl he'
    · exact .inr (.step hi e)

end Paper5.Grove.Family
