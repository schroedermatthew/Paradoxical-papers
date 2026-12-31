import Paper5.GroveCore

/-! # Sliding a stop by reversing one edge -/

noncomputable section
namespace Paper5.Grove.Family
open Classical
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {x : X} {a b : V Γ L → Option (V Γ L)}
  {D E : V Γ L → Prop} {u v w p i j : V Γ L} {z : F.Stopped}
local notation "W" => V Γ L

theorem alternative (F : Family Γ X L) (hv : F.active x v) (i : W) :
    ∃ j, F.edge x v j ∧ j ≠ i := by
  obtain ⟨w,hw⟩ := hv
  obtain ⟨j,k,hj,hk,hn⟩ := F.enough (.inl hw)
  by_cases e : j = i
  · exact ⟨k,hk,e ▸ hn.symm⟩
  exact ⟨j,hj,e⟩

def Step (F : Family Γ X L) (x : X) (a : W → Option W) (v i : W) :=
  F.adj x v i ∧ a v ≠ some i

theorem Step.head (h : F.Step x a v i) (ha : ∀ v, F.ClosedAt x a v) : a i = some v :=
  by_contra fun e => h.2 (((ha v).2 i h.1).mpr e)

theorem Step.inject (ha : ∀ v, F.ClosedAt x a v) (h : F.Step x a v i) (h' : F.Step x a u i) :
    v = u := Option.some.inj ((h.head ha).symm.trans (h'.head ha))

def flipped (a : W → Option W) (v i w : W) :=
  if w = v then some i else if w = i then none else a w

theorem flip_closed (ha : ∀ v, F.ClosedAt x a v) (hv : a v = none)
    (hi : F.adj x v i) : ∀ w, F.ClosedAt x (flipped a v i) w := by
  have he : a i = some v := Step.head ⟨hi,by simp [hv]⟩ ha
  have hn := F.adj_ne hi
  have hm (w j : W) (hn : ¬ (w = v ∧ j = i)) (hn' : ¬(w = i ∧ j = v)) :
      flipped a v i w = some j ↔ a w = some j := by
    by_cases h : w = v
    · subst w
      simp [flipped,hv,show i ≠ j from fun e => hn ⟨rfl,e.symm⟩]
    by_cases h' : w = i
    · subst w
      simp [flipped,he,h,show v ≠ j from fun e => hn' ⟨rfl,e.symm⟩]
    simp [flipped,h,h']
  intro w
  constructor
  · intro j hj
    by_cases e : w = v
    · subst w
      simp [flipped] at hj
      exact hj ▸ hi
    by_cases e' : w = i
    · rw [flipped,ite_eq_right e,ite_eq_left e'] at hj
      contradiction
    exact (ha w).1 _ ((hm w j (fun h => e h.1) (fun h => e' h.1)).mp hj)
  · intro j hj
    by_cases h : w = v ∧ j = i
    · obtain ⟨rfl,rfl⟩ := h
      simp [flipped,hn.symm]
    by_cases h' : w = i ∧ j = v
    · obtain ⟨rfl,rfl⟩ := h'
      simp [flipped,hn.symm]
    rw [hm w j h h',ne_eq,hm _ _ (fun e => h' e.symm) (fun e => h e.symm)]
    exact (ha w).2 j hj

def slide (F : Family Γ X L) {z : F.Stopped}
    (hv : v ∈ F.stops z) (hi : F.adj z.val.1 v i) : F.Stopped :=
  ⟨(z.val.1,flipped z.val.2 v i),flip_closed z.property hv.2 hi⟩

theorem slide_stops (F : Family Γ X L) {z : F.Stopped}
    (hv : v ∈ F.stops z) (hi : F.adj z.val.1 v i) :
    F.stops (F.slide hv hi) = insert i (F.stops z \ {v}) := by
  have ha := F.adj_active (F.adj_symm hi)
  have hn := F.adj_ne hi
  ext w
  change (F.active z.val.1 w ∧ flipped z.val.2 v i w = none) ↔ _
  by_cases h : w = v
  · subst w; simp [flipped,hn]
  by_cases e : w = i
  · subst w; simp [flipped,h,ha]
  simp [flipped,h,e,stops]

end Paper5.Grove.Family
