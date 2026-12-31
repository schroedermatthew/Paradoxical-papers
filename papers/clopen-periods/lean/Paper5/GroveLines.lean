import Paper5.GroveSlide

/-!
# Comparing orientations with the same stops

View the first orientation as the parent direction. Vertices on which
the second disagrees form disjoint lines. A line follows a single child
and always continues through the parent. Conversely these lines uniquely
specify the second orientation.
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {x : X} {a b : V Γ L → Option (V Γ L)}
  {D E : V Γ L → Prop} {u v w p i j : V Γ L} {z : F.Stopped}
local notation "W" => V Γ L
structure Lines (F : Family Γ X L) (x : X) (a : W → Option W) (D : W → Prop) : Prop where
  valid : ∀ v, F.ClosedAt x a v
  up : ∀ v i, F.Step x a v i → D i → D v
  down : ∀ v, D v → ∃! i, F.Step x a v i ∧ D i
  live : ∀ v, D v → a v ≠ none

theorem diff_child (ha : ∀ v, F.ClosedAt x a v) (hb : ∀ v, F.ClosedAt x b v) (h : F.Step x a v i) :
    b i ≠ a i ↔ b v = some i := by
  rw [h.head ha]
  exact ((hb v).2 _ h.1).symm

theorem lines_of (ha : ∀ v, F.ClosedAt x a v) (hb : ∀ v, F.ClosedAt x b v)
    (e : ∀ v, a v = none ↔ b v = none) : F.Lines x a (fun v => b v ≠ a v) := by
  refine ⟨ha,fun v i h hi => ?_,fun v hv => ?_,fun v hv he => hv (((e v).mp he).trans he.symm)⟩
  · have h' := (diff_child ha hb h).mp hi
    exact fun e => h.2 (e.symm.trans h')
  · obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp (show b v ≠ none from
      fun he => hv (he.trans ((e v).mpr he).symm))
    have h : F.Step x a v i := ⟨(hb v).1 _ hi,fun he => hv (hi.trans he.symm)⟩
    exact ⟨i,⟨h,(diff_child ha hb h).mpr hi⟩,fun j hj =>
      Option.some.inj (((diff_child ha hb hj.1).mp hj.2).symm.trans hi)⟩

namespace Lines

def turn (h : F.Lines x a D) (v : W) :=
  if e : D v then some ((h.down v e).exists.choose) else a v

theorem same (h : F.Lines x a D) (e : ¬D v) : h.turn v = a v := dite_eq_right e

theorem turn_spec (h : F.Lines x a D) (e : D v) :
    h.turn v = some i ↔ F.Step x a v i ∧ D i := by
  rw [turn,dite_eq_left e,Option.some.injEq]
  exact ⟨fun hi => hi ▸ (h.down v e).exists.choose_spec,
    fun hi => (h.down v e).unique (h.down v e).exists.choose_spec hi⟩

theorem none (h : F.Lines x a D) (v : W) : h.turn v = none ↔ a v = none := by
  by_cases e : D v
  · rw [turn,dite_eq_left e]
    exact iff_of_false (by simp) (h.live _ e)
  rw [h.same e]

theorem turn_down (h : F.Lines x a D) (hi : F.Step x a v i) :
    h.turn v = some i ↔ D i := by
  by_cases e : D v
  · rw [h.turn_spec e]
    simp [hi]
  exact iff_of_false (by rw [h.same e];exact hi.2) (fun he => e (h.up _ _ hi he))

theorem turn_up (h : F.Lines x a D) (hi : a v = some i) : h.turn v = some i ↔ ¬D v := by
  by_cases e : D v
  · rw [h.turn_spec e]
    exact iff_of_false (fun he => he.1.2 hi) (fun hn => hn e)
  exact iff_of_true ((h.same e).trans hi) e

theorem closed (h : F.Lines x a D) (v : W) : F.ClosedAt x h.turn v := by
  constructor
  · intro i hi
    by_cases e : D v
    · exact ((h.turn_spec e).mp hi).1.1
    rw [h.same e] at hi
    exact (h.valid _).1 _ hi
  intro i hi
  by_cases he : a v = some i
  · have h' : F.Step x a i v :=
      ⟨F.adj_symm hi,((h.valid v).2 i hi).mp he⟩
    rw [h.turn_up he,ne_eq,h.turn_down h']
  have h' : F.Step x a v i := ⟨hi,he⟩
  rw [h.turn_down h',ne_eq,h.turn_up (h'.head h.valid),not_not]

theorem restore (h : F.Lines x a (fun v => b v ≠ a v)) (hb : ∀ v, F.ClosedAt x b v) :
    h.turn = b := by
  funext v
  by_cases e : b v ≠ a v
  · obtain ⟨i,hi⟩ := (h.down v e).exists
    exact ((h.turn_spec e).mpr hi).trans ((diff_child h.valid hb hi.1).mp hi.2).symm
  exact (h.same e).trans (not_not.mp e).symm

theorem local_eq (h : F.Lines x a D) (g : F.Lines x a E)
    (he : D v ↔ E v) (hc : ∀ i, F.Step x a v i → (D i ↔ E i)) :
    h.turn v = g.turn v := by
  by_cases e : D v
  · obtain ⟨i,hi⟩ := (h.down v e).exists
    exact ((h.turn_spec e).mpr hi).trans
      ((g.turn_spec (he.mp e)).mpr ⟨hi.1,(hc _ hi.1).mp hi.2⟩).symm
  exact (h.same e).trans (g.same (mt he.mpr e)).symm

theorem parent (h : F.Lines x a D) (e : D v) :
    ∃ u, F.Step x a u v ∧ D u := by
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp (h.live v e)
  have hj := (h.valid v).1 _ hi
  have h' : F.Step x a i v :=
    ⟨F.adj_symm hj,((h.valid v).2 i hj).mp hi⟩
  exact ⟨_,h',h.up _ _ h' e⟩

end Lines
end Paper5.Grove.Family
