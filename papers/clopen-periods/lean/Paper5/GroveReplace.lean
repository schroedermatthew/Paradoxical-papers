import Paper5.GroveRay

/-! # Replacing the tail of a disagreement line -/

noncomputable section
namespace Paper5.Grove.Family
open Classical
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {x : X} {a b : V Γ L → Option (V Γ L)}
  {D E : V Γ L → Prop} {u v w p i j : V Γ L} {z : F.Stopped}
local notation "W" => V Γ L
namespace Lines

theorem live_of (h : F.Lines x a D) (hu : D u) : F.active x u := by
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp (h.live u hu)
  exact F.adj_active ((h.valid u).1 _ hi)

def splice (F : Family Γ X L) (x : X) (a : W → Option W) (u : W) (D R : W → Prop) (v : W) :=
  if F.Below x a u v then R v else D v

variable {R : V Γ L → Prop}

theorem splice_in (e : F.Below x a u v) : splice F x a u D R v ↔ R v := by simp [splice,e]

theorem splice_out (e : ¬F.Below x a u v) : splice F x a u D R v ↔ D v := by simp [splice,e]

theorem splice_next (hu : D u) (hr : F.Ray x a u R) (ha : ∀ v, F.ClosedAt x a v)
    (e : ¬ F.Below x a u v) (i) (hi : F.Step x a v i) :
    splice F x a u D R i ↔ D i := by
  by_cases he : u = i
  · rw [←he,splice_in Below.self]; exact iff_of_true hr.root hu
  exact splice_out (fun h => he ((h.back ha hi).resolve_right e))

theorem graft (h : F.Lines x a D) (hu : D u) (hr : F.Ray x a u R) :
    F.Lines x a (splice F x a u D R) := by
  refine ⟨h.valid,fun v i hi hc => ?_,fun v hv => ?_,fun v hv => ?_⟩
  · by_cases e : F.Below x a u v
    · have ht := (splice_in (.step hi e)).mp hc
      exact (splice_in e).mpr (hr.up v i hi ht (fun eq =>
        (show F.Below x a i v by rwa [eq]).cycle h.valid hi))
    exact (splice_out e).mpr (h.up v i hi ((splice_next hu hr h.valid e i hi).mp hc))
  · by_cases e : F.Below x a u v
    · obtain ⟨i,⟨hi,he⟩,hn⟩ := hr.down v ((splice_in e).mp hv)
      exact ⟨i,⟨hi,(splice_in (.step hi e)).mpr he⟩,fun j hj =>
        hn j ⟨hj.1,(splice_in (.step hj.1 e)).mp hj.2⟩⟩
    obtain ⟨i,⟨hi,he⟩,hn⟩ := h.down v ((splice_out e).mp hv)
    exact ⟨i,⟨hi,(splice_next hu hr h.valid e i hi).mpr he⟩,fun j hj =>
      hn j ⟨hj.1,(splice_next hu hr h.valid e j hj.1).mp hj.2⟩⟩
  · by_cases e : F.Below x a u v
    · cases e with
      | self => exact h.live _ hu
      | step hi _ => rw [hi.head h.valid];simp
    exact h.live _ ((splice_out e).mp hv)

theorem graft_out (h : F.Lines x a D) (hu : D u) (hr : F.Ray x a u R)
    (e : ¬ F.Below x a u v) : (h.graft hu hr).turn v = h.turn v :=
  (h.graft hu hr).local_eq h (splice_out e) (splice_next hu hr h.valid e)

theorem below_one (h : F.Lines x a D) (hu : D u) (w : W) :
    ∃ v, F.Below x a u v ∧ D v ∧ ¬ F.Below x a v w := by
  have aux (v) (hv : F.Below x a u v) (he : D v) :
      ∃ z, F.Below x a u z ∧ D z ∧ ¬ F.Below x a z v := by
    obtain ⟨i,⟨hi,hd⟩,_⟩ := h.down _ he
    exact ⟨_,.step hi hv,hd,Below.cycle h.valid hi⟩
  by_cases hw : F.Below x a u w
  · induction hw with
    | self => exact aux _ .self hu
    | @step w i hi _ ih =>
      obtain ⟨v,hv,he,hn⟩ := ih
      by_cases eq : v = i
      · subst v; exact aux _ hv he
      exact ⟨_,hv,he,fun e => eq ((e.back h.valid hi).resolve_right hn)⟩
  · exact ⟨u,.self,hu,hw⟩

theorem below_all (h : F.Lines x a D) (hu : D u) (K : Finset W) :
    ∃ v, F.Below x a u v ∧ D v ∧ ∀ w ∈ K, ¬F.Below x a v w := by
  induction K using Finset.induction_on with
  | empty => exact ⟨u,.self,hu,by simp⟩
  | @insert w K _ ih =>
    obtain ⟨v,hv,he,hn⟩ := ih
    obtain ⟨t,ht,ht',ht''⟩ := h.below_one he w
    refine ⟨t,hv.join ht,ht',fun s hs => ?_⟩
    rcases Finset.mem_insert.mp hs with rfl|hs
    · exact ht''
    · exact fun e => hn _ hs (ht.join e)

/-- Preserve the original tests while hiding the line in its cone
from a bounded number of distant tests. -/
theorem perturb (h : F.Lines x a D) (hu : D u) (K : Finset W) (N : ℕ) :
    ∃ J : Finset W, ∀ L : Finset W, L.card ≤ N → Disjoint J L →
      ∃ E, ∃ e : F.Lines x a E, (∀ v ∈ K, e.turn v = h.turn v) ∧
        (∀ v, ¬ F.Below x a u v → e.turn v = h.turn v) ∧
        ∀ v ∈ L, F.Below x a u v → e.turn v = a v := by
  obtain ⟨t,ht,he,hn⟩ := h.below_all hu K
  obtain ⟨J,hw⟩ := avoid h.valid (h.live_of he) N
  refine ⟨(ht.interval h.valid).toFinset ∪ J,fun L hl hd => ?_⟩
  obtain ⟨r,hr,hL⟩ := hw L hl (Finset.disjoint_union_left.mp hd).2
  refine ⟨_,h.graft he hr,fun v e => h.graft_out he hr (hn v e),
    fun v e => h.graft_out he hr (fun h => e (ht.join h)),fun v hv ev => ?_⟩
  apply same
  by_cases e : F.Below x a t v
  · exact mt (splice_in e).mp (hL v hv)
  intro ee
  have h' := (h.compare ev ht ((splice_out e).mp ee) he).resolve_right e
  exact Finset.disjoint_left.mp hd (Finset.mem_union_left _
    ((ht.interval h.valid).mem_toFinset.mpr ⟨ev,h'⟩)) hv

end Lines
end Paper5.Grove.Family
