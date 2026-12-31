import Paper5.GroveReplace

/-!
# A side branch above any discrepancy

The parent chain of a discrepancy never terminates. At least every
second ancestor has another child, since a positive parent direction
corresponds to a negative child direction at the next ancestor.
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {x : X} {a b : V Γ L → Option (V Γ L)}
  {D E : V Γ L → Prop} {u v w p i j : V Γ L} {z : F.Stopped}
local notation "W" => V Γ L
theorem Below.fork (ha : ∀ v, F.ClosedAt x a v) (hi : F.Step x a u i) (h : F.Below x a u v)
    (hn : ¬F.Below x a i v) (he : F.Below x a v w) (hu : u ≠ v) :
    ¬F.Below x a i w := by
  obtain ⟨j,hj,ht⟩ := h.first hu
  intro e
  exact hn ((e.unique ha (ht.join he) hi hj).symm ▸ ht)

namespace Lines

theorem fork_one (h : F.Lines x a D) (hv : D v) :
    ∃ u i, F.Step x a u i ∧ F.Below x a u v ∧ u ≠ v ∧ ¬F.Below x a i v := by
  obtain ⟨u,hi,hu⟩ := h.parent hv
  obtain ⟨j,hj,hne⟩ := F.alternative (h.live_of hu) v
  by_cases e : a u = some j
  · obtain ⟨w,hl,hw⟩ := h.parent hu
    obtain rfl := Option.some.inj ((hl.head h.valid).symm.trans e)
    obtain ⟨q,hq',hq⟩ := F.pos_child x a (h.live_of hw)
    have hn : q ≠ u := fun h => F.asymm hj (h ▸ hq')
    have hp : F.Below x a _ v := .step hi (.step hl .self)
    refine ⟨_,q,hq,hp,?_,fun t => hn (t.unique h.valid (.step hi .self) hq hl)⟩
    intro ee
    apply Below.cycle h.valid hl
    have ht : F.Below x a u v := .step hi .self
    exact Eq.mp (congrArg (F.Below x a u) ee.symm) ht
  · have ht : F.Step x a u j := ⟨.inl hj,e⟩
    exact ⟨u,_,ht,.step hi .self,F.adj_ne hi.1,
      fun t => hne (t.unique h.valid .self ht hi)⟩

theorem fork_all (h : F.Lines x a D) (hv : D v) (K : Finset W) :
    ∃ u i, F.Step x a u i ∧ F.Below x a u v ∧ u ≠ v ∧ ¬F.Below x a i v ∧
      ∀ t ∈ K, t ≠ u ∧ ¬F.Below x a i t := by
  induction K using Finset.induction_on generalizing v with
  | empty =>
    obtain ⟨u,i,hi,hu,hn,ht⟩ := h.fork_one hv
    exact ⟨u,i,hi,hu,hn,ht,by simp⟩
  | @insert w K _ ih =>
    obtain ⟨u,i,hi,hu,hen,ht,hK⟩ := ih hv
    by_cases e : w = u ∨ F.Below x a i w
    · have hw : F.Below x a u w := e.elim (fun e => e.symm ▸ Below.self)
        (fun e => (Below.step hi Below.self).join e)
      obtain ⟨t,j,hj,ha,han,he,hK'⟩ := ih (h.ancestor hu hv)
      refine ⟨t,j,hj,ha.join hu,fun e => han (ha.antisymm h.valid (e.symm ▸ hu)),
        ha.fork h.valid hj he hu han,fun s hs => ?_⟩
      rcases Finset.mem_insert.mp hs with rfl|hs
      · exact ⟨fun e => han (ha.antisymm h.valid (e ▸ hw)),ha.fork h.valid hj he hw han⟩
      · exact hK' _ hs
    · refine ⟨u,i,hi,hu,hen,ht,fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact ⟨fun eq => e (.inl eq),fun hh => e (.inr hh)⟩
      · exact hK _ ht

theorem clear_one (h : F.Lines x a D) (hv : D v) (K : Finset W) :
    ∃ u E, ∃ e : F.Lines x a E, D u ∧ E u ∧ ¬E v ∧
      (∀ t, ¬F.Below x a u t → e.turn t = h.turn t) ∧
      ∀ t ∈ K, E t → D t := by
  obtain ⟨u,i,hi,hu,hen,ht,hK⟩ := h.fork_all hv K
  have hd := h.ancestor hu hv
  have hr := (trunk_branch h.valid (F.adj_active (F.adj_symm hi.1))).past h.valid hi
  refine ⟨u,_,h.graft hd hr,hd,(splice_in .self).mpr hr.root,?_,
    fun _ ht => h.graft_out hd hr ht,fun t hk e => ?_⟩
  · exact fun e => ht ((((splice_in hu).mp e).resolve_left hen.symm).live
      (F.adj_active (F.adj_symm hi.1))).2
  by_cases he : F.Below x a u t
  · obtain ⟨hne,hne'⟩ := hK t hk
    exact (hne' ((((splice_in he).mp e).resolve_left hne).live
      (F.adj_active (F.adj_symm hi.1))).2).elim
  exact (splice_out he).mp e

end Lines
end Paper5.Grove.Family
