import Paper5.GroveCompare

/-! # The orbit sum depends only on the stop and base point -/

noncomputable section
namespace Paper5.Grove.Family
open Classical
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {x : X} {a b : V Γ L → Option (V Γ L)}
  {D E : V Γ L → Prop} {u v p q i j : V Γ L} {z w : F.Stopped}
local notation "W" => V Γ L

theorem none_iff (hx : z.val.1 = w.val.1) (hs : F.stops z = F.stops w)
    (v : W) : z.val.2 v = none ↔ w.val.2 v = none := by
  by_cases ha : F.active z.val.1 v
  · have h := Set.ext_iff.mp hs v
    simp only [stops,Set.mem_ofPred_eq,←hx,ha,true_and] at h
    exact h
  have e (t : F.Stopped) (he : z.val.1 = t.val.1) : t.val.2 v = none := by
    by_contra hn
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hn
    rw [he] at ha
    exact ha (F.adj_active ((t.property v).1 _ hi))
  exact iff_of_true (e z rfl) (e w hx)

open Paper5.Fixed
namespace PathDefect
variable [ContinuousConstSMul Γ X] [CompactSpace X] [TotallySeparatedSpace X]
  {c : C(X,ℤ)} (B : F.PathDefect c)
variable [Fintype L]

theorem alt_eq (hz : F.stops z = {p}) (h : F.Lines z.val.1 z.val.2 D) :
    total Γ B.f (alt z h) = total Γ B.f z := by
  obtain ⟨K,hK⟩ := F.controls (B.coef p)
  suffices ∀ (T : Finset W) (E : W → Prop) (e : F.Lines z.val.1 z.val.2 E),
      (∀ v ∈ K, E v → v ∈ T) → total Γ B.f (alt z e) = total Γ B.f z from this K D h fun _ hv _ => hv
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro E e he
    rw [←B.coef_eq ((alt_stops e).trans hz).subset,←B.coef_eq hz.subset]
    exact hK _ _ rfl fun v hv => e.same fun ht => Finset.notMem_empty _ (he v hv ht)
  | @insert v T hv ih =>
    intro E e he
    by_cases h' : E v
    · obtain ⟨u,R,r,hu,hu',hn,eq,hr⟩ := e.clear_one h' K
      refine (B.cone_eq hz e r hu hu' eq).trans (ih R r fun t ht hm => ?_)
      exact (Finset.mem_insert.mp (he t ht (hr t ht hm))).resolve_left (fun h => hn (h ▸ hm))
    · refine ih E e fun t ht hm => ?_
      exact (Finset.mem_insert.mp (he t ht hm)).resolve_left (fun h => h' (h ▸ hm))

theorem independent (hx : z.val.1 = w.val.1) (hz : F.stops z = {p}) (hw : F.stops w = {p}) :
    total Γ B.f z = total Γ B.f w := by
  have hb : ∀ v, F.ClosedAt z.val.1 w.val.2 v := by rw [hx];exact w.property
  have h := lines_of z.property hb (none_iff hx (hz.trans hw.symm))
  have he : alt z h = w := Subtype.ext (Prod.ext hx (h.restore hb))
  exact (B.alt_eq hz h).symm.trans (congrArg (total Γ B.f) he)

end PathDefect
end Paper5.Grove.Family
