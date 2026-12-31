import Paper7.OrderInflate

/-!
# Paper 7, §10.1. The direct 2r+1 bound

Each even site leads into another even site, whose first point is the site.
An odd site ends at the site itself. A join therefore incurs at most one
extra step beyond the two site transitions.
-/

noncomputable section
open Classical Function Set
namespace Paper7.Ordering
open Pairing Cells Auto Auto.RayMap

variable {X I : Type} [MeasurableSpace X] {R : X → X → Prop} {r : ℕ}

namespace Sites
variable [Fintype I] (A : Sites I X R r) (hs : ∀ x, ¬ A.tall x)

variable (q : A.SiteRays)

theorem vertex_zero (u) : A.vertex hs u 0 = u.val := by
  obtain ⟨l,hl⟩ := List.head?_eq_some_iff.mp (A.spec hs u.val).2.start
  rw [vertex,hl]
  rfl

theorem vertex_last (u) : Steps R 1 (A.vertex hs u (A.len hs u - 1)) u.val := by
  have hl := A.len_pos hs u
  have he : A.len hs u - 1 < A.len hs u := by omega
  have hm : (A.line hs u.val).getD (A.len hs u-1) [] ∈ (A.line hs u.val).getLast? := by
    unfold len at he ⊢
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem he,List.getD_eq_getElem _ _ he]
    rfl
  exact read_steps A.g A.short ((A.spec hs u.val).2.finish _ hm) u.val

theorem vertex_step {u i} (h : i + 1 < A.len hs u) :
    Steps R 3 (A.vertex hs u i) (A.vertex hs u (i+1)) := by
  have hi : i < A.len hs u := by omega
  rw [vertex,vertex,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ h]
  exact read_steps A.g A.short ((A.spec hs u.val).2.chain.getElem i h) u.val

theorem pick_step {u i} (h : i + 1 < A.len hs u) :
    Steps R 3 (A.pick hs q u i) (A.pick hs q u (i+1)) := by
  unfold pick flipAt
  split
  · exact A.vertex_step hs h
  · rw [show A.len hs u - 1 - i = A.len hs u - 1 - (i+1) + 1 by omega]
    exact (A.vertex_step hs (by omega)).rev

omit [Fintype I] in
theorem site_step (u : A.root) : Steps R (2*r) u.val (RayMap.forward q u).val := by
  have hp (y) : Steps R r (Subtype.val y) (RayMap.pred q y).val := by
    by_cases h : q.height y = 0
    · rw [pred_zero q h]
      exact (Steps.stay _).weaken (Nat.zero_le _)
    have h' := (q.step (RayMap.pred q y)).rev
    rwa [next_pred q h] at h'
  rw [RayMap.forward]
  split
  · exact (q.step u).join (q.step _) (by omega)
  · exact (hp u).join (hp _) (by omega)

theorem cross (u) :
    Steps R (2*r+1) (A.pick hs q u (A.len hs u - 1)) (A.pick hs q (RayMap.forward q u) 0) := by
  have h := A.site_step q u
  by_cases he : q.height u % 2 = 0
  · have hv : q.height (RayMap.forward q u) % 2 = 0 := by
      rw [RayMap.forward,ite_eq_left he,q.rise,q.rise]
      omega
    rw [pick,pick,flipAt,ite_eq_left he,flipAt,ite_eq_left hv,A.vertex_zero]
    exact (A.vertex_last hs u).join h (by omega)
  · rw [pick,pick,flipAt,ite_eq_right he,Nat.sub_self,A.vertex_zero,flipAt]
    split
    · rw [A.vertex_zero]
      exact h.weaken (by omega)
    · rw [Nat.sub_zero]
      exact h.join (A.vertex_last hs _).rev (by omega)

theorem walk_step (hr : 1 ≤ r) (x) : Steps R (2*r+1) x (A.walk hs q x) := by
  rw [walk]
  split
  · rename_i h
    have h' := A.pick_step hs q h
    rw [A.pick_self] at h'
    exact h'.weaken (by omega)
  · rename_i h
    have ho := A.ord_lt hs q x
    have hc := A.cross hs q (A.site x)
    rwa [show A.len hs (A.site x) - 1 = A.ord hs q x by omega,A.pick_self] at hc

end Sites

/-- §10.1, direct construction from (1) to (3) with the stated 2r+1 displacement. -/
theorem transversal_of_omissions {G : Type} [Group G] [MulAction G X]
    [StandardBorelSpace X] [Fintype I] (s : I → G)
    (hgen : ∀ u : G, ∃ l : List I, (l.map s).prod = u)
    (hg : ∀ u : G, Measurable (fun x : X => u • x))
    (hr : 1 ≤ r) (f : X → X) (hf : Measurable f) (hi : Injective f)
    (hb : ∀ x, Steps (Generator s) r x (f x))
    (ho : ∀ x, ∃ g : G, g • x ∉ range f) :
    ∃ (F : X ≃ᵐ X) (D : Set X), InfiniteOrbits F ∧ Transversal F D ∧
      ∀ x, Steps (Generator s) (2*r+1) x (F x) := by
  obtain ⟨A⟩ := sites_of_omissions s hgen hg f hf hi hb ho
  obtain ⟨B,hs⟩ := A.enlarge hr
  obtain ⟨q⟩ := B.site_rays
  exact ⟨B.inflate hs q,_,B.inflate_infinite hs q,B.inflate_transversal hs q,B.walk_step hs q hr⟩

end Paper7.Ordering
