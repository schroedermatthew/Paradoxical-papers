import Paper7.RecurrentGrow
import Paper7.RecurrentCut

/-! # Paper 7 §6.3. A fixed defensive half for each edge status

Along a branch, only tiles created on its path can impose a bit.
At a vertex write the square indicator for every level at least the
bound of its current tile. The interior of each compulsory older
template stays in the same tile, so the edited bits are all free.
No target test in the guarded half depends on data across the cut.
-/

noncomputable section
open Function Set Classical Paper2.EdgeGame
namespace Paper7.Recurrent
variable {n : ℕ}

namespace Place
variable (w : Γ → Place n) (h : ∀ v a, Match (w v) a (w (v * edge a)))

def paint : Raw := fun q =>
  let s := (w q.1).star q.2
  {s with bit := if (w q.1).tile.bound ≤ q.2 then squares q.1.toWord.length else s.bit}

include h in
theorem along {v : Γ} {j : ℕ} (pos : 0 < j) (inc : ((w v).star j).inc.Nonempty)
    (U : Set Γ) (start : v ∈ U)
    (stay : ∀ u ∈ U, ∀ a, (w u).inside a → u * edge a ∈ U)
    {l} (hl : Reach (plan n) (plan n j).patch l) :
    v * FreeGroup.mk l ∈ U ∧ (w (v * FreeGroup.mk l)).tile = (w v).tile ∧
      (w (v * FreeGroup.mk l)).v = (w v).v * FreeGroup.mk l := by
  induction hl with
  | root => simp [← FreeGroup.one_eq_mk,start]
  | @step u a i _ _ _ seen ih =>
    obtain ⟨inU,tile,point⟩ := ih
    have edgeIn : (w (v * FreeGroup.mk u)).inside a := by
      rw [inside,tile,point,mul_assoc]
      exact ((w v).tile.legal.landing _ (w v).mem j pos inc _ seen).1
    have e := (h _ _).within edgeIn
    rw [show FreeGroup.mk (u++[a]) = FreeGroup.mk u * edge a from rfl,← mul_assoc]
    refine ⟨stay _ inU _ edgeIn,e.1.trans tile,?_⟩
    rw [e.2,point,mul_assoc]

include h in
theorem painted (j : ℕ) : Legal n j (plan n j) (paint w) := by
  refine ⟨fun v => ?_,fun v => (w v).tile.legal.valid _ (w v).mem j,
    fun v => (w v).tile.legal.sep _ (w v).mem j,fun v a => (h v a).link j,?_⟩
  · simpa only [counts,paint,star] using (w v).tile.legal.sizes _ (w v).mem j
  · intro v pos inc q hq
    obtain ⟨_,tile,point⟩ := along w h (v := v) pos inc univ trivial
      (fun _ _ _ _ => trivial) ((complete n j).path q hq)
    have bound := (w v).tile.capped _ (w v).mem j inc
    have lt := (older n j q hq).1.trans_le bound
    have fixed := ((w v).tile.legal.landing _ (w v).mem j pos inc q hq).2
    simp only [paint,star,tile,point,ite_eq_right (not_le.mpr lt),fixed]

end Place

theorem guarded (hn : 2 ≤ n) (a : Slot) (P Q : Prop) (sep : P → ¬Q) :
    ∃ x : Z n, Guard n a x.val ∧ (a ∈ (x.val (1,level n a)).out ↔ P) ∧
      (rev a ∈ (x.val (1,level n a)).inc ↔ Q) ∧
      ∀ v, Away a v → ∀ i, 0 < i → (x.val (v,i)).inc.Nonempty →
        ∀ q ∈ (plan n i).patch, Away a (v * FreeGroup.mk q.1) := by
  obtain ⟨p,ext,bound,ho,hi⟩ := Place.fresh hn a P Q sep
  obtain ⟨w,root,h,cap⟩ := Place.grow_from hn p
  let x : Z n := ⟨Place.paint w,Place.painted w h⟩
  refine ⟨x,?_,?_,?_,?_⟩
  · intro v j _ le small
    have e := cap v j (bound.trans_le le) small
    exact ite_eq_left e
  · change (w 1).sends a ↔ P
    rwa [root]
  · change (w 1).gets a ↔ Q
    rwa [root]
  · intro v hv i pos inc q hq
    have closed (u) (hu : Away a u) (b : Slot) (hb : (w u).inside b) : Away a (u * edge b) := by
      by_contra bad
      obtain ⟨rfl,rfl⟩ := hu.exit bad
      rw [root] at hb
      exact ext hb
    exact (Place.along w h (v := v) pos inc {u | Away a u} hv closed
      ((complete n i).path q hq)).1

theorem Guard.transfer {a : Slot} {x y : Raw} (h : Guard n a x)
    (e : ∀ v, Away a v → ∀ i, y (v,i) = x (v,i)) : Guard n a y := by
  intro v i hv le small
  rw [e v hv i]
  exact h _ _ hv le small

end Paper7.Recurrent