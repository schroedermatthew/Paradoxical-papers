import Paper5.GroveTravel
import Paper5.GroveSide

/-!
# Independence of the one-stop sum

Take one branch at a time. Move the stop away from all the original
tests. The two alternatives on this branch can be chosen to agree on
the new tests, while preserving the old tests.
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {x : X} {a b : V Γ L → Option (V Γ L)}
  {D E : V Γ L → Prop} {u v p q i j : V Γ L} {z w : F.Stopped}
local notation "W" => V Γ L

def alt (z : F.Stopped) (h : F.Lines z.val.1 z.val.2 D) : F.Stopped :=
  ⟨(z.val.1,h.turn),h.closed⟩

theorem alt_stops (h : F.Lines z.val.1 z.val.2 D) :
    F.stops (alt z h) = F.stops z := by
  ext v
  exact and_congr_right fun _ => h.none v

theorem shift_stops (g : Γ) (hz : F.stops z = {p}) :
    F.stops (g • z) = {g • p} := by
  ext v
  rw [F.stop_iff,hz]
  exact inv_smul_eq_iff

theorem normal_stops (hz : F.stops z = {p}) :
    F.stops (p.pos⁻¹ • z) = {V.mk 1 p.layer} := by
  rw [shift_stops _ hz]
  change ({V.mk (p.pos⁻¹*p.pos) p.layer} : Set W) = _
  rw [inv_mul_cancel]

open Paper5.Fixed
namespace PathDefect
variable [ContinuousConstSMul Γ X] [CompactSpace X] [TotallySeparatedSpace X]
  {c : C(X,ℤ)} (B : F.PathDefect c)
variable [Fintype L]

theorem cone_eq (hz : F.stops z = {p})
    (h : F.Lines z.val.1 z.val.2 D)
    (e : F.Lines z.val.1 z.val.2 E)
    (hu : D u) (he : E u)
    (eq : ∀ v, ¬ F.Below z.val.1 z.val.2 u v → e.turn v = h.turn v) :
    total Γ B.f (alt z h) = total Γ B.f (alt z e) := by
  obtain ⟨K,hK⟩ := F.controls (B.coef p)
  choose U' hU using fun l => F.controls (B.coef ⟨1,l⟩)
  let U := Finset.univ.biUnion U'
  obtain ⟨J,hW⟩ := h.perturb hu K U.card
  obtain ⟨R,hR⟩ := e.perturb he K U.card
  have hp : p ∈ F.stops z := by simp [hz]
  obtain ⟨q,hq,hd⟩ := far_linked (F:=F) (x:=z.val.1) hp.1 U (J ∪ R)
  let T := U.image (fun v => q.pos • v)
  obtain ⟨_,a,ka,ea,la⟩ := hW T Finset.card_image_le (Finset.disjoint_union_left.mp hd).1
  obtain ⟨_,b,kb,eb,lb⟩ := hR T Finset.card_image_le (Finset.disjoint_union_left.mp hd).2
  have ht (v) (hv : v ∈ T) : a.turn v = b.turn v := by
    by_cases hv' : F.Below z.val.1 z.val.2 u v
    · rw [la v hv hv',lb v hv hv']
    rw [ea v hv',eb v hv',eq v hv']
  obtain ⟨a',b',ha,hb,sa,sb,ec,ta,tb⟩ :=
    B.transport (z:=alt z a) (w:=alt z b) hq rfl
      ((alt_stops a).trans hz) ((alt_stops b).trans hz) T ht
  have hx : (q.pos⁻¹ • a').val.1 = (q.pos⁻¹ • b').val.1 :=
    congrArg (fun x : X => q.pos⁻¹ • x) (ha.symm.trans hb)
  have hc := hU q.layer (q.pos⁻¹ • a') (q.pos⁻¹ • b') hx (fun v hv => by
    change (a'.val.2 ((q.pos⁻¹)⁻¹ • v)).map (q.pos⁻¹ • ·) =
      (b'.val.2 ((q.pos⁻¹)⁻¹ • v)).map (q.pos⁻¹ • ·)
    rw [inv_inv,ec _ (Finset.mem_image.mpr
      ⟨v,Finset.mem_biUnion.mpr ⟨q.layer,Finset.mem_univ _,hv⟩,rfl⟩)])
  rw [B.coef_eq (normal_stops sa).subset,B.coef_eq (normal_stops sb).subset,
    total_shift,total_shift] at hc
  have ha0 := hK (alt z a) (alt z h) rfl ka
  have hb0 := hK (alt z b) (alt z e) rfl kb
  rw [B.coef_eq ((alt_stops a).trans hz).subset,B.coef_eq ((alt_stops h).trans hz).subset] at ha0
  rw [B.coef_eq ((alt_stops b).trans hz).subset,B.coef_eq ((alt_stops e).trans hz).subset] at hb0
  exact ha0.symm.trans (ta.trans (hc.trans (tb.symm.trans hb0)))

end PathDefect
end Paper5.Grove.Family
