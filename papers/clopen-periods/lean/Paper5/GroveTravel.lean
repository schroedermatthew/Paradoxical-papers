import Paper5.GroveLinks
import Paper5.GroveDefect

/-! # Transport through an infinite component -/

noncomputable section
namespace Paper5.Grove.Family
open Classical
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {x : X} {a b : V Γ L → Option (V Γ L)}
  {D E : V Γ L → Prop} {u v p q i j : V Γ L} {z w : F.Stopped}
local notation "W" => V Γ L

theorem linked_infinite (hp : F.active x p) : {q | F.Linked x p q}.Infinite := by
  intro h
  obtain ⟨t,ht⟩ := id hp
  have et : F.adj x p t := .inl ht
  obtain ⟨v,hv,_,he⟩ := F.leaf_away x h.toFinset p
    ⟨t,h.mem_toFinset.mpr (Linked.self.edge et),(F.adj_ne et).symm⟩
  have hl : F.Linked x p v := h.mem_toFinset.mp hv
  have ha : F.active x v := by
    cases hl with
    | self => exact hp
    | edge _ hi => exact F.adj_active (F.adj_symm hi)
  obtain ⟨i,hi⟩ := id ha
  obtain ⟨j,hj,hn⟩ := F.alternative ha i
  exact hn (he j i (h.mem_toFinset.mpr (hl.edge (.inl hj)))
    (h.mem_toFinset.mpr (hl.edge (.inl hi))) (.inl hj) (.inl hi))

theorem far_linked [Fintype L] (hp : F.active x p) (K H : Finset W) :
    ∃ q, F.Linked x p q ∧ Disjoint H (K.image (fun v => q.pos • v)) := by
  by_contra bad
  apply linked_infinite hp
  let U := (H ×ˢ K).image fun v => v.1.pos * v.2.pos⁻¹
  apply ((U.finite_toSet.prod (Set.finite_univ (α := L))).image
    (fun v => V.mk v.1 v.2)).subset
  intro q hq
  have hd : ¬ Disjoint H (K.image (fun v => q.pos • v)) := fun e => bad ⟨_,hq,e⟩
  obtain ⟨v,hv,e⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp e
  refine ⟨(q.pos,q.layer),⟨Finset.mem_image.mpr
    ⟨(q.pos • w,w),Finset.mem_product.mpr ⟨hv,hw⟩,?_⟩,trivial⟩,rfl⟩
  exact mul_inv_cancel_right _ _

open Paper5.Fixed
namespace PathDefect
variable [ContinuousConstSMul Γ X] [CompactSpace X] [TotallySeparatedSpace X]
  {c : C(X,ℤ)} (B : F.PathDefect c)

theorem transport (h : F.Linked z.val.1 p q) (hx : z.val.1 = w.val.1)
    (hz : F.stops z = {p}) (hw : F.stops w = {p})
    (U : Finset W) (e : ∀ v ∈ U, z.val.2 v = w.val.2 v) :
    ∃ a b : F.Stopped, z.val.1 = a.val.1 ∧ z.val.1 = b.val.1 ∧
      F.stops a = {q} ∧ F.stops b = {q} ∧
      (∀ v ∈ U, a.val.2 v = b.val.2 v) ∧
      total Γ B.f z = total Γ B.f a ∧ total Γ B.f w = total Γ B.f b := by
  induction h with
  | self => exact ⟨z,w,rfl,hx,hz,hw,e,rfl,rfl⟩
  | @edge q i _ hi ih =>
    obtain ⟨a,b,ha,hb,sa,sb,e',ta,tb⟩ := ih
    have ia : F.adj a.val.1 q i := by rw [←ha]; exact hi
    have ib : F.adj b.val.1 q i := by rw [←hb]; exact hi
    have ma : q ∈ F.stops a := by simp [sa]
    have mb : q ∈ F.stops b := by simp [sb]
    refine ⟨F.slide ma ia,F.slide mb ib,ha,hb,?_,?_,fun v hv => ?_,
      ta.trans (B.slide_total ma (by simp [sa]) ia),tb.trans (B.slide_total mb (by simp [sb]) ib)⟩
    · simp [F.slide_stops,sa]
    · simp [F.slide_stops,sb]
    · change flipped a.val.2 q i v = flipped b.val.2 q i v
      simp only [flipped,e' v hv]


end PathDefect
end Paper5.Grove.Family
