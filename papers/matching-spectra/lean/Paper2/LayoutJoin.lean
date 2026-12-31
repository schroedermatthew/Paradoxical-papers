import Paper2.LayoutCopies

/-! Install the central return and all the additional maps of §7.2. -/
noncomputable section
open Classical TopologicalSpace
namespace Paper2.Layout
open Filling CompletionColors
variable {d t : ℕ} {g : Fin t → ℕ} {V : Type} [TopologicalSpace V]

abbrev orig (i : Fin (d+1)) : Name d g := .inl (.inl i)
abbrev mid (b : Bool) : Name d g := .inl (.inr b)

structure Joined (G : Graph V (Color d)) (r : V → Site d g)
    (H : Graph V (Name d g)) : Prop where
  acyclic : H.graph.IsAcyclic
  left : H.left = G.left
  old : ∀ i, H.active (orig i) = G.active i
  turn : ∀ i, H.turn (orig i) = G.turn i
  center : ∀ b, H.active (mid b) = fiber r (.aux .p₀) ∪ fiber r (.aux .p₁)
  toCenter : ∀ b, H.turn (mid b) '' fiber r (.aux .p₀) = fiber r (.aux .p₁)
  maps : ∀ a, H.active (.inr a) = src r a ∪ dst r a
  move : ∀ a, H.turn (.inr a) '' src r a = dst r a
  returns : ∃ L : fiber r (.aux .p₀) ≃ₜ fiber r (.aux .p₀),
    (∀ y, H.graph.Reachable y.val (L y).val) ∧
    ∀ y, Dense {z | Relation.EqvGen (fun a b => L a = b) y z}
  exception : ∃ (D : Graph V (Fin (d+1) ⊕ Bool)), ∃ μ p,
    Graph.SignedExtension D H μ (src r) (dst r) p (fun a k => Map.weight k a) ∧
    (∀ a, p a ∈ src r a) ∧ (∀ k, Invariant D.pairs (μ k)) ∧
    (∀ k, μ k D.left - μ k D.leftᶜ = 1)

variable {G : Graph V (Color d)} {r : V → Site d g} {μ : Index d g → Set V → ℚ}

theorem Seed.join [CompactSpace V] [MetrizableSpace V] [ZeroDimensionalSpace V] [PerfectSpace V]
    (S : Seed G r μ) : ∃ H, Joined G r H := by
  choose f hf using S.identifications.1
  let X := fiber r (.aux .p₀)
  let Y := fiber r (.aux .p₁)
  have hX : IsClopen X := S.lc.isClopen_fiber _
  have hY : IsClopen Y := S.lc.isClopen_fiber _
  have hdis : Disjoint X Y := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have he := (show r x = .aux .p₀ from hx).symm.trans hy
    cases he
  have hμ := fun k => (S.inv k).1
  have he (k) : μ k X = μ k Y := (S.mass_aux k .p₀).trans (S.mass_aux k .p₁).symm
  obtain ⟨C,L,hc,ha,hb,hcy,hv,_,ht,_,hd⟩ :=
    Graph.signed_central_return hμ S.fill hX hY (S.hit _ (by simp)) (S.hit _ (by simp)) hdis he
  have dis (i b) : Disjoint (G.active i) (C.active b) := by
    rw [ha]
    exact Set.disjoint_left.mpr fun x hx h => h.elim
      (fun p => S.stop x .p₀ p i hx) (fun p => S.stop x .p₁ p i hx)
  have hl (b) (x) (hx : x ∈ C.active b) : x ∈ G.left ↔ x ∈ C.left := by
    rw [hc]
    rw [ha] at hx
    rcases hx with h | h
    · refine iff_of_true ((S.side x ?_).mpr ?_) h
      · rw [show r x = .aux .p₀ from h]; simp
      · rw [show r x = .aux .p₀ from h]; trivial
    · have he : r x = .aux .p₁ := h
      have hs := S.side x (by rw [he]; simp)
      rw [he] at hs
      exact iff_of_false (fun h => hs.mp h) (fun a => Set.disjoint_left.mp hdis a h)
  let D := G.merge C dis hl
  have hi (k) : Invariant D.pairs (μ k) := by
    refine ⟨hμ k,?_⟩
    intro t h
    rw [show D.pairs = _ from G.merge_pairs C dis hl] at h
    rcases h with h | ⟨i,hu,_,eq⟩
    · exact (S.inv k).2 t h
    · rw [eq]
      exact (hv i _ hu k).symm
  have isolated : ∀ x ∈ copies r, ∀ i, x ∉ D.active i := by
    rintro x ⟨e,hx⟩ (i|b)
    · exact hx.elim (fun h => S.stop x (.r₀ e) h i) (fun h => S.stop x (.r₁ e) h i)
    · change x ∉ C.active b
      rw [ha]
      rcases hx with h | h <;> simp [X, Y, fiber, h]
  choose p hp using fun a => (S.endpoints a).1
  obtain ⟨H,hH,_⟩ := S.extend_copies D (G.merge_acyclic C dis hl S.acyclic hcy)
    rfl isolated f hf p hp
  have hm (b) : H.active (mid b) = X ∪ Y := (hH.old (.inr b)).trans (ha b)
  have eq (b) : H.turn (mid b) = C.turn b := hH.oldTurn (.inr b)
  refine ⟨H,hH.acyclic,hH.left,fun i => hH.old (.inl i),fun i => hH.oldTurn (.inl i),
    hm,fun b => ?_,fun a => ?_,hH.image,⟨L,?_,hd⟩,⟨D,μ,p,hH,hp,hi,S.diff⟩⟩
  · rw [eq]
    exact hb b
  · rw [← hH.source,← hH.target,← Set.inter_union_distrib_left,Set.union_compl_self,
      Set.inter_univ]
  · intro x
    have h (b : Bool) (y : X) : H.graph.Adj y.val (C.turn b y.val) :=
      ⟨mid b,(hm b).symm ▸ Or.inl y.property,by rw [eq]⟩
    have step := h true x
    rw [ht x] at step
    exact step.reachable.trans (h false (L x)).reachable.symm

end Paper2.Layout
