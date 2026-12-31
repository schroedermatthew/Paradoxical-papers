import Paper2.Threshold

/-! Passing from a finite family of named clopen matchings to numbered
colors. Each full sheet is reached by a single color. -/
noncomputable section
open Classical TopologicalSpace
namespace Paper2.Graph
variable {V I J : Type*} [TopologicalSpace V] (G : Graph V I)

def number (e : J ≃ I) : Graph V J where
  left := G.left
  left_clopen := G.left_clopen
  active j := G.active (e j)
  clopen _ := G.clopen _
  turn j := G.turn (e j)
  invol _ := G.invol _
  stays _ := G.stays _
  changes _ := G.changes _
  unique x _ _ hi hj h := e.injective (G.unique x _ _ hi hj h)

theorem number_graph (e : J ≃ I) : (G.number e).graph = G.graph := by
  ext x y
  exact ⟨fun ⟨i,hi⟩ => ⟨e i,hi⟩,fun ⟨i,hi⟩ => by
    obtain ⟨j,rfl⟩ := e.surjective i
    exact ⟨j,hi⟩⟩

theorem number_pairs (e : J ≃ I) : (G.number e).pairs ⊆ G.pairs :=
  fun _ ⟨i,hi⟩ => ⟨e i,hi⟩

variable [Fintype I] [Fintype J] {d t : ℕ}

theorem number_regular (e : J ≃ I) (h : G.Regular d) : (G.number e).Regular d :=
  fun x => (e.sum_comp (G.unitLoad x)).trans (h x)

def number_blocks (e : J ≃ I) (B : BlockData G t d) : BlockData (G.number e) t d where
  piece := B.piece
  locally := B.locally
  identity := e.symm B.identity
  present x := by change x ∈ G.active (e _) ↔ _; rw [e.apply_symm_apply]; exact B.present x
  paired x := by
    change x ∈ G.active (e _) → B.piece (G.turn (e _) x) = B.piece x
    rw [e.apply_symm_apply]
    exact B.paired x
  colors j := e ⁻¹' B.colors j
  slots j hj x := (e.sum_comp (fun i => if i ∈ B.colors j then G.unitLoad x i else 0)).trans
    (B.slots j hj x)

omit [Fintype J] in
theorem meet_left (h : G.Regular d) (hd : 0 < d) (x : V) :
    ∃ y ∈ G.left, G.graph.Reachable x y := by
  by_cases hx : x ∈ G.left
  · exact ⟨x,hx,.rfl⟩
  have : ∃ i, x ∈ G.active i := by
    by_contra! hn
    have he := h x
    simp [unitLoad,hn] at he
    omega
  obtain ⟨i,hi⟩ := this
  exact ⟨G.turn i x,(G.changes i x hi).mpr hx,
    (show G.graph.Adj x (G.turn i x) from ⟨i,hi,rfl⟩).reachable⟩

omit [Fintype J] in
theorem route_sheet (i : I) {Y : Set V} (hs : Y ⊆ G.leftᶜ)
    (ha : G.active i = G.left ∪ Y) : G.Route (stack G.left 1) (stack Y 1) := by
  let w : V → I → ℕ := fun x j => if j = i then G.unitLoad x j else 0
  have hv : G.Valid w := by
    refine ⟨fun x j hx => by simp [w,unitLoad,hx],fun x j hx => ?_⟩
    simp [w,G.valid_unit.symm x j hx]
  have hl : IsLocallyConstant w := by
    apply locallyConstant_pi
    intro j
    by_cases hj : j = i
    · simpa [w,hj,unitLoad] using
        (lc_if (G.clopen i) (IsLocallyConstant.const (1 : ℕ)) (.const 0))
    · simpa [w,hj] using! (IsLocallyConstant.const (X := V) (0 : ℕ))
  have hw (x : V) : ∑ j, w x j = G.unitLoad x i := by simp [w]
  convert Route.edge hv hl using 1
  · ext x
    by_cases hx : x ∈ G.left <;> simp [stack,hw,unitLoad,ha,hx]
  · ext x
    by_cases hx : x ∈ Y
    · have hnx : x ∉ G.left := hs hx
      simp [stack,hw,unitLoad,ha,hx,hnx]
    by_cases hl : x ∈ G.left <;> simp [stack,hw,unitLoad,ha,hx,hl]

end Paper2.Graph
