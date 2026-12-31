import Paper2.BlockPackage
import Paper2.ThreeSheets

/-!
# The numbered forest and its block construction (§§10.4–10.6)

The same renumbering transports the distinguished matching, all block
degrees and, when present, the second full-sheet matching.
-/

namespace Paper2.Sheets

variable {d t : ℕ} [NeZero d] (S : Sheets t d)

/-- Package the sheet construction in a forest with consecutively numbered
colors. The last implication records the additional route used in §10.6. -/
theorem package {I : Type} [Fintype I] (G : Graph S.V I) (hr : G.Regular d)
    (ha : G.graph.IsAcyclic) (B : BlockData G t d) (hl : G.left = S.X)
    (hv : ∀ r ∈ G.pairs, S.μ r.1 = S.μ r.2)
    (iy : ∃ i, G.active i = S.X ∪ S.Y)
    (ret : ∀ x ∈ S.X, S.X ⊆ closure {v | G.graph.Reachable x v})
    (b : Bool) (iz : b = true → ∃ i, G.active i = S.X ∪ S.Z) :
    ∃ F : Forest d (Fintype.card I), ∃ H : F.BlockConstruction t,
      b = true → F.G.Route (Graph.stack F.G.left 1) (Graph.stack H.Z 1) := by
  let e := (Fintype.equivFin I).symm
  let N := G.number e
  have hN : N.left = S.X := hl
  have hgraph : N.graph = G.graph := G.number_graph e
  have reg : N.Regular d := G.number_regular e hr
  have acyc : N.graph.IsAcyclic := hgraph.symm ▸ ha
  have cover : N.leftᶜ = S.Y ∪ S.Z := by rw [hN, S.cover]
  have right : S.μ N.leftᶜ = 2 • S.ι (BoxCone.total t d) := by
    rw [cover, S.splitting.union _ _ S.hy S.hz S.disjoint, S.vy, S.vz, two_nsmul]
  have route (U : Set S.V) (hu : U ⊆ S.Y ∪ S.Z)
      (hi : ∃ i, G.active i = S.X ∪ U) :
      N.Route (Graph.stack N.left 1) (Graph.stack U 1) := by
    obtain ⟨i, hi⟩ := hi
    apply N.route_sheet (e.symm i) (by rwa [cover])
    change G.active (e (e.symm i)) = N.left ∪ U
    rw [e.apply_symm_apply, hi, hN]
  have returns (x : S.V) (hx : x ∈ N.left) :
      N.left ⊆ closure {v | N.graph.Reachable x v} := by
    rw [hN, hgraph]
    exact ret x (hN ▸ hx)
  let : MeasurableSpace S.V := borel _
  let : BorelSpace S.V := ⟨rfl⟩
  let F : Forest d (Fintype.card I) := {
    V := S.V
    G := N
    regular := reg
    acyclic := acyc
  }
  let H : F.BlockConstruction t := {
    Q := S.Q
    ι := S.ι
    embedding := S.inj
    μ := S.μ
    value := S.splitting.toClopenValue
    invariant := fun r h => hv r (G.number_pairs e h)
    left := by change S.μ N.left = _; rw [hN]; exact S.vx
    right := right
    Y := S.Y
    Z := S.Z
    hy := S.hy
    hz := S.hz
    nonempty := S.nz
    disjoint := S.disjoint
    cover := cover
    identity := route S.Y Set.subset_union_left iy
    meet := N.meet_left reg (NeZero.pos d)
    returns := returns
    blocks := G.number_blocks e B
  }
  exact ⟨F, H, fun hb => route S.Z Set.subset_union_right (iz hb)⟩

end Paper2.Sheets

