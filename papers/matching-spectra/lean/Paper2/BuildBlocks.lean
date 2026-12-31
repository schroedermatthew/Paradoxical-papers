import Paper2.BlockPieces
import Paper2.CentralPair
import Paper2.BlockCounts
import Paper2.FamilyAdjoin
import Paper2.SlotBlock
import Paper2.ThreeSheets

/-! Assemble the colored graph on the three sheets. In the asymmetric
case the extra full color and the last output slot exchange sheets. -/
noncomputable section
open Classical TopologicalSpace

namespace Paper2.Sheets
variable {d t : ℕ} [NeZero d] (S : Sheets t d)

theorem build (ht : 2 ≤ t) (hd : max (t+2) (2*t-1) ≤ d)
    (b : Bool) (hb : b = true → t = 2 ∧ 5 ≤ d) :
    ∃ G : Graph S.V (BlockPalette d t), G.Regular d ∧ G.graph.IsAcyclic ∧
      Nonempty (BlockData G t d) ∧ G.left = S.X ∧
      (∀ r ∈ G.pairs, S.μ r.1 = S.μ r.2) ∧
      (∃ i, G.active i = S.X ∪ S.Y) ∧
      (∀ x ∈ S.X, S.X ⊆ closure {v | G.graph.Reachable x v}) ∧
      (b = true → ∃ i, G.active i = S.X ∪ S.Z) := by
  have yr : S.Y ⊆ S.Xᶜ := by rw [S.cover]; exact Set.subset_union_left
  have zr : S.Z ⊆ S.Xᶜ := by rw [S.cover]; exact Set.subset_union_right
  obtain ⟨G,hx,ha,hy,hg,hp,ret⟩ := Graph.central_pair S.splitting S.simple S.refines
    S.hx S.hy S.nx S.ny (Set.disjoint_left.mpr fun _ h k => yr k h) (S.vx.trans S.vy.symm)
  obtain ⟨A,B,piece,hA,hB,ax,by',vA,vB,lc,hz,hbound,hpair,hpart⟩ :=
    block_pieces S.ι S.splitting G hx ha hy hp S.hy S.hz S.disjoint S.cover S.vx
  let extra := fun i : Fin (d-t-2) => if b = true ∧ i.val = 0 then S.Z else S.Y
  let out := fun j : Fin d => if b = true ∧ j.val+1 = d then S.Y else S.Z
  have hout (j) : IsClopen (out j) ∧ out j ⊆ S.Xᶜ ∧
      S.μ (out j) = S.ι (BoxCone.total t d) := by
    unfold out
    split
    · exact ⟨S.hy,yr,S.vy⟩
    · exact ⟨S.hz,zr,S.vz⟩
  have hsum (j : Fin d) : t • S.μ (A j) = t • S.μ (B j) + S.μ (out j) := by
    rw [vA,vB,(hout j).2.2,← map_nsmul,← map_add,BoxCone.atom_absorbs]
  choose P D hP hD hl hr eq pc dc using fun j =>
    slot_block S.splitting S.refines (hA j) (hB j) (hout j).1 (hsum j)
  let L : Fin (d-t-2) ⊕ (Fin d × Entry t) → Set S.V :=
    Sum.elim (fun _ => S.X) (fun p => P p.1 p.2)
  let R : Fin (d-t-2) ⊕ (Fin d × Entry t) → Set S.V :=
    Sum.elim extra (fun p => D p.1 p.2)
  have pr (j : Fin d) (i) : D j i ⊆ S.Xᶜ :=
    (hr j i).trans (Set.union_subset ((by' j).trans yr) (hout j).2.1)
  have hv : ∀ r ∈ G.pairs, S.μ r.1 = S.μ r.2 := by
    rintro r ⟨i,hu,_,e⟩
    rw [e,hp i _ hu]
  have props (i) : IsClopen (L i) ∧ IsClopen (R i) ∧ L i ⊆ G.left ∧ R i ⊆ G.leftᶜ ∧
      S.μ (L i) = S.μ (R i) := by
    rw [hx]
    rcases i with i|⟨j,i⟩
    · change IsClopen S.X ∧ IsClopen (extra i) ∧ S.X ⊆ S.X ∧ extra i ⊆ S.Xᶜ ∧
        S.μ S.X = S.μ (extra i)
      unfold extra
      split
      · exact ⟨S.hx,S.hz,Set.Subset.rfl,zr,S.vx.trans S.vz.symm⟩
      · exact ⟨S.hx,S.hy,Set.Subset.rfl,yr,S.vx.trans S.vy.symm⟩
    · exact ⟨hP j i,hD j i,(hl j i).trans (ax j),pr j i,eq j i⟩
  obtain ⟨H,hH,inv,left,old,oldT,new,_⟩ := G.adjoin_family hg hv S.splitting S.div L R
    (fun i => (props i).1) (fun i => (props i).2.1) (fun i => (props i).2.2.1)
    (fun i => (props i).2.2.2.1) (fun i => (props i).2.2.2.2)
  have hh := left.trans hx
  have old' (i : Bool) : H.active (.inl i) = H.left ∪ S.Y := by rw [old,ha,hh]
  have slots (j : Fin d) (x : S.V) :
      (∑ i : Entry t, H.unitLoad x (.inr (.inr (j,i)))) =
        (if piece x = some j.val then t else 0) + (if x ∈ out j then 1 else 0) := by
    have e : (∑ i : Entry t, H.unitLoad x (.inr (.inr (j,i)))) =
        (∑ i, if x ∈ P j i then 1 else 0 : ℕ) + (∑ i, if x ∈ D j i then 1 else 0 : ℕ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have act : H.active (.inr (.inr (j,i))) = P j i ∪ D j i := new _
      by_cases hx : x ∈ P j i
      · have hn : x ∉ D j i := fun h => pr j i h (ax j (hl j i hx))
        simp [Graph.unitLoad,act,hx,hn]
      · simp [Graph.unitLoad,act,hx]
    rw [e,pc,dc,← add_assoc]
    by_cases h : x ∈ A j
    · have hn : x ∉ B j := fun g => yr (by' j g) (ax j h)
      simp [hpart,h,hn]
    · simp [hpart,h]
  obtain ⟨reg,blocks⟩ := block_counts ht hd b hb H S.Y S.Z S.disjoint
    (by rw [hh,S.cover]) piece lc hz hbound old'
    (by intro x h; rw [oldT]; rw [old,ha] at h; exact hpair x h)
    (by intro i; rw [hh]; exact new (.inl i)) slots
  refine ⟨H,reg,hH,blocks,hh,inv,⟨.inl false,(old _).trans (ha _)⟩,?_,?_⟩
  · have hsub : G.graph ≤ H.graph := by
      rintro x y ⟨i,hi,he⟩
      exact ⟨.inl i,by rwa [old],by rwa [oldT]⟩
    intro x h
    exact (ret x h).trans (closure_mono (fun _ p => SimpleGraph.Reachable.mono hsub p))
  · intro h
    have := hb h
    let i : Fin (d-t-2) := ⟨0,by omega⟩
    refine ⟨.inr (.inl i),?_⟩
    rw [new]
    simp [L,R,extra,i,h]

end Paper2.Sheets
