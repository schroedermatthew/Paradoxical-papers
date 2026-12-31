import Paper2.Words

/-! §8.3. Comparison by clopen tagged embeddings. -/
noncomputable section
open Classical
namespace Paper2.Graph
variable {V I : Type*} [TopologicalSpace V] [Fintype I] {G : Graph V I}
  {p q r s : V → ℕ} {A B : Set V}

def Embeds (G : Graph V I) (p q : V → ℕ) := IsLocallyConstant p ∧ ∃ D, G.Route (p+D) q

theorem Route.embeds (h : G.Route p q) : G.Embeds p q :=
  ⟨h.lc.1,0,by simpa using h⟩

theorem Embeds.trans (h : G.Embeds p q) (g : G.Embeds q r) : G.Embeds p r := by
  obtain ⟨hp,D,hd⟩ := h
  obtain ⟨hr,E,he⟩ := g
  have hl : IsLocallyConstant E := by
    have : E = (q+E)-q := by simp
    rw [this]
    exact he.lc.1.comp₂ hd.lc.2 (· - ·)
  exact ⟨hp,D+E,by rw [← add_assoc]; exact (hd.add (.refl hl)).trans he⟩

theorem Embeds.add (h : G.Embeds p q) (g : G.Embeds r s) : G.Embeds (p+r) (q+s) := by
  obtain ⟨hp,D,hd⟩ := h
  obtain ⟨hr,E,he⟩ := g
  exact ⟨hp.add hr,D+E,by rw [add_add_add_comm]; exact hd.add he⟩

theorem embeds_of_le (G : Graph V I) (hp : IsLocallyConstant p) (hq : IsLocallyConstant q) (h : p ≤ q) :
    G.Embeds p q :=
  ⟨hp,q-p, by rw [add_tsub_cancel_of_le h]; exact .refl hq⟩

theorem embeds_of_subset (G : Graph V I) (ha : IsClopen A) (hb : IsClopen B) (h : A ⊆ B) (k : ℕ) :
    G.Embeds (stack A k) (stack B k) := by
  apply G.embeds_of_le (stack_lc ha k) (stack_lc hb k)
  intro x
  by_cases hx : x ∈ A
  · simp [stack,hx,h hx]
  · simp [stack,hx]

theorem route_one {j : I} (ha : IsClopen A) (hs : A ⊆ G.active j ∩ G.left) :
    G.Route (stack A 1) (stack (G.turn j '' A) 1) := by
  let U := A ∪ G.turn j '' A
  have hc : IsClopen U :=
    ha.union ⟨(G.turn j).isClosedMap _ ha.1,(G.turn j).isOpenMap _ ha.2⟩
  have ht (x : V) (h : x ∈ G.turn j '' A) : x ∈ G.active j ∧ x ∉ G.left := by
    obtain ⟨y,hy,rfl⟩ := h
    exact ⟨G.stays _ _ (hs hy).1,fun h' => (G.changes _ _ (hs hy).1).mp h' (hs hy).2⟩
  have flip (x : V) : G.turn j x ∈ U ↔ x ∈ U := by
    have e : x ∈ G.turn j '' A ↔ G.turn j x ∈ A := by
      constructor
      · rintro ⟨y,hy,rfl⟩
        rwa [G.invol]
      · exact fun h => ⟨_,h,G.invol _ _⟩
    simp only [U,Set.mem_union,(G.turn j).injective.mem_set_image,e,or_comm]
  let w := fun x i => if i = j then stack U 1 x else 0
  have hv : G.Valid w := by
    constructor
    · intro x i h
      by_cases he : i = j
      · subst i
        have hn : x ∉ U := fun hx => h (hx.elim (fun a => (hs a).1) (fun a => (ht _ a).1))
        simp [w,stack,hn]
      · simp [w,he]
    · intro x i _
      by_cases he : i = j
      · subst i
        simp [w,stack,flip]
      · simp [w,he]
  have h := Route.edge hv ((stack_lc hc 1).comp fun n i => if i = j then n else 0)
  have e (x : V) : ∑ i, w x i = stack U 1 x := by simp [w]
  have el : (fun x => if x ∈ G.left then ∑ i, w x i else 0) = stack A 1 := by
    funext x
    rw [e]
    by_cases hx : x ∈ G.left
    · have hn : x ∉ G.turn j '' A := fun h => (ht _ h).2 hx
      simp [stack,U,hx,hn]
    · have hn : x ∉ A := fun h => hx (hs h).2
      simp [stack,hx,hn]
  have er : (fun x => if x ∈ G.left then 0 else ∑ i, w x i) = stack (G.turn j '' A) 1 := by
    funext x
    rw [e]
    by_cases hx : x ∈ G.left
    · have hn : x ∉ G.turn j '' A := fun h => (ht _ h).2 hx
      simp [stack,hx,hn]
    · have hn : x ∉ A := fun h => hx (hs h).2
      simp [stack,U,hx,hn]
  rw [el,er] at h
  exact h

theorem reachable_embeds {x y : V} (h : G.graph.Reachable x y)
    (hb : IsClopen B) (hy : y ∈ B) :
    ∃ A, IsClopen A ∧ x ∈ A ∧ G.Embeds (stack A 1) (stack B 1) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨B,hb,hy,(Route.refl (stack_lc hb _)).embeds⟩
  | @cons x y z h _ ih =>
    obtain ⟨j,hx,rfl⟩ := h
    obtain ⟨A,ha,hA,he⟩ := ih hy
    by_cases hl : x ∈ G.left
    · let D := (G.active j ∩ G.left) ∩ (G.turn j ⁻¹' A)
      have hd : IsClopen D :=
        ((G.clopen j).inter G.left_clopen).inter (ha.preimage (G.turn j).continuous)
      have hi : G.turn j '' D ⊆ A := Set.image_subset_iff.mpr (fun _ h => h.2)
      have hc : IsClopen (G.turn j '' D) :=
        ⟨(G.turn j).isClosedMap _ hd.1,(G.turn j).isOpenMap _ hd.2⟩
      exact ⟨D,hd,⟨⟨hx,hl⟩,hA⟩,(route_one hd Set.inter_subset_left).embeds.trans
        ((G.embeds_of_subset hc ha hi 1).trans he)⟩
    · let D := (G.active j ∩ G.left) ∩ A
      have hd : IsClopen D := ((G.clopen j).inter G.left_clopen).inter ha
      have hc : IsClopen (G.turn j '' D) :=
        ⟨(G.turn j).isClosedMap _ hd.1,(G.turn j).isOpenMap _ hd.2⟩
      have hm : G.turn j x ∈ D := ⟨⟨G.stays _ _ hx,(G.changes _ _ hx).mpr hl⟩,hA⟩
      exact ⟨_,hc,⟨_,hm,G.invol _ _⟩,(route_one hd Set.inter_subset_left).symm.embeds.trans
        ((G.embeds_of_subset hd ha Set.inter_subset_right 1).trans he)⟩

end Paper2.Graph
