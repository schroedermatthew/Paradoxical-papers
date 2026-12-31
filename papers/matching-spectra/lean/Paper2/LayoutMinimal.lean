import Paper2.LayoutJoin
import Paper2.CompletionRoutes

/-! Section 7.4 on the graph before recoloring. The table routes every
component through the central copies, where the joined graph has dense
returns. The nonempty R pieces witness absorption. -/

namespace Paper2.Layout
open CompletionColors

theorem Joined.dynamics {V : Type} [TopologicalSpace V] [CompactSpace V]
    {d t : ℕ} {g : Fin t → ℕ} {G : Graph V (Fin (d+1))} {H : Graph V (Name d g)}
    {r : V → Site d g} {μ : Index d g → Set V → ℚ} {hd : 3 ≤ d}
    (J : Joined G r H) (S : Seed G r μ) (T : Table H hd)
    (hr : ∀ x, ∃ b, T.region x = (r x).region.tag b)
    (reach : ∀ x, ∃ y, H.graph.Reachable x y ∧ ∃ a, r y = .aux a) :
    H.Minimal ∧ ¬ HasInvariantProb H.pairs ∧
      ∀ k, k ∈ H.wordSpectrum ↔ Nat.setGcd (H.clopenSpectrum : Set ℕ) ∣ k := by
  have center : T.P₀ = fiber r (.aux .p₀) ∧ T.P₁ = fiber r (.aux .p₁) := by
    constructor <;> ext x <;> obtain ⟨b,hb⟩ := hr x <;>
      simp only [Table.P₀, Table.P₁, fiber, Set.mem_ofPred_eq, hb] <;>
      rcases r x with _|_|_|(_|_|_|_|_|_) <;> simp [Site.region, Region.tag]
  have maps := T.completionMaps
  rw [center.1, center.2] at maps
  have visit (x) : ∃ y, H.graph.Reachable x y ∧
      (y ∈ fiber r (.aux .p₀) ∨ y ∈ fiber r (.aux .p₁) ∨
        y ∈ T.R₀ ∨ y ∈ T.R₁ ∨ y ∈ T.J₀ ∨ y ∈ T.J₁) := by
    obtain ⟨y,hy,a,ey⟩ := reach x
    obtain ⟨b,hb⟩ := hr y
    refine ⟨y,hy,?_⟩
    cases a <;> cases b <;>
      simp [fiber,Table.R₀,Table.R₁,Table.J₀,Table.J₁,hb,ey,Site.region,Region.tag]
  have hne : (T.R₁ ∪ T.R₀).Nonempty := by
    let e : Cell d g := (⟨0,by simp⟩,⟨0,fun _ => Nat.zero_le _⟩)
    obtain ⟨y,hy⟩ := S.hit (.aux (.r₁ e)) (by simp)
    obtain ⟨b,hb⟩ := hr y
    rw [show r y = .aux (.r₁ e) from hy] at hb
    exact ⟨y,Or.inl ⟨e.1.val,hb⟩⟩
  obtain ⟨L,step,dense⟩ := J.returns
  obtain ⟨hmin,hno⟩ := maps.minimal_no_prob visit L step dense
    T.clopen_R₀ T.clopen_R₁ T.disjoint_R hne
  have hl : fiber r (.aux .p₀) ⊆ H.left := by rw [J.left]; exact S.left .beta
  have hu : fiber r (.aux .p₁) ⊆ H.leftᶜ := by rw [J.left]; exact S.right .gamma
  have ha := maps.absorption T.clopen_R₀ T.clopen_R₁ T.disjoint_R
  exact ⟨hmin,hno,hmin.word_formula T.regular (by omega) (T.clopen_R₁.union T.clopen_R₀) hne ha
    (H.embeds_of_subset (S.lc.isClopen_fiber _) H.left_clopen hl 1)
    (maps.identity.embeds.trans
      (H.embeds_of_subset (S.lc.isClopen_fiber _) H.left_clopen.compl hu 1))⟩

end Paper2.Layout
