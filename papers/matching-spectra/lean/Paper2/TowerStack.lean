import Paper2.TowerStage
import Paper2.TowerSwap

/-! Stacking clopen towers. On a pair of equal-value pieces of the base, an
exchange redirects the returns. Deleting the first piece from the base
makes one of the two new transitions permanent. -/

namespace Paper2.Towers.Stage

variable {X Q : Type*} [TopologicalSpace X] {μ : Set X → Q} (s : Stage μ)
    {P E R : Set X}

/-- Stack the towers over P above the towers over E using the given involution. -/
theorem attach_swap (hp : IsClopen P) (hpB : P ⊆ s.B) (heB : E ⊆ s.B)
    (hd : Disjoint P E) (σ : X ≃ₜ X) (hi : Function.Involutive σ)
    (hμ : ∀ U, IsClopen U → μ (σ '' U) = μ U)
    (hpe : ∀ x, x ∈ P → σ x ∈ E) (hep : ∀ x, x ∈ E → σ x ∈ P)
    (hoff : ∀ x, x ∉ P ∪ E → σ x = x) :
    ∃ t : Stage μ, t.Extends s ∧ t.B = s.B \ P ∧ t.F = s.F.trans σ := by
  let G := s.F.trans σ
  let B := s.B \ P
  have fixed (x : X) (hx : s.F x ∉ s.B) : G x = s.F x :=
    hoff _ fun hx' => hx (hx'.elim (fun ha => hpB ha) (fun hb => heB hb))
  have keep {x y : X} (h : Link s.F s.B x y) : Link G B x y := by
    refine Relation.EqvGen.mono (r := fun a b => s.F a ∉ s.B ∧ s.F a = b) ?_ x y h
    intro a b hab
    rw [fixed a hab.1]
    exact ⟨fun ha => hab.1 ha.1, hab.2⟩
  have enter (x : X) (hx : G x ∈ P) : Link G B x (G x) :=
    .rel _ _ ⟨fun h => h.2 hx, rfl⟩
  -- The old top over σ b now goes permanently to b.
  have join (b : X) (hb : b ∈ P) : Link G B b (σ b) := by
    let z := s.F.symm (σ b)
    have hz : s.F z = σ b := s.F.apply_symm_apply _
    have hz' : G z = b := (congrArg σ hz).trans (hi b)
    have hzb : Link G B z b := hz' ▸ enter z (hz'.symm ▸ hb)
    have hze : Link G B z (σ b) := hz ▸ keep (s.turn z)
    exact .trans _ _ _ (.symm _ _ hzb) hze
  have reach (x : X) : ∃ b ∈ B, Link G B x b := by
    obtain ⟨b, hb, hx⟩ := s.reach x
    by_cases h : b ∈ P
    · have he := hpe _ h
      exact ⟨σ b, ⟨heB he, fun hp' => Set.disjoint_left.mp hd hp' he⟩,
        .trans _ _ _ (keep hx) (join b h)⟩
    exact ⟨b, ⟨hb, h⟩, keep hx⟩
  have turn (x : X) : Link G B x (G x) := by
    by_cases h : s.F x ∈ P
    · exact .trans _ _ _ (keep (s.turn x)) (join _ h)
    by_cases e : s.F x ∈ E
    · exact enter x (hep _ e)
    change Link G B x (σ (s.F x))
    rw [hoff _ (fun hm => hm.elim h e)]
    exact keep (s.turn x)
  have pres (U : Set X) (hu : IsClopen U) : μ (G '' U) = μ U := by
    have hu' : IsClopen (s.F '' U) := ⟨s.F.isClosedMap _ hu.1, s.F.isOpenMap _ hu.2⟩
    change μ ((σ ∘ s.F) '' U) = μ U
    rw [Set.image_comp, hμ _ hu', s.pres _ hu]
  exact ⟨⟨G, B, s.cl.inter hp.compl, pres, reach, turn⟩,
    ⟨fun _ hx => hx.1, fixed⟩, rfl, rfl⟩

variable [AddCommMonoid Q]

theorem attach (h : Avoidance.ClopenValue μ) (hh : Cells.Homogeneous μ)
    (hp : IsClopen P) (he : IsClopen E) (hp' : P.Nonempty) (he' : E.Nonempty)
    (hpB : P ⊆ s.B) (heB : E ⊆ s.B) (hd : Disjoint P E) (hv : μ P = μ E) :
    ∃ t : Stage μ, t.Extends s ∧ t.B = s.B \ P := by
  obtain ⟨σ, hi, hμ, hpe, hep, hoff⟩ := swap_exists_invol h hh hp he hp' he' hd hv
  obtain ⟨t, ht, hB, _⟩ := s.attach_swap hp hpB heB hd σ hi hμ hpe hep hoff
  exact ⟨t, ht, hB⟩

/-- The targets in R can overlap, since no part of R is deleted. -/
theorem reduce (h : Avoidance.ClopenValue μ) (hh : Cells.Homogeneous μ)
    (_hr : IsClopen R) (hrb : R ⊆ s.B) {n : ℕ} (P : Fin n → Set X)
    (hp : ∀ i, IsClopen (P i)) (hd : Pairwise fun i j => Disjoint (P i) (P j))
    (hu : ⋃ i, P i = s.B \ R)
    (he : ∀ i, (P i).Nonempty → ∃ E : Set X,
      IsClopen E ∧ E.Nonempty ∧ E ⊆ R ∧ μ (P i) = μ E) :
    ∃ t : Stage μ, t.Extends s ∧ t.B = R := by
  classical
  have hsub (i : Fin n) : P i ⊆ s.B \ R := by
    rw [← hu]
    exact Set.subset_iUnion P i
  have step (J : Finset (Fin n)) :
      ∃ t : Stage μ, t.Extends s ∧ t.B = s.B \ ⋃ i ∈ J, P i := by
    induction J using Finset.induction_on with
    | empty => exact ⟨s, s.extends_refl, by simp⟩
    | @insert i J hi ih =>
      obtain ⟨t, ht, hB⟩ := ih
      rw [Finset.set_biUnion_insert]
      by_cases hni : (P i).Nonempty
      · obtain ⟨E, hec, hen, her, hv⟩ := he i hni
        have hpB : P i ⊆ t.B := by
          rw [hB]
          intro x hx
          refine ⟨(hsub i hx).1, ?_⟩
          intro hxx
          obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hxx
          have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
          exact Set.disjoint_left.mp (hd hne) hx hxj
        have heB : E ⊆ t.B := by
          rw [hB]
          intro x hx
          refine ⟨hrb (her hx), ?_⟩
          intro hxx
          obtain ⟨j, _, hxj⟩ := Set.mem_iUnion₂.mp hxx
          exact (hsub j hxj).2 (her hx)
        have hdis : Disjoint (P i) E :=
          Set.disjoint_left.mpr fun _ hx hy => (hsub i hx).2 (her hy)
        obtain ⟨u, hu', huB⟩ := t.attach h hh (hp i) hec hni hen hpB heB hdis hv
        refine ⟨u, hu'.trans ht, ?_⟩
        rw [huB, hB]
        ext x
        simp only [Set.mem_sdiff, Set.mem_union]
        tauto
      · exact ⟨t, ht, by rw [Set.not_nonempty_iff_eq_empty.mp hni, Set.empty_union, hB]⟩
  obtain ⟨t, ht, hB⟩ := step Finset.univ
  simp only [Finset.mem_univ, Set.iUnion_true, hu] at hB
  refine ⟨t, ht, ?_⟩
  rw [hB]
  exact Set.sdiff_sdiff_cancel_left hrb

end Paper2.Towers.Stage
