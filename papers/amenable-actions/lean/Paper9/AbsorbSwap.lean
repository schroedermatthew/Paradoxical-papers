import Paper9.AbsorbPacket

/-! §6.3. Simultaneously swap the two classes of every pair.
The profile checks make the result independent of chart choices
and preserve each earlier tower and each protected clopen set. -/

open Set Filter Topology TopologicalSpace
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] {R : X → X → Prop} {A : Exhaustion R}
    {k : ℕ} {P : Finset (Clopens X)} {p : Profile A k P}

structure Preserves (A : Exhaustion R) (k : ℕ) (P : Finset (Clopens X)) (u : X ≃ₜ X) : Prop where
  bounded : A.Bounded u
  sets : ∀ U ∈ P, ∀ z, u z ∈ U ↔ z ∈ U
  old : ∀ i ≤ k, ∀ z w, A.T i (u z) (u w) ↔ A.T i z w

namespace Packet
variable (B : Packet p) [CompactSpace X]

lemma swap : ∃ u : X ≃ₜ X, Preserves A k P u ∧ ∀ x ∈ B.D, u x = B.f x := by
  have step (z) : ∃ y, (¬ B.Active z → y = z) ∧
      ∀ x ∈ B.D, ∀ b, ∀ g ∈ p.F, B.cell b g x = z → y = B.cell (!b) g x := by
    by_cases a : B.Active z
    · obtain ⟨x,hx,b,g,hg,rfl⟩ := a
      refine ⟨B.cell (!b) g x,fun n => (n ⟨x,hx,b,g,hg,rfl⟩).elim,?_⟩
      intro w hw c h hh e
      obtain ⟨rfl,rfl⟩ := B.unique hw hx hh hg
        (b := c) (c := b) (by rw [e]; exact (A.tower k).equiv.refl _)
      exact ((B.side_same _ hw).2 _ hg _ hh).1.mp e.symm
    · exact ⟨z,fun _ => rfl,fun x hx b g hg e => (a ⟨x,hx,b,g,hg,e⟩).elim⟩
  choose u off act using step
  have flip (x) (hx : x ∈ B.D) (b) (g) (hg : g ∈ p.F) :
      u (B.cell b g x) = B.cell (!b) g x := act _ x hx b g hg rfl
  have inv : Function.Involutive u := by
    intro z
    by_cases a : B.Active z
    · obtain ⟨x,hx,b,g,hg,rfl⟩ := a
      rw [flip x hx b g hg,flip x hx _ g hg,Bool.not_not]
    · rw [off z a,off z a]
  have cont : Continuous u := by
    apply continuous_def.mpr
    intro V ov
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change u z ∈ V at hz
    by_cases a : B.Active z
    · obtain ⟨x,hx,b,g,hg,rfl⟩ := a
      rw [flip x hx b g hg] at hz
      have o : IsOpen (B.D ∩ B.cell (!b) g ⁻¹' V) := B.cl.isOpen.inter
        (ov.preimage (g.continuous.comp (B.side_cont _)))
      have op : IsOpenMap (B.cell b g) := g.isOpenMap.comp (B.side_open b)
      refine mem_of_superset ((op _ o).mem_nhds (mem_image_of_mem _ ⟨hx,hz⟩)) ?_
      rintro _ ⟨y,⟨hy,vy⟩,rfl⟩
      change u (B.cell b g y) ∈ V
      rw [flip y hy b g hg]
      exact vy
    · rw [off _ a] at hz
      filter_upwards [B.active_closed.isOpen_compl.mem_nhds a,ov.mem_nhds hz] with w n v
      exact (show u w ∈ V from (off w n).symm ▸ v)
  have bound (z) : A.T B.l z (u z) := by
    by_cases a : B.Active z
    · obtain ⟨x,hx,b,g,hg,rfl⟩ := a
      rw [flip x hx b g hg]
      exact (A.tower _).equiv.trans ((A.tower _).equiv.symm (B.cell_move b hg x))
        (B.cell_move _ hg x)
    · rw [off _ a]
      exact (A.tower _).equiv.refl _
  have sets (V) (hv : V ∈ P) (z) : u z ∈ V ↔ z ∈ V := by
    by_cases a : B.Active z
    · obtain ⟨x,hx,b,g,hg,rfl⟩ := a
      rw [flip x hx b g hg]
      exact ((B.side_same b hx).1 g hg V hv).symm
    · rw [off _ a]
  have maps (i) (hi : i ≤ k) (z w) (r : A.T i z w) (a : B.Active z) :
      B.Active w ∧ A.T i (u z) (u w) := by
    obtain ⟨x,hx,b,g,hg,rfl⟩ := a
    obtain ⟨h,hh,rfl⟩ := p.cover _ _ ((A.tower k).equiv.trans
      (p.move g hg (B.side b x)) (A.mono hi r))
    refine ⟨⟨x,hx,b,h,hh,rfl⟩,?_⟩
    change A.T i (u (B.cell b g x)) (u (B.cell b h x))
    rw [flip x hx _ _ hg,flip x hx _ _ hh]
    exact ((B.side_same b hx).2 g hg h hh).2 i hi |>.mp r
  have old (i) (hi : i ≤ k) (z w) (r : A.T i z w) : A.T i (u z) (u w) := by
    by_cases a : B.Active z
    · exact (maps i hi _ _ r a).2
    have b : ¬ B.Active w := fun c => a (maps i hi _ _ ((A.tower _).equiv.symm r) c).1
    rwa [off z a,off w b]
  let h : X ≃ₜ X := ⟨⟨u,u,inv,inv⟩,cont,cont⟩
  refine ⟨h,⟨⟨B.l,bound⟩,sets,?_⟩,fun x hx => flip x hx false _ p.id⟩
  intro i hi z w
  refine ⟨fun e => ?_,old i hi _ _⟩
  have q := old i hi (u z) (u w) e
  rwa [inv z,inv w] at q

end Packet
end Paper9.Absorb
