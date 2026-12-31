import Paper9.CoverPackDown

/-! §3.2. Packing equivalence and comparison transfer for étale
groupoids. The extra Boolean sheet makes every isotropy arrow
available in the full group, including nontrivial isotropy. -/
open Set Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut.Etale
variable {X D I : Type} [TopologicalSpace X] [TopologicalSpace D]
    {E : Etale X D} {A B : Set (X × I)} {m n : ℕ}

variable [TopologicalSpace I] [DiscreteTopology I] [Finite I]
    [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X]

lemma track_up (a : IsClopen A) (pos : 0 < n) (p : E.ArrowPacking A B m n) :
    ∃ q : Packing (E.Deck I) (embed A) (embed B) (Fin m) (Fin n), Tracks p q := by
  choose f lc spec using fun i => choose_near a (p.correct i) (1,⟨0,pos⟩) (p.local_instruction i)
  let step (i) := f i ∘ forget
  have hit (i) (x : A) :
      (step i (incl x.val)).1 • incl x.val = incl (E.dst (p.arrow i x),p.sheet i x) :=
    (spec i x).2.2
  refine ⟨⟨step,fun i => (lc i).comp_continuous forget_continuous,?_,?_⟩,spec⟩
  · intro i w h
    obtain ⟨x,rfl⟩ := of_embed h
    rw [hit]
    exact incl_mem (p.into _ _)
  intro i j u v hu hv
  obtain ⟨x,rfl⟩ := of_embed hu
  obtain ⟨y,rfl⟩ := of_embed hv
  intro e q
  rw [hit,hit] at q
  obtain ⟨z,s⟩ := Prod.mk.inj (incl_inj q)
  have r : p.row i x = p.row j y :=
    (spec i x).2.1.symm.trans (e.trans (spec j y).2.1)
  obtain ⟨a,b⟩ := p.inj i j x y r s z
  exact ⟨a,b ▸ rfl⟩

theorem packing_of_arrow (a : IsClopen A) (pos : 0 < n) (p : E.ArrowPacking A B m n) :
    Fits (E.Deck I) (embed A) (embed B) m n :=
  ⟨(track_up a pos p).choose⟩

theorem arrow_iff (a : IsClopen A) (pos : 0 < n) :
    E.ArrowFits A B m n ↔ Fits (E.Deck I) (embed A) (embed B) m n :=
  ⟨fun ⟨p⟩ => packing_of_arrow a pos p,fun ⟨p⟩ => arrow_of_packing p⟩

/-- §3.2. Unperforation of the deck action yields comparison for
the étale groupoid on all finite sheet amplifications. -/
theorem comparison (h : Unperforated (E.Deck I) (Units X I)) : E.ArrowComparison I := by
  intro A B a b n pos p
  exact (arrow_iff a (by decide : 0 < 1)).mpr
    (h _ _ (embed_clopen a) (embed_clopen b) n pos ((arrow_iff a pos).mp p))

end Paper9.Cut.Etale
