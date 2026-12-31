import Paper9.CoverPack

/-! §3.2. Passing from bisections on the source to full motions
and back also preserves surjectivity. Thus the tag-zero model
detects equality of types as well as packing order. -/

open Set TopologicalSpace
namespace Paper9.Cut.Etale

variable {X D I : Type} [TopologicalSpace X] [TopologicalSpace D]
    {E : Etale X D} [TopologicalSpace I] [DiscreteTopology I]
    {A B : Set (X × I)} {m n : ℕ}

/-- Every target point, with its row, occurs as an output. -/
def ArrowPacking.Onto (p : E.ArrowPacking A B m n) : Prop :=
  ∀ j (y : X × I), y ∈ B → ∃ i, ∃ x : A, p.row i x = j ∧
    (E.dst (p.arrow i x),p.sheet i x) = y

omit [DiscreteTopology I] in
lemma Tracks.onto_iff {p : E.ArrowPacking A B m n}
    {q : Packing (E.Deck I) (embed A) (embed B) (Fin m) (Fin n)}
    (h : Tracks p q) :
    p.Onto ↔ ∀ j y, y ∈ embed B → ∃ i x, x ∈ embed A ∧
      (q.step i x).2 = j ∧ (q.step i x).1 • x = y := by
  constructor
  · intro sur j y hy
    obtain ⟨v,rfl⟩ := of_embed hy
    obtain ⟨i,x,row,hit⟩ := sur j v.val v.property
    exact ⟨i,incl x.val,incl_mem x.property,(h i x).2.1.trans row,
      (h i x).2.2.trans (congrArg incl hit)⟩
  intro sur j y hy
  obtain ⟨i,x,hx,row,hit⟩ := sur j (incl y) (incl_mem hy)
  obtain ⟨u,rfl⟩ := of_embed hx
  exact ⟨i,u,(h i u).2.1.symm.trans row,incl_inj ((h i u).2.2.symm.trans hit)⟩

/-- §3.2. A bijective packing between two stacks of units is
equivalent to a bijective packing between their tag-zero images. -/
theorem bijective_iff [Finite I] [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X]
    (a : IsClopen A) :
    (∃ p : E.ArrowPacking A B 1 1, p.Onto) ↔
    ∃ q : Packing (E.Deck I) (embed A) (embed B) (Fin 1) (Fin 1),
      ∀ y ∈ embed B, ∃ x ∈ embed A, (q.step 0 x).1 • x = y := by
  constructor
  · rintro ⟨p,sur⟩
    obtain ⟨q,h⟩ := track_up a (by decide : 0 < 1) p
    refine ⟨q,fun y hy => ?_⟩
    obtain ⟨i,x,a,_,e⟩ := h.onto_iff.mp sur 0 y hy
    exact ⟨x,a,Subsingleton.elim i 0 ▸ e⟩
  rintro ⟨q,sur⟩
  obtain ⟨p,h⟩ := track_down q
  refine ⟨p,h.onto_iff.mpr (fun j y hy => ?_)⟩
  obtain ⟨x,a,e⟩ := sur y hy
  exact ⟨0,x,a,Subsingleton.elim _ _,e⟩

end Paper9.Cut.Etale
