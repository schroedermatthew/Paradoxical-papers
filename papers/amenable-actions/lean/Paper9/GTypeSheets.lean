import Paper9.CoverPackDefs

/-! §3.2. On a stack with two tags, store the source tag in the
sheet index. Thus the clopen types of the full action can all be
represented by stacks on tag zero, including the empty stack. -/

open Set TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut.Etale

variable {X D I : Type} [TopologicalSpace X] [TopologicalSpace D] (E : Etale X D)

def padTag (A : Set (Units X I)) : Set (Units X (I × Bool)) :=
  {y | (y.1,y.2.1) ∈ A ∧ y.2.2 = false}

def untag (A : Set (Units X I)) : Set (X × (I × Bool)) :=
  {y | ((y.1,y.2.2),y.2.1) ∈ A}

def storeTag (b : Bool) : E.Deck (I × Bool) :=
  (if b then E.flip else 1, Equiv.prodCongr (Equiv.refl I) (Equiv.swap false b))

lemma storeTag_apply (x : X) (i : I) (b : Bool) :
    E.storeTag (I := I) b • ((x,b),(i,false)) = ((x,false),(i,b)) := by
  refine Prod.ext ?_ (Prod.ext rfl (Equiv.swap_apply_left _ _))
  cases b <;> rfl

variable [TopologicalSpace I] {A : Set (Units X I)}

lemma padTag_clopen (a : IsClopen A) : IsClopen (padTag A) :=
  (a.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
    ((isClopen_discrete {false}).preimage (continuous_snd.comp continuous_snd))

lemma untag_clopen (a : IsClopen A) : IsClopen (untag A) :=
  a.preimage ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
    (continuous_fst.comp continuous_snd))

/-- §3.2. The two tags can be made into extra sheets by a bijective
packing, using only a global tag flip and changes of sheet. -/
theorem packing_untag (A : Set (Units X I)) :
    ∃ p : Packing (E.Deck (I × Bool)) (padTag A) (embed (untag A)) (Fin 1) (Fin 1),
      ∀ y ∈ embed (untag A), ∃ x ∈ padTag A, (p.step 0 x).1 • x = y := by
  let f (_ : Fin 1) (y : Units X (I × Bool)) : E.Deck (I × Bool) × Fin 1 :=
    (E.storeTag y.1.2,0)
  have hit (i : Fin 1) (y : Units X (I × Bool)) (h : y ∈ padTag A) :
      (f i y).1 • y = ((y.1.1,false),(y.2.1,y.1.2)) := by
    rcases y with ⟨⟨x,b⟩,j,t⟩
    change ((x,b),j) ∈ A ∧ t = false at h
    rw [h.2]
    exact E.storeTag_apply _ _ _
  refine ⟨⟨f,?_,?_,?_⟩,?_⟩
  · intro i
    have c : IsLocallyConstant (fun y : Units X (I × Bool) => y.1.2) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro y
      exact (continuous_snd.comp continuous_fst).continuousAt
        ((isOpen_discrete {y.1.2}).mem_nhds (mem_singleton _))
    exact c.comp (fun b => (E.storeTag b,0))
  · intro i y h
    rw [hit i y h]
    exact ⟨rfl,h.1⟩
  · intro i j y z a b _ eq
    rw [hit i y a,hit j z b] at eq
    obtain ⟨l,r⟩ := Prod.mk.inj eq
    exact ⟨Subsingleton.elim _ _,Prod.ext
      (Prod.ext (Prod.mk.inj l).1 (Prod.mk.inj r).2)
      (Prod.ext (Prod.mk.inj r).1 (a.2.trans b.2.symm))⟩
  intro y h
  let x := ((y.1.1,y.2.2),(y.2.1,false))
  have a : x ∈ padTag A := ⟨h.2,rfl⟩
  refine ⟨x,a,(hit 0 x a).trans ?_⟩
  exact Prod.ext (Prod.ext rfl h.1.symm) rfl

end Paper9.Cut.Etale
