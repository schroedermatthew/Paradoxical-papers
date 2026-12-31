import Paper6.FlowPaths

/-! # §§4.1, 5.4, 9.2. Forgetting formal loops

The slots used in the continuity arguments include all labels, even at
inputs where they become loops. The network used for counting can drop
them. Cuts and protected components are unchanged.
-/

noncomputable section
namespace Paper6.Flow.Network
open Classical Finset Relation

variable {V E : Type} (G : Network V E)

abbrev Nonloop := {e : E // G.src e ≠ G.dst e}

def loopless : Network V G.Nonloop where
  src e := G.src e.val
  rev e := ⟨G.rev e.val,by rw [G.reverse]; exact Ne.symm e.property⟩
  invol e := Subtype.ext (G.invol e.val)
  out x := (G.out x).subtype (fun e => G.src e ≠ G.dst e)
  mem x e := Finset.mem_subtype.trans (G.mem _ _)
  component := G.component
  stays e := G.stays e.val

theorem no_loop (e : G.Nonloop) : G.loopless.src e ≠ G.loopless.dst e := e.property

theorem boundary_image (U : Finset V) :
    (G.loopless.boundary U).image Subtype.val = G.boundary U := by
  ext e
  rw [mem_image,G.mem_boundary]
  constructor
  · rintro ⟨d,h,rfl⟩
    exact (G.loopless.mem_boundary _ _).mp h
  rintro ⟨a,b⟩
  have ne : G.src e ≠ G.dst e := fun h => b (h ▸ a)
  exact ⟨⟨e,ne⟩,(G.loopless.mem_boundary _ _).mpr ⟨a,b⟩,rfl⟩

theorem loopless_card (U : Finset V) :
    (G.loopless.boundary U).card = (G.boundary U).card := by
  rw [← G.boundary_image U,card_image_of_injective _ Subtype.val_injective]

/-- The exact expansion inequality needed for repair is insensitive to loops. -/
theorem loopless_expands (C k : ℤ) (P : Set V) :
    G.loopless.expands C k P ↔ G.expands C k P := by
  have eq (U : Finset V) :
      ((G.loopless.boundary U).filter fun e => G.loopless.dst e ∈ P).card =
      ((G.boundary U).filter fun e => G.dst e ∈ P).card := by
    rw [← G.boundary_image U,filter_image,card_image_of_injective _ Subtype.val_injective]
    rfl
  simp only [expands,G.loopless_card,eq]

theorem loopless_small (P : Set V) (m : ℕ) (h : G.loopless.small P m) : G.small P m := by
  intro x hx
  obtain ⟨T,ht,hs⟩ := h _ hx
  refine ⟨T,ht,fun y hy => hs ?_⟩
  change ReflTransGen _ _ _ at hy
  induction hy with
  | refl => exact ReflTransGen.refl
  | @tail u v _ e ih =>
    by_cases eq : u = v
    · exact eq ▸ ih
    obtain ⟨⟨d,a,b⟩,hu,hv⟩ := e
    have hn : G.src d ≠ G.dst d := by rwa [a,b]
    exact ReflTransGen.tail ih ⟨⟨⟨d,hn⟩,a,b⟩,hu,hv⟩

end Paper6.Flow.Network
