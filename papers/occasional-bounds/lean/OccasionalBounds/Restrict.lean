import OccasionalBounds.Balls

/-! # §5. Restriction to a Borel piece, with singletons elsewhere -/

open Set Filter
open scoped Classical
noncomputable section
namespace OccasionalBounds
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

/-- Keep the entire ambient space so all pieces can use the same parameters. -/
def restrict (E : Setoid X) (Y : X → Prop) : Setoid X where
  r x y := E.r x y ∧ (x = y ∨ Y x ∧ Y y)
  iseqv := by
    refine ⟨fun _ => ⟨E.refl _,Or.inl rfl⟩,fun h => ⟨E.symm h.1,h.2.imp Eq.symm And.symm⟩,?_⟩
    rintro x y z ⟨xy,e⟩ ⟨yz,g⟩
    refine ⟨E.trans xy yz,?_⟩
    rcases e with rfl|e
    · exact g
    rcases g with rfl|g
    · exact Or.inr e
    exact Or.inr ⟨e.1,g.2⟩

variable (Y : X → Prop)

def Listing.restrictTo (D : Listing E) (m : Measurable Y) : Listing (restrict E Y) where
  atIndex x n := if Y x ∧ Y (D.atIndex x n) then D.atIndex x n else x
  first x := by simp [D.first]
  borel i := Measurable.ite (m.and (m.comp (D.borel i))).setOf (D.borel i) measurable_id
  range_eq x := by
    ext y
    constructor
    · rintro ⟨n,rfl⟩
      simp only [mem_ofPred_eq]
      split
      · exact ⟨D.related _ _,.inr ‹_›⟩
      · exact (restrict E Y).refl _
    · rintro ⟨e,rfl|h⟩
      · exact ⟨0,by simp [D.first]⟩
      obtain ⟨n,hn⟩ := D.locate e
      exact ⟨n,by simp [hn,h]⟩

def Geometry.restrictTo [MeasurableEq X] (B : Geometry E) (m : Measurable Y) :
    Geometry (restrict E Y) where
  W n x := {y | y ∈ B.W n x ∧ (restrict E Y).r x y}
  finite n x := (B.finite n x).subset (fun _ h => h.1)
  borel n := by
    have e : (fun z : X × X => z.2 ∈ B.W n z.1 ∧ (restrict E Y).r z.1 z.2) =
        fun z => z.2 ∈ B.W n z.1 ∧ (z.1 = z.2 ∨ Y z.1 ∧ Y z.2) := by
      funext z
      exact propext ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,B.sub _ _ _ h.1,h.2⟩⟩
    exact e.symm ▸ (B.borel n).and ((measurable_fst.eq measurable_snd).or
      ((m.comp measurable_fst).and (m.comp measurable_snd)))
  sub _ _ _ h := h.2
  large x y h := (B.large _ _ h.1).mono fun _ a => ⟨a,h⟩
  self _ _ := ⟨B.self _ _,(restrict E Y).refl _⟩
  zero _ _ h := B.zero _ _ h.1
  symm h := ⟨B.symm h.1,(restrict E Y).symm h.2⟩
  mono e h := ⟨B.mono e h.1,h.2⟩
  triangle h g := ⟨B.triangle h.1 g.1,(restrict E Y).trans h.2 g.2⟩
end OccasionalBounds
