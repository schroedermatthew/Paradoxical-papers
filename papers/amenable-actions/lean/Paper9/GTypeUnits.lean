import Paper9.GTypeSheets
import Paper9.TypeSlices

/-! §§2.1 and 3.2. A concrete quotient for the type semigroup of an
étale groupoid. Its representatives are clopen stacks placed on tag
zero in the two-tag full action. The sum is disjoint union, and
multiplication by a natural number repeats each sheet. -/

open Set TopologicalSpace
noncomputable section
namespace Paper9.Cut.Etale

variable {X D I J : Type} [TopologicalSpace X] [TopologicalSpace D] (E : Etale X D)

/-- The quotient by bijective clopen packings of the full action.
Theorems `common_units`, `units_eq` and `units_le` identify this
presentation with finite stacks of units and their arrow packings. -/
abbrev S : Type 1 := Types.Monoid (clopen_law (G := E.Full) (X := X × Bool))

variable [Finite I] [TopologicalSpace I] [DiscreteTopology I]

def ofUnits (A : Set (X × I)) (a : IsClopen A) : E.S :=
  Types.ofClopen E.Full (embed A) (embed_clopen a)

variable {A B : Set (X × I)}

/-- A fresh index gives disjoint copies even if the point sets overlap. -/
def unitSum (A : Set (X × I)) (B : Set (X × J)) : Set (X × (I ⊕ J)) :=
  {y | Sum.elim (fun i => (y.1,i) ∈ A) (fun j => (y.1,j) ∈ B) y.2}

section
variable [Finite J] [TopologicalSpace J] [DiscreteTopology J] {C : Set (X × J)}

lemma unitSum_clopen (a : IsClopen A) (c : IsClopen C) : IsClopen (unitSum A C) := by
  apply (Types.clopen_slices _).mpr
  rintro (i|j)
  · exact (Types.clopen_slices _).mp a i
  exact (Types.clopen_slices _).mp c j

/-- §2.1. On units, addition is disjoint union on distinct sheets. -/
theorem units_add (a : IsClopen A) (c : IsClopen C) :
    E.ofUnits A a + E.ofUnits C c = E.ofUnits (unitSum A C) (unitSum_clopen a c) := by
  unfold ofUnits Types.ofClopen Types.ofSet
  rw [Types.mk_add, Types.mk_eq]
  apply Types.permute E.Full (Equiv.refl (I ⊕ J))
  rintro _ (i|j) <;> exact Iff.rfl

end

def unitRows (A : Set (X × I)) (n : ℕ) : Set (X × (I × Fin n)) :=
  {y | (y.1,y.2.1) ∈ A}

omit [DiscreteTopology I] [Finite I] in
lemma unitRows_clopen (a : IsClopen A) (n : ℕ) : IsClopen (unitRows A n) :=
  a.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

/-- §2.1. The scalar action forms rows of copies, including zero rows. -/
theorem units_nsmul (a : IsClopen A) (n : ℕ) :
    n • E.ofUnits A a = E.ofUnits (unitRows A n) (unitRows_clopen a n) := by
  unfold ofUnits Types.ofClopen Types.ofSet
  rw [Types.mk_rows]
  rfl

/-- No positive number of copies of a nonempty stack fits into zero rows. -/
lemma units_le_zero (a : IsClopen A) (m : ℕ) :
    m • E.ofUnits A a ≤ 0 ↔ ∀ (_ : Fin m), A → False := by
  unfold ofUnits Types.ofClopen Types.ofSet
  rw [Types.mk_rows]
  constructor
  · rintro ⟨f,_⟩ i x
    exact Empty.elim (f ⟨((x.val.1,false),x.val.2,i),incl_mem x.property⟩).val.2
  intro h
  change Types.Into _ _ (Types.none _)
  let U := (Types.stack (embed A) ((Types.clopen_slices _).mp (embed_clopen a))).rows m
  have bad (x : U.Pt) : False := h x.val.2.2 ⟨(x.val.1.1,x.val.2.1),x.property.2⟩
  let f (x : U.Pt) : (Types.none (IsClopen : Set (X × Bool) → Prop)).Pt := (bad x).elim
  refine ⟨f,fun x => (bad x).elim,⟨⟨Empty,Empty.elim,Empty.elim,Empty.elim,Empty.elim,
    fun i => Empty.elim i,fun x => (bad x).elim,fun i => Empty.elim i⟩⟩⟩

end Paper9.Cut.Etale
