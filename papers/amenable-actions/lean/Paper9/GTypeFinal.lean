import Paper9.GTypeAmple
import Paper9.GTypeUnits
import Paper9.TypeOrder
import Paper9.GTypePacking
import Paper9.TypeClopen
import Paper9.CoverFinal

/-! Theorem B(b). The tag-zero representatives present the groupoid
type semigroup. On common sheets the quotient tests reduce exactly
to packings by compact open bisections, with no restriction on isotropy. -/

open Set TopologicalSpace
noncomputable section
namespace Paper9.Cut.Etale
variable {X D I : Type} [TopologicalSpace X] [TopologicalSpace D]
    [CompactSpace X] (E : Etale X D)
    [Finite I] [TopologicalSpace I] [DiscreteTopology I]

/-- Move both tags into the stack of sheets, freeing the second tag. -/
lemma to_units (A : Set (Units X I)) (a : IsClopen A) :
    Types.ofClopen E.Full A a = E.ofUnits (untag A) (untag_clopen a) := by
  refine (Types.pad_clopen E.Full A a (padTag_clopen a)).trans ?_
  exact (Types.clopen_eq_iff E.Full _ _ (padTag_clopen a)
    (embed_clopen (untag_clopen a))).mpr (E.packing_untag A)

/-- §§2.1, 3.2. Any pair of types has representatives by clopen
subsets of the same finite stack of units. -/
theorem common_units (s t : E.S) :
    ∃ (J : Type) (_ : Finite J) (_ : TopologicalSpace J) (_ : DiscreteTopology J)
      (A B : Set (X × J)) (a : IsClopen A) (b : IsClopen B),
      s = E.ofUnits A a ∧ t = E.ofUnits B b := by
  obtain ⟨J,fin,A,B,u,v,p,q⟩ := Types.common _ s t
  let : TopologicalSpace J := ⊥
  let : DiscreteTopology J := ⟨rfl⟩
  have a := (Types.clopen_slices A).mpr u
  have b := (Types.clopen_slices B).mpr v
  exact ⟨J × Bool,inferInstance,inferInstance,inferInstance,untag A,untag B,
    untag_clopen a,untag_clopen b,p.trans (E.to_units A a),q.trans (E.to_units B b)⟩

omit [CompactSpace X] in
/-- The preorder is the algebraic order on this quotient. -/
theorem units_algebraic (s t : E.S) : s ≤ t ↔ ∃ r : E.S, s + r = t :=
  Types.le_iff_add _ _ _

variable [T2Space X] [ZeroDimensionalSpace X]
    {A B : Set (X × I)}

/-- On the common stack, equality means bijective arrow packing. -/
theorem units_eq (a : IsClopen A) (b : IsClopen B) :
    E.ofUnits A a = E.ofUnits B b ↔ ∃ p : E.ArrowPacking A B 1 1, p.Onto :=
  (Types.clopen_eq_iff E.Full _ _ (embed_clopen a) (embed_clopen b)).trans
    (bijective_iff a).symm

/-- All copy counts, including zero. Arrow instructions have the
actual source as domain, so zero target rows need no default action. -/
theorem units_le (a : IsClopen A) (b : IsClopen B) (m n : ℕ) :
    m • E.ofUnits A a ≤ n • E.ofUnits B b ↔ E.ArrowFits A B m n := by
  by_cases pos : 0 < n
  · exact (Types.clopen_iff E.Full _ _ (embed_clopen a) (embed_clopen b) m n pos).trans
      (arrow_iff a pos).symm
  obtain rfl := Nat.eq_zero_of_not_pos pos
  rw [zero_smul,E.units_le_zero]
  constructor
  · intro h
    refine ⟨⟨fun i x => (h i x).elim,fun i x => (h i x).elim,fun i x => (h i x).elim,
      ?_,?_,?_,fun i x => (h i x).elim,fun i x => (h i x).elim,
      fun i _ x => (h i x).elim⟩⟩
    · intro i
      exact continuous_iff_continuousAt.mpr fun x => (h i x).elim
    · intro i
      rw [IsLocallyConstant.iff_eventually_eq]
      exact fun x => (h i x).elim
    · intro i
      rw [IsLocallyConstant.iff_eventually_eq]
      exact fun x => (h i x).elim
  rintro ⟨p⟩ i x
  exact Fin.elim0 (p.row i x)

theorem units_order (a : IsClopen A) (b : IsClopen B) :
    E.ofUnits A a ≤ E.ofUnits B b ↔ E.ArrowFits A B 1 1 := by
  simpa only [one_smul] using E.units_le a b 1 1

end Paper9.Cut.Etale

namespace Paper9.Printed
open Cut

/-- Theorem B(b), on the type semigroup itself, with ampleness
expressed by a basis of compact open bisections. -/
theorem theoremBb {X D : Type} [TopologicalSpace X] [TopologicalSpace D]
    [T2Space X] [CompactSpace X] [LocallyCompactSpace D] [T2Space D]
    (E : Etale X D) (a : E.Ample) (h : E.TopAmenable) :
    ∀ s t : E.S, ∀ n : ℕ, 0 < n → (n+1) • s ≤ n • t → s ≤ t := by
  have : ZeroDimensionalSpace X := E.locallyCompact_ample_iff.mp ⟨inferInstance,a⟩
  intro s t n pos
  obtain ⟨I,fin,top,disc,A,B,a,b,rfl,rfl⟩ := E.common_units s t
  intro p
  exact (E.units_order a b).mpr
    (Paper9.theoremBb' E h I A B a b n pos ((E.units_le a b _ _).mp p))

end Paper9.Printed
