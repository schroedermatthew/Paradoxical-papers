import Mathlib.Dynamics.Minimal
import Mathlib.Topology.LocalAtTarget
import Paper6.Projections

/-! # The common set of unique lifts and rigidity (§§7.4–7.5)
The starting map over the base need not commute with the action. -/
namespace Paper6
open Set Function Topology
variable {Γ R Y T : Type} [Group Γ] [TopologicalSpace R] [TopologicalSpace Y]
  [TopologicalSpace T]

theorem protected_dense [BaireSpace R] {A : Type} [Countable A] (U : A → Set R)
    (op : ∀ i, IsOpen (U i)) (d : ∀ i, Dense (U i)) :
    Dense (⋂ i, U i) ∧ IsGδ (⋂ i, U i) :=
  ⟨dense_iInter_of_isOpen op d, IsGδ.iInter_of_isOpen op⟩

theorem exterior_point [CompactSpace Y] (S : ℕ → Set Y)
    (cl : ∀ n, IsClosed (S n)) (dec : ∀ n, S (n+1) ⊆ S n) (ne : ∀ n, (S n).Nonempty) :
    ∃ y, ∀ n, y ∈ S n := by
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S dec ne (cl 0).isCompact cl
  exact ⟨y,mem_iInter.mp hy⟩

omit [TopologicalSpace R] in
theorem dense_lifts [MulAction Γ Y] [MulAction.IsMinimal Γ Y] [MulAction Γ R]
    {D : Set R} (ne : D.Nonempty) (inv : ∀ (g : Γ) r, r ∈ D → g • r ∈ D)
    (p : Y → R) (onto : Surjective p) (eqv : ∀ (g : Γ) y, p (g • y) = g • p y) :
    Dense (p ⁻¹' D) := by
  obtain ⟨r,hr⟩ := ne
  obtain ⟨y,rfl⟩ := onto r
  apply (MulAction.dense_orbit Γ y).mono
  rintro _ ⟨g,rfl⟩
  exact show p (g • y) ∈ D by rw [eqv]; exact inv _ _ hr

/-- §7.4. The restriction to singleton fibers is a homeomorphism by closedness. -/
noncomputable def uniqueHomeo [CompactSpace T] [T2Space R]
    (p : C(T,R)) (onto : Surjective p) {D : Set R}
    (single : ∀ x y, p x ∈ D → p x = p y → x = y) : (p ⁻¹' D) ≃ₜ D := by
  have bij : Bijective (D.restrictPreimage p) :=
    ⟨fun x y h => Subtype.ext (single _ _ x.property (congrArg Subtype.val h)),
      onto.restrictPreimage _⟩
  let e := Equiv.ofBijective _ bij
  have q := (p.continuous.isClosedMap.restrictPreimage D).isQuotientMap
    p.continuous.restrictPreimage bij.2
  refine ⟨e, p.continuous.restrictPreimage, q.continuous_iff.mpr ?_⟩
  change Continuous (e.symm ∘ e)
  rw [e.symm_comp_self]
  exact continuous_id

namespace Diagram
variable {X : Rows → Type} [∀ I, TopologicalSpace (X I)]
  [CompactSpace Y] [∀ I, T2Space (X I)] (P : Diagram Y X)
  {I J : Rows} (π : ∀ K, X K → R) (r : Y → R)
  (base : ∀ K y, π K (P.q K y) = r y)
  {D : Set R} (dense : Dense (r ⁻¹' D))
  (single : ∀ K x y, π K x ∈ D → π K x = π K y → x = y)

omit [CompactSpace Y] [TopologicalSpace R] in
include base dense single in
theorem forced (f : C(X I, X J)) (hover : ∀ x, π J (f x) = π I x) :
    ∀ y, f (P.q I y) = P.q J y := by
  have h : (f ∘ P.q I) = P.q J := by
    refine Continuous.ext_on dense (f.continuous.comp (P.q I).continuous)
      (P.q J).continuous (fun y hy => ?_)
    apply single J
    · rw [comp_apply, hover, base]
      exact hy
    · rw [comp_apply, hover, base, base]
  exact congrFun h

def VariableRows : Prop :=
  ∀ k : ℕ+, ∃ y z, P.q ∅ y = P.q ∅ z ∧
    (∀ l : ℕ+, l ≠ k → P.q {l} y = P.q {l} z) ∧ P.q {k} y ≠ P.q {k} z

omit [TopologicalSpace R] in
include base dense single in
/-- Theorem B(c). A missing row contradicts equality on the full model. -/
theorem map_iff (varies : P.VariableRows) (I J : Rows) :
    (∃ f : C(X I, X J), ∀ x, π J (f x) = π I x) ↔ J ⊆ I := by
  constructor
  · rintro ⟨f,hf⟩ k hk
    by_contra hn
    obtain ⟨y,z,b,h,d⟩ := varies k
    have same := (P.ker I y z).mpr ⟨b, fun l hl => h l (by rintro rfl; contradiction)⟩
    have e := P.forced π r base dense single f hf
    exact d (((P.ker J y z).mp (by rw [← e, ← e, same])).2 k hk)
  · intro h
    refine ⟨P.drop h, fun x => ?_⟩
    obtain ⟨y,rfl⟩ := P.onto I x
    rw [drop_q, base, base]

omit [TopologicalSpace R] in
include base dense single in
theorem map_unique (h : J ⊆ I) (f : C(X I, X J)) (hover : ∀ x, π J (f x) = π I x) :
    f = P.drop h := by
  ext x
  obtain ⟨y,rfl⟩ := P.onto I x
  rw [P.forced π r base dense single f hover, drop_q]

end Diagram
end Paper6
