import Paper6.MarkPattern
import Paper5.ColorMinimal

/-!
# Recurrence and protection, §§6.3 and 7.4

The stage n+1 installs scale n (using zero-based indices). Each visit
may be required to have arbitrarily large scale. This gives protection
of any specified row at any specified site.
-/

noncomputable section
namespace Paper6
open Classical Set Topology Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B W : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B] [MulAction Γ W]
  {S : Finset Γ} {D : Proper S} {J : ℕ → Shape Γ} {E : ℕ → Set B}
  {R : Readings Γ B W} {Y : ℕ → SubMulAction Γ W} {X : SubMulAction Γ W}
  {t : ℕ → Test Γ B}

/-- The finite-stage facts used in the recurrence proof. Stages need
not have mutually consistent rules for choosing marks. -/
structure MarkStages (D : Proper S) (J : ℕ → Shape Γ) (E : ℕ → Set B)
    (R : Readings Γ B W) (Y : ℕ → SubMulAction Γ W) (t : ℕ → Test Γ B) : Prop where
  repeats : Test.Repeats t
  shift : ∀ (g : Γ) y n, 1 ∈ R.mark (g⁻¹ • y) n ↔ g ∈ R.mark y n
  geo : ∀ n, Geometry D J (n+1)
  ball : ∀ n v, D.d 1 v ≤ n+1 → v ∈ (J n).B
  openE : ∀ n, IsOpen (E n)
  nonemptyE : ∀ n, (E n).Nonempty
  nested : ∀ n, ∀ y ∈ Y (n+1), Nested J (R.mark y) (n+1)
  sep : ∀ n, ∀ y ∈ Y (n+1), Separated D J (R.mark y) (n+1)
  cov : ∀ n, ∀ y ∈ Y (n+1), Covers D J (R.mark y) (sites Γ E (R.base y)) (n+1)
  data : ∀ n, let U := Test.chosen R (t n) n (Y n)
              ∃ w ∈ Y n, Witness R J U n w ∧
                ∀ y ∈ Y (n+1), 1 ∈ R.mark y n → AtCenter R J U n w y

namespace MarkStages

theorem forces (s : MarkStages D J E R Y t) (n : ℕ)
    (y : W) (hy : y ∈ Y (n+1)) (g : Γ) (hg : g ∈ R.mark y n) :
    g⁻¹ • y ∈ R.cylinder (Test.chosen R (t n) n (Y n)) := by
  obtain ⟨w,_,hw,pat⟩ := s.data n
  exact forces16 (s.geo n) hw _ (fun u z => s.shift u z n)
    (s.nested n) (s.sep n) pat _ hy _ hg

/-- The point obtained by moving a center to 1 satisfies both the
cylinder and the centered mark test. -/
theorem late_visit [MulAction.IsMinimal Γ B] (s : MarkStages D J E R Y t)
    (lim : (X : Set W) = ⋂ n, (Y n : Set W)) (T : Test Γ B)
    (h : (R.cylinder T ∩ (X : Set W)).Nonempty) (m : ℕ) :
    ∃ n ≥ m, ∀ y ∈ Y (n+1), ∃ g : Γ,
      g⁻¹ • y ∈ R.cylinder T ∧ 1 ∈ R.mark (g⁻¹ • y) n := by
  obtain ⟨n,le,eq,ready⟩ := s.repeats.late T m
  obtain ⟨x,xt,hx⟩ := h
  rw [lim] at hx
  have pick : Test.chosen R (t n) n (Y n) = T := by
    have ne : (R.cylinder T ∩ (Y n : Set W)).Nonempty := ⟨x,xt,mem_iInter.mp hx n⟩
    simp [eq,Test.chosen,ready,ne]
  refine ⟨n,le,fun y hy => ?_⟩
  obtain ⟨u,hu⟩ := (s.openE n).exists_smul_mem Γ (R.base y) (s.nonemptyE n)
  have a : u⁻¹ ∈ sites Γ E (R.base y) n := by simpa [sites] using hu
  obtain ⟨g,hg,_⟩ := s.cov n _ hy n (Nat.lt_succ_self _) u⁻¹ a
  exact ⟨g,by rw [← pick]; exact s.forces n y hy g hg,(s.shift g y n).mpr hg⟩

variable [TopologicalSpace W] [ZeroDimensionalSpace B]

/-- Minimality of the intersection from recurrence of all surviving tests. -/
theorem minimal [MulAction.IsMinimal Γ B] (s : MarkStages D J E R Y t)
    (lim : (X : Set W) = ⋂ n, (Y n : Set W)) (h : IsInducing R.record) :
    MulAction.IsMinimal Γ X := by
  let O : ℕ → Set (Set W) := fun n =>
    {V | ∀ y ∈ Y n, ∃ g : Γ, g⁻¹ • y ∈ V}
  apply Paper5.StageLimit.minimal_of_hits lim O
  · intro U hu x hx hx'
    obtain ⟨T,ht,sub⟩ := R.basis h hu hx'
    obtain ⟨n,_,visits⟩ := s.late_visit lim T ⟨x,ht,hx⟩ 0
    refine ⟨n+1,R.cylinder T,?_,ht,sub⟩
    intro y hy
    obtain ⟨g,hg,_⟩ := visits y hy
    exact ⟨g,hg⟩
  exact fun _ _ hv _ => hv

/-- §7.4. On the factor retaining the marks, each individual protection
test is open and dense. -/
theorem mark_open_dense [MulAction.IsMinimal Γ B] (s : MarkStages D J E R Y t)
    (lim : (X : Set W) = ⋂ n, (Y n : Set W)) (h : IsInducing R.record)
    {Z : Type} [TopologicalSpace Z] (p : C(X,Z)) (onto : Function.Surjective p)
    (M : Z → ℕ → Set Γ) (marks : ∀ x : X, M (p x) = R.mark x.val)
    (op : ∀ i g, IsOpen {z | g ∈ M z i}) (k : ℕ) (v : Γ) :
    IsOpen {z | v ∈ ⋃ n, protectedAt J (M z) k n} ∧
      Dense {z | v ∈ ⋃ n, protectedAt J (M z) k n} := by
  constructor
  · refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    obtain ⟨n,i,hk,hi,g,hg,hv⟩ := mem_iUnion.mp hz
    exact Filter.mem_of_superset ((op i g).mem_nhds hg)
      (fun _ h' => mem_iUnion.mpr ⟨n,i,hk,hi,g,h',hv⟩)
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨z,hz⟩
  obtain ⟨x,rfl⟩ := onto z
  obtain ⟨V,hv,eq⟩ := isOpen_induced_iff.mp (hu.preimage p.continuous)
  have px : x.val ∈ V := show x ∈ Subtype.val ⁻¹' V by rw [eq]; exact hz
  obtain ⟨T,xt,sub⟩ := R.basis h hv px
  obtain ⟨n,le,visits⟩ := s.late_visit lim T ⟨x.val,xt,x.property⟩ (max k (D.d 1 v))
  have hx : x.val ∈ Y (n+1) := mem_iInter.mp (lim ▸ x.property : x.val ∈ ⋂ n, (Y n : Set W)) _
  obtain ⟨g,hg,mem⟩ := visits x.val hx
  let y : X := g⁻¹ • x
  have py : y ∈ p ⁻¹' U := by rw [← eq]; exact sub hg
  refine ⟨p y,py,?_⟩
  change v ∈ ⋃ t, protectedAt J (M (p y)) k t
  rw [marks]
  refine mem_iUnion.mpr ⟨n+1,n,(le_max_left _ _).trans le,Nat.lt_succ_self _,1,mem,?_⟩
  exact (mem_hole J _ _ _).mpr ⟨v,s.ball n v (by omega),one_mul _⟩

end MarkStages

end Paper6
