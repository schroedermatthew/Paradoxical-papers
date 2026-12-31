import Mathlib.SetTheory.Cardinal.Free
import Paper5.ExteriorPlace
import Paper5.ExteriorGroveLimit

/-!
# One bit per positive generator (§§1.3 and 13.4)

A symbol lists the bits on the positive steps. Antisymmetry determines
all negative steps, so the resulting subshift remembers the whole flow.
-/

noncomputable section
namespace Paper5.Exterior
open Reduction Paper1 Classical

variable {G : Type} [Group G] {k : ℕ} (d : Basis G k)

def bits (A : Stage d.S k 1) : C(A,Shift G (Index k)) :=
  ⟨fun x v i => decide ((x.val.val v (d.pos i)).val = 1),by
    refine continuous_pi fun v => continuous_pi fun i => ?_
    have h : Continuous (fun x : A => (x.val.val v (d.pos i)).val) :=
      continuous_subtypeVal.comp ((continuous_apply _).comp
        ((FlowSpace.continuous_at_vertex v).comp continuous_subtypeVal))
    exact (show Continuous (fun a : ℤ => decide (a = 1)) from continuous_of_discreteTopology).comp h⟩

theorem bits_injective {A : Stage d.S k 1}
    (hb : (A : Set (Space d.S k 1)) ⊆ (binary d : Set (Space d.S k 1))) :
    Function.Injective (bits d A) := by
  intro x y e
  have pos (v i) : (x.val.val v (d.pos i)).val = (y.val.val v (d.pos i)).val := by
    have h := congrFun (congrFun e v) i
    change decide ((x.val.val v (d.pos i)).val = 1) =
      decide ((y.val.val v (d.pos i)).val = 1) at h
    have hx := hb x.property v i
    have hy := hb y.property v i
    simp only [decide_eq_decide] at h
    omega
  apply Subtype.ext
  apply Subtype.ext
  funext v s
  apply Subtype.ext
  by_cases h : s ∈ d.S
  · obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp h
    cases b
    · have hx := x.val.property.2.1 v _ (d.mem (i,false))
      have hy := y.val.property.2.1 v _ (d.mem (i,false))
      rw [Basis.step_false,inv_inv] at hx hy
      rw [Basis.step_false]
      exact neg_injective (hx.symm.trans ((pos _ _).trans hy))
    exact pos _ _
  exact (x.val.property.1 v s h).trans (y.val.property.1 v s h).symm

/-- The binary form of the finite-period subshift assertion in Theorem D.
Its points are exactly the positive-edge records of a closed minimal
family of flows of divergence k. The same period holds after product
with the color space, and after product with a suitable free Cantor action. -/
theorem binary_subshift [Countable G] (φ : FreeGroup Bool →* G)
    (inj : Function.Injective φ) (k : ℕ) (hk : 2 ≤ k) :
    let d := basis φ inj k
    ∃ A : Stage d.S k 1, IsClosed (A : Set (Space d.S k 1)) ∧ Nonempty A ∧
      MulAction.IsMinimal G A ∧ (A : Set (Space d.S k 1)) ⊆ (binary d : Set (Space d.S k 1)) ∧
      period G A = k ∧ period G (A × ColorSpace G) = k ∧
      ∃ N : SubMulAction G (Shift G (Index k)),
        (N : Set (Shift G (Index k))) = Set.range (bits d A) ∧
        IsClosed (N : Set (Shift G (Index k))) ∧ Nonempty N ∧ MulAction.IsMinimal G N ∧
        period G N = k ∧ ∃ (X : Type) (_ : TopologicalSpace X) (_ : IsCantor X)
          (_ : MulAction G X) (_ : ContinuousConstSMul G X),
          IsFreeAction G X ∧ period G (N × X) = k := by
  let d := basis φ inj k
  have : Infinite G := Infinite.of_injective φ inj
  have : Nonempty (ColorSpace G) := (ColorSpace.universal G).1
  obtain ⟨Y,h,bin⟩ := retained_binary (placement G) φ inj k hk
  obtain ⟨A,cl,ne,min,p,q,B,hB,sub⟩ := retained_limit d.symm h
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp cl.isCompact
  have hb := sub.trans (bin B hB)
  exact ⟨A,cl,ne,min,hb,p,q,shift_image (G := G) (Z := ColorSpace G) ColorSpace.free p q (bits d A)
    (bits_injective d hb) (fun _ _ => rfl)⟩

theorem free_subshift [Countable G] (φ : FreeGroup Bool →* G)
    (inj : Function.Injective φ) (k : ℕ) (hk : 2 ≤ k) : Subshift G k := by
  obtain ⟨_,_,_,_,_,_,_,N,_,hN⟩ := binary_subshift φ inj k hk
  exact ⟨Index k,inferInstance,N,hN⟩

end Paper5.Exterior
