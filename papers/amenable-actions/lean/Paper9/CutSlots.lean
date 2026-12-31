import Paper9.CutCompose
import Mathlib.Data.Finset.Card

/-! §2.2. Which slots are used? Recording an extra slot makes the last one vacant everywhere. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} [ContinuousConstSMul G X]

def used (p : Packing G A B (Fin m) (Fin n)) (y : X) (j : Fin (n+1)) : Prop :=
  ∃ i x, x ∈ A ∧ (p.step i x).2.castSucc = j ∧ (p.step i x).1 • x = y

omit [ContinuousConstSMul G X] in
lemma last_unused (p : Packing G A B (Fin m) (Fin n)) (y : X) :
    ¬ used p y (Fin.last n) := by
  rintro ⟨i,x,_,e,_⟩
  exact Fin.castSucc_ne_last _ e

lemma used_lc [CompactSpace X] (ha : IsClopen A) (p : Packing G A B (Fin m) (Fin n)) :
    IsLocallyConstant (used p) := by
  refine vector _ fun j => ?_
  let T := ⋃ i, range (fun x => (p.step i x).1)
  let : Finite T := (finite_iUnion fun i => ((p.lc i).comp Prod.fst).range_finite).to_subtype
  let W (y : X) (k : Fin m × T) :=
    k.2.val⁻¹ • y ∈ A ∧ (p.step k.1 (k.2.val⁻¹ • y)).1 = k.2.val ∧
      (p.step k.1 (k.2.val⁻¹ • y)).2.castSucc = j
  have loc : IsLocallyConstant W := by
    refine vector _ fun k => ?_
    have c := continuous_const_smul (T := X) k.2.val⁻¹
    exact ((test ha).comp_continuous c).comp₂ ((p.lc k.1).comp_continuous c)
      (fun a t => a ∧ t.1 = k.2.val ∧ t.2.castSucc = j)
  have e (y) : used p y j ↔ ∃ k, W y k := by
    constructor
    · rintro ⟨i,x,hx,he,rfl⟩
      refine ⟨(i,⟨_,mem_iUnion.mpr ⟨i,mem_range_self x⟩⟩),?_⟩
      simp only [W,inv_smul_smul]
      exact ⟨hx,trivial,he⟩
    · rintro ⟨k,hx,hg,he⟩
      exact ⟨k.1,_,hx,he,by rw [hg,smul_inv_smul]⟩
  simp_rw [e]
  exact loc.comp (fun a => ∃ k, a k)

end Paper9.Cut
