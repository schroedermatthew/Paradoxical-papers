import RandomFinitePartitions.Results
import Mathlib.Topology.Maps.Proper.Basic

/-! # §3.1. The row infimum is attained, even on an infinite subset -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical unitInterval
noncomputable section
namespace RandomFinitePartitions.Fixed

theorem closed_all {A T : Type} [TopologicalSpace T] {P : A → T → Prop}
    (h : ∀ a, IsClosed {t | P a t}) : IsClosed {t | ∀ a, P a t} := by
  rw [show {t | ∀ a, P a t} = ⋂ a, {t | P a t} by ext; simp]
  exact isClosed_iInter h

theorem closed_and {T : Type} [TopologicalSpace T] {P Q : T → Prop}
    (a : IsClosed {t | P t}) (b : IsClosed {t | Q t}) :
    IsClosed {t | P t ∧ Q t} := a.inter b

theorem minimum {A : ℝ → Prop} {T : Type} [TopologicalSpace T] [CompactSpace T]
    (exists' : ∃ t, A t) (pos : ∀ t, A t → 0 ≤ t) (P : ℝ × T → Prop)
    (closed : IsClosed {t | P t}) (eq : ∀ t, A t ↔ ∃ x, P (t,x)) : A (opt A) := by
  have h : {t | A t} = Prod.fst '' {t | P t} := by
    ext t
    rw [mem_ofPred_eq,eq]
    exact ⟨fun ⟨x,k⟩ => ⟨(t,x),k,rfl⟩,by rintro ⟨⟨t,x⟩,k,rfl⟩; exact ⟨x,k⟩⟩
  have c : IsClosed {t | A t} := h.symm ▸ isClosedMap_fst_of_compactSpace _ closed
  exact c.csInf_mem exists' ⟨0,fun t => pos t⟩

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}
theorem row_minimum (B : Geometry E) (r S : ℕ) (Y : Set X) :
    Rows B r S Y (opt (Rows B r S Y)) := by
  let V := X → X → I
  let p (u : V) (x z : X) := if z ∈ B.W S x then (u x z : ℝ) else 0
  let P (t : ℝ × V) := 0 ≤ t.1 ∧ (∀ x : ↥Y, (∑' z, p t.2 x.val z) = 1) ∧
    ∀ x : ↥Y, ∀ y : ↥(Y ∩ B.W r x.val), dist (p t.2 x.val) (p t.2 y.val) ≤ t.1
  have cont (x z) : Continuous (fun t : ℝ × V => p t.2 x z) := by
    unfold p
    by_cases e : z ∈ B.W S x
    · simp only [ite_eq_left e]
      exact continuous_subtypeVal.comp ((continuous_apply z).comp
        ((continuous_apply x).comp continuous_snd))
    simp only [ite_eq_right e]
    exact continuous_const
  have off (u : V) (x z) (n : z ∉ B.W S x) : p u x z = 0 := ite_eq_right n
  apply minimum ⟨2,restrict B r S Y _ (dirac B r S)⟩ (fun _ h => h.1) P
  · refine closed_and (isClosed_le continuous_const continuous_fst) (closed_and
      (closed_all fun x => isClosed_eq ?_ continuous_const)
      (closed_all fun x => closed_all fun y => isClosed_le ?_ continuous_fst))
    · have e (t : ℝ × V) : (∑' z, p t.2 x.val z) =
          ∑ z ∈ (B.finite S x.val).toFinset, p t.2 x.val z :=
        tsum_eq_sum fun z n => off _ _ z (fun e => n ((Set.Finite.mem_toFinset _).mpr e))
      simp_rw [e]
      exact continuous_finsetSum _ fun z _ => cont _ _
    · let F := (B.finite S x.val).union (B.finite S y.val)
      have e (t : ℝ × V) : dist (p t.2 x.val) (p t.2 y.val) =
          ∑ z ∈ F.toFinset, |p t.2 x.val z - p t.2 y.val z| := by
        apply tsum_eq_sum
        intro z n
        have h : z ∉ B.W S x.val ∪ B.W S y.val := fun k => n (F.mem_toFinset.mpr k)
        simp [off _ _ _ (fun k => h (.inl k)),off _ _ _ (fun k => h (.inr k))]
      simp_rw [e]
      exact continuous_finsetSum _ fun z _ => ((cont _ _).sub (cont _ _)).abs
  intro t
  constructor
  · rintro ⟨l,q,k,h⟩
    have b (x : X) (a : x ∈ Y) (z) : q x z ∈ Set.Icc (0:ℝ) 1 := by
      obtain ⟨o,g,c⟩ := k x a
      have s : HasSum (q x) (∑ z ∈ (B.finite S x).toFinset, q x z) := hasSum_sum_of_ne_finset_zero (s := (B.finite S x).toFinset)
        (f := q x) (fun z n => g z fun m => n ((Set.Finite.mem_toFinset _).mpr m))
      exact ⟨o _,(s.summable.le_tsum z (fun i _ => o i)).trans c.le⟩
    let u : V := fun x z => if a : x ∈ Y then ⟨q x z,b x a z⟩ else 0
    have eq (x : ↥Y) : p u x.val = q x.val := by
      funext z
      by_cases e : z ∈ B.W S x.val
      · simp [p,u,e,x.prop]
      rw [off _ _ _ e,(k _ x.prop).2.1 _ e]
    refine ⟨u,l,fun x => ?_,fun x y => ?_⟩
    · rw [eq]; exact (k _ x.prop).2.2
    · rw [eq,eq ⟨y.val,y.prop.1⟩]
      exact h _ x.prop _ y.prop.1 y.prop.2
  rintro ⟨u,l,b,k⟩
  exact ⟨l,p u,fun x hx => ⟨fun z => ite_nonneg (u x z).prop.1 le_rfl,off u x,b ⟨x,hx⟩⟩,
    fun x a y h e => k ⟨x,a⟩ ⟨y,h,e⟩⟩

end RandomFinitePartitions.Fixed
