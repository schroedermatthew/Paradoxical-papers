import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Paper8.GreedyPlay

/-! Paper 8, Lemma 1. The two specializations state equation (4) and
the point test. Both are instances of the same construction. -/

open Finset
open scoped Classical
noncomputable section
namespace Paper8

variable {J G X L : Type} [Group G] [MulAction G X] [Fintype J]
    (D : J → Finset G) (l : J → G → L)
    {A U : J → Set X} {C O : Set X}

namespace Greedy

theorem move_test (j : J) (x : X)
    (lt : (∑ i, ((diffs D l i j).filter fun g => g • x ∈ U i).card) <
      ((D j).filter fun b => b • x ∈ C).card) :
    Advantage D l U (fun _ => C) j x := by
  refine ⟨G,inferInstance,(fun g : G => g • x),1,(fun g h => mul_smul g h x),one_smul _ _,?_⟩
  have inj : Function.Injective (fun b : G => (l j b, b • (1:G))) := by
    intro a b e
    simpa using (show a*1 = b*1 from congrArg Prod.snd e)
  rw [sources,card_sigma,targets,filter_image,card_image_of_injective _ inj]
  simpa only [smul_eq_mul,mul_one,image_id',Function.id_def] using lt

theorem point_test (j : J) (x : X)
    (lt : (∑ i, (((diffs D l i j).image fun g => g • x).filter fun y => y ∈ U i).card) <
      (((D j).filter fun b => b • x ∈ C).image fun b => (l j b,b • x)).card) :
    Advantage D l U (fun _ => C) j x := by
  refine ⟨X,inferInstance,id,x,fun _ _ => rfl,rfl,?_⟩
  rw [sources,card_sigma,targets,filter_image]
  exact lt

end Greedy

open Greedy

variable [TopologicalSpace X] [NormalSpace X] [T2Space X] [ContinuousConstSMul G X]
    (ha : ∀ i, IsCompact (A i)) (hu : ∀ i, IsOpen (U i)) (hs : ∀ i, A i ⊆ U i)
    (hc : IsCompact C) (ho : IsOpen O) (hco : C ⊆ O)

include ha hu hs hc ho hco

theorem lemma1_general
    (count : ∀ j, ∀ x ∈ A j, Advantage D l U (fun _ => C) j x) :
    Pieces D l A U O := by
  let T := univ.biUnion fun j => (D j).image fun b => (j,b)
  have mem (j : J) (b : G) : (j,b) ∈ T ↔ b ∈ D j := by simp [T]
  have ready : Ready D l T A U (fun _ => C) (fun _ => O) :=
    ⟨fun a h => (mem _ _).mp h,fun j => (ha j).isClosed,hu,hs,
      fun _ => hc.isClosed,fun _ => ho,fun _ => hco,count,
      fun j _ _ b hb _ => (mem j b).mpr hb⟩
  obtain ⟨W,hw,cover,sep⟩ := play ready
  refine ⟨fun j b => W (j,b),fun i d hd => hw (i,d) ((mem i d).mpr hd),?_,?_⟩
  · intro i x hx
    obtain ⟨b,hb,he⟩ := cover i x hx
    exact ⟨b,(mem i b).mp hb,he⟩
  · intro i d hd j b hb hl x hx y hy he
    exact Prod.mk.inj (sep _ ((mem _ _).mpr hd) _ ((mem _ _).mpr hb) hl x hx y hy he)

/-- Equation (4), counting group elements. -/
theorem lemma1 (count : ∀ j, ∀ x ∈ A j,
    (∑ i, ((diffs D l i j).filter fun g => g • x ∈ U i).card) <
      ((D j).filter fun b => b • x ∈ C).card) : Pieces D l A U O :=
  lemma1_general D l ha hu hs hc ho hco (fun j x hx => move_test D l j x (count j x hx))

/-- Point version of Lemma 1. Images of finite sets count coincidences
only once, separately in each source and each target label. -/
theorem lemma1_points (count : ∀ j, ∀ x ∈ A j,
    (∑ i, (((diffs D l i j).image fun g => g • x).filter fun y => y ∈ U i).card) <
      (((D j).filter fun b => b • x ∈ C).image fun b => (l j b,b • x)).card) :
    Pieces D l A U O :=
  lemma1_general D l ha hu hs hc ho hco (fun j x hx => point_test D l j x (count j x hx))

end Paper8
