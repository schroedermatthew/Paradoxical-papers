import Mathlib.Data.Fintype.Sigma
import Paper8.GreedyDefs

/-! §2, Lemma 1. Count both sides in an auxiliary G-set Y over X.
For moves use Y = G and the orbit map at the test point. For points
use Y = X and the identity. Both tests use the same injection on losses. -/

open Finset
open scoped Classical
noncomputable section
namespace Paper8.Greedy

variable {G X Y J L : Type} [Group G] [MulAction G X] [MulAction G Y]
    [Fintype J] (D : J → Finset G) (l : J → G → L)

def sources (f : Y → X) (t : Y) (P : J → Set X) (j : J) : Finset (Σ _ : J, Y) :=
  univ.sigma fun i => ((diffs D l i j).image fun g => g • t).filter fun z => f z ∈ P i

def targets (f : Y → X) (t : Y) (C : L → Set X) (j : J) : Finset (L × Y) :=
  ((D j).image fun b => (l j b, b • t)).filter fun z => f z.2 ∈ C z.1

def Advantage (P : J → Set X) (C : L → Set X) (j : J) (x : X) : Prop :=
  ∃ (Y : Type) (_ : MulAction G Y) (f : Y → X) (t : Y),
    (∀ (g : G) (y : Y), f (g • y) = g • f y) ∧ f t = x ∧
    (sources D l f t P j).card < (targets D l f t C j).card

/-- Remove a set at just one index. -/
def cut {I : Type} (P : I → Set X) (i : I) (V : Set X) (k : I) :=
  P k \ {x | k = i ∧ x ∈ V}

theorem cut_le {I : Type} (P : I → Set X) (i : I) (V : Set X) (k : I) :
    cut P i V k ⊆ P k := fun _ h => h.1

theorem losses (i : J) (d : G) (hd : d ∈ D i)
    (P : J → Set X) (C : L → Set X) (j : J)
    (f : Y → X) (t : Y) (equiv : ∀ (g : G) (z : Y), f (g • z) = g • f z) :
    let P' := cut P i ((fun x => d • x) ⁻¹' C (l i d))
    let C' := cut C (l i d) ((fun x => d⁻¹ • x) ⁻¹' P i)
    (targets D l f t C j \ targets D l f t C' j).card ≤
      (sources D l f t P j \ sources D l f t P' j).card := by
  intro P' C'
  have lost {z : L × Y} (hz : z ∈ targets D l f t C j \ targets D l f t C' j) :
      z.1 = l i d ∧ d⁻¹ • f z.2 ∈ P i := by
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hz
    obtain ⟨hb,hc⟩ := mem_filter.mp hy
    exact of_not_not fun h => hn (mem_filter.mpr ⟨hb,hc,h⟩)
  apply card_le_card_of_injOn (fun z => ⟨i,d⁻¹ • z.2⟩)
  · intro z hz
    obtain ⟨hl,hp⟩ := lost hz
    obtain ⟨hb,hc⟩ := mem_filter.mp (mem_sdiff.mp hz).1
    refine mem_sdiff.mpr ⟨mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨?_,?_⟩⟩,?_⟩
    · obtain ⟨b,hbD,rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨d⁻¹*b,mem_diffs.mpr ⟨d,hd,b,hbD,hl.symm,rfl⟩,mul_smul _ _ _⟩
    · exact (equiv _ _).symm ▸ hp
    · intro hs
      have h' : f (d⁻¹ • z.2) ∈ P' i := (mem_filter.mp (mem_sigma.mp hs).2).2
      apply h'.2
      refine ⟨rfl,?_⟩
      change d • f (d⁻¹ • z.2) ∈ C (l i d)
      rwa [equiv,smul_inv_smul,← hl]
  · intro a ha b hb e
    exact Prod.ext ((lost ha).1.trans (lost hb).1.symm)
      (MulAction.injective d⁻¹ (congrArg Sigma.snd e))

theorem preserve (i : J) (d : G) (hd : d ∈ D i) {P : J → Set X} {C : L → Set X}
    {j : J} {x : X} (h : Advantage D l P C j x) :
    Advantage D l (cut P i ((fun y => d • y) ⁻¹' C (l i d)))
      (cut C (l i d) ((fun y => d⁻¹ • y) ⁻¹' P i)) j x := by
  obtain ⟨Y,inst,f,t,e,et,lt⟩ := h
  refine ⟨Y,inst,f,t,e,et,?_⟩
  let P' := cut P i ((fun y => d • y) ⁻¹' C (l i d))
  let C' := cut C (l i d) ((fun y => d⁻¹ • y) ⁻¹' P i)
  have subP : sources D l f t P' j ⊆ sources D l f t P j := by
    intro a ha
    obtain ⟨hu,ha⟩ := mem_sigma.mp ha
    obtain ⟨hm,hp⟩ := mem_filter.mp ha
    exact mem_sigma.mpr ⟨hu,mem_filter.mpr ⟨hm,hp.1⟩⟩
  have subC : targets D l f t C' j ⊆ targets D l f t C j := by
    intro a ha
    obtain ⟨hm,hc⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hm,hc.1⟩
  have he := losses D l i d hd P C j f t e
  change (targets D l f t C j \ targets D l f t C' j).card ≤
    (sources D l f t P j \ sources D l f t P' j).card at he
  have h1 := card_sdiff_add_card_eq_card subP
  have h2 := card_sdiff_add_card_eq_card subC
  change (sources D l f t P' j).card < (targets D l f t C' j).card
  omega

theorem available {P : J → Set X} {C : L → Set X} {j : J} {x : X}
    (h : Advantage D l P C j x) : ∃ b ∈ D j, b • x ∈ C (l j b) := by
  obtain ⟨Y,inst,f,t,e,rfl,lt⟩ := h
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt lt)
  obtain ⟨hb,hc⟩ := mem_filter.mp ha
  obtain ⟨b,hbD,rfl⟩ := mem_image.mp hb
  exact ⟨b,hbD,by rw [← e]; exact hc⟩

end Paper8.Greedy
