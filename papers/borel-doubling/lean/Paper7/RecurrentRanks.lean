import Mathlib.Topology.Perfect
import Paper7.Ranks
import Paper7.RecurrentOrbit

/-! # Paper 7 §5.2. Signed rank rearrangement and the Cantor property

At the head the arrival list records the direction of travel of the
arrow. The label is therefore unchanged on crossing. The group element
used on the left shift is the inverse of that signed generator.
-/

noncomputable section
open Set Function Classical TopologicalSpace Paper7.Ranks
namespace Paper7.Recurrent

variable {n : ℕ} {p : Plan}

def root (z : Space n p) (j : ℕ) := z.val (1,j)

theorem local_root (j : ℕ) : IsLocallyConstant (fun z : Space n p => root z j) :=
  (IsLocallyConstant.iff_continuous _).mpr ((continuous_apply (1,j)).comp
    (show Continuous (fun z : Space n p => z.val) from continuous_subtypeVal))

def step (a : Slot) := (edge a)⁻¹

theorem root_link (z : Space n p) (j : ℕ) (a : Slot) :
    a ∈ (root z j).out ↔ a ∈ (root (step a • z) j).inc := by
  simp only [root,shift,step,inv_inv,mul_one]
  simpa only [one_mul] using (z.property j).linked 1 a

theorem upper (n : ℕ) (p : Plan) : ClopenEquiv Γ (Space n p) (n+1) n := by
  obtain ⟨e,he⟩ := exists_injective_nat Slot
  let : LinearOrder Slot := LinearOrder.lift' e he
  let O := fun z : Space n p => (root z 0).out
  let I := fun z : Space n p => (root z 0).inc
  have sizes (z : Space n p) : (O z).card = n+1 ∧ (I z).card = n := (z.property 0).sizes 1
  let out := sorted O (fun z => (sizes z).1)
  let inc := sorted I (fun z => (sizes z).2)
  have link (z) (a : Slot) : a ∈ range (out z) ↔ a ∈ range (inc (step a • z)) := by
    unfold out inc
    rw [range_sorted,range_sorted]
    exact root_link z 0 a
  have loc := local_rule step out inc link
    (locally_sorted O _ ((local_root 0).comp Star.out))
    (locally_sorted I _ ((local_root 0).comp Star.inc))
  have label := loc.comp (fun t => (step t.1,t.2))
  exact ⟨_,label.range_finite,label,rank_bijection step out inc link⟩

theorem no_finite_invariant (A : Set (Space n p)) (ne : A.Nonempty)
    (invar : ∀ (g : Γ) x, x ∈ A → g • x ∈ A) : A.Infinite := by
  intro fin
  let := fin.fintype
  obtain ⟨l,_,_,inj,_⟩ := upper n p
  let f : A × Fin (n+1) → A × Fin n := fun a =>
    let t := l (a.1.val,a.2)
    (⟨t.1 • a.1.val,invar _ _ a.1.property⟩,t.2)
  have hi : Injective f := by
    intro a b h
    have eq : (a.1.val,a.2) = (b.1.val,b.2) :=
      inj (congrArg (tagMap Subtype.val) h)
    exact Prod.ext (Subtype.ext (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
  have bound := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_succ] at bound
  have : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ne.to_subtype
  omega

theorem orbit_infinite (x : Space n p) : (MulAction.orbit Γ x).Infinite := by
  apply no_finite_invariant (MulAction.orbit Γ x) ⟨x,1,one_smul _ _⟩
  rintro g _ ⟨h,rfl⟩
  exact ⟨g*h,mul_smul _ _ _⟩

instance perfect : PerfectSpace (Space n (plan n)) := by
  constructor
  intro x _
  apply accPt_iff_nhds.mpr
  intro U hu
  by_contra nh
  have op : IsOpen ({x} : Set (Space n (plan n))) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ rfl
    exact Filter.mem_of_superset hu fun y hy => by
      by_contra he
      exact nh ⟨y,⟨hy,trivial⟩,he⟩
  have isolated (g : Γ) : IsOpen ({g • x} : Set (Space n (plan n))) := by
    simpa only [image_singleton] using isOpenMap_smul g _ op
  have cover : univ ⊆ ⋃ g : Γ, ({g • x} : Set (Space n (plan n))) := by
    intro z _
    obtain ⟨y,e,hy⟩ := (MulAction.dense_orbit Γ z).inter_open_nonempty _ op
      (singleton_nonempty x)
    obtain ⟨g,rfl⟩ := (show y ∈ MulAction.orbit Γ z from hy)
    have a : g • z = x := e
    exact mem_iUnion.mpr ⟨g⁻¹,show z = _ by rw [← a,inv_smul_smul]⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ isolated cover
  apply orbit_infinite x
  apply (s.finite_toSet.image (fun g : Γ => g • x)).subset
  intro y _
  obtain ⟨g,hg,e⟩ := mem_iUnion₂.mp (hs (mem_univ y))
  exact ⟨g,hg,Eq.symm e⟩

end Paper7.Recurrent
