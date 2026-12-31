import Paper8.NilReorder
import Paper8.GrowthBridge
import Paper8.Polynomial

/-! §4.2. The nilpotency class and the generator count suffice for
a common degree. No finite generation of the full kernel is used. -/

open Finset Subgroup
open scoped Classical Pointwise
noncomputable section
namespace Paper8.Collect

def Bound (G : Type) [Group G] (d : ℕ) : Prop :=
  ∀ r : ℕ, ∃ b : ℕ, ∀ Y : Finset G, Level d Y → Y.card ≤ r →
    ∀ n : ℕ, 0 < n → (Y^n).card ≤ (n+1)^b

variable {G : Type} [Group G] {d : ℕ}

lemma mixed (lower : Bound G d) (k r : ℕ) : ∃ b : ℕ,
    ∀ A B : Finset G, Level (d+1) A → A.card ≤ k → Level d B → B.card ≤ r →
      ∀ n : ℕ, 0 < n → ((A ∪ B)^n).card ≤ (n+1)^b := by
  induction k generalizing r with
  | zero =>
    obtain ⟨b,hb⟩ := lower r
    refine ⟨b,fun A B _ hA low hB n hn => ?_⟩
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hA),empty_union]
    exact hb _ low hB n hn
  | succ k ih =>
    let R := r + (1+d*(k+r))
    obtain ⟨b,hb⟩ := ih R
    refine ⟨(d+2+1)*b+1,fun A B high hA low hB n hn => ?_⟩
    rcases A.eq_empty_or_nonempty with e|⟨a,ha⟩
    · apply (hb A B high (by simp [e]) low (hB.trans (Nat.le_add_right _ _)) n hn).trans
      apply Nat.pow_le_pow_right (by omega)
      rw [Nat.succ_mul]
      omega
    let A' := A.erase a
    have hk : A'.card ≤ k := by
      unfold A'
      rw [card_erase_of_mem ha]
      omega
    have lift : Level (d+1) A' := fun x hx => high _ (erase_subset _ _ hx)
    have H : Level (d+1) (A' ∪ B) := by
      intro x hx
      rcases mem_union.mp hx with hx|hx
      · exact lift _ hx
      exact upperCentralSeries_mono G (Nat.le_succ _) (low _ hx)
    obtain ⟨C,hc,sz,red⟩ := reduce a H
    have sm : (B ∪ C).card ≤ R := by
      apply (card_union_le _ _).trans
      exact Nat.add_le_add hB (sz.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
        ((card_union_le _ _).trans (Nat.add_le_add hk hB))) _))
    have hc' : Level d (B ∪ C) := fun x hx =>
      (mem_union.mp hx).elim (low _) (hc _)
    have eq : A ∪ B = insert a (A' ∪ B) := by
      rw [← insert_union,insert_erase ha]
    rw [eq]
    apply (red n).trans
    rw [union_assoc]
    exact (Nat.mul_le_mul_right _ (hb _ _ lift hk hc' sm _ (by positivity))).trans
      (increase n (d+2) b hn)

theorem uniform (G : Type) [Group G] (d : ℕ) : Bound G d := by
  induction d with
  | zero =>
    refine fun _ => ⟨0,fun Y hy _ n _ => ?_⟩
    have sub : Y ⊆ (1 : Finset G) := fun x hx => mem_one.mpr (show x = 1 from hy _ hx)
    simpa using (card_le_card (pow_subset_pow_left (n := n) sub))
  | succ d ih =>
    intro r
    obtain ⟨b,hb⟩ := mixed ih r 0
    refine ⟨b,fun Y hy sz n hn => ?_⟩
    simpa using hb Y ∅ hy sz (by intro y he; simp at he) (by simp) n hn

theorem nilpotent_bound (G : Type) [Group G] [Group.IsNilpotent G] :
    ∃ b : ℕ → ℕ, ∀ r : ℕ, ∀ T : Finset G, T.card ≤ r →
      ∀ n : ℕ, 0 < n → (wordBall T n).card ≤ (n+1)^b r := by
  let d := Group.nilpotencyClass G
  choose b hb using uniform G d
  refine ⟨fun r => b (1 + (r+r)),fun r T len n hn => ?_⟩
  let Y := insert (1:G) (T ∪ T⁻¹)
  have lev : Collect.Level d Y := by
    intro x _
    unfold d
    rw [Subgroup.upperCentralSeries_nilpotencyClass]
    exact Subgroup.mem_top _
  have size : Y.card ≤ 1 + (r+r) := by
    apply (card_insert_le _ _).trans
    rw [add_comm]
    exact Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add len (by simpa using len))) _
  exact hb _ Y lev size n hn

end Paper8.Collect

namespace Paper8
variable {G Q : Type} [Group G] [Group Q]

theorem nilpotent_growth (π : G →* Q) [Group.IsNilpotent π.ker] :
    ∃ b, PolyKernel π b := by
  let N := π.ker
  obtain ⟨b,hb⟩ := Collect.nilpotent_bound N
  refine ⟨b,fun r A sz sub => ?_⟩
  let T := A.preimage N.subtype N.subtype_injective.injOn
  have eq : T.image N.subtype = A := by
    rw [show T = A.preimage N.subtype N.subtype_injective.injOn from rfl,
      image_preimage,filter_eq_self]
    exact fun x hx => ⟨⟨x,sub _ hx⟩,rfl⟩
  have len : T.card ≤ r := by
    rw [← card_image_of_injective T N.subtype_injective,eq]
    exact sz
  refine ⟨2^b r,fun n hn => ?_⟩
  rw [← eq,wordBall.card_subtype,← mul_pow]
  exact (hb _ T len n hn).trans (Nat.pow_le_pow_left (show n+1 ≤ 2*n by omega) (b r))

end Paper8
