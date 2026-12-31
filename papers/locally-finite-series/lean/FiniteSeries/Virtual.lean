import FiniteSeries.Collect

/-! # §3.1. Finite index and passage to a projected alphabet -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Growth
open Subgroup

/-- Read words from the right, recording one subgroup letter after
each update of the left coset. -/
theorem virtual (V : Finset G) (g : Group.IsVirtuallyNilpotent G) : Poly V := by
  obtain ⟨P,h,f⟩ := g
  let _ : DecidableEq P := Classical.typeDecidableEq _
  let _ : Fintype (G ⧸ P) := Fintype.ofFinite _
  let R := insert 1 (Finset.univ.image (fun z : G ⧸ P => z.out))
  let U := (R⁻¹*V*R).preimage P.subtype P.subtype_injective.injOn
  have split (n : ℕ) : V^n ⊆ R*(U^n).image P.subtype := by
    induction n with
    | zero =>
      intro x hx
      rw [pow_zero,Finset.mem_one] at hx
      rw [hx]
      exact Finset.mem_mul.mpr ⟨_,Finset.mem_insert_self ..,_,
        Finset.mem_image_of_mem _ (show (1:P) ∈ U^0 by simp),by simp⟩
    | succ n ih =>
      intro x hx
      rw [pow_succ'] at hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hx
      obtain ⟨r,hr,d,hd,rfl⟩ := Finset.mem_mul.mp (ih hb)
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hd
      let q : G ⧸ P := ↑(a*r)
      have m : q.out ∈ R := Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ q))
      let u : P := ⟨_, QuotientGroup.eq.mp (show (↑q.out : G ⧸ P) = ↑(a*r)
        from QuotientGroup.out_eq' q)⟩
      have hu : u ∈ U := by
        apply Finset.mem_preimage.mpr
        exact Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr
          ⟨_,Finset.mem_inv.mpr ⟨_,m,rfl⟩,_,ha,rfl⟩,_,hr,mul_assoc ..⟩
      rw [pow_succ' U]
      exact Finset.mem_mul.mpr ⟨_,m,_, Finset.mem_image_of_mem _
        (Finset.mem_mul.mpr ⟨_,hu,_,hy,rfl⟩),by simp [u,mul_assoc]⟩
  obtain ⟨c,d,b⟩ := nilpotent U
  refine ⟨R.card*c,d,fun n => ?_⟩
  rw [mul_assoc]
  exact (Finset.card_le_card (split n)).trans (Finset.card_mul_le.trans
    (Nat.mul_le_mul_left _ (Finset.card_image_le.trans (b n))))

theorem lift (V : Finset G) (g : Group.IsVirtuallyNilpotent (Subgroup.closure
    (↑V : Set G))) : Poly V := by
  let H := Subgroup.closure (↑V : Set G)
  let _ : DecidableEq H := Classical.typeDecidableEq _
  let U := V.preimage H.subtype H.subtype_injective.injOn
  have eq : U.image H.subtype = V := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_preimage.mp hy
    intro hx
    exact Finset.mem_image.mpr ⟨⟨x,Subgroup.subset_closure hx⟩,Finset.mem_preimage.mpr hx,rfl⟩
  obtain ⟨c,d,b⟩ := virtual U g
  refine ⟨c,d,fun n => ?_⟩
  rw [← eq, ← Finset.image_pow]
  exact Finset.card_image_le.trans (b n)

end Growth

/-- The quotient assumption, using finite generating sets directly. -/
def LocalVN (Q : Type) [Group Q] := ∀ V : Finset Q,
  Group.IsVirtuallyNilpotent (Subgroup.closure (↑V : Set Q))

theorem polynomial {Q : Type} [Group Q] (π : G →* Q) (v : LocalVN Q) (S : Alphabet G) :
    ∃ b, S.words.Polynomial π b := by
  obtain ⟨c,d,h⟩ := Growth.lift (S.T.image π) (v _)
  refine ⟨d,c*2^d,fun n hn => ?_⟩
  change ((S.T^n).image π).card ≤ _
  rw [Finset.image_pow,mul_assoc,← mul_pow]
  exact (h n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

end FiniteSeries
