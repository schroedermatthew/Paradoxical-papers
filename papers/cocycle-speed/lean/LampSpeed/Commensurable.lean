import LampSpeed.SharpGroup

/-! §1, Commensurable groups. The elements of R^k ⋊ ℤ with height divisible
by b form a subgroup of index b, which is isomorphic to R^(kb) ⋊ ℤ. The proof
reads the row of integer lamps in blocks of kb instead of k. -/

open LampSpeed.Strip
noncomputable section
namespace LampSpeed.Phase

/-- The subgroup of all heights divisible by b. -/
def divisible (k b : ℕ) : Subgroup (Wreath (Fin k → R)) where
  carrier := {g | (b:ℤ) ∣ g.ht}
  one_mem' := dvd_zero _
  mul_mem' h h' := dvd_add h h'
  inv_mem' h := dvd_neg.mpr h

theorem index_divisible (k b : ℕ) [NeZero b] : (divisible k b).index = b := by
  let f : Wreath (Fin k → R) →* Multiplicative (ZMod b) :=
    { toFun := fun g => Multiplicative.ofAdd (g.ht : ZMod b)
      map_one' := by simp
      map_mul' := fun x y => by simp }
  have hk : divisible k b = f.ker := by
    ext g
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd g.ht b).symm
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨n,hn⟩ := ZMod.intCast_surjective y.toAdd
    exact ⟨Wreath.up n, congrArg Multiplicative.ofAdd hn⟩
  rw [hk, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top]
  exact Nat.card_zmod b

/-- The lamps of both groups form the same row. A shift by one block of size c
is a shift by b blocks of size k. -/
def blocks (k b c : ℕ) [NeZero k] [NeZero b] [NeZero c] (hc : c = k*b) :
    Wreath (Fin c → R) ≃* divisible k b where
  toFun g := ⟨⟨(flattenLamp k).symm (flattenLamp c g.lamp), b * g.ht⟩, dvd_mul_right _ _⟩
  invFun g := ⟨(flattenLamp c).symm (flattenLamp k g.1.lamp), g.1.ht / b⟩
  left_inv g := Wreath.ext (by simp) (Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne b))
  right_inv g := Subtype.ext (Wreath.ext (by simp) (Int.mul_ediv_cancel' g.2))
  map_mul' g h := by
    refine Subtype.ext (Wreath.ext ?_ (mul_add _ _ _))
    apply (flattenLamp k).injective
    simp only [Wreath.mul_lamp, Subgroup.coe_mul, map_add, flattenLamp_shift,
      AddEquiv.apply_symm_apply, hc, Nat.cast_mul, mul_assoc]

/-- Both groups contain R^(kb) ⋊ ℤ, with index b and k. The shift of the common
subgroup has height b in the first group and height k in the second. -/
theorem commensurable (k b : ℕ) [NeZero k] [NeZero b] :
    (divisible k b).index = b ∧ (divisible b k).index = k ∧
    ∃ (e : Wreath (Fin (k*b) → R) ≃* divisible k b)
      (f : Wreath (Fin (k*b) → R) ≃* divisible b k),
      (∀ g, (e g).1.ht = b * g.ht) ∧ (∀ g, (f g).1.ht = k * g.ht) ∧
      (e Wreath.tau).1 = Wreath.up b ∧ (f Wreath.tau).1 = Wreath.up k := by
  have shift (k b c : ℕ) [NeZero k] [NeZero b] [NeZero c] (hc : c = k*b) :
      (blocks k b c hc Wreath.tau).1 = Wreath.up b :=
    Wreath.ext (by simp [blocks, Wreath.tau, Wreath.up]) (mul_one _)
  exact ⟨index_divisible k b, index_divisible b k, blocks k b _ rfl,
    blocks b k _ (Nat.mul_comm k b), fun _ => rfl, fun _ => rfl, shift _ _ _ _, shift _ _ _ _⟩

end LampSpeed.Phase
