import Paper7.BandLinksBase

/-! # Paper 7, §12.2. Existence and uniqueness at each end of a colored link

The two families of slots partition one interval of equal total length.
The template permutations then recover the other offset from the color.
-/

noncomputable section
open Paper7.Barrier Paper7.Threshold Paper7.Bundle
namespace Paper7.TreeGame.Port
variable {n : ℕ}

private theorem bounds (x : Ω n) : 0 ≤ time x ∧ time x < W n (word x) := x.property

private theorem same {x y : Ω n} (hw : word x = word y) (ho : off x = off y)
    (ht : time x = time y) : x = y := Subtype.ext (Prod.ext (Prod.ext hw ho) ht)

namespace Templates
variable (P : Templates n)

theorem link_child (hn : 2 ≤ n) (x : Ω n) (b : Bool) (j : ℕ) (hj : j < m n b) :
    ∃ y : Ω n, P.Link (P.input b j (off x)).succ x y ∧ word y = b :: word x := by
  have lo : 0 ≤ time x + j * W n (word x) :=
    add_nonneg (bounds x).1 (mul_nonneg (Nat.cast_nonneg _) (w_pos hn _).le)
  have hi : time x + j * W n (word x) < up n (b :: word x) * W n (b :: word x) := by
    rw [link_mass hn]
    exact placed_lt (bounds x) hj
  obtain ⟨k,hk,t,ht,eq⟩ := partition_point (w_pos hn _) lo hi
  let o := (P.output k).symm (P.input b j (off x))
  let y : Ω n := ⟨((b :: word x,o),t),ht⟩
  refine ⟨y,⟨b,j,k,rfl,hj,hk,rfl,?_,eq.symm⟩,rfl⟩
  exact congrArg Fin.succ ((P.output k).apply_symm_apply _).symm

theorem link_parent (hn : 2 ≤ n) (y : Ω n) (k : ℕ) (hk : k < up n (word y)) :
    ∃ x : Ω n, P.Link (P.output k (off y)).succ x y ∧ word x = (word y).tail := by
  cases e : word y with
  | nil => simp [e,up] at hk
  | cons b w =>
    have lo : 0 ≤ time y + k * W n (word y) :=
      add_nonneg (bounds y).1 (mul_nonneg (Nat.cast_nonneg _) (w_pos hn _).le)
    have hi : time y + k * W n (word y) < m n b * W n w := by
      rw [← link_mass hn,← e]
      exact placed_lt (bounds y) hk
    obtain ⟨j,hj,t,ht,eq⟩ := partition_point (w_pos hn _) lo hi
    let o := (P.input b j).symm (P.output k (off y))
    let x : Ω n := ⟨((w,o),t),ht⟩
    refine ⟨x,⟨b,j,k,e,hj,hk,?_,rfl,eq⟩,rfl⟩
    exact congrArg Fin.succ ((P.input b j).apply_symm_apply _).symm

variable {P} {c : Palette n} {x y z : Ω n}

theorem Link.ends (h : P.Link c x y) : c ∈ (P.label x).inc ∧ c ∈ (P.label y).out := by
  obtain ⟨b,j,k,_,hj,hk,hi,ho,_⟩ := h
  refine ⟨(P.inc _ _ _).mpr ⟨b,j,hj,hi⟩,?_⟩
  rw [ho]
  exact P.out _ _ _ hk

theorem Link.right (h : P.Link c x y) (h' : P.Link c x z) : y = z := by
  obtain ⟨b,j,k,hy,hj,_,hi,ho,ht⟩ := h
  obtain ⟨b',j',k',hz,hj',_,hi',ho',ht'⟩ := h'
  obtain ⟨rfl,rfl⟩ := P.oneIn _ _ _ _ _ hj hj' (Fin.succ_inj.mp (hi.symm.trans hi'))
  have hw : word y = word z := hy.trans hz.symm
  have hy' := bounds y
  rw [hw] at ht hy'
  obtain ⟨rfl,et⟩ := unique_point hy' (bounds z) (ht.symm.trans ht')
  exact same hw ((P.output k).injective (Fin.succ_inj.mp (ho.symm.trans ho'))) et

theorem Link.left (h : P.Link c x y) (h' : P.Link c z y) : x = z := by
  obtain ⟨b,j,k,hx,_,hk,hi,ho,ht⟩ := h
  obtain ⟨b',j',k',hz,_,hk',hi',ho',ht'⟩ := h'
  obtain ⟨rfl,hw⟩ := List.cons.inj (hx.symm.trans hz)
  have hkk := P.oneOut _ _ _ (hk.trans_le (up_high _)) (hk'.trans_le (up_high _))
    (Fin.succ_inj.mp (ho.symm.trans ho'))
  subst k'
  have hx' := bounds x
  rw [hw] at ht hx'
  obtain ⟨rfl,et⟩ := unique_point hx' (bounds z) (ht.trans ht'.symm)
  exact same hw ((P.input b j).injective (Fin.succ_inj.mp (hi.symm.trans hi'))) et

end Templates
end Paper7.TreeGame.Port
