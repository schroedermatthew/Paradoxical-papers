import Paper5.GroveEnds
import Paper5.GroveFamily

/-! # Rays and the bit description of the space of ends (§10.1)

A nonempty directed forest with no sink has a forward ray starting
from each active vertex. Paper 5 recovers the chosen end of every
component from the divergence of the bits. -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5.Grove

variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (F : Family Γ X L)
local notation "W" => V Γ L

private theorem no_return (x : X) (r : ℕ → W) (step : ∀ i, F.edge x (r i) (r (i+1)))
    {i j : ℕ} (lt : i < j) : r i ≠ r j := by
  intro eq
  let U := (Ico i j).image r
  have mem (a : ℕ) (ha : i ≤ a) (hb : a ≤ j) : r a ∈ U := by
    rcases hb.eq_or_lt with e|h
    · rw [e,← eq]
      exact mem_image_of_mem _ (mem_Ico.mpr ⟨le_rfl,lt⟩)
    exact mem_image_of_mem _ (mem_Ico.mpr ⟨ha,h⟩)
  obtain ⟨v,hv,_,leaf⟩ := F.leaf_away x U (r i)
    ⟨_,mem (i+1) (by omega) lt,(F.adj_ne (.inl (step i))).symm⟩
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  obtain ⟨ik,kj⟩ := mem_Ico.mp hk
  have prev : ∃ w ∈ U, F.edge x w (r k) := by
    rcases ik.eq_or_lt with e|a
    · refine ⟨r (j-1),mem _ (by omega) (by omega),?_⟩
      rw [← e,eq]
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j)] using step (j-1)
    exact ⟨r (k-1),mem _ (by omega) (by omega),by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using step (k-1)⟩
  obtain ⟨w,hw,he⟩ := prev
  have same := leaf w (r (k+1)) hw (mem _ (by omega) kj) (.inr he) (.inl (step k))
  exact F.asymm (step k) (same ▸ he)

/-- The original outgoing edges alone give an infinite simple ray. -/
theorem forward_ray {x : X} (v : W) (hv : F.active x v) :
    ∃ r : ℕ → W, r 0 = v ∧ Function.Injective r ∧ ∀ i, F.edge x (r i) (r (i+1)) := by
  let next (w : W) := if h : F.active x w then h.choose else w
  have edge (w : W) (h : F.active x w) : F.edge x w (next w) := by
    rw [show next w = h.choose from dite_eq_left h]
    exact h.choose_spec
  let r := fun i : ℕ => next^[i] v
  have e (i) : r (i+1) = next (r i) := Function.iterate_succ_apply' _ _ _
  have live (i : ℕ) : F.active x (r i) := by
    induction i with
    | zero => exact hv
    | succ i ih => rw [e]; exact F.adj_active (.inr (edge _ ih))
  have step (i) : F.edge x (r i) (r (i+1)) := by rw [e]; exact edge _ (live i)
  refine ⟨r,rfl,fun i j h => ?_,step⟩
  exact le_antisymm (le_of_not_gt fun h' => no_return F x r step h' h.symm)
    (le_of_not_gt fun h' => no_return F x r step h' h)

/-- The displayed bits of any end assignment satisfy the balance
condition, including at the inactive vertices. -/
theorem whole_balanced (z : F.Whole) :
    F.Balanced z.val.val.1 (fun v w => F.bit (v,w) z.val) where
  bits v w := by rw [F.bit_apply]; split <;> simp
  absent v w h := by rw [F.bit_apply]; exact ite_eq_right fun a => h a.1
  eqn v := by
    rw [F.balance z.val v _ (Finset.Subset.refl _),ite_eq_right (z.property v),add_zero]

/-- The converse in §10.1. The bits recover a unique system of
simple rays with common tails exactly as in Paper 5, §5.2. -/
theorem ends_iff (x : X) (p : W → W → ℤ) :
    F.Balanced x p ↔ (∃ z : F.Whole, z.val.val.1 = x ∧ ∀ v w, F.bit (v,w) z.val = p v w) ∧
      ∃! R, F.Rays x p R := by
  refine ⟨fun h => ⟨h.realize,h.ends⟩,?_⟩
  rintro ⟨⟨z,rfl,e⟩,_⟩
  rw [← funext fun v => funext (e v)]
  exact whole_balanced F z

end Paper6.Lift
