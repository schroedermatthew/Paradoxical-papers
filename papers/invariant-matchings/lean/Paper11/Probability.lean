import Paper11.NameLoads
import Paper11.Swap
import Paper3.Basic

/-!
# Paper 11: an invariant probability from a positive mass (Section 8.2)

A mass on the clopen sets that every named edge preserves becomes, after division by the total, an invariant probability of the colored graph.
-/

namespace Paper11

open Set Paper3

variable {X : Type*} [TopologicalSpace X] {G : Type*} [AddCommGroup G]

/-- The involution `τ` preserves the charge of the clopen subsets of `W`. -/
def PreservesOn (κ : Charge X G) (W : Set X) (τ : X → X) : Prop := ∀ U ⊆ W, IsClopen U → κ (τ ⁻¹' U) = κ U

/-- A swap that carries a charge to itself preserves it on both sides. -/
theorem IsSwap.preservesOn {κ : Charge X G} {A B : Set X} {τ : X → X} (h : IsSwap A B τ) (hc : Carries κ κ A τ) (hA : IsClopen A) :
    PreservesOn κ (A ∪ B) τ := fun U hU hUc => by
  have h1 := hc (U ∩ A) inter_subset_right (hUc.inter hA)
  have h2 := hc.symm h (U \ A) (fun x hx => (hU hx.1).resolve_left hx.2) (hUc.diff hA)
  have h3 : IsClopen (τ ⁻¹' (U ∩ A)) := (hUc.inter hA).preimage h.cont
  have h4 : IsClopen (τ ⁻¹' (U \ A)) := (hUc.diff hA).preimage h.cont
  rw [← κ.inter_add_diff hUc hA, ← h1, ← h2, ← κ.union h3 h4 (disjoint_sdiff_inter.symm.preimage τ), ← preimage_union, inter_union_sdiff]

namespace Paint

variable {I C : Type*} [Finite I] {M : Sys I X} (Q : Paint M C) (hM : M.Top) (hF : M.Forest) {F : Subfield ℝ}

/-- The probability of a clopen set. -/
noncomputable def prob (ν : Charge X F) (U : Set X) : ℝ := (ν U : ℝ) / (ν univ : ℝ)

/-- **An invariant probability** from a positive invariant mass. -/
noncomputable def invariantProb {ν : Charge X F} (hpos : ∀ U, IsClopen U → U.Nonempty → 0 < ν U) (hX : (univ : Set X).Nonempty)
    (hinv : ∀ i, PreservesOn ν (M.act i) (M.t i)) : (Q.graph hM hF).InvariantProb where
  val := prob ν
  nonneg U hU := by
    have h1 : 0 ≤ ν U := by
      rcases U.eq_empty_or_nonempty with rfl | hne
      · rw [ν.empty]
      · exact (hpos U hU hne).le
    have h2 := (hpos univ isClopen_univ hX).le
    exact div_nonneg (by exact_mod_cast h1) (by exact_mod_cast h2)
  univ_one := div_self (by have h := (hpos univ isClopen_univ hX).ne'; exact_mod_cast h)
  add_disjoint U W hU hW h := by rw [prob, prob, prob, ν.union hU hW h, Subfield.coe_add, add_div]
  inv c U hU hUc := by
    classical
    have := Fintype.ofFinite I
    rw [prob, prob]
    congr 2
    have h0 : ∀ V : Set X, (Q.graph hM hF).turn c '' V = Q.move c ⁻¹' V := fun V => by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change Q.move c (Q.move c y) ∈ V
        rwa [Q.move_move]
      · exact fun h => ⟨Q.move c x, h, Q.move_move c x⟩
    rw [h0]
    have h1 : Pairwise (Function.onFun Disjoint fun i => Q.dom i c) := fun i j hij => disjoint_left.2 fun x hx hx' =>
      hij (Q.proper i j x hx.1 hx'.1 ((show Q.col i x = c from hx.2).trans (Eq.symm hx'.2)))
    have h2 : U ⊆ ⋃ i, Q.dom i c := fun x hx => mem_iUnion.2 (hUc hx).1
    have h3 : ∀ i, IsClopen (Q.move c ⁻¹' Q.dom i c) := fun i => (Q.isClopen_dom hM i c).preimage (Q.continuous_move hM c)
    rw [ν.sum_inter _ (fun i => Q.isClopen_dom hM i c) h1 hU h2, ν.sum_inter _ h3 (fun i j hij => (h1 hij).preimage _) (hU.preimage (Q.continuous_move hM c))
      (by rw [← preimage_iUnion]; exact preimage_mono h2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← preimage_inter, ← hinv i (U ∩ Q.dom i c) (fun x hx => hx.2.1) (hU.inter (Q.isClopen_dom hM i c))]
    congr 1
    ext x
    constructor
    · intro hx
      have h4 : Q.move c x ∈ Q.dom i c := hx.2
      have h5 : M.t i (Q.move c x) = x := by rw [← Q.move_eq h4, Q.move_move]
      have h6 : x ∈ Q.dom i c := h5 ▸ Q.dom_t h4
      change M.t i x ∈ U ∩ Q.dom i c
      rw [← Q.move_eq h6]; exact hx
    · intro hx
      have h4 : M.t i x ∈ Q.dom i c := hx.2
      have h5 : x ∈ Q.dom i c := by have h7 := Q.dom_t h4; rwa [Sys.t_t] at h7
      change Q.move c x ∈ U ∩ Q.dom i c
      rw [Q.move_eq h5]; exact hx

theorem fullSupport {ν : Charge X F} (hpos : ∀ U, IsClopen U → U.Nonempty → 0 < ν U) (hX : (univ : Set X).Nonempty)
    (hinv : ∀ i, PreservesOn ν (M.act i) (M.t i)) : (Q.graph hM hF).HasFullSupportInvariantProb :=
  ⟨Q.invariantProb hM hF hpos hX hinv, fun U hU hne =>
    div_pos (by have h := hpos U hU hne; exact_mod_cast h) (by have h := hpos univ isClopen_univ hX; exact_mod_cast h)⟩

end Paint

end Paper11
