import FiniteSeries.Combined

/-! # §1. The solvable-kernel conclusion using the reversed derived series -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

open Paint Subgroup

variable {Q : Type} [Group Q] {π : G →* Q}

theorem abelian_fc (N M : Subgroup G) [N.Normal] (h : ⁅M,M⁆ ≤ N) :
    FC N M := by
  intro u hu
  apply (Set.finite_singleton (QuotientGroup.mk' N u)).subset
  rintro _ ⟨a,ha,rfl⟩
  have e : QuotientGroup.mk' N (a*u*a⁻¹*u⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr
    (h (commutator_mem_commutator ha hu))
  rw [map_mul,map_inv,mul_inv_eq_one] at e
  exact e

theorem theorem1_solvable [Countable G] [StandardBorelSpace X] [MeasurableConstSMul G X]
    (loc : LocallyFinite π) (vn : LocalVN Q) [Group.IsSolvable π.ker] :
    Hyperfinite G X := by
  obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := π.ker)
  let E (i : ℕ) := (Subgroup.derivedSeries π.ker i).map π.ker.subtype
  have step (i) : E (i+1) = ⁅E i,E i⁆ := by
    unfold E
    rw [Subgroup.derivedSeries_succ,Subgroup.map_commutator]
  have zero : E 0 = π.ker := by
    ext x
    rw [show E 0 = (⊤ : Subgroup π.ker).map π.ker.subtype from rfl,Subgroup.mem_map]
    constructor
    · rintro ⟨a,_,rfl⟩;exact a.property
    exact fun h => ⟨⟨_,h⟩,Subgroup.mem_top _,rfl⟩
  have norm (i) : (E i).Normal := by
    induction i with
    | zero => rw [zero];infer_instance
    | succ i ih => rw [step];infer_instance
  let L (i : Fin (n+1)) := E (n-i.val)
  have succ (i : Fin (n+1)) (h : ⊥ < i) : ∃ j, j ⋖ i := by
    have qi : 0 < i.val := h
    refine ⟨⟨i.val-1,by omega⟩,?_,?_⟩
    · change i.val-1 < i.val
      omega
    · intro j a b
      change i.val-1 < j.val at a
      omega
  have s : Series π L := by
    constructor
    · change E (n-0) = ⊥
      simp [E,hn]
    · change E (n-n) = _
      rw [Nat.sub_self,zero]
    · intro i j h
      exact Subgroup.map_mono (Subgroup.derivedSeries_antitone _
        (Nat.sub_le_sub_left (show i.val ≤ j.val from h) _))
    · exact fun i => norm _
    · exact fun i h z => (z (succ i h)).elim
  apply theorem1 loc vn s
  intro i j e
  apply @abelian_fc _ _ _ _ (s.norm i)
  have a : i.val < j.val := e.1
  have b : j.val ≤ i.val+1 := by
    by_contra! l
    exact e.2 (show i < (⟨i.val+1,by omega⟩ : Fin (n+1)) from Nat.lt_succ_self _) l
  unfold L
  rw [show n-i.val = n-j.val+1 by omega,step]

#print axioms theorem1_solvable

end FiniteSeries
