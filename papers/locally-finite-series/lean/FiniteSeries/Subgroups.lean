import FiniteSeries.Normalize
import FiniteSeries.CyclicStep

/-! # §3.1. Every subgroup of a finitely generated virtually nilpotent group is finitely generated -/

noncomputable section
namespace FiniteSeries.Growth
open Set Subgroup
open scoped Classical Pointwise
variable {G : Type} [Group G]

theorem small_layer (d : ℕ) (U : Finset G)
    (h : ∀ x ∈ U, x ∈ upperCentralSeries G d) : Small (C U) := by
  induction d generalizing U with
  | zero =>
    have eq : C U = ⊥ := eq_bot_iff.mpr ((Subgroup.closure_le _).mpr
      (fun x hx => h x hx))
    intro B l
    rw [eq] at l
    rw [eq_bot_iff.mpr l]
    infer_instance
  | succ d ih =>
    have aux (V : Finset G) (v : ∀ x ∈ V, x ∈ upperCentralSeries G (d+1))
        (E : Finset G) (e : ∀ x ∈ E, x ∈ upperCentralSeries G d) : Small (C (V ∪ E)) := by
      induction V using Finset.induction_on generalizing E with
      | empty => simpa using ih E e
      | @insert a V _ k =>
        have u : ∀ x ∈ V ∪ E, x ∈ upperCentralSeries G (d+1) := by
          intro x hx
          rcases Finset.mem_union.mp hx with z|z
          · exact v x (Finset.mem_insert_of_mem z)
          exact upperCentralSeries_mono G (Nat.le_succ _) (e _ z)
        obtain ⟨W,l,m⟩ := grow_set a d (V ∪ E) u
        have r := k (fun x hx => v x (Finset.mem_insert_of_mem hx)) (E ∪ W)
          (fun x hx => (Finset.mem_union.mp hx).elim (e x) (l x))
        rw [← Finset.union_assoc] at r
        intro B b
        apply cyclic_step r a m B
        apply b.trans
        apply (Subgroup.closure_le _).mpr
        intro x hx
        rw [Finset.coe_union,Finset.coe_insert,Set.insert_union] at hx
        rcases hx with rfl|hx
        · exact (show zpowers x ≤ zpowers x ⊔ C _ from le_sup_left) (mem_zpowers _)
        exact (show C ((V ∪ E) ∪ W) ≤ _ from le_sup_right)
          (subset_closure (Finset.mem_union_left _ (Finset.mem_union.mpr hx)))
    simpa using aux U h ∅ (by simp)

theorem nil_subgroups [Group.FG G] [Group.IsNilpotent G]
    (B : Subgroup G) : Group.FG B := by
  obtain ⟨U,h⟩ := Group.exists_of_isMulFG G
  obtain ⟨d,e⟩ := Group.IsNilpotent.nilpotent G
  exact small_layer d U (by simp [e]) B (by rw [C,h];exact le_top)

theorem virtual_subgroups [Group.FG G] (h : Group.IsVirtuallyNilpotent G)
    (B : Subgroup G) : Group.FG B := by
  obtain ⟨P,p,f⟩ := h
  have s : Small P := by
    intro H u
    exact (isMulFG_congr (Subgroup.subgroupOfEquivOfLe u)).mp (nil_subgroups _)
  exact finite_step P s B le_top

#print axioms virtual_subgroups

end FiniteSeries.Growth
