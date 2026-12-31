import Paper5.ExteriorZero

/-! # The strict fixed boundary estimate in Case II (§4.2)

In a nonempty finite set the internal edges of the forest are fewer
than the vertices. Cayley.edges counts each internal edge twice. -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5.Exterior Paper5.Cayley

variable {Γ : Type} [Group Γ] {m : ℕ} (d : Basis Γ m)

theorem degree_sum (U : Finset Γ) :
    edges d.S U U + boundary d.S U = 2*((m:ℝ)+3)*U.card := by
  rw [boundary,← edges_add_right d.S U _ _ disjoint_compl_right,sup_compl_eq_top]
  simp [edges,arcs,d.card,mul_comm]

theorem internal_edges (U : Finset Γ) (ne : U.Nonempty) :
    edges d.S U U < 2*U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨x,hx,leaf⟩ := d.leaf U ne
    let V := U.erase x
    have part : ({x} : Finset Γ) ∪ V = U := by simp [V,hx]
    have hdis : Disjoint ({x} : Finset Γ) V := by simp [V]
    have di : Disjoint (↑({x} : Finset Γ) : Set Γ) (V : Set Γ) := by simpa using hdis
    have loop : edges d.S {x} ({x} : Finset Γ) = 0 := by
      have h := degree_sum d {x}
      rw [d.single,card_singleton,d.card] at h
      push_cast at h
      rw [coe_singleton]
      linarith
    rcases V.eq_empty_or_nonempty with hv | hv
    · rw [← part,hv,union_empty,loop,card_singleton]
      norm_num
    have ext : edges d.S {x} V ≤ 1 := by
      suffices (arcs d.S {x} V).card ≤ 1 by unfold edges; exact_mod_cast this
      rw [card_le_one]
      rintro ⟨a,s⟩ h ⟨b,t⟩ h'
      obtain ⟨⟨ha,hs⟩,ha'⟩ := (mem_arcs _ _ _ _ _).mp h
      obtain ⟨⟨hb,ht⟩,hb'⟩ := (mem_arcs _ _ _ _ _).mp h'
      obtain rfl := mem_singleton.mp ha
      obtain rfl := mem_singleton.mp hb
      obtain ⟨p,_,rfl⟩ := mem_image.mp hs
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      rw [leaf p q (mem_erase.mp ha').2 (mem_erase.mp hb').2]
    have h := ih V (erase_ssubset hx) hv
    rw [← part,coe_union,edges_add_left _ _ _ _ hdis,edges_add_right _ _ _ _ di,
      edges_add_right _ _ _ _ di,loop,edges_comm d.symm V {x},card_union_of_disjoint hdis,
      card_singleton]
    push_cast
    linarith

theorem fixed_strict (U : Finset Γ) (ne : U.Nonempty) :
    (2*((m:ℝ)+3)-2)*U.card < boundary d.S U := by
  linarith [internal_edges d U ne,degree_sum d U]

end Paper6.Lift
