import Paper5.ExteriorMap

/-! # The free Cayley boundary estimate and the stage without marks -/

noncomputable section
namespace Paper5.Exterior
open Classical Finset Cayley

variable {G : Type} [Group G] {k : ℕ} (d : Basis G k)

theorem Basis.single (x : G) : boundary d.S {x} = (d.S.card : ℝ) := by
  have eq : arcs d.S {x} (({x} : Finset G) : Set G)ᶜ = {x} ×ˢ d.S := by
    ext ⟨y,s⟩
    rw [mem_arcs,mem_product]
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    rw [show y = x from mem_singleton.mp h.1]
    intro he
    have same : x*s = x := mem_singleton.mp he
    exact d.no_one ((show s = 1 from mul_left_cancel (same.trans (mul_one x).symm)) ▸ (show s ∈ d.S from h.2))
  rw [boundary,edges,eq,card_product,card_singleton,one_mul]

/-- Each step from a point of U ends either in U or across its boundary. -/
theorem Basis.count_edges (U : Finset G) :
    edges d.S U U + boundary d.S U = (U.card : ℝ) * d.S.card := by
  rw [boundary, ← edges_add_right d.S U _ _ disjoint_compl_right, Set.union_compl_self]
  simp [edges,arcs]

/-- §13.1. A nonempty finite set spans at most its size minus one edges.
The directed count includes both orientations of each such edge. -/
theorem Basis.induced_edges (U : Finset G)
    (hne : U.Nonempty) : edges d.S U U ≤ 2 * ((U.card : ℝ) - 1) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨x,hx,leaf⟩ := d.leaf U hne
    let V := U.erase x
    have le : edges d.S {x} V ≤ 1 := by
      suffices (arcs d.S {x} V).card ≤ 1 by unfold edges; exact_mod_cast this
      rw [card_le_one]
      rintro ⟨a,s⟩ h ⟨b,t⟩ h'
      obtain ⟨⟨ha,hs⟩,m⟩ := (mem_arcs _ _ _ _ _).mp h
      obtain ⟨⟨hb,ht⟩,n⟩ := (mem_arcs _ _ _ _ _).mp h'
      obtain rfl := mem_singleton.mp ha
      obtain rfl := mem_singleton.mp hb
      obtain ⟨p,_,rfl⟩ := mem_image.mp hs
      obtain ⟨q,_,rfl⟩ := mem_image.mp ht
      rw [leaf p q (mem_erase.mp m).2 (mem_erase.mp n).2]
    have e : ({x} : Finset G) ∪ V = U := by simp [V,hx]
    have hd : Disjoint ({x} : Finset G) V := by simp [V]
    have single : edges d.S {x} {x} = 0 := by
      have count := d.count_edges {x}
      rw [d.single,card_singleton,Nat.cast_one,one_mul,coe_singleton] at count
      exact add_right_cancel (count.trans (zero_add _).symm)
    by_cases hem : V = ∅
    · rw [hem,union_empty] at e
      rw [← e]; simpa using single.le
    have sub := ih V (erase_ssubset hx) (ne_empty_iff_nonempty.mp hem)
    have ec : (U.card : ℝ) = 1 + V.card := by
      exact_mod_cast (by rw [← e,card_union_of_disjoint hd,card_singleton] : U.card = 1 + V.card)
    have split := edges_add_left d.S {x} V U hd
    rw [e] at split
    have de : Disjoint (({x} : Finset G) : Set G) (V : Set G) := by simpa using hd
    have row (W : Finset G) : edges d.S W U = edges d.S W {x} + edges d.S W V := by
      have row' := edges_add_right d.S W _ _ de
      rw [← coe_union,e,coe_singleton] at row'
      exact row'
    rw [row {x}, row V,single] at split
    have comm := edges_comm d.symm V {x}
    simp only [coe_singleton] at comm
    rw [comm] at split
    linarith

/-- Subtract twice the number of internal edges from the sum of degrees. -/
theorem Basis.expansion (U : Finset G) :
    (2*((k:ℝ)+3)-2)*U.card ≤ boundary d.S U := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp [boundary,edges,arcs]
  have count := d.count_edges U
  rw [d.card] at count
  push_cast at count
  linarith [d.induced_edges U hne]

def blank (hk : 2 ≤ k) : Family d (ColorSpace G) where
  data _ := {
    P := ∅
    h := fun _ _ => 0
    hk := hk
    good := by
      intro U _
      have e : edges d.S U ∅ = 0 := by simp [edges,arcs]
      rw [spareBoundary,e,mul_zero,sub_zero,one_mul]
      exact (mul_le_mul_of_nonneg_right (by norm_num; linarith)
        (Nat.cast_nonneg _)).trans (d.expansion U)
    valid := by simp [Valid]
    binary := by simp
    fixed := by simp
    zero := by simp }
  cl _ := isClopen_empty
  cont := continuous_const
  holes := by simp
  flow := by simp

end Paper5.Exterior
