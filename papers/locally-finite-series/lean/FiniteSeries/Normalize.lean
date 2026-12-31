import FiniteSeries.Lower

/-! # §3.1. Completing a finite generating set under conjugation by one letter -/

noncomputable section
namespace FiniteSeries.Growth
open Set Subgroup
open scoped Classical Pointwise
variable {G : Type} [Group G]

def C (V : Finset G) := Subgroup.closure (↑V : Set G)

theorem closed_conj (a : G) (V : Finset G)
    (h : ∀ x ∈ V, a*x*a⁻¹ ∈ C V ∧ a⁻¹*x*a ∈ C V) : a ∈ normalizer (C V) := by
  have s : C V ≤ (C V).comap (MulAut.conj a).toMonoidHom :=
    (Subgroup.closure_le _).mpr (fun x hx => (h x hx).1)
  have t : C V ≤ (C V).comap (MulAut.conj a⁻¹).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    change a⁻¹*x*(a⁻¹)⁻¹ ∈ C V
    rw [inv_inv]
    exact (h x hx).2
  apply mem_normalizer_iff.mpr
  intro x
  refine ⟨fun z => s z,fun z => ?_⟩
  have m : a⁻¹*(a*x*a⁻¹)*(a⁻¹)⁻¹ ∈ C V := t z
  simpa only [inv_inv,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] using m

theorem grow_set (a : G) (d : ℕ) (V : Finset G)
    (h : ∀ x ∈ V, x ∈ upperCentralSeries G (d+1)) :
    ∃ E : Finset G, (∀ x ∈ E, x ∈ upperCentralSeries G d) ∧
      a ∈ normalizer (C (V ∪ E)) := by
  induction d generalizing V with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    rw [Finset.union_empty]
    apply closed_conj
    intro x hx
    have q := h x hx
    rw [upperCentralSeries_one,Subgroup.mem_center_iff] at q
    have v : x ∈ C V := subset_closure hx
    rw [q a,q a⁻¹,mul_inv_cancel_right,inv_mul_cancel_right]
    exact ⟨v,v⟩
  | succ d ih =>
    let A (x : G) := x⁻¹*a⁻¹*x*a
    let B (x : G) := x⁻¹*a*x*a⁻¹
    let U := V.image A ∪ V.image B
    have l : ∀ x ∈ U, x ∈ upperCentralSeries G (d+1) := by
      intro x hx
      rcases Finset.mem_union.mp hx with r|r
      · obtain ⟨y,e,rfl⟩ := Finset.mem_image.mp r
        exact lower (h y e) a
      obtain ⟨y,e,rfl⟩ := Finset.mem_image.mp r
      simpa [B] using lower (h y e) a⁻¹
    obtain ⟨E,m,n⟩ := ih U l
    refine ⟨U ∪ E,fun x hx => (Finset.mem_union.mp hx).elim (l x)
      (fun e => upperCentralSeries_mono G (Nat.le_succ _) (m _ e)),?_⟩
    let H := C (V ∪ (U ∪ E))
    have le : C (U ∪ E) ≤ H := Subgroup.closure_mono (by
      intro x hx;exact Finset.mem_union_right _ hx)
    apply closed_conj
    intro x hx
    have t : x ∈ H := Subgroup.subset_closure hx
    rcases Finset.mem_union.mp hx with v|v
    · have s (y) (hy : y ∈ U) : x*y ∈ H :=
        H.mul_mem t (le (Subgroup.subset_closure (Finset.mem_union_left _ hy)))
      constructor
      · simpa [B,← mul_assoc] using s _ (Finset.mem_union_right _ (Finset.mem_image_of_mem B v))
      simpa [A,← mul_assoc] using s _ (Finset.mem_union_left _ (Finset.mem_image_of_mem A v))
    have q : x ∈ C (U ∪ E) := Subgroup.subset_closure v
    have i : a⁻¹ ∈ normalizer (C (U ∪ E)) := Subgroup.inv_mem _ n
    have r := (mem_normalizer_iff.mp i x).mp q
    rw [inv_inv] at r
    exact ⟨le ((mem_normalizer_iff.mp n x).mp q),le r⟩

end FiniteSeries.Growth
