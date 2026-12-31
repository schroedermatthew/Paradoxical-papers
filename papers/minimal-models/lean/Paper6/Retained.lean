import Paper6.ForestTest
import Paper5.ExteriorSelection

/-! # The retained prefix of the fixed generators (§§10.2–10.3)
Paper 5's ordered selection works with h ineligible edges, two different
target divergences and a prefix independent of the number of layers. -/

namespace Paper6.Ray
open Finset Paper5.Exterior
variable {m h q : ℕ}

def earlyIndex (le : q+1 ≤ m+3) (j : Fin (q+1)) : Index m := j.castLE le

theorem early_injective (le : q+1 ≤ m+3) : Function.Injective (earlyIndex le) :=
  fun _ _ e => Fin.ext (congrArg (fun x : Index m => x.val) e)

/-- The residual rank gives enough edges for two outgoing choices and
enough common generators for the argument in (25). -/
theorem retained (eq : q = 2*h+4) (hm : q+2*h+4 ≤ m+3) {p r : ℤ}
    (hp : p = q ∨ p = (q:ℤ)+1) (lo : p-h ≤ r) (hi : r ≤ p+h)
    (E : Finset (Index m)) (holes : (univ \ E).card ≤ h) :
    let n := r.toNat+1
    let le : q+1 ≤ m+3 := by omega
    pick E n ⊆ E ∧ (pick E n).card = n ∧ 2 ≤ n ∧
      ∃ s : Finset (Fin (q+1)), q+1-h ≤ s.card ∧ ∀ j ∈ s, earlyIndex le j ∈ pick E n := by
  intro n le
  have enough : n ≤ E.card := by
    have t := card_le_card_sdiff_add_card (s := (univ : Finset (Index m))) (t := E)
    rw [card_univ,Fintype.card_fin] at t
    unfold n
    omega
  have size : (pick E n).card = n := by
    rw [pick,List.toFinset_card_of_nodup (E.sort_nodup (· ≤ ·)).take,
      List.length_take,length_sort,min_eq_left enough]
  have sub : pick E n ⊆ E :=
    fun _ h => (E.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp h))
  refine ⟨sub,size,by unfold n; omega,?_⟩
  let L := univ.image (earlyIndex le)
  have num : L.card = q+1 := by
    unfold L
    rw [card_image_of_injective _ (early_injective le),card_univ,Fintype.card_fin]
  have large : q+1-h ≤ (L ∩ E).card := by
    have a := card_sdiff_add_card_inter L E
    have b := card_le_card (show L \ E ⊆ univ \ E from
      fun _ h => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩)
    omega
  have key : q+1-h ≤ (L ∩ pick E n).card := by
    by_cases all : pick E n ⊆ L
    · rw [inter_eq_right.mpr all,size]
      unfold n
      omega
    obtain ⟨i,chosen,late⟩ := not_subset.mp all
    apply large.trans
    apply card_le_card
    intro j hj
    obtain ⟨early,eligible⟩ := mem_inter.mp hj
    refine mem_inter.mpr ⟨early,?_⟩
    by_contra skipped
    obtain ⟨t,_,rfl⟩ := mem_image.mp early
    have cmp := pick_before chosen eligible skipped
    exact late (mem_image.mpr ⟨⟨i.val,lt_of_le_of_lt cmp t.isLt⟩,mem_univ _,Fin.ext rfl⟩)
  let s := univ.filter fun j => earlyIndex le j ∈ pick E n
  refine ⟨s, key.trans (le_trans (card_le_card ?_) (card_image_le (s := s)
    (f := earlyIndex le))), fun _ h => (mem_filter.mp h).2⟩
  intro i hi'
  obtain ⟨hl,he⟩ := mem_inter.mp hi'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
  exact mem_image.mpr ⟨j, mem_filter.mpr ⟨hj,he⟩,rfl⟩

end Paper6.Ray
