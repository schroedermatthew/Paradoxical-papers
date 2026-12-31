import Paper9.SweepDefs

/-! Layer counting with stabilizers. At level j a point appears if
more than j motions in F take the center there. Summing the sizes of
these ordinary sets recovers the counts with multiplicity. -/
open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Tower.Sweep
variable {G X : Type} [Group G] [MulAction G X] {F H : Finset G}

def layer (F : Finset G) (x : X) (j : ℕ) : Finset X :=
  (F.image (fun g => g • x)).filter fun y => j < (F.filter fun g => g • x = y).card

lemma at_layer {x y : X} {j : ℕ} :
    y ∈ layer F x j ↔ j < (F.filter fun g => g • x = y).card := by
  refine ⟨fun a => (mem_filter.mp a).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨g,hg⟩ := card_pos.mp (Nat.zero_le j |>.trans_lt h)
  exact mem_image.mpr ⟨g,mem_filter.mp hg⟩

lemma transfer (g : G) (s : ∀ u ∈ F, g*u ∈ H) (x : X) (j : ℕ) {y : X}
    (m : y ∈ layer F x j) : g • y ∈ layer H x j := by
  apply at_layer.mpr
  apply (at_layer.mp m).trans_le
  refine card_le_card_of_injOn (fun u => g*u) ?_ (mul_right_injective g).injOn
  intro u hu
  obtain ⟨t,e⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨s _ t,by rw [mul_smul,e]⟩

lemma layer_count (x : X) (P : Set X) {n : ℕ} (h : F.card ≤ n) :
    ∑ j ∈ range n, ((layer F x j).filter fun y => y ∉ P).card = (live F P x).card := by
  let B := (F.image fun g => g • x).filter fun y => y ∉ P
  have e (j) : ((layer F x j).filter fun y => y ∉ P) =
      B.filter fun y => j < (F.filter fun g => g • x = y).card := by
    ext y
    simp only [layer,B,mem_filter,and_assoc,and_comm]
  simp_rw [e,card_filter (fun y => _ < (F.filter fun g => g • x = y).card)]
  rw [sum_comm]
  have z (y : X) : ((range n).filter fun j => j < (F.filter fun g => g • x = y).card) =
      range (F.filter fun g => g • x = y).card := by
    ext j
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun l => l.trans_le ((card_filter_le _ _).trans h)
  simp_rw [← card_filter,z,card_range]
  rw [sum_card_fiberwise_eq_card_filter F B (fun g => g • x)]
  congr 1
  ext g
  simp only [B,live,mem_filter]
  exact and_congr_right fun t => and_iff_right (mem_image_of_mem _ t)

lemma all_count (x : X) {n : ℕ} (h : F.card ≤ n) :
    ∑ j ∈ range n, (layer F x j).card = F.card := by
  simpa [live] using layer_count x ∅ h

end Paper9.Tower.Sweep
