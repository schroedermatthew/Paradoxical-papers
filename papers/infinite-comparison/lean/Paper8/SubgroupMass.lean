import Paper8.TowerMass

/-! Section 4.1. The strict threshold 1/(p+1) permits at most p
simultaneous hits in each family of disjoint translates. -/

open Finset Paper8.Tower
open scoped Classical Pointwise
noncomputable section
namespace Paper8.SubgroupCase

variable {G X : Type} {I : Type} [Fintype I] {p : ℕ}

theorem count_heavy (u : Weights G) (hu : ∀ g, 0 ≤ u g)
    (ht : ∑' g, u g = 1) (B : I → Set G)
    (sep : ∀ i j z, z ∈ B i → z ∈ B j → i = j)
    (large : ∀ i, 1 / ((p:ℝ)+1) < mass (B i) u) :
    Fintype.card I ≤ p := by
  by_contra! h
  have : Nonempty I := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt h)
  have hsum : (∑ _ : I, 1 / ((p:ℝ)+1)) < 1 :=
    (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => large i)).trans_le
      (sum_mass_le_one u hu ht B sep)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_lt_one (by positivity)] at hsum
  have hh : Fintype.card I < p+1 := by exact_mod_cast hsum
  omega

theorem count_colors {S : Type} [Fintype S] (color : I → S) (u : Weights G)
    (hu : ∀ g, 0 ≤ u g) (ht : ∑' g, u g = 1) (B : I → Set G)
    (sep : ∀ i j z, color i = color j → z ∈ B i → z ∈ B j → i = j)
    (large : ∀ i, 1 / ((p:ℝ)+1) < mass (B i) u) :
    Fintype.card I ≤ p * Fintype.card S := by
  have each (s : S) : Fintype.card {i // color i = s} ≤ p := by
    refine count_heavy u hu ht (fun i => B i.val) ?_ (fun i => large i.val)
    intro i j z hi hj
    exact Subtype.ext (sep _ _ z (i.property.trans j.property.symm) hi hj)
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv color), Fintype.card_sigma]
  exact (sum_le_sum (fun s _ => each s)).trans_eq (by simp [mul_comm])

variable [Group G] [TopologicalSpace X] [MulAction G X]

/-- Open sources obtained by testing mass at the image point. Their
inverse translates cover, while the sum of all move counts is small. -/
theorem sources (ha : TopologicallyAmenable G X) (hp : 0 < p)
    (S L : Finset G) (A : Fin p → Set G) (q : Fin p → G) (color : L → S)
    (cover : ∀ z : G, ∃ i, (q i)⁻¹ * z ∈ A i)
    (sep : ∀ (l m : L) i j z, color l = color m →
      l.val * z ∈ A i → m.val * z ∈ A j → l = m ∧ i = j) :
    ∃ U : Fin p → Set X, (∀ i, IsOpen (U i)) ∧
      (∀ x : X, ∃ i, (q i)⁻¹ • x ∈ U i) ∧
      ∀ x : X, (∑ i, (L.filter fun g => g • x ∈ U i).card) ≤ p * S.card := by
  let δ := (1 / (p:ℝ) - 1 / ((p:ℝ)+1)) / 3
  have hδ : 0 < δ := div_pos (sub_pos.mpr
    (one_div_lt_one_div_of_lt (by positivity) (by linarith))) (by norm_num)
  let test := L ∪ univ.image (fun i => (q i)⁻¹)
  obtain ⟨μ, hμ, hn, ht, he⟩ := ha test δ hδ
  let U (i : Fin p) := {y : X | 1 / ((p:ℝ)+1) + δ < mass (A i) (μ y)}
  let shifted (i : Fin p) (g : G) := {z : G | g*z ∈ A i}
  have approx (x : X) (i : Fin p) (g : G) (hg : g ∈ test) :
      |mass (A i) (μ (g • x)) - mass (shifted i g) (μ x)| < δ :=
    (move_estimate _ _ g _ _ (fun _ => Iff.rfl)).trans_lt (he g hg x)
  refine ⟨U,fun i => isOpen_lt continuous_const ((continuous_mass (A i)).comp hμ),?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := large_member hp (μ x) (hn x) (ht x)
      (fun i => shifted i (q i)⁻¹) cover
    have hh := (abs_lt.mp (approx x i (q i)⁻¹
      (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))).1
    refine ⟨i,?_⟩
    change 1 / ((p:ℝ)+1) + δ < mass (A i) (μ ((q i)⁻¹ • x))
    unfold δ at *
    linarith only [hh, hi, hδ]
  · intro x
    let J (i : Fin p) := L.filter (fun g => g • x ∈ U i)
    let T := Σ i, ↥(J i)
    let move (s : T) : L := ⟨s.2.val,(mem_filter.mp s.2.property).1⟩
    have bound : Fintype.card T ≤ p * Fintype.card S := by
      refine count_colors (fun s => color (move s)) (μ x) (hn x) (ht x)
        (fun s => shifted s.1 (move s).val) ?_ ?_
      · rintro ⟨i,l⟩ ⟨j,m⟩ z h hl hm
        obtain ⟨e,rfl⟩ := sep _ _ i j z h hl hm
        exact congrArg (Sigma.mk i) (Subtype.ext (congrArg (fun r : L => r.val) e))
      · intro s
        have hx : 1 / ((p:ℝ)+1) + δ < mass (A s.1) (μ ((move s).val • x)) :=
          (mem_filter.mp s.2.property).2
        have hh := (abs_lt.mp (approx x s.1 (move s).val
          (mem_union_left _ (move s).property))).2
        exact lt_of_not_ge fun h => by linarith only [hx,hh,h]
    simpa only [T, J, Fintype.card_sigma, Fintype.card_coe] using bound

end Paper8.SubgroupCase
