import Paper11.Hall
import Paper11.Swap
import Paper3.BipartiteFlow
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Paper 11: avoiding a finite list of graphs (proof of Lemma 5)

Let `U` and `V` be disjoint clopen sets with filling pairs of equal totals, and let `g i` be finitely many homeomorphisms of the space. There is
a swap of `U` and `V` that carries one pair to the other and differs from every `g i` at every point of `U`.

As in the text both sets are cut into `2 s + 1` coarse cells of equal mass, where `s` is the number of the `g i`, and then into fine cells. Two
fine cells are permitted if no `g i` takes a point of the first into the second. The weighted form of Hall's condition gives positive masses on
all permitted pairs, and the connected graph of permitted pairs carries the charges.
-/

namespace Paper11

open Set Function TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X]
  {F Γ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup Γ]

/-- A clopen set with a filling pair is a disjoint union of `n` cells of equal mass. -/
theorem FillsOn.exists_coarse {κ : Charge X (F × Γ)} {U : Set X} (h : FillsOn κ U) (hU : IsClopen U) (hne : U.Nonempty) (n : ℕ) [NeZero n] :
    ∃ P : Fin n → Set X, (∀ i, IsClopen (P i)) ∧ (∀ i, (P i).Nonempty) ∧ Pairwise (Disjoint on P) ∧ ⋃ i, P i = U ∧
      ∀ i, (κ (P i)).1 = (κ U).1 / n := by
  classical
  have hm := h.pos U subset_rfl hU hne
  have hn0 : (0 : F) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := h.split (ι := Fin n) (fun i => ((κ U).1 / n, if i = 0 then (κ U).2 else 0)) (fun i => by positivity)
    subset_rfl hU (by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    · rw [Prod.snd_sum]; simp)
  exact ⟨P, h1, h2, h3, h4, fun i => by rw [h5 i]⟩

/-- Fine cells: they lie in coarse cells, and every `g i` takes each of them into one coarse cell or away from all of them. -/
theorem exists_fine {U : Set X} (hU : IsClopen U) {n : ℕ} [NeZero n] {P Q : Fin n → Set X} (hP : ∀ i, IsClopen (P i)) (hPU : ⋃ i, P i = U)
    (hQ : ∀ i, IsClopen (Q i)) (hQd : Pairwise (Disjoint on Q)) {ι : Type*} [Finite ι] {g : ι → X → X} (hg : ∀ i, Continuous (g i)) :
    ∃ (r : ℕ) (u : Fin r → Set X), (∀ i, IsClopen (u i)) ∧ (∀ i, (u i).Nonempty) ∧ Pairwise (Disjoint on u) ∧ ⋃ i, u i = U ∧
      (∀ i, ∃ a, u i ⊆ P a) ∧ ∀ i l, ∃ b, ∀ x ∈ u i, ∀ b', g l x ∈ Q b' → b' = b := by
  classical
  obtain ⟨r, u, h1, h2, h3, h4, h5⟩ := exists_clopen_partition hU
    (p := fun W => (∃ a, W ⊆ P a) ∧ ∀ l, ∃ b, ∀ x ∈ W, ∀ b', g l x ∈ Q b' → b' = b)
    (fun W W' hW h => ⟨h.1.imp fun a ha => hW.trans ha, fun l => (h.2 l).imp fun b hb x hx => hb x (hW hx)⟩) (fun x hx => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 (hPU ▸ hx)
      have h6 : ∀ l, ∃ O, IsOpen O ∧ x ∈ O ∧ ∃ b, ∀ y ∈ O, ∀ b', g l y ∈ Q b' → b' = b := fun l => by
        by_cases h7 : ∃ b, g l x ∈ Q b
        · obtain ⟨b, hb⟩ := h7
          exact ⟨g l ⁻¹' Q b, (hQ b).2.preimage (hg l), hb, b, fun y hy b' hy' => by_contra fun h => disjoint_left.1 (hQd h) hy' hy⟩
        · refine ⟨g l ⁻¹' (⋃ b, Q b)ᶜ, (isClosed_iUnion_of_finite fun b => (hQ b).1).isOpen_compl.preimage (hg l), fun h => h7 (mem_iUnion.1 h),
            0, fun y hy b' hy' => absurd (mem_iUnion.2 ⟨b', hy'⟩) hy⟩
      choose O hO hxO hOb using h6
      refine ⟨P a ∩ ⋂ l, O l, (hP a).2.inter (isOpen_iInter_of_finite hO), ⟨ha, mem_iInter.2 hxO⟩, ⟨a, inter_subset_left⟩, fun l => ?_⟩
      obtain ⟨b, hb⟩ := hOb l
      exact ⟨b, fun y hy => hb y (mem_iInter.1 hy.2 l)⟩)
  exact ⟨r, u, h1, h2, h3, h4, fun i => (h5 i).1, fun i l => (h5 i).2 l⟩

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X] in
/-- The mass of the coarse cells with indices in a finite set, computed from the fine cells. -/
theorem Charge.sum_fine {κ : Charge X (F × Γ)} {U : Set X} {n r : ℕ} {P : Fin n → Set X} {u : Fin r → Set X}
    (hPd : Pairwise (Disjoint on P)) (hPU : ⋃ i, P i = U) (hu : ∀ i, IsClopen (u i)) (hud : Pairwise (Disjoint on u)) (huU : ⋃ i, u i = U) {a : Fin r → Fin n} (ha : ∀ i, u i ⊆ P (a i)) {m : F} (hm : ∀ i, (κ (P i)).1 = m)
    (S : Finset (Fin n)) : ∑ i with a i ∈ S, (κ (u i)).1 = S.card * m := by
  classical
  have h1 : ∀ c, κ (P c) = ∑ i with a i = c, κ (u i) := fun c => by
    rw [← κ.biUnion _ u (fun i _ => hu i) fun i _ j _ hij => hud hij]
    congr 1
    ext x
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 (huU ▸ hPU ▸ mem_iUnion.2 ⟨c, hx⟩ : x ∈ ⋃ i, u i)
      exact ⟨i, by_contra fun h' => disjoint_left.1 (hPd h') (ha i hi) hx, hi⟩
    · rintro ⟨i, rfl, hi⟩
      exact ha i hi
  have h2 : ∑ i with a i ∈ S, (κ (u i)).1 = ∑ c ∈ S, (κ (P c)).1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := S) (fun i hi => (Finset.mem_filter.1 hi).2)]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [h1 c, Prod.fst_sum, Finset.filter_filter]
    exact Finset.sum_congr (Finset.filter_congr fun i _ => ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩) fun _ _ => rfl
  rw [h2, Finset.sum_congr rfl fun c _ => hm c, Finset.sum_const, nsmul_eq_mul]

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X] [TopologicalSpace X] [AddCommGroup Γ] in
theorem exists_pos_le {ι : Type*} [Finite ι] (f : ι → F) (hf : ∀ i, 0 < f i) : ∃ ε : F, 0 < ε ∧ ∀ i, ε ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => h.elim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩

open Classical in
/-- Fine cells of `U` and `V`, the permitted pairs of cells, and values of positive mass on the permitted pairs with the given sums. -/
theorem exists_permitted {κ κ' : Charge X (F × Γ)} {U V : Set X} (hU : IsClopen U) (hV : IsClopen V) (h : FillsOn κ U)
    (h' : FillsOn κ' V) (e : κ U = κ' V) (hne : U.Nonempty) {ι : Type*} [Fintype ι] (g : ι → X ≃ₜ X) :
    ∃ (r r' : ℕ) (u : Fin r → Set X) (v : Fin r' → Set X) (E : Fin r → Fin r' → Prop) (w : Fin r → Fin r' → F × Γ),
      ((∀ i, IsClopen (u i)) ∧ Pairwise (Disjoint on u) ∧ ⋃ i, u i = U) ∧ ((∀ j, IsClopen (v j)) ∧ Pairwise (Disjoint on v) ∧ ⋃ j, v j = V) ∧
      (∀ i j, E i j → ∀ l, ∀ x ∈ u i, g l x ∉ v j) ∧ (∀ i, ∃ j, E i j) ∧ (∀ j, ∃ i, E i j) ∧ (∀ i j, E i j → 0 < (w i j).1) ∧
      (∀ i, ∑ j with E i j, w i j = κ (u i)) ∧ ∀ j, ∑ i with E i j, w i j = κ' (v j) := by
  have hm := h.pos U subset_rfl hU hne
  have hne' : V.Nonempty := Charge.nonempty_of_pos (κ := κ') (by rw [← e]; exact hm)
  -- coarse cells and fine cells
  set s := Fintype.card ι with hs
  obtain ⟨P, hP, hPne, hPd, hPU, hPm⟩ := h.exists_coarse hU hne (2 * s + 1)
  obtain ⟨Q, hQ, hQne, hQd, hQV, hQm⟩ := h'.exists_coarse hV hne' (2 * s + 1)
  obtain ⟨r, u, hu, hune, hud, huU, huP, huQ⟩ := exists_fine hU hP hPU hQ hQd (g := fun l => g l) fun l => (g l).continuous
  obtain ⟨r', v, hv, hvne, hvd, hvV, hvQ, hvP⟩ := exists_fine hV hQ hQV hP hPd (g := fun l => (g l).symm) fun l => (g l).symm.continuous
  choose a ha using huP
  choose b hb using hvQ
  choose β hβ using huQ
  choose α hα using hvP
  -- the permitted pairs
  obtain ⟨E, hEdef⟩ : ∃ E : Fin r → Fin r' → Prop, ∀ i j, E i j ↔ ∀ l, ∀ x ∈ u i, g l x ∉ v j := ⟨_, fun _ _ => Iff.rfl⟩
  have hE1 : ∀ i j, ¬E i j → b j ∈ Finset.univ.image (β i) := fun i j hij => by
    rw [hEdef] at hij
    push Not at hij
    obtain ⟨l, x, hx, hx'⟩ := hij
    exact Finset.mem_image.2 ⟨l, Finset.mem_univ l, (hβ i l x hx _ (hb j hx')).symm⟩
  have hE2 : ∀ i j, ¬E i j → a i ∈ Finset.univ.image (α j) := fun i j hij => by
    rw [hEdef] at hij
    push Not at hij
    obtain ⟨l, x, hx, hx'⟩ := hij
    refine Finset.mem_image.2 ⟨l, Finset.mem_univ l, (hα j l _ hx' _ ?_).symm⟩
    rw [(g l).symm_apply_apply]; exact ha i hx
  have hcβ : ∀ i, (Finset.univ.image (β i)).card ≤ s := fun i => Finset.card_image_le
  have hcα : ∀ j, (Finset.univ.image (α j)).card ≤ s := fun j => Finset.card_image_le
  have hbs : ∀ c, ∃ j, b j = c := fun c => by
    obtain ⟨x, hx⟩ := hQne c
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hvV ▸ hQV ▸ mem_iUnion.2 ⟨c, hx⟩ : x ∈ ⋃ j, v j)
    exact ⟨j, by_contra fun h' => disjoint_left.1 (hQd h') (hb j hj) hx⟩
  have has : ∀ c, ∃ i, a i = c := fun c => by
    obtain ⟨x, hx⟩ := hPne c
    obtain ⟨j, hj⟩ := mem_iUnion.1 (huU ▸ hPU ▸ mem_iUnion.2 ⟨c, hx⟩ : x ∈ ⋃ j, u j)
    exact ⟨j, by_contra fun h' => disjoint_left.1 (hPd h') (ha j hj) hx⟩
  have hcommon : ∀ i i', ∃ j, E i j ∧ E i' j := fun i i' => by
    obtain ⟨c, hc⟩ : ∃ c, c ∉ Finset.univ.image (β i) ∪ Finset.univ.image (β i') := by
      by_contra hcon
      push Not at hcon
      have h1 := Finset.card_le_card (fun c _ => hcon c : (Finset.univ : Finset (Fin (2 * s + 1))) ⊆ _)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h2 := Finset.card_union_le (Finset.univ.image (β i)) (Finset.univ.image (β i'))
      have h3 := hcβ i
      have h4 := hcβ i'
      omega
    obtain ⟨j, rfl⟩ := hbs c
    rw [Finset.mem_union, not_or] at hc
    exact ⟨j, by_contra fun h1 => hc.1 (hE1 i j h1), by_contra fun h1 => hc.2 (hE1 i' j h1)⟩
  have hpartner : ∀ j, ∃ i, E i j := fun j => by
    obtain ⟨c, hc⟩ : ∃ c, c ∉ Finset.univ.image (α j) := by
      by_contra hcon
      push Not at hcon
      have h1 := Finset.card_le_card (fun c _ => hcon c : (Finset.univ : Finset (Fin (2 * s + 1))) ⊆ _)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h3 := hcα j
      omega
    obtain ⟨i, rfl⟩ := has c
    exact ⟨i, by_contra fun h1 => hc (hE2 i j h1)⟩
  -- the common mass of the coarse cells
  set m₀ : F := (κ U).1 / ((2 * s + 1 : ℕ) : F) with hm₀
  have hm0 : 0 < m₀ := div_pos hm (by positivity)
  have hQm' : ∀ c, (κ' (Q c)).1 = m₀ := fun c => by rw [hQm c, ← e]
  have huSub : ∀ i, u i ⊆ U := fun i => huU ▸ subset_iUnion u i
  have hvSub : ∀ j, v j ⊆ V := fun j => hvV ▸ subset_iUnion v j
  have hsumU : ∑ i, κ (u i) = κ U := by rw [← κ.iUnion u hu hud, huU]
  have hsumV : ∑ j, κ' (v j) = κ' V := by rw [← κ'.iUnion v hv hvd, hvV]
  -- a small mass for every permitted pair
  obtain ⟨ε, hε, hεu, hεv, hεm⟩ : ∃ ε : F, 0 < ε ∧ (∀ i, ε ≤ (κ (u i)).1) ∧ (∀ j, ε ≤ (κ' (v j)).1) ∧ ε ≤ m₀ := by
    obtain ⟨ε₁, h1, h2⟩ := exists_pos_le (fun i => (κ (u i)).1) fun i => h.pos _ (huSub i) (hu i) (hune i)
    obtain ⟨ε₂, h3, h4⟩ := exists_pos_le (fun j => (κ' (v j)).1) fun j => h'.pos _ (hvSub j) (hv j) (hvne j)
    exact ⟨min ε₁ (min ε₂ m₀), lt_min h1 (lt_min h3 hm0), fun i => (min_le_left _ _).trans (h2 i),
      fun j => (min_le_right _ _).trans ((min_le_left _ _).trans (h4 j)), (min_le_right _ _).trans (min_le_right _ _)⟩
  set K : F := (r : F) * r' + r + r' + 1 with hK
  have hr : (0 : F) ≤ r := Nat.cast_nonneg r
  have hr' : (0 : F) ≤ r' := Nat.cast_nonneg r'
  have hKpos : 0 < K := by positivity
  set δ : F := ε / K with hδ
  have hδpos : 0 < δ := div_pos hε hKpos
  have hδK : δ * K = ε := div_mul_cancel₀ ε hKpos.ne'
  have hδ1 : r' * δ ≤ ε := by rw [← hδK, mul_comm]; exact mul_le_mul_of_nonneg_left (by rw [hK]; nlinarith [mul_nonneg hr hr']) hδpos.le
  have hδ2 : r * δ ≤ ε := by rw [← hδK, mul_comm]; exact mul_le_mul_of_nonneg_left (by rw [hK]; nlinarith [mul_nonneg hr hr']) hδpos.le
  have hδ3 : r' * (r * δ) ≤ ε := by
    rw [← hδK]; nlinarith [mul_nonneg hr hr', mul_nonneg hδpos.le hr, mul_nonneg hδpos.le hr']
  let d : Fin r → Fin r' → F := fun i j => if E i j then δ else 0
  have hd0 : ∀ i j, 0 ≤ d i j := fun i j => by
    simp only [d]; by_cases h1 : E i j
    · rw [ite_eq_left h1]; exact hδpos.le
    · rw [ite_eq_right h1]
  have hd1 : ∀ i j, d i j ≤ δ := fun i j => by
    simp only [d]; by_cases h1 : E i j
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]; exact hδpos.le
  have hdr : ∀ i, ∑ j, d i j ≤ r' * δ := fun i => (Finset.sum_le_sum fun j _ => hd1 i j).trans (by simp)
  have hdc : ∀ j, ∑ i, d i j ≤ r * δ := fun j => (Finset.sum_le_sum fun i _ => hd1 i j).trans (by simp)
  -- the remaining masses satisfy Hall's condition
  obtain ⟨φ, hφ0, hφE, hφr, hφc⟩ := exists_flow E (fun i => (κ (u i)).1 - ∑ j, d i j) (fun j => (κ' (v j)).1 - ∑ i, d i j)
    (fun i => sub_nonneg.2 ((hdr i).trans (hδ1.trans (hεu i)))) (fun j => sub_nonneg.2 ((hdc j).trans (hδ2.trans (hεv j)))) (by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm (f := fun j i => d i j), ← Prod.fst_sum, ← Prod.fst_sum, hsumU, hsumV, e])
    (fun S hS => by
      have hle : ∑ i ∈ S, ((κ (u i)).1 - ∑ j, d i j) ≤ ∑ i ∈ S, (κ (u i)).1 :=
        Finset.sum_le_sum fun i _ => sub_le_self _ (Finset.sum_nonneg fun j _ => hd0 i j)
      have hb0 : ∀ j, 0 ≤ (κ' (v j)).1 - ∑ i, d i j := fun j => sub_nonneg.2 ((hdc j).trans (hδ2.trans (hεv j)))
      have ha0 : ∀ i, 0 ≤ (κ (u i)).1 - ∑ j, d i j := fun i => sub_nonneg.2 ((hdr i).trans (hδ1.trans (hεu i)))
      by_cases hcase : ∑ i ∈ S, (κ (u i)).1 ≤ s * m₀
      · obtain ⟨i, hi⟩ := hS
        have h1 : (Finset.univ.filter fun j => b j ∈ (Finset.univ.image (β i))ᶜ) ⊆ nbh E S := fun j hj => by
          refine mem_nbh.2 ⟨i, hi, by_contra fun h1 => ?_⟩
          exact (Finset.mem_compl.1 (Finset.mem_filter.1 hj).2) (hE1 i j h1)
        have h2 := Charge.sum_fine (κ := κ') hQd hQV hv hvd hvV hb hQm' (Finset.univ.image (β i))ᶜ
        have h3 : (s + 1 : F) ≤ ((Finset.univ.image (β i))ᶜ.card : F) := by
          rw [Finset.card_compl, Fintype.card_fin]
          have := hcβ i
          exact_mod_cast (by omega : s + 1 ≤ 2 * s + 1 - (Finset.univ.image (β i)).card)
        have h4 : ∑ j with b j ∈ (Finset.univ.image (β i))ᶜ, ∑ i, d i j ≤ r' * (r * δ) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => Finset.sum_nonneg fun i _ => hd0 i j).trans ?_
          exact (Finset.sum_le_sum fun j _ => hdc j).trans (by simp)
        calc _ ≤ s * m₀ := hle.trans hcase
          _ ≤ (s + 1) * m₀ - r' * (r * δ) := by linarith [hδ3.trans hεm]
          _ ≤ ∑ j with b j ∈ (Finset.univ.image (β i))ᶜ, ((κ' (v j)).1 - ∑ i, d i j) := by
            rw [Finset.sum_sub_distrib, h2]
            have := mul_le_mul_of_nonneg_right h3 hm0.le
            linarith
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg h1 fun j _ _ => hb0 j
      · have h1 : nbh E S = Finset.univ := Finset.eq_univ_iff_forall.2 fun j => by
          by_contra h1
          refine hcase ?_
          have h2 : S ⊆ Finset.univ.filter fun i => a i ∈ Finset.univ.image (α j) := fun i hi =>
            Finset.mem_filter.2 ⟨Finset.mem_univ i, hE2 i j fun h2 => h1 (mem_nbh.2 ⟨i, hi, h2⟩)⟩
          refine (Finset.sum_le_sum_of_subset_of_nonneg h2 fun i _ _ => (h.pos _ (huSub i) (hu i) (hune i)).le).trans ?_
          rw [Charge.sum_fine (κ := κ) hPd hPU hu hud huU ha hPm]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcα j) hm0.le
        rw [h1]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => ha0 i).trans (le_of_eq ?_)
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm (f := fun j i => d i j), ← Prod.fst_sum, ← Prod.fst_sum, hsumU,
          hsumV, e])
  -- the charges on the permitted pairs
  have hrne : Nonempty (Fin r) := let ⟨i, _⟩ := has 0; ⟨i⟩
  have hrne' : Nonempty (Fin r') := let ⟨j, _⟩ := hbs 0; ⟨j⟩
  let S : Fin r ⊕ Fin r' → Fin r ⊕ Fin r' → Prop := fun x y => ∃ i j, E i j ∧ ((x = Sum.inl i ∧ y = Sum.inr j) ∨ (x = Sum.inr j ∧ y = Sum.inl i))
  have hS1 : ∀ i j, E i j → S (Sum.inl i) (Sum.inr j) := fun i j h1 => ⟨i, j, h1, Or.inl ⟨rfl, rfl⟩⟩
  have hS2 : ∀ i j, E i j → S (Sum.inr j) (Sum.inl i) := fun i j h1 => ⟨i, j, h1, Or.inr ⟨rfl, rfl⟩⟩
  have hconn : ∀ x y, Relation.ReflTransGen S x y := fun x y => by
    have h1 : ∀ i i', Relation.ReflTransGen S (Sum.inl i) (Sum.inl i') := fun i i' => by
      obtain ⟨j, hj, hj'⟩ := hcommon i i'
      exact (Relation.ReflTransGen.single (hS1 i j hj)).tail (hS2 i' j hj')
    rcases x with i | j <;> rcases y with i' | j'
    · exact h1 i i'
    · obtain ⟨i', hi'⟩ := hpartner j'
      exact (h1 i i').tail (hS1 _ _ hi')
    · obtain ⟨i, hi⟩ := hpartner j
      exact (h1 i i').head (hS2 _ _ hi)
    · obtain ⟨i, hi⟩ := hpartner j
      obtain ⟨i', hi'⟩ := hpartner j'
      exact ((h1 i i').head (hS2 _ _ hi)).tail (hS1 _ _ hi')
  obtain ⟨w, hwE, hwr, hwc⟩ := Paper3.BaireCompletion.exists_bipartite_edge_weights E
    (fun x y => Relation.ReflTransGen.mono (r := S) (by rintro _ _ ⟨i, j, h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact h1) x y (hconn x y)) (fun i => (κ (u i)).2) (fun j => (κ' (v j)).2)
    (by rw [← Prod.snd_sum, ← Prod.snd_sum, hsumU, hsumV, e])
  refine ⟨r, r', u, v, E, fun i j => (φ i j + d i j, w i j), ⟨hu, hud, huU⟩, ⟨hv, hvd, hvV⟩, fun i j => (hEdef i j).1,
    fun i => (hcommon i i).imp fun _ h1 => h1.1, hpartner, fun i j hij => ?_, fun i => ?_, fun j => ?_⟩
  · have h1 : d i j = δ := ite_eq_left hij
    change 0 < φ i j + d i j
    rw [h1]; linarith [hφ0 i j]
  · have h1 : ∀ j, ¬E i j → (φ i j + d i j, w i j) = 0 := fun j h2 => by
      have h3 : d i j = 0 := ite_eq_right h2
      rw [hφE i j h2, hwE i j h2, h3, add_zero]; rfl
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => h1 j fun h2 =>
      hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, h2⟩)).trans (Prod.ext ?_ ?_)
    · rw [Prod.fst_sum]; change ∑ j, (φ i j + d i j) = _; rw [Finset.sum_add_distrib, hφr]; ring
    · rw [Prod.snd_sum]; exact hwr i
  · have h1 : ∀ i, ¬E i j → (φ i j + d i j, w i j) = 0 := fun i h2 => by
      have h3 : d i j = 0 := ite_eq_right h2
      rw [hφE i j h2, hwE i j h2, h3, add_zero]; rfl
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => h1 j fun h2 =>
      hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, h2⟩)).trans (Prod.ext ?_ ?_)
    · rw [Prod.fst_sum]; change ∑ i, (φ i j + d i j) = _; rw [Finset.sum_add_distrib, hφc]; ring
    · rw [Prod.snd_sum]; exact hwc j

open Classical in
/-- **Avoiding a finite list of graphs.** -/
theorem exists_avoiding {κ κ' : Charge X (F × Γ)} {U V : Set X} (hU : IsClopen U) (hV : IsClopen V) (hd : Disjoint U V) (h : FillsOn κ U)
    (h' : FillsOn κ' V) (e : κ U = κ' V) {ι : Type*} [Finite ι] (g : ι → X ≃ₜ X) :
    ∃ σ, IsSwap U V σ ∧ Carries κ κ' U σ ∧ ∀ l, ∀ x ∈ U, σ x ≠ g l x := by
  have := Fintype.ofFinite ι
  rcases U.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨σ, h1, h2⟩ := exists_swap hU hV hd h h' e
    exact ⟨σ, h1, h2, fun _ x hx => absurd hx (notMem_empty x)⟩
  obtain ⟨r, r', u, v, E, w, ⟨hu, hud, huU⟩, ⟨hv, hvd, hvV⟩, hE, hEr, hEc, hw, hwr, hwc⟩ := exists_permitted hU hV h h' e hne g
  have huSub : ∀ i, u i ⊆ U := fun i => huU ▸ subset_iUnion u i
  have hvSub : ∀ j, v j ⊆ V := fun j => hvV ▸ subset_iUnion v j
  -- split every fine cell into one piece for each permitted partner
  choose P hP hPd hPu using fun i => h.split_finset (Finset.univ.filter fun j => E i j)
    (let ⟨j, hj⟩ := hEr i; ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩) (w i) (fun j hj => hw i j (Finset.mem_filter.1 hj).2)
    (huSub i) (hu i) (hwr i)
  choose Q hQ hQd hQv using fun j => h'.split_finset (Finset.univ.filter fun i => E i j)
    (let ⟨i, hi⟩ := hEc j; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩) (fun i => w i j) (fun i hi => hw i j (Finset.mem_filter.1 hi).2)
    (hvSub j) (hv j) (hwc j)
  let I := {p : Fin r × Fin r' // E p.1 p.2}
  have hmem : ∀ k : I, k.1.2 ∈ Finset.univ.filter fun j => E k.1.1 j := fun k => Finset.mem_filter.2 ⟨Finset.mem_univ _, k.2⟩
  have hmem' : ∀ k : I, k.1.1 ∈ Finset.univ.filter fun i => E i k.1.2 := fun k => Finset.mem_filter.2 ⟨Finset.mem_univ _, k.2⟩
  let A : I → Set X := fun k => P k.1.1 k.1.2
  let B : I → Set X := fun k => Q k.1.2 k.1.1
  have hA : ∀ k, IsClopen (A k) := fun k => (hP _ _ (hmem k)).1
  have hB : ∀ k, IsClopen (B k) := fun k => (hQ _ _ (hmem' k)).1
  have hAu : ∀ k, A k ⊆ u k.1.1 := fun k x hx => hPu k.1.1 ▸ mem_biUnion (hmem k) hx
  have hBv : ∀ k, B k ⊆ v k.1.2 := fun k x hx => hQv k.1.2 ▸ mem_biUnion (hmem' k) hx
  have hAU : ∀ k, A k ⊆ U := fun k => (hAu k).trans (huSub _)
  have hBV : ∀ k, B k ⊆ V := fun k => (hBv k).trans (hvSub _)
  have hAB : ∀ k, Disjoint (A k) (B k) := fun k => hd.mono (hAU k) (hBV k)
  have hAd : Pairwise (Disjoint on A) := fun k k' hk => by
    by_cases h1 : k.1.1 = k'.1.1
    · have h2 : k.1.2 ≠ k'.1.2 := fun h2 => hk (Subtype.ext (Prod.ext h1 h2))
      have h3 := hPd k.1.1 (hmem k) (by rw [h1]; exact hmem k') h2
      change Disjoint (P k.1.1 k.1.2) (P k'.1.1 k'.1.2)
      rw [← h1]; exact h3
    · exact (hud h1).mono (hAu k) (hAu k')
  have hBd : Pairwise (Disjoint on B) := fun k k' hk => by
    by_cases h1 : k.1.2 = k'.1.2
    · have h2 : k.1.1 ≠ k'.1.1 := fun h2 => hk (Subtype.ext (Prod.ext h2 h1))
      have h3 := hQd k.1.2 (hmem' k) (by rw [h1]; exact hmem' k') h2
      change Disjoint (Q k.1.2 k.1.1) (Q k'.1.2 k'.1.1)
      rw [← h1]; exact h3
    · exact (hvd h1).mono (hBv k) (hBv k')
  have hAun : ⋃ k, A k = U := by
    refine Subset.antisymm (iUnion_subset hAU) fun x hx => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (huU ▸ hx)
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 (hPu i ▸ hi)
    exact mem_iUnion.2 ⟨⟨(i, j), (Finset.mem_filter.1 hj).2⟩, hj'⟩
  have hBun : ⋃ k, B k = V := by
    refine Subset.antisymm (iUnion_subset hBV) fun x hx => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hvV ▸ hx)
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 (hQv j ▸ hj)
    exact mem_iUnion.2 ⟨⟨(i, j), (Finset.mem_filter.1 hi).2⟩, hi'⟩
  -- match corresponding pieces and glue
  choose σ hσ hσc using fun k : I => exists_swap (hA k) (hB k) (hAB k) (h.mono (hAU k)) (h'.mono (hBV k))
    ((hP _ _ (hmem k)).2.trans (hQ _ _ (hmem' k)).2.symm)
  have hdis : Pairwise (Disjoint on fun k => A k ∪ B k) := fun k k' hk => by
    refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hAd hk, hd.mono (hAU k) (hBV k')⟩, disjoint_union_right.2 ⟨?_, hBd hk⟩⟩
    exact (hd.mono (hAU k') (hBV k)).symm
  obtain ⟨τ, hτ, hτσ⟩ := IsSwap.glue hA hB hdis hσ
  have hτc := Carries.glue hA hdis hτ hσ hτσ hσc
  rw [hAun] at hτ hτc
  rw [hBun] at hτ
  refine ⟨τ, hτ, hτc, fun l x hx hxl => ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hAun ▸ hx : x ∈ ⋃ k, A k)
  rw [hτσ k x (Or.inl hk)] at hxl
  exact hE _ _ k.2 l x (hAu k hk) (hxl ▸ hBv k ((hσ k).left x hk))

end Paper11
