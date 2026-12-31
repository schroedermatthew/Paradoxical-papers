import Paper11.Charge
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper 11: filling pairs (Section 4.1)

A pair consists of a mass with values in an ordered field `F` and a charge with values in an abelian group `Γ`. In Lean it is one charge with
values in `F × Γ`. It is filling on a set `A` if the mass is positive on nonempty clopen subsets of `A`, and if every such set contains a clopen
subset of every prescribed smaller positive mass and every prescribed charge.

`FillsOn.split` is rule 1 of Section 4.1, and `FillsOn.sub_dirac` is rule 3. `FillsOn.union` treats disjoint unions. The criterion
`FillsOn.of_exchange` splits the property into a part on masses and a part on the exchange of charge at equal mass.
-/

namespace Paper11

open Set Function

variable {X : Type*} [TopologicalSpace X] {F Γ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup Γ]

/-- The pair `κ` is filling on the clopen subsets of `A`. -/
structure FillsOn (κ : Charge X (F × Γ)) (A : Set X) : Prop where
  pos : ∀ U ⊆ A, IsClopen U → U.Nonempty → 0 < (κ U).1
  fill : ∀ U ⊆ A, IsClopen U → ∀ r, 0 < r → r < (κ U).1 → ∀ w, ∃ U' ⊆ U, IsClopen U' ∧ κ U' = (r, w)

variable {κ : Charge X (F × Γ)} {A B U V : Set X}

theorem Charge.nonempty_of_pos (h : 0 < (κ U).1) : U.Nonempty := by
  rw [← ne_empty_iff_nonempty]
  rintro rfl
  rw [κ.empty] at h
  exact lt_irrefl _ h

namespace FillsOn

theorem mono (h : FillsOn κ A) (hB : B ⊆ A) : FillsOn κ B :=
  ⟨fun U hU => h.pos U (hU.trans hB), fun U hU => h.fill U (hU.trans hB)⟩

theorem congr {κ' : Charge X (F × Γ)} (h : FillsOn κ A) (hκ : ∀ U ⊆ A, IsClopen U → κ' U = κ U) : FillsOn κ' A where
  pos U hU hUc hne := by rw [hκ U hU hUc]; exact h.pos U hU hUc hne
  fill U hU hUc r h0 hr w := by
    rw [hκ U hU hUc] at hr
    obtain ⟨U', h1, h2, h3⟩ := h.fill U hU hUc r h0 hr w
    exact ⟨U', h1, h2, by rw [hκ U' (h1.trans hU) h2, h3]⟩

theorem nonneg (h : FillsOn κ A) (hU : U ⊆ A) (hUc : IsClopen U) : 0 ≤ (κ U).1 := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · rw [κ.empty]; exact le_rfl
  · exact (h.pos U hU hUc hne).le

theorem mass_mono (h : FillsOn κ A) (hV : V ⊆ A) (hUc : IsClopen U) (hVc : IsClopen V) (hUV : U ⊆ V) : (κ U).1 ≤ (κ V).1 := by
  have h1 := h.nonneg (sdiff_subset.trans hV) (hVc.diff hUc)
  rw [κ.diff hVc hUc hUV, Prod.fst_sub] at h1
  linarith

/-- Rule 1 of Section 4.1 for a nonempty finite set of indices. -/
theorem split_finset (h : FillsOn κ A) {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (v : ι → F × Γ) (hv : ∀ i ∈ s, 0 < (v i).1) :
    ∀ {U : Set X}, U ⊆ A → IsClopen U → ∑ i ∈ s, v i = κ U → ∃ P : ι → Set X, (∀ i ∈ s, IsClopen (P i) ∧ κ (P i) = v i) ∧
      (s : Set ι).PairwiseDisjoint P ∧ ⋃ i ∈ s, P i = U := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact fun {U} _ hUc hsum => ⟨fun _ => U, fun i hi => ⟨hUc, by rw [← hsum, Finset.sum_singleton, Finset.mem_singleton.1 hi]⟩, by simp, by simp⟩
  | cons a s ha hs ih =>
    intro U hU hUc hsum
    rw [Finset.sum_cons] at hsum
    have h1 : 0 < ∑ i ∈ s, (v i).1 := Finset.sum_pos (fun i hi => hv i (Finset.mem_cons_of_mem hi)) hs
    have h2 : (κ U).1 = (v a).1 + ∑ i ∈ s, (v i).1 := by rw [← hsum, Prod.fst_add, Prod.fst_sum]
    obtain ⟨U', h3, h4, h5⟩ := h.fill U hU hUc (v a).1 (hv a (Finset.mem_cons_self a s)) (by linarith) (v a).2
    have h6 : ∑ i ∈ s, v i = κ (U \ U') := by rw [κ.diff hUc h4 h3, h5, ← hsum]; abel
    obtain ⟨P, h7, h8, h9⟩ := ih (fun i hi => hv i (Finset.mem_cons_of_mem hi)) (sdiff_subset.trans hU) (hUc.diff h4) h6
    have h10 : ∀ i ∈ s, i ≠ a := fun i hi e => ha (e ▸ hi)
    have h11 : ∀ i ∈ s, update P a U' i = P i := fun i hi => update_of_ne (h10 i hi) _ _
    refine ⟨update P a U', fun i hi => ?_, ?_, ?_⟩
    · rcases Finset.mem_cons.1 hi with rfl | hi
      · rw [update_self]; exact ⟨h4, h5⟩
      · rw [h11 i hi]; exact h7 i hi
    · rw [Finset.coe_cons]
      refine (Set.pairwiseDisjoint_insert_of_notMem (by exact_mod_cast ha)).2 ⟨fun i hi j hj hij => ?_, fun j hj => ?_⟩
      · rw [onFun, h11 i hi, h11 j hj]; exact h8 hi hj hij
      · rw [update_self, h11 j hj]
        exact disjoint_left.2 fun x hx hx' => ((h9 ▸ mem_biUnion hj hx' : x ∈ U \ U')).2 hx
    · rw [Finset.cons_eq_insert, Finset.set_biUnion_insert, update_self, iUnion₂_congr h11, h9, union_sdiff_cancel h3]

/-- **Rule 1 of Section 4.1 (splitting).** A clopen set can be split into cells with prescribed values of positive mass. -/
theorem split (h : FillsOn κ A) {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → F × Γ) (hv : ∀ i, 0 < (v i).1) (hU : U ⊆ A) (hUc : IsClopen U)
    (hs : ∑ i, v i = κ U) : ∃ P : ι → Set X, (∀ i, IsClopen (P i)) ∧ (∀ i, (P i).Nonempty) ∧ Pairwise (Disjoint on P) ∧ ⋃ i, P i = U ∧
      ∀ i, κ (P i) = v i := by
  obtain ⟨P, h1, h2, h3⟩ := h.split_finset Finset.univ Finset.univ_nonempty v (fun i _ => hv i) hU hUc hs
  refine ⟨P, fun i => (h1 i (Finset.mem_univ i)).1, fun i => ?_, fun i j hij => h2 (by simp) (by simp) hij, by simpa using h3, fun i => (h1 i (Finset.mem_univ i)).2⟩
  exact Charge.nonempty_of_pos (κ := κ) (by rw [(h1 i (Finset.mem_univ i)).2]; exact hv i)

/-- Every point has clopen neighborhoods of arbitrarily small mass. -/
theorem exists_small [Archimedean F] (h : FillsOn κ A) (hU : U ⊆ A) (hUc : IsClopen U) {x : X} (hx : x ∈ U) {ε : F} (hε : 0 < ε) :
    ∃ W ⊆ U, IsClopen W ∧ x ∈ W ∧ (κ W).1 < ε := by
  classical
  have hm := h.pos U hU hUc ⟨x, hx⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((κ U).1 / ε)
  have hn0 : (0 : F) < n := lt_trans (by positivity) hn
  have : NeZero n := ⟨by rintro rfl; simp at hn0⟩
  -- the cells have equal mass, and the first one gets the whole charge
  obtain ⟨P, h1, -, -, h2, h3⟩ := h.split (ι := Fin n) (fun i => ((κ U).1 / n, if i = 0 then (κ U).2 else 0)) (fun i => by positivity) hU hUc (by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    · rw [Prod.snd_sum]; simp)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h2 ▸ hx)
  refine ⟨P i, h2 ▸ subset_iUnion P i, h1 i, hi, ?_⟩
  rw [h3 i, div_lt_iff₀ hn0]
  rwa [div_lt_iff₀ hε, mul_comm] at hn

/-- A disjoint union of two sets with filling pairs. The mass is allocated in proportion, and the charge goes to one of the sets. -/
theorem union (hA : IsClopen A) (hB : IsClopen B) (hd : Disjoint A B) (h : FillsOn κ A) (h' : FillsOn κ B) : FillsOn κ (A ∪ B) := by
  have key : ∀ U ⊆ A ∪ B, IsClopen U → κ U = κ (U ∩ A) + κ (U ∩ B) := fun U hU hUc => by
    rw [← κ.union (hUc.inter hA) (hUc.inter hB) (hd.mono inter_subset_right inter_subset_right), ← inter_union_distrib_left,
      inter_eq_left.2 hU]
  have h0 : ∀ U, IsClopen U → 0 ≤ (κ (U ∩ A)).1 ∧ 0 ≤ (κ (U ∩ B)).1 := fun U hUc =>
    ⟨h.nonneg inter_subset_right (hUc.inter hA), h'.nonneg inter_subset_right (hUc.inter hB)⟩
  constructor
  · rintro U hU hUc ⟨x, hx⟩
    rw [key U hU hUc, Prod.fst_add]
    obtain ⟨h1, h2⟩ := h0 U hUc
    rcases hU hx with hx' | hx'
    · linarith [h.pos _ inter_subset_right (hUc.inter hA) ⟨x, hx, hx'⟩]
    · linarith [h'.pos _ inter_subset_right (hUc.inter hB) ⟨x, hx, hx'⟩]
  · intro U hU hUc r hr0 hr w
    rw [key U hU hUc, Prod.fst_add] at hr
    obtain ⟨h1, h2⟩ := h0 U hUc
    set a := (κ (U ∩ A)).1 with ha
    set b := (κ (U ∩ B)).1 with hb
    rcases h1.eq_or_lt with h3 | h3
    · obtain ⟨U', h4, h5, h6⟩ := h'.fill _ inter_subset_right (hUc.inter hB) r hr0 (by linarith) w
      exact ⟨U', h4.trans inter_subset_left, h5, h6⟩
    rcases h2.eq_or_lt with h3' | h3'
    · obtain ⟨U', h4, h5, h6⟩ := h.fill _ inter_subset_right (hUc.inter hA) r hr0 (by linarith) w
      exact ⟨U', h4.trans inter_subset_left, h5, h6⟩
    have hab : 0 < a + b := by linarith
    have h4 : r * a / (a + b) < a := by rw [div_lt_iff₀ hab]; nlinarith
    have h5 : r * b / (a + b) < b := by rw [div_lt_iff₀ hab]; nlinarith
    obtain ⟨U₁, h6, h7, h8⟩ := h.fill _ inter_subset_right (hUc.inter hA) (r * a / (a + b)) (by positivity) h4 w
    obtain ⟨U₂, h9, h10, h11⟩ := h'.fill _ inter_subset_right (hUc.inter hB) (r * b / (a + b)) (by positivity) h5 0
    refine ⟨U₁ ∪ U₂, union_subset (h6.trans inter_subset_left) (h9.trans inter_subset_left), h7.union h10, ?_⟩
    rw [κ.union h7 h10 (hd.mono (h6.trans inter_subset_right) (h9.trans inter_subset_right)), h8, h11, Prod.mk_add_mk, add_zero]
    refine Prod.ext ?_ rfl
    change r * a / (a + b) + r * b / (a + b) = r
    field_simp

theorem iUnion {ι : Type*} [Finite ι] {P : ι → Set X} (hP : ∀ i, IsClopen (P i)) (hd : Pairwise (Disjoint on P)) (h : ∀ i, FillsOn κ (P i)) :
    FillsOn κ (⋃ i, P i) := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ s : Finset ι, FillsOn κ (⋃ i ∈ s, P i) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun U hU _ hne => ?_, fun U hU _ r hr0 hr => ?_⟩
      · exact absurd (hU hne.some_mem) (by simp)
      · obtain ⟨x, hx⟩ := Charge.nonempty_of_pos (hr0.trans hr)
        exact absurd (hU hx) (by simp)
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      exact union (hP a) (isClopen_biUnion_finset fun i _ => hP i) (disjoint_iUnion₂_right.2 fun i hi => hd fun e => ha (e ▸ hi)) (h a) ih
  simpa using h1 Finset.univ

/-- **Rule 3 of Section 4.1 (a point mass).** The pair stays filling if a multiple of a point mass is subtracted from its charge. -/
theorem sub_dirac [Archimedean F] (h : FillsOn κ A) (x : X) (b : Γ) : FillsOn (κ - Charge.dirac x ((0 : F), b)) A := by
  have h1 : ∀ U, ((κ - Charge.dirac x ((0 : F), b)) U).1 = (κ U).1 := fun U => by
    by_cases hx : x ∈ U
    · rw [Charge.sub_apply, Charge.dirac_of_mem hx]; simp
    · rw [Charge.sub_apply, Charge.dirac_of_notMem hx]; simp
  refine ⟨fun U hU hUc hne => by rw [h1]; exact h.pos U hU hUc hne, fun U hU hUc r hr0 hr w => ?_⟩
  rw [h1] at hr
  by_cases hx : x ∈ U
  · -- choose the complement inside `U`, away from the point
    obtain ⟨W, h2, h3, h4, h5⟩ := h.exists_small hU hUc hx (lt_min hr0 (sub_pos.2 hr))
    obtain ⟨h6, h7⟩ := lt_min_iff.1 h5
    have h8 : (κ (U \ W)).1 = (κ U).1 - (κ W).1 := by rw [κ.diff hUc h3 h2]; rfl
    obtain ⟨V', h9, h10, h11⟩ := h.fill (U \ W) (sdiff_subset.trans hU) (hUc.diff h3) ((κ U).1 - r) (by linarith) (by rw [h8]; linarith)
      ((κ U).2 - b - w)
    have h12 : x ∈ U \ V' := ⟨hx, fun h' => (h9 h').2 h4⟩
    refine ⟨U \ V', sdiff_subset, hUc.diff h10, ?_⟩
    rw [Charge.sub_apply, Charge.dirac_of_mem h12, κ.diff hUc h10 (h9.trans sdiff_subset), h11]
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.snd_sub]; abel
  · obtain ⟨U', h2, h3, h4⟩ := h.fill U hU hUc r hr0 hr w
    exact ⟨U', h2, h3, by rw [Charge.sub_apply, Charge.dirac_of_notMem fun h' => hx (h2 h'), h4, sub_zero]⟩

/-- A criterion for filling pairs. The masses can be prescribed without regard to the charge. In addition, for two nonempty clopen sets `R⁺` and
`R⁻` and any `w` there are clopen sets `V₂ ⊆ R⁺` and `V₁ ⊆ R⁻` of the same mass whose charges differ by `w`. -/
theorem of_exchange (hpos : ∀ U ⊆ A, IsClopen U → U.Nonempty → 0 < (κ U).1)
    (hdiv : ∀ U ⊆ A, IsClopen U → ∀ r, 0 < r → r < (κ U).1 → ∃ U' ⊆ U, IsClopen U' ∧ (κ U').1 = r)
    (hex : ∀ R ⊆ A, ∀ R' ⊆ A, IsClopen R → IsClopen R' → R.Nonempty → R'.Nonempty → ∀ w : Γ, ∃ V ⊆ R, ∃ V' ⊆ R', IsClopen V ∧ IsClopen V' ∧
      (κ V').1 = (κ V).1 ∧ (κ V').2 = (κ V).2 + w) : FillsOn κ A := by
  refine ⟨hpos, fun U hU hUc r hr0 hr w => ?_⟩
  -- a set of the right mass that leaves room outside
  obtain ⟨U₁, h1, h2, h3⟩ := hdiv U hU hUc r hr0 hr
  have h4 : 0 < (κ (U \ U₁)).1 := by rw [κ.diff hUc h2 h1, Prod.fst_sub]; linarith
  obtain ⟨V, h5, V', h6, h7, h8, h9, h10⟩ := hex U₁ (h1.trans hU) (U \ U₁) (sdiff_subset.trans hU) h2 (hUc.diff h2)
    (Charge.nonempty_of_pos (by rw [h3]; exact hr0)) (Charge.nonempty_of_pos h4) (w - (κ U₁).2)
  refine ⟨(U₁ \ V) ∪ V', union_subset (sdiff_subset.trans h1) (h6.trans sdiff_subset), (h2.diff h7).union h8, ?_⟩
  rw [κ.union (h2.diff h7) h8 (disjoint_left.2 fun x hx hx' => (h6 hx').2 hx.1), κ.diff h2 h7 h5]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, Prod.fst_sub, h9, h3]; ring
  · rw [Prod.snd_add, Prod.snd_sub, h10]; abel

end FillsOn

/-- A filling pair on the image of an injective map that takes clopen sets to clopen sets. -/
theorem FillsOn.image {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : Injective f) (hcont : Continuous f)
    (hc : ∀ U, IsClopen U → IsClopen (f '' U)) {κ : Charge Y (F × Γ)} (h : FillsOn (κ.pull hf hc) A) : FillsOn κ (f '' A) where
  pos U hU hUc hne := by
    have h1 : f '' (f ⁻¹' U) = U := image_preimage_eq_of_subset (hU.trans (image_subset_range f A))
    have h2 := h.pos (f ⁻¹' U) (fun x hx => by obtain ⟨y, hy, e⟩ := hU hx; exact hf e ▸ hy) (hUc.preimage hcont) (by
      obtain ⟨y, hy⟩ := hne
      obtain ⟨x, -, rfl⟩ := hU hy
      exact ⟨x, hy⟩)
    rwa [Charge.pull_apply, h1] at h2
  fill U hU hUc r hr0 hr w := by
    have h1 : f '' (f ⁻¹' U) = U := image_preimage_eq_of_subset (hU.trans (image_subset_range f A))
    obtain ⟨U', h3, h4, h5⟩ := h.fill (f ⁻¹' U) (fun x hx => by obtain ⟨y, hy, e⟩ := hU hx; exact hf e ▸ hy) (hUc.preimage hcont) r hr0
      (by rwa [Charge.pull_apply, h1]) w
    exact ⟨f '' U', (image_mono h3).trans h1.subset, hc U' h4, h5⟩

theorem FillsOn.pull {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : Injective f) (hcont : Continuous f)
    (hc : ∀ U, IsClopen U → IsClopen (f '' U)) {κ : Charge Y (F × Γ)} (h : FillsOn κ (f '' A)) : FillsOn (κ.pull hf hc) A where
  pos U hU hUc hne := h.pos _ (image_mono hU) (hc U hUc) (hne.image f)
  fill U hU hUc r hr0 hr w := by
    obtain ⟨U', h1, h2, h3⟩ := h.fill _ (image_mono hU) (hc U hUc) r hr0 hr w
    have h4 : f '' (f ⁻¹' U') = U' := image_preimage_eq_of_subset (h1.trans (image_subset_range f U))
    exact ⟨f ⁻¹' U', fun x hx => by obtain ⟨y, hy, e⟩ := h1 hx; exact hf e ▸ hy, h2.preimage hcont, by rw [Charge.pull_apply, h4, h3]⟩

end Paper11
