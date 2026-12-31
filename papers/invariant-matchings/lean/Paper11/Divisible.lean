import Paper11.Fill
import Paper11.Product
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators

/-!
# Paper 11: how filling pairs are verified (proofs of Lemmas 3, 4, 14 and 15)

The proofs in the text have two parts. The first part finds a clopen set of prescribed mass inside a disjoint union of rectangles: take whole
rectangles, and cut one of them. This is the property `Div` of the mass, and `Div.prod` treats products. The second part corrects the charge
inside small pieces of equal mass. `Exch κ A w` says that the charge `w` can be gained in this way. The possible gains form a subgroup.
-/

namespace Paper11

open Set Function

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {F Γ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup Γ]

/-- Every smaller positive mass occurs inside `A`. -/
def DivOn (ν : Charge X F) (A : Set X) : Prop := ∀ U ⊆ A, IsClopen U → ∀ r, 0 < r → r < ν U → ∃ U' ⊆ U, IsClopen U' ∧ ν U' = r

/-- The mass is positive on the nonempty clopen subsets of `A`. -/
def PosOn (ν : Charge X F) (A : Set X) : Prop := ∀ U ⊆ A, IsClopen U → U.Nonempty → 0 < ν U

theorem PosOn.nonneg {ν : Charge X F} {A U : Set X} (h : PosOn ν A) (hU : U ⊆ A) (hUc : IsClopen U) : 0 ≤ ν U := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · rw [ν.empty]
  · exact (h U hU hUc hne).le

theorem PosOn.mono {ν : Charge X F} {A B : Set X} (h : PosOn ν A) (hB : B ⊆ A) : PosOn ν B := fun U hU => h U (hU.trans hB)
theorem DivOn.mono {ν : Charge X F} {A B : Set X} (h : DivOn ν A) (hB : B ⊆ A) : DivOn ν B := fun U hU => h U (hU.trans hB)

/-- One set from which every smaller positive mass can be cut. -/
def Cut (ν : Charge X F) (U : Set X) : Prop := ∀ r, 0 < r → r < ν U → ∃ U' ⊆ U, IsClopen U' ∧ ν U' = r

theorem Cut.union {ν : Charge X F} {U V : Set X} (hU : IsClopen U) (hV : IsClopen V) (hd : Disjoint U V) (h : Cut ν U) (h' : Cut ν V)
    : Cut ν (U ∪ V) := fun r hr0 hr => by
  rw [ν.union hU hV hd] at hr
  rcases lt_trichotomy r (ν U) with h1 | h1 | h1
  · obtain ⟨W, h2, h3, h4⟩ := h r hr0 h1
    exact ⟨W, h2.trans subset_union_left, h3, h4⟩
  · exact ⟨U, subset_union_left, hU, h1.symm⟩
  · obtain ⟨W, h2, h3, h4⟩ := h' (r - ν U) (by linarith) (by linarith)
    exact ⟨U ∪ W, union_subset_union_right U h2, hU.union h3, by rw [ν.union hU h3 (hd.mono_right h2), h4]; ring⟩

theorem Cut.iUnion {ν : Charge X F} {ι : Type*} [Finite ι] {P : ι → Set X} (hP : ∀ i, IsClopen (P i)) (hd : Pairwise (Disjoint on P))
    (h : ∀ i, Cut ν (P i)) : Cut ν (⋃ i, P i) := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ s : Finset ι, Cut ν (⋃ i ∈ s, P i) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro r hr0 hr
      have h2 : ν (⋃ i ∈ (∅ : Finset ι), P i) = 0 := by simp [ν.empty]
      rw [h2] at hr
      exact absurd hr (not_lt.2 hr0.le)
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      exact (h a).union (hP a) (isClopen_biUnion_finset fun i _ => hP i) (disjoint_iUnion₂_right.2 fun i hi => hd fun e => ha (e ▸ hi)) ih
  simpa using h1 Finset.univ

/-- The product of two masses with values in the field. -/
noncomputable def mulCharge [CompactSpace X] [CompactSpace Y] (ν : Charge X F) (ν' : Charge Y F) : Charge (X × Y) F :=
  ν.prod AddMonoidHom.mul ν'

theorem mulCharge_rect [CompactSpace X] [CompactSpace Y] (ν : Charge X F) (ν' : Charge Y F) {P : Set X} (hP : IsClopen P) (Q : Set Y) :
    mulCharge ν ν' (P ×ˢ Q) = ν P * ν' Q := Charge.prod_rect _ _ _ hP Q

/-- **Take whole rectangles and cut one of them.** The product of a positive mass and a divisible mass is divisible. -/
theorem DivOn.prod [CompactSpace X] [CompactSpace Y] {ν : Charge X F} {ν' : Charge Y F} (h : PosOn ν univ) (h' : DivOn ν' univ) :
    DivOn (mulCharge ν ν') univ := fun U _ hU => by
  obtain ⟨n, P, Q, h1, h2, h3, h4, -, -, rfl⟩ := exists_rectangles hU
  refine Cut.iUnion (fun i => (h1 i).prod (h3 i)) (fun i j hij => (h4 hij).set_prod_left _ _) fun i r hr0 hr => ?_
  rw [mulCharge_rect _ _ (h1 i)] at hr
  have h5 := h (P i) (subset_univ _) (h1 i) (h2 i)
  obtain ⟨V, h6, h7, h8⟩ := h' (Q i) (subset_univ _) (h3 i) (r / ν (P i)) (div_pos hr0 h5) (by rwa [div_lt_iff₀ h5, mul_comm])
  exact ⟨P i ×ˢ V, prod_mono subset_rfl h6, (h1 i).prod h7, by rw [mulCharge_rect _ _ (h1 i), h8, mul_div_cancel₀ _ h5.ne']⟩

theorem PosOn.prod [CompactSpace X] [CompactSpace Y] {ν : Charge X F} {ν' : Charge Y F} (h : PosOn ν univ) (h' : PosOn ν' univ) :
    PosOn (mulCharge ν ν') univ := fun U _ hU hne => by
  obtain ⟨n, P, Q, h1, h2, h3, h4, -, -, rfl⟩ := exists_rectangles hU
  rw [(mulCharge ν ν').iUnion _ (fun i => (h1 i).prod (h3 i)) fun i j hij => (h4 hij).set_prod_left _ _]
  obtain ⟨⟨x, y⟩, hxy⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 hxy
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · rw [mulCharge_rect _ _ (h1 j)]
    exact mul_nonneg (h.nonneg (subset_univ _) (h1 j)) (h'.nonneg (subset_univ _) (h3 j))
  · rw [mulCharge_rect _ _ (h1 i)]
    exact mul_pos (h _ (subset_univ _) (h1 i) (h2 i)) (h' _ (subset_univ _) (h3 i) ⟨y, hi.2⟩)

/-- A nonempty clopen subset of a product contains a nonempty clopen rectangle. -/
theorem exists_rect [CompactSpace X] [CompactSpace Y] {U : Set (X × Y)} (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ P Q, IsClopen P ∧ IsClopen Q ∧ P.Nonempty ∧ Q.Nonempty ∧ P ×ˢ Q ⊆ U := by
  obtain ⟨n, P, Q, h1, h2, h3, -, -, -, h5⟩ := exists_rectangles hU
  obtain ⟨⟨x, y⟩, hxy⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h5 ▸ hxy : (x, y) ∈ ⋃ i, P i ×ˢ Q i)
  exact ⟨P i, Q i, h1 i, h3 i, h2 i, ⟨y, hi.2⟩, h5 ▸ subset_iUnion (fun i => P i ×ˢ Q i) i⟩

/-- The charge `w` can be gained by passing from a piece of `R` to a piece of `R'` of the same mass. -/
def Exch (κ : Charge X (F × Γ)) (A : Set X) (w : Γ) : Prop := ∀ R ⊆ A, ∀ R' ⊆ A, IsClopen R → IsClopen R' → R.Nonempty → R'.Nonempty →
  ∃ V ⊆ R, ∃ V' ⊆ R', IsClopen V ∧ IsClopen V' ∧ (κ V').1 = (κ V).1 ∧ (κ V').2 = (κ V).2 + w

namespace Exch

variable {κ : Charge X (F × Γ)} {A : Set X} {w w' : Γ}

theorem zero : Exch κ A 0 := fun _ _ _ _ _ _ _ _ => ⟨∅, empty_subset _, ∅, empty_subset _, isClopen_empty, isClopen_empty, rfl, (add_zero _).symm⟩

theorem neg (h : Exch κ A w) : Exch κ A (-w) := fun R hR R' hR' hc hc' hne hne' => by
  obtain ⟨V, h1, V', h2, h3, h4, h5, h6⟩ := h R' hR' R hR hc' hc hne' hne
  exact ⟨V', h2, V, h1, h4, h3, h5.symm, by rw [h6]; abel⟩

/-- A nonempty clopen set can be split into two nonempty clopen sets. -/
theorem exists_split (hpos : PosOn (κ.map (AddMonoidHom.fst F Γ)) A) (hdiv : DivOn (κ.map (AddMonoidHom.fst F Γ)) A) {R : Set X} (hR : R ⊆ A)
    (hc : IsClopen R) (hne : R.Nonempty) : ∃ R₁ ⊆ R, IsClopen R₁ ∧ R₁.Nonempty ∧ (R \ R₁).Nonempty := by
  have h1 := hpos R hR hc hne
  obtain ⟨R₁, h2, h3, h4⟩ := hdiv R hR hc _ (half_pos h1) (half_lt_self h1)
  refine ⟨R₁, h2, h3, ?_, ?_⟩
  · rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [Charge.empty] at h4
    linarith
  · rw [← ne_empty_iff_nonempty]
    intro e
    have h5 : R₁ = R := Subset.antisymm h2 (sdiff_eq_empty.1 e)
    rw [h5] at h4
    linarith

theorem add (hpos : PosOn (κ.map (AddMonoidHom.fst F Γ)) A) (hdiv : DivOn (κ.map (AddMonoidHom.fst F Γ)) A) (h : Exch κ A w) (h' : Exch κ A w') :
    Exch κ A (w + w') := fun R hR R' hR' hc hc' hne hne' => by
  obtain ⟨R₁, h1, h2, h3, h4⟩ := exists_split hpos hdiv hR hc hne
  obtain ⟨R₁', h1', h2', h3', h4'⟩ := exists_split hpos hdiv hR' hc' hne'
  obtain ⟨V, h5, V', h6, h7, h8, h9, h10⟩ := h R₁ (h1.trans hR) R₁' (h1'.trans hR') h2 h2' h3 h3'
  obtain ⟨W, h11, W', h12, h13, h14, h15, h16⟩ := h' (R \ R₁) (sdiff_subset.trans hR) (R' \ R₁') (sdiff_subset.trans hR') (hc.diff h2)
    (hc'.diff h2') h4 h4'
  refine ⟨V ∪ W, union_subset (h5.trans h1) (h11.trans sdiff_subset), V' ∪ W', union_subset (h6.trans h1') (h12.trans sdiff_subset),
    h7.union h13, h8.union h14, ?_, ?_⟩
  · rw [κ.union h7 h13 (disjoint_left.2 fun x hx hx' => (h11 hx').2 (h5 hx)), κ.union h8 h14 (disjoint_left.2 fun x hx hx' => (h12 hx').2 (h6 hx)),
      Prod.fst_add, Prod.fst_add, h9, h15]
  · rw [κ.union h7 h13 (disjoint_left.2 fun x hx hx' => (h11 hx').2 (h5 hx)), κ.union h8 h14 (disjoint_left.2 fun x hx hx' => (h12 hx').2 (h6 hx)),
      Prod.snd_add, Prod.snd_add, h10, h16]
    abel

end Exch

/-- A filling pair from a positive divisible mass and the exchange property for generators of the group of charges. -/
theorem FillsOn.of_generators {κ : Charge X (F × Γ)} {A : Set X} (hpos : PosOn (κ.map (AddMonoidHom.fst F Γ)) A)
    (hdiv : DivOn (κ.map (AddMonoidHom.fst F Γ)) A) {S : Set Γ} (hS : AddSubgroup.closure S = ⊤) (h : ∀ w ∈ S, Exch κ A w) : FillsOn κ A := by
  refine FillsOn.of_exchange hpos hdiv fun R hR R' hR' hc hc' hne hne' w => ?_
  have h1 : Exch κ A w := by
    have h2 : w ∈ AddSubgroup.closure S := hS ▸ AddSubgroup.mem_top w
    induction h2 using AddSubgroup.closure_induction with
    | mem x hx => exact h x hx
    | zero => exact Exch.zero
    | add x y _ _ hx hy => exact hx.add hpos hdiv hy
    | neg x _ hx => exact hx.neg
  exact h1 R hR R' hR' hc hc' hne hne'

/-- The rational multiples of the basis vectors generate a finite power of the rationals. Positive multiples suffice. -/
theorem closure_single {ι : Type*} [Finite ι] [DecidableEq ι] :
    AddSubgroup.closure {w : ι → ℚ | ∃ i, ∃ a : ℚ, 0 < a ∧ w = Pi.single i a} = ⊤ := by
  have := Fintype.ofFinite ι
  refine eq_top_iff.2 fun w _ => ?_
  rw [← Finset.univ_sum_single w]
  refine sum_mem fun i _ => ?_
  rcases lt_trichotomy (w i) 0 with h | h | h
  · have h1 : (Pi.single i (w i) : ι → ℚ) = -Pi.single i (-w i) := by rw [Pi.single_neg, neg_neg]
    rw [h1]
    exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure ⟨i, _, by linarith, rfl⟩)
  · rw [h, Pi.single_zero]; exact AddSubgroup.zero_mem _
  · exact AddSubgroup.subset_closure ⟨i, _, h, rfl⟩

end Paper11
