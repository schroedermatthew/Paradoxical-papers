import Paper11.Divisible
import Paper3.StoneSpace
import Mathlib.Algebra.Order.Field.Subfield

/-!
# Paper 11: the Stone space of the interval algebra (proof of Lemma 3)

`Line K` is the Stone space of the algebra of finite unions of intervals `[a, b) ⊆ [0, 1)` with endpoints in the field `K`. It is the space `P₁` of
the text. An additive map `π` of `K` gives the charge with the value `π (b - a)` on the interval `[a, b)`. The rotations by elements of `K` act on
the space and preserve these charges.
-/

namespace Paper11

open Set Function TopologicalSpace Paper3 Paper3.MinimalCenter

variable (K : Subfield ℝ)

theorem one_mem_field : (1 : ℝ) ∈ K.toAddSubgroup := K.one_mem

/-- The Stone space of the interval algebra. -/
abbrev Line := StoneSpace (one_mem_field K)

theorem isCantor_line [Countable K] : IsCantor (Line K) := by
  have : Countable K.toAddSubgroup := ‹Countable K›
  refine isCantor_stoneSpace _ fun a b h => ?_
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
  exact ⟨⟨q, SubfieldClass.ratCast_mem K q⟩, h1, h2⟩

variable {K}

/-- The interval `[a, b)` as a member of the algebra. -/
noncomputable def ivAlg (a b : K) (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) : IntAlg K.toAddSubgroup := ⟨Ico (a : ℝ) b, [((a : ℝ), (b : ℝ))], fun p hp => by
  rw [List.mem_singleton] at hp
  subst hp
  exact ⟨a.2, b.2, h0, hab, h1⟩, by simp⟩

/-- The clopen set that belongs to the interval `[a, b)`. -/
noncomputable def iv (a b : K) (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) : Set (Line K) := hat (one_mem_field K) (ivAlg a b h0 hab h1)

theorem isClopen_iv {a b : K} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) : IsClopen (iv a b h0 hab h1) := isClopen_hat _ _

/-- The set of a smaller member of the algebra is smaller. -/
theorem hat_mono {U V : IntAlg K.toAddSubgroup} (h : U.1 ⊆ V.1) : hat (one_mem_field K) U ⊆ hat (one_mem_field K) V := fun p hp => by
  have h1 : unionA U V = V := Subtype.ext (union_eq_right.2 h)
  have h2 := p.2.2.2.1 U V
  rw [h1] at h2
  change p.1 V = true
  rw [h2, show p.1 U = true from hp, Bool.true_or]

theorem iv_mono {a b c d : K} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) (h0' : 0 ≤ c) (hcd : c ≤ d) (h1' : d ≤ 1) (hca : c ≤ a) (hbd : b ≤ d) :
    iv a b h0 hab h1 ⊆ iv c d h0' hcd h1' := hat_mono (Ico_subset_Ico hca hbd)

theorem subset_Ico (U : IntAlg K.toAddSubgroup) : U.1 ⊆ Ico (0 : ℝ) 1 := ((isIntAlg_iff_exists_partition (one_mem_field K) U.1).1 U.2).choose_spec.1

theorem ev_mem_hat {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (U : IntAlg K.toAddSubgroup) : ev (one_mem_field K) x hx ∈ hat (one_mem_field K) U ↔ x ∈ U.1 := by
  simp [hat, ev]

theorem hat_nonempty {U : IntAlg K.toAddSubgroup} : (hat (one_mem_field K) U).Nonempty ↔ U.1.Nonempty := by
  constructor
  · rintro ⟨p, hp⟩
    rw [← ne_empty_iff_nonempty]
    intro h
    have h1 : U = botA K.toAddSubgroup := Subtype.ext h
    rw [h1] at hp
    have h2 : p.1 (botA K.toAddSubgroup) = true := hp
    rw [p.2.1] at h2
    exact Bool.noConfusion h2
  · rintro ⟨x, hx⟩
    exact ⟨ev _ x (subset_Ico U hx), (ev_mem_hat _ U).2 hx⟩

theorem iv_nonempty {a b : K} (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1) : (iv a b h0 hab.le h1).Nonempty :=
  hat_nonempty.2 ⟨a, le_rfl, hab⟩

/-- Every nonempty clopen set contains the set of a nondegenerate interval. -/
theorem exists_iv_subset {U : Set (Line K)} (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ (a b : K) (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1), iv a b h0 hab.le h1 ⊆ U := by
  obtain ⟨V, hV, -⟩ := clopen_eq_hat _ U hU
  subst hV
  obtain ⟨x, hx⟩ := hat_nonempty.1 hne
  obtain ⟨V, L, hL, rfl⟩ := V
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hL p hp
  have h6 : p.1 < p.2 := lt_of_le_of_lt hxp.1 hxp.2
  exact ⟨⟨p.1, h1⟩, ⟨p.2, h2⟩, h3, h6, h5, hat_mono fun _ hy => mem_iUnion₂.2 ⟨p, hp, hy⟩⟩

variable {G : Type*} [AddCommGroup G]

open Classical in
/-- The charge of an additive map of the field. -/
noncomputable def lineCharge (π : K →+ G) : Charge (Line K) G where
  toFun U := if h : IsClopen U then (stoneCharge (one_mem_field K) (π.comp ⟨⟨fun x => ⟨x.1, x.2⟩, rfl⟩, fun _ _ => rfl⟩)).val ⟨U, h⟩ else 0
  union' U V hU hV hd := by
    rw [dite_eq_left hU, dite_eq_left hV, dite_eq_left (hU.union hV)]
    exact ClopenCharge.add_disjoint _ ⟨U, hU⟩ ⟨V, hV⟩ hd

theorem lineCharge_apply (π : K →+ G) {U : Set (Line K)} (h : IsClopen U) : lineCharge π U =
    (stoneCharge (one_mem_field K) (π.comp ⟨⟨fun x => ⟨x.1, x.2⟩, rfl⟩, fun _ _ => rfl⟩)).val ⟨U, h⟩ := by classical exact dite_eq_left h

theorem lineCharge_iv (π : K →+ G) {a b : K} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) : lineCharge π (iv a b h0 hab h1) = π (b - a) := by
  rw [lineCharge_apply π (isClopen_iv h0 hab h1)]
  refine (stoneCharge_hat _ _ (ivAlg a b h0 hab h1)).trans ?_
  exact algCharge_Ico (one_mem_field K) _ a.2 b.2 h0 hab h1 _

theorem lineCharge_univ (π : K →+ G) : lineCharge π univ = π 1 := by
  rw [lineCharge_apply π isClopen_univ]
  exact stoneCharge_total _ _

/-- A clopen set is a finite disjoint union of sets of intervals. -/
theorem exists_iv_partition {U : Set (Line K)} (hU : IsClopen U) : ∃ (n : ℕ) (P : Fin n → Set (Line K)), Pairwise (Disjoint on P) ∧
    ⋃ i, P i = U ∧ ∀ i, ∃ (a b : K) (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1), P i = iv a b h0 hab.le h1 := by
  obtain ⟨V, hV, -⟩ := clopen_eq_hat _ U hU
  subst hV
  obtain ⟨P, hP⟩ := (isIntAlg_iff_exists_partition (one_mem_field K) V.1).1 V.2
  -- the segments of the partition that lie in the set
  have hlen := P.length_ge_two
  let a : Fin (P.pts.length - 1) → K := fun j => ⟨P.pts[j.1]'(by have := j.2; omega), P.mem_H _ (List.getElem_mem _)⟩
  let b : Fin (P.pts.length - 1) → K := fun j => ⟨P.pts[j.1 + 1]'(by have := j.2; omega), P.mem_H _ (List.getElem_mem _)⟩
  have hab : ∀ j, a j < b j := fun j => P.seg_left_lt_right j
  have ha0 : ∀ j, 0 ≤ a j := fun j => (P.mem_Icc_of_mem (List.getElem_mem _)).1
  have hb1 : ∀ j, b j ≤ 1 := fun j => (P.mem_Icc_of_mem (List.getElem_mem _)).2
  classical
  let s : Finset (Fin (P.pts.length - 1)) := Finset.univ.filter fun j => P.seg j ⊆ V.1
  let e : Fin s.card ≃ s := s.equivFin.symm
  have hs : ∀ i, P.seg (e i).1 ⊆ V.1 := fun i => (Finset.mem_filter.1 (e i).2).2
  refine ⟨s.card, fun i => iv (a (e i)) (b (e i)) (ha0 _) (hab _).le (hb1 _), fun i j hij => ?_, ?_,
    fun i => ⟨a (e i), b (e i), ha0 _, hab _, hb1 _, rfl⟩⟩
  · have h1 : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    change Disjoint (hat _ _) (hat _ _)
    rw [disjoint_iff_inter_eq_empty, ← hat_inter, ← not_nonempty_iff_eq_empty, hat_nonempty, interA_val]
    rintro ⟨x, hx, hx'⟩
    exact h1 ((P.existsUnique_seg (P.seg_subset_Ico (e i).1 hx)).unique hx hx')
  · refine Subset.antisymm (iUnion_subset fun i => hat_mono (hs i)) fun p hp => ?_
    -- the union of the segments is the whole set
    by_contra hcon
    have h1 : ∃ W : IntAlg K.toAddSubgroup, hat (one_mem_field K) W = hat (one_mem_field K) V \ ⋃ i, iv (a (e i)) (b (e i)) (ha0 _) (hab _).le (hb1 _) := by
      obtain ⟨W, hW, -⟩ := clopen_eq_hat (one_mem_field K) (hat (one_mem_field K) V \ ⋃ i, iv (a (e i)) (b (e i)) (ha0 _) (hab _).le (hb1 _))
        ((isClopen_hat _ _).diff (isClopen_iUnion_of_finite fun i => isClopen_iv _ _ _))
      exact ⟨W, hW⟩
    obtain ⟨W, hW⟩ := h1
    have h2 : (hat (one_mem_field K) W).Nonempty := ⟨p, hW ▸ ⟨hp, hcon⟩⟩
    obtain ⟨x, hx⟩ := hat_nonempty.1 h2
    have h3 : ev (one_mem_field K) x (subset_Ico W hx) ∈ hat (one_mem_field K) W := (ev_mem_hat _ W).2 hx
    rw [hW] at h3
    have h4 : x ∈ V.1 := (ev_mem_hat _ V).1 h3.1
    obtain ⟨j, hj, -⟩ := P.existsUnique_seg (subset_Ico W hx)
    have h5 : P.seg j ⊆ V.1 := (hP.2 j).resolve_right fun h => disjoint_left.1 h hj h4
    have h6 : j ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ j, h5⟩
    refine h3.2 (mem_iUnion.2 ⟨e.symm ⟨j, h6⟩, ?_⟩)
    rw [show e (e.symm ⟨j, h6⟩) = ⟨j, h6⟩ from e.apply_symm_apply _]
    exact (ev_mem_hat _ (ivAlg (a j) (b j) _ _ _)).2 hj

/-- The length of a clopen set. -/
noncomputable def len : Charge (Line K) K := lineCharge (AddMonoidHom.id K)

theorem len_iv {a b : K} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) : len (iv a b h0 hab h1) = b - a := lineCharge_iv _ h0 hab h1

theorem divOn_len : DivOn (len (K := K)) univ := fun U _ hU => by
  obtain ⟨n, P, h1, rfl, h2⟩ := exists_iv_partition hU
  have h3 : ∀ i, IsClopen (P i) := fun i => by
    obtain ⟨a, b, h0, hab, h1, h⟩ := h2 i
    rw [h]; exact isClopen_iv _ _ _
  refine Cut.iUnion h3 h1 fun i r hr0 hr => ?_
  obtain ⟨a, b, h0, hab, h1, h⟩ := h2 i
  rw [h, len_iv] at hr
  have h4 : a + r ≤ b := by linarith
  refine ⟨iv a (a + r) h0 (by linarith) (h4.trans h1), ?_, isClopen_iv _ _ _, by rw [len_iv]; ring⟩
  rw [h]; exact iv_mono _ _ _ _ _ _ le_rfl h4

theorem posOn_len : PosOn (len (K := K)) univ := fun U _ hU hne => by
  obtain ⟨n, P, h1, rfl, h2⟩ := exists_iv_partition hU
  have h3 : ∀ i, IsClopen (P i) := fun i => by
    obtain ⟨a, b, h0, hab, h1, h⟩ := h2 i
    rw [h]; exact isClopen_iv _ _ _
  have h4 : ∀ i, 0 < len (P i) := fun i => by
    obtain ⟨a, b, h0, hab, h1, h⟩ := h2 i
    rw [h, len_iv]; linarith
  rw [len.iUnion P h3 h1]
  obtain ⟨p, hp⟩ := hne
  obtain ⟨i, -⟩ := mem_iUnion.1 hp
  exact Finset.sum_pos (fun i _ => h4 i) ⟨i, Finset.mem_univ i⟩

/-! ### Rotations -/

/-- The rotation by an element of the field, as a homeomorphism of the space. -/
noncomputable def turn (γ : K) : Line K ≃ₜ Line K where
  toFun := rotHomeo (one_mem_field K) γ γ.2
  invFun := rotHomeo (one_mem_field K) (-γ : ℝ) (K.neg_mem γ.2)
  left_inv p := Subtype.ext (funext fun U => by
    change p.1 (rotPre _ (γ : ℝ) _ (rotPre _ (-γ : ℝ) _ U)) = p.1 U
    rw [rotPre_comp _ (-γ : ℝ) γ (K.neg_mem γ.2) γ.2 U]
    have h0 : rotPre (one_mem_field K) (-γ + γ : ℝ) (K.add_mem (K.neg_mem γ.2) γ.2) U = rotPre (one_mem_field K) 0 K.zero_mem U :=
      Subtype.ext (by simp [rotPre])
    exact congrArg p.1 (h0.trans (rotPre_zero _ U)))
  right_inv p := Subtype.ext (funext fun U => by
    change p.1 (rotPre _ (-γ : ℝ) _ (rotPre _ (γ : ℝ) _ U)) = p.1 U
    rw [rotPre_comp _ (γ : ℝ) (-γ) γ.2 (K.neg_mem γ.2) U]
    have h0 : rotPre (one_mem_field K) (γ + -γ : ℝ) (K.add_mem γ.2 (K.neg_mem γ.2)) U = rotPre (one_mem_field K) 0 K.zero_mem U :=
      Subtype.ext (by simp [rotPre])
    exact congrArg p.1 (h0.trans (rotPre_zero _ U)))
  continuous_toFun := continuous_rotHomeo _ _ _
  continuous_invFun := continuous_rotHomeo _ _ _

theorem turn_apply (γ : K) (p : Line K) (U : IntAlg K.toAddSubgroup) : (turn γ p).1 U = p.1 (rotPre (one_mem_field K) γ γ.2 U) := rfl

theorem turn_preimage_hat (γ : K) (U : IntAlg K.toAddSubgroup) :
    turn γ ⁻¹' hat (one_mem_field K) U = hat (one_mem_field K) (rotPre (one_mem_field K) γ γ.2 U) := rfl

/-- Rotations preserve the charges. -/
theorem lineCharge_turn (π : K →+ G) (γ : K) {U : Set (Line K)} (hU : IsClopen U) : lineCharge π (turn γ ⁻¹' U) = lineCharge π U := by
  obtain ⟨V, hV, -⟩ := clopen_eq_hat _ U hU
  subst hV
  rw [turn_preimage_hat, lineCharge_apply π (isClopen_hat _ _), lineCharge_apply π (isClopen_hat _ _), stoneCharge_hat, stoneCharge_hat]
  exact rotPre_charge _ _ _ _ _

/-- The points of the interval are dense in the space. -/
theorem exists_ev_mem {U : Set (Line K)} (hU : IsOpen U) (hne : U.Nonempty) : ∃ x, ∃ hx : x ∈ Ico (0 : ℝ) 1, ev (one_mem_field K) x hx ∈ U := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨V, h1, h2⟩ := hat_base _ U hU p hp
  obtain ⟨x, hx⟩ := hat_nonempty.1 ⟨p, h1⟩
  exact ⟨x, subset_Ico V hx, h2 ((ev_mem_hat _ V).2 hx)⟩

theorem turn_ev (γ : K) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : turn γ (ev (one_mem_field K) x hx) = ev (one_mem_field K) (rot γ x) (rot_mem_Ico _ _) := by
  refine Subtype.ext (funext fun U => ?_)
  exact decide_eq_decide.2 ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

end Paper11
