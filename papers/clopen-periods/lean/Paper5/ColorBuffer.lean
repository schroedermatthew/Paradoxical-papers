import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Paper5.ColorGood

/-!
# Enlarging a good set while controlling the added region (Lemma 14(b))

If a new point were too far from every prescribed set, the component
containing it would have room for disjoint balls of radius `a` around
every prescribed set it meets. This contradicts the energy bound.
-/

noncomputable section
namespace Paper5.Cayley

open scoped Classical
open Set

variable {Γ : Type*} [Group Γ] {S : Finset Γ}

/-- The properties of the integral distance used in Lemma 14. -/
structure Distance (S : Finset Γ) where
  d : Γ → Γ → ℕ
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  step : ∀ x, ∀ s ∈ S, d x (x * s) ≤ 1

def ClosedWithin (S T W : Finset Γ) : Prop :=
  ∀ y ∈ W, ∀ s ∈ S, y * s ∈ T → y * s ∈ W

/-- The component of `x` in the induced graph on `T`, by its least-closed-set
property. -/
theorem component (S T : Finset Γ) (x : Γ) (hx : x ∈ T) :
    ∃ W : Finset Γ, x ∈ W ∧ W ⊆ T ∧ ClosedWithin S T W ∧
      ∀ B : Finset Γ, x ∈ B → ClosedWithin S T B → W ⊆ B := by
  let W := T.filter fun y => ∀ B : Finset Γ, x ∈ B → ClosedWithin S T B → y ∈ B
  refine ⟨W, Finset.mem_filter.mpr ⟨hx, fun _ h _ => h⟩, Finset.filter_subset _ _, ?_, ?_⟩
  · intro y hy s hs hys
    exact Finset.mem_filter.mpr ⟨hys, fun B hB hb =>
      hb y ((Finset.mem_filter.mp hy).2 B hB hb) s hs hys⟩
  · intro B hB hb y hy
    exact (Finset.mem_filter.mp hy).2 B hB hb

theorem ball_lower (D : Distance S) {T W : Finset Γ} {x p : Γ}
    (hx : x ∈ W) (hp : p ∈ W) (hw : ClosedWithin S T W)
    (hmin : ∀ B : Finset Γ, x ∈ B → ClosedWithin S T B → W ⊆ B)
    (a : ℕ) (hfar : a < D.d p x) :
    a + 1 ≤ (W.filter (fun y => D.d p y ≤ a)).card := by
  induction a with
  | zero =>
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, by rw [D.self]⟩⟩
  | succ a ih =>
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt (ih (by omega))
    apply Finset.card_lt_card
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨hy, h⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hy, by omega⟩
    · intro he
      let B := W.filter fun y => a < D.d p y
      have hB : ClosedWithin S T B := by
        intro y hy s hs hys
        obtain ⟨hy, hpy⟩ := Finset.mem_filter.mp hy
        have hws := hw y hy s hs hys
        refine Finset.mem_filter.mpr ⟨hws, ?_⟩
        by_contra! h
        have he' : D.d p y ≤ a + 1 := by
          have ht := D.triangle p (y * s) y
          have hs' := D.step y s hs
          rw [D.symm (y * s) y] at ht
          omega
        exact (not_le_of_gt hpy)
          (Finset.mem_filter.mp (he (Finset.mem_filter.mpr ⟨hy, he'⟩))).2
      have hb := hmin B (Finset.mem_filter.mpr ⟨hx, by omega⟩) hB hp
      have := (Finset.mem_filter.mp hb).2
      rw [D.self] at this
      omega

/-- Number of new vertices in any component of a minimizing enlargement. -/
theorem component_upper (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {C l δ : ℝ}
    (hC : 0 ≤ C) (hd : δ < l)
    {A B R W : Finset Γ} (ha : Good S C l A)
    (hsub : A ∪ B ⊆ R) (hmin : ∀ V : Finset Γ, A ∪ B ⊆ V →
      energy S C (l - δ) R ≤ energy S C (l - δ) V)
    (hw : W ⊆ R \ A) (hc : ClosedWithin S (R \ A) W) :
    δ * W.card ≤ C * S.card * (W ∩ B).card := by
  let V := R \ W
  let T := W ∩ B
  have hWR : W ⊆ R := hw.trans Finset.sdiff_subset
  have hAV : A ⊆ V := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_union_left _ hx), fun h =>
      (Finset.mem_sdiff.mp (hw h)).2 hx⟩
  have hWV : Disjoint W V :=
    Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h
  have hTV : Disjoint T V := hWV.mono_left Finset.inter_subset_left
  have he : edges S W V = edges S W A := by
    have haeq : arcs S W V = arcs S W A := by
      ext ⟨x, s⟩
      rw [mem_arcs, mem_arcs]
      refine and_congr_right fun h => ⟨fun h' => ?_, fun h' => hAV h'⟩
      obtain ⟨hr, hn⟩ := Finset.mem_sdiff.mp h'
      by_contra hnot
      exact hn (hc x h.1 s h.2 (Finset.mem_sdiff.mpr ⟨hr, hnot⟩))
    rw [edges, edges, haeq]
  have good := ha W (fun _ h => (Finset.mem_sdiff.mp (hw h)).2)
  have hunion : W ∪ V = R := by
    ext x
    simp only [V, Finset.mem_union, Finset.mem_sdiff]
    have h : x ∈ W → x ∈ R := fun h => hWR h
    tauto
  have hlow := energy_union hsym C (l - δ) W V hWV
  rw [hunion, spareBoundary, he] at hlow
  have htop := hmin (T ∪ V) (by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_right _ (hAV h)
    by_cases hw' : x ∈ W
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw', h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hsub hx, hw'⟩))
  rw [energy_union hsym _ _ _ _ hTV, spareBoundary] at htop
  unfold spareBoundary at good
  have hbound : C * boundary S T ≤ C * (S.card * (T.card : ℝ)) :=
    mul_le_mul_of_nonneg_left (edges_le S T _) hC
  change δ * W.card ≤ C * S.card * T.card
  linarith [mul_nonneg hC (edges_nonneg S T V),
    mul_nonneg (sub_nonneg.mpr hd.le) (Nat.cast_nonneg (α := ℝ) T.card)]

/-- Lemma 14(b). The bound on `a` is expressed after multiplication by
the positive number `δ`. -/
theorem enlarge_good (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (D : Distance S)
    {C l η δ : ℝ} (hC : 0 ≤ C) (hl : l < C * η) (hδ : 0 < δ) (hd : δ < l)
    (hexp : ∀ U : Finset Γ, η * U.card ≤ boundary S U)
    {A : Finset Γ} (ha : Good S C l A) {ι : Type*} (I : Finset ι) (F : ι → Finset Γ)
    {m a : ℕ} (hm : ∀ i ∈ I, (F i).card ≤ m) (hb : C * S.card * m ≤ δ * a)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j, 2 * a < D.d x y) :
    ∃ R : Finset Γ, A ∪ I.biUnion F ⊆ R ∧ Good S C (l - δ) R ∧
      ∀ x ∈ R \ A, ∃ i ∈ I, ∃ y ∈ F i, D.d x y ≤ a := by
  let B := I.biUnion F
  obtain ⟨R, hr, hmin⟩ := exists_min_energy S hC
    (show l - δ < C * η by linarith) hexp (A ∪ B)
  refine ⟨R, hr, good_of_min_energy hsym hr hmin, ?_⟩
  intro x hx
  by_contra! hfar
  obtain ⟨W, hxw, hw, hc, hleast⟩ := component S (R \ A) x hx
  have hu := component_upper hsym hC hd ha hr hmin hw hc
  let J := I.filter fun i => ∃ p ∈ W, p ∈ F i
  have hj : J ⊆ I := Finset.filter_subset _ _
  have hs : W ∩ B ⊆ J.biUnion F := by
    intro p hp
    obtain ⟨hw', hb'⟩ := Finset.mem_inter.mp hp
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hb'
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, p, hw', hpi⟩, hpi⟩
  have hsize : (W ∩ B).card ≤ J.card * m := calc
    _ ≤ (J.biUnion F).card := Finset.card_le_card hs
    _ ≤ ∑ i ∈ J, (F i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ J, m := Finset.sum_le_sum fun i hi => hm i (hj hi)
    _ = _ := by simp
  have hupper : W.card ≤ J.card * a := by
    have hsize' : ((W ∩ B).card : ℝ) ≤ J.card * (m : ℝ) := by exact_mod_cast hsize
    have h' := mul_le_mul_of_nonneg_left hsize' (mul_nonneg hC (Nat.cast_nonneg S.card))
    have h'' := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) J.card)
    have hr' : δ * W.card ≤ δ * (J.card * (a : ℝ)) := by linarith
    exact_mod_cast (le_of_mul_le_mul_left hr' hδ)
  have hne : 0 < W.card := Finset.card_pos.mpr ⟨x, hxw⟩
  have hpos : 0 < J.card := Nat.pos_of_mul_pos_right (hne.trans_le hupper)
  have hh : ∀ i : J, ∃ p ∈ W, p ∈ F i := fun i => (Finset.mem_filter.mp i.2).2
  choose p hp hpi using hh
  let balls := fun i : J => W.filter fun y => D.d (p i) y ≤ a
  have hdis : (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint balls := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    have hi := (Finset.mem_filter.mp hzi).2
    have hj' := (Finset.mem_filter.mp hzj).2
    have hsep' := hsep i (hj i.2) j (hj j.2) (fun h => hij (Subtype.ext h))
      (p i) (hpi i) (p j) (hpi j)
    have ht := D.triangle (p i) z (p j)
    rw [D.symm z (p j)] at ht
    omega
  have hsmall : (Finset.univ.biUnion balls) ⊆ W := by
    intro z hz
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp hi).1
  have hlow : J.card * (a + 1) ≤ W.card := calc
    _ = ∑ _ : J, (a + 1) := by simp
    _ ≤ ∑ i : J, (balls i).card := Finset.sum_le_sum fun i _ =>
      ball_lower D hxw (hp i) hc hleast a (by
        rw [D.symm]
        exact hfar i (hj i.2) (p i) (hpi i))
    _ = (Finset.univ.biUnion balls).card := (Finset.card_biUnion hdis).symm
    _ ≤ W.card := Finset.card_le_card hsmall
  rw [Nat.mul_succ] at hlow
  omega

end Paper5.Cayley
