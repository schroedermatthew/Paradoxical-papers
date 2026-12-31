import Paper1.Cantor
import Paper1.ClopenCover
import Paper1.ThreeSheets
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Paper 1: why a fixed distance would fail (end of Section 6.6)

The free group on two letters acts freely on a Cantor space and preserves a Borel probability. For each
fixed distance `s` finitely many clopen sets, with distinct points at distance greater than `s`, cover the
three sheets over this space. The graph has Hall margin 1. But there is no clopen perfect matching, because
the two source sheets have mass 2 and the target sheet has mass 1.

The Cantor space is a product of finite permutation groups, `PermGroup`. The factor number `n` permutes the
group elements of length at most `n`. A generator acts there by left multiplication wherever the product
still has length at most `n`.
-/

namespace Paper1

open Topology MeasureTheory TopologicalSpace

/-! ### Finite permutation groups -/

/-- The group elements of length at most `n`. -/
abbrev WordBall (n : ℕ) : Type := {g : FreeGroup Bool // g.norm ≤ n}

instance (n : ℕ) : Finite (WordBall n) := (finite_norm_le n).to_subtype

noncomputable instance (n : ℕ) : Fintype (WordBall n) := Fintype.ofFinite _

/-- The identity, as an element of the ball. -/
def WordBall.one (n : ℕ) : WordBall n := ⟨1, by rw [FreeGroup.norm_one]; exact Nat.zero_le n⟩

/-- Left multiplication by `u`, where it stays in the ball. -/
def leftEquiv (n : ℕ) (u : FreeGroup Bool) :
    {h : WordBall n // (u * h.1).norm ≤ n} ≃ {h : WordBall n // (u⁻¹ * h.1).norm ≤ n} where
  toFun h := ⟨⟨u * h.1.1, h.2⟩, by
    change (u⁻¹ * (u * h.1.1)).norm ≤ n
    rw [inv_mul_cancel_left]
    exact h.1.2⟩
  invFun h := ⟨⟨u⁻¹ * h.1.1, h.2⟩, by
    change (u * (u⁻¹ * h.1.1)).norm ≤ n
    rw [mul_inv_cancel_left]
    exact h.1.2⟩
  left_inv h := Subtype.ext (Subtype.ext (inv_mul_cancel_left u h.1.1))
  right_inv h := Subtype.ext (Subtype.ext (mul_inv_cancel_left u h.1.1))

/-- This partial injection, extended to a permutation of the ball. -/
noncomputable def leftPerm (n : ℕ) (u : FreeGroup Bool) : Equiv.Perm (WordBall n) :=
  (leftEquiv n u).extendSubtype

theorem leftPerm_apply {n : ℕ} {u : FreeGroup Bool} {h : WordBall n} (hu : (u * h.1).norm ≤ n) :
    leftPerm n u h = ⟨u * h.1, hu⟩ :=
  Equiv.extendSubtype_apply_of_mem (leftEquiv n u) h hu

/-- The homomorphism to the permutations of the ball of radius `n`. -/
noncomputable def ballHom (n : ℕ) : FreeGroup Bool →* Equiv.Perm (WordBall n) :=
  FreeGroup.lift fun i => leftPerm n (FreeGroup.of i)

/-- A word of length at most `n` sends the identity to the element that it represents. -/
theorem ballHom_one {n : ℕ} : ∀ w : List Letter, w.length ≤ n →
    (ballHom n (FreeGroup.mk w) (WordBall.one n)).1 = FreeGroup.mk w := by
  intro w
  induction w with
  | nil =>
    intro _
    have h1 : FreeGroup.mk ([] : List Letter) = 1 := rfl
    rw [h1, map_one]
    rfl
  | cons l w ih =>
    intro hw
    have hw' : w.length ≤ n := (Nat.le_succ _).trans hw
    have hmk : FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    have hn : (FreeGroup.mk [l] * FreeGroup.mk w).norm ≤ n := by
      rw [← hmk]
      exact FreeGroup.norm_mk_le.trans hw
    have h1 := ih hw'
    set h : WordBall n := ballHom n (FreeGroup.mk w) (WordBall.one n) with hh
    rw [hmk, map_mul, Equiv.Perm.mul_apply, ← hh]
    obtain ⟨i, _ | _⟩ := l
    · -- an inverse generator
      have h2 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [h2] at hn ⊢
      have h3 : leftPerm n (FreeGroup.of i) ⟨(FreeGroup.of i)⁻¹ * FreeGroup.mk w, hn⟩ = h := by
        have h4 : (FreeGroup.of i * ((FreeGroup.of i)⁻¹ * FreeGroup.mk w)).norm ≤ n := by
          rw [mul_inv_cancel_left]
          exact FreeGroup.norm_mk_le.trans hw'
        rw [leftPerm_apply h4]
        refine Subtype.ext ?_
        change FreeGroup.of i * ((FreeGroup.of i)⁻¹ * FreeGroup.mk w) = h.1
        rw [mul_inv_cancel_left, h1]
      rw [map_inv, ballHom, FreeGroup.lift_apply_of, Equiv.Perm.inv_eq_iff_eq.2 h3.symm]
    · -- a generator
      have h2 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
      rw [h2] at hn ⊢
      have h3 : (FreeGroup.of i * h.1).norm ≤ n := by rwa [h1]
      rw [ballHom, FreeGroup.lift_apply_of, leftPerm_apply h3]
      change FreeGroup.of i * h.1 = _
      rw [h1]

/-- One factor of the compact group, with the discrete topology. -/
def Layer (n : ℕ) : Type := Equiv.Perm (WordBall n)

noncomputable instance (n : ℕ) : Group (Layer n) := inferInstanceAs (Group (Equiv.Perm (WordBall n)))
instance (n : ℕ) : Finite (Layer n) := inferInstanceAs (Finite (Equiv.Perm (WordBall n)))
instance (n : ℕ) : TopologicalSpace (Layer n) := ⊥
instance (n : ℕ) : DiscreteTopology (Layer n) := ⟨rfl⟩

/-- **The compact group of Section 6.6**, a product of finite permutation groups. -/
def PermGroup : Type := ∀ n, Layer n

namespace PermGroup

noncomputable instance : Group PermGroup := inferInstanceAs (Group (∀ n, Layer n))
instance : TopologicalSpace PermGroup := inferInstanceAs (TopologicalSpace (∀ n, Layer n))
instance : IsTopologicalGroup PermGroup := inferInstanceAs (IsTopologicalGroup (∀ n, Layer n))
instance : CompactSpace PermGroup := inferInstanceAs (CompactSpace (∀ n, Layer n))
instance : MetrizableSpace PermGroup := inferInstanceAs (MetrizableSpace (∀ n, Layer n))
instance : ZeroDimensionalSpace PermGroup := inferInstanceAs (ZeroDimensionalSpace (∀ n, Layer n))
instance : MeasurableSpace PermGroup := borel _
instance : BorelSpace PermGroup := ⟨rfl⟩

/-- The free group as a subgroup of the compact group. -/
noncomputable def hom : FreeGroup Bool →* PermGroup where
  toFun g n := ballHom n g
  map_one' := funext fun n => map_one (ballHom n)
  map_mul' g h := funext fun n => map_mul (ballHom n) g h

theorem hom_injective : Function.Injective hom := by
  refine (injective_iff_map_eq_one hom).2 fun g hg => ?_
  have h1 : ballHom g.norm g = 1 := congrFun hg g.norm
  have h2 := ballHom_one (n := g.norm) g.toWord le_rfl
  rw [FreeGroup.mk_toWord, h1] at h2
  exact h2.symm

/-- The free group acts by left translations. -/
noncomputable instance : MulAction (FreeGroup Bool) PermGroup := MulAction.compHom PermGroup hom

theorem smul_def (g : FreeGroup Bool) (x : PermGroup) : g • x = hom g * x := rfl

instance : ContinuousConstSMul (FreeGroup Bool) PermGroup :=
  ⟨fun g => (continuous_const.mul continuous_id : Continuous fun x : PermGroup => hom g * x)⟩

/-- **The action is free** (Section 6.6). -/
theorem isFreeAction : IsFreeAction (FreeGroup Bool) PermGroup := by
  intro g x h
  rw [smul_def] at h
  exact hom_injective ((mul_eq_right.1 h).trans (map_one hom).symm)

/-- **The space is a Cantor space** (Section 6.6), as a countable product of finite groups with more than
one element. A neighborhood restricts only finitely many factors, and the factor number `n` has more than
one element if `n ≥ 1`. -/
instance : IsCantor PermGroup where
  nonempty := ⟨1⟩
  compact := inferInstance
  metrizable := inferInstance
  zeroDimensional := inferInstance
  not_isOpen_singleton := by
    intro (x : ∀ n, Layer n) hx
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 (show IsOpen ({x} : Set (∀ n, Layer n)) from hx) x rfl
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (insert 0 I)
    rw [Finset.mem_insert, not_or] at hn
    -- the generator `a` acts on the ball of radius `n` as a permutation different from the identity
    have hne : ballHom n (FreeGroup.of true) ≠ 1 := by
      intro h
      have h1 := ballHom_one (n := n) [(true, true)] (Nat.one_le_iff_ne_zero.2 hn.1)
      have h2 : FreeGroup.mk [(true, true)] = FreeGroup.of true := rfl
      rw [h2, h] at h1
      exact FreeGroup.of_ne_one true h1.symm
    -- change `x` in the factor `n` only
    let c : Layer n := ballHom n (FreeGroup.of true)
    have h3 : Function.update x n (x n * c) = x := hsub fun i hi => by
      have hin : i ≠ n := by
        rintro rfl
        exact hn.2 (Finset.mem_coe.1 hi)
      rw [Function.update_of_ne hin]
      exact (hu i hi).2
    have h4 : x n * c = x n := by
      have h5 := congrFun h3 n
      rwa [Function.update_self] at h5
    exact hne (mul_eq_left.1 h4)

/-- **The action preserves a Borel probability**, the normalized Haar measure (Section 6.6). -/
theorem exists_invariant : ∃ μ : Measure PermGroup, IsProbabilityMeasure μ ∧
    ∀ g : FreeGroup Bool, μ.map (fun x => g • x) = μ := by
  refine ⟨Measure.haarMeasure ⊤, ⟨?_⟩, fun g => ?_⟩
  · have h := Measure.haarMeasure_self (G := PermGroup) (K₀ := ⊤)
    rwa [PositiveCompacts.coe_top] at h
  · exact map_mul_left_eq_self (Measure.haarMeasure (⊤ : PositiveCompacts PermGroup)) (hom g)

end PermGroup

/-! ### Covers at a fixed distance -/

/-- **Finite clopen covers at any fixed distance** (Section 6.6). For a free action on a compact Hausdorff
space with a clopen base, finitely many clopen sets cover the three sheets, and distinct points of each set
have distance greater than `s`. -/
theorem exists_finite_cover {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ZeroDimensionalSpace X] [MulAction (FreeGroup Bool) X] [ContinuousConstSMul (FreeGroup Bool) X]
    (hfree : IsFreeAction (FreeGroup Bool) X) (s : ℕ) :
    ∃ 𝒦 : Set (Set (ThreeSheets × X)), 𝒦.Finite ∧ (∀ K ∈ 𝒦, IsClopen K) ∧ ⋃₀ 𝒦 = Set.univ ∧
      ∀ K ∈ 𝒦, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
        (s : ℕ∞) < (sheetGraph (X := X) twoMoves).edist x y := by
  have hfin : {g : FreeGroup Bool | g ≠ 1 ∧ g.norm ≤ 2 * s}.Finite :=
    (finite_norm_le (2 * s)).subset fun g hg => hg.2
  have h1 : ∀ x : X, ∃ U, IsClopen U ∧ x ∈ U ∧
      ∀ g : FreeGroup Bool, g ≠ 1 → g.norm ≤ 2 * s → ∀ y ∈ U, g • y ∉ U := by
    intro x
    obtain ⟨U, hU, hxU, h⟩ := exists_isClopen_moved hfin (isCompact_singleton (x := x)) (by
      rintro g ⟨hg, _⟩ y hy hgy
      have hy : y = x := hy
      have hgy : g • y = x := hgy
      rw [hy] at hgy
      exact hg (hfree g x hgy))
    exact ⟨U, hU, hxU rfl, fun g hg hgn => h g ⟨hg, hgn⟩⟩
  choose U hU hxU hsep using h1
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U fun x => (hU x).2.mem_nhds (hxU x)
  refine ⟨(fun p : ThreeSheets × X => {q : ThreeSheets × X | q.1 = p.1 ∧ q.2 ∈ U p.2}) ''
      (Set.univ ×ˢ (t : Set X)), ?_, ?_, ?_, ?_⟩
  · exact (Set.finite_univ.prod t.finite_toSet).image _
  · rintro _ ⟨⟨a, x⟩, _, rfl⟩
    exact ((isClopen_discrete {a}).preimage continuous_fst).inter ((hU x).preimage continuous_snd)
  · refine Set.eq_univ_of_forall fun ⟨a, y⟩ => ?_
    have h2 : y ∈ ⋃ x ∈ t, U x := by
      rw [ht]
      exact Set.mem_univ y
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 h2
    exact Set.mem_sUnion.2 ⟨_, ⟨(a, x), ⟨Set.mem_univ a, Finset.mem_coe.2 hx⟩, rfl⟩, rfl, hy⟩
  · rintro _ ⟨⟨a, x⟩, _, rfl⟩ ⟨b, y⟩ ⟨hb, hy⟩ ⟨c, z⟩ ⟨hc, hz⟩ hne
    by_contra h
    obtain ⟨g, h2, h3⟩ := exists_smul_of_edist sheetGraph_length (not_lt.1 h)
    have h3 : g • y = z := h3
    have h4 : g ≠ 1 := by
      rintro rfl
      rw [one_smul] at h3
      exact hne (Prod.ext (hb.trans hc.symm) h3)
    refine hsep x g h4 h2 y hy ?_
    rw [h3]
    exact hz

/-! ### The mass count -/

/-- **The mass count** (Section 6.6). If a group preserves a Borel probability on `X`, then no choice of
Borel pieces matches the two source sheets with the target sheet: the source sheets have mass 2, the target
sheet has mass 1, and every label preserves mass. -/
theorem not_matching_of_invariant {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X]
    [ContinuousConstSMul Γ X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : ∀ g : Γ, μ.map (fun x => g • x) = μ) {M : Finset Γ} {P : Bool × M → Set (ThreeSheets × X)}
    (hP : ∀ i, P i ⊆ (sheetMove M i).source)
    (hm : ∀ i, MeasurableSet {x | (ThreeSheets.source i.1, x) ∈ P i}) :
    ¬∀ v, ∃! s, v ∈ piece (sheetMove M) P s := by
  classical
  intro hu
  let A : Bool × M → Set X := fun i => {x | (ThreeSheets.source i.1, x) ∈ P i}
  let B : Bool × M → Set X := fun i => (fun x => (i.2 : Γ)⁻¹ • x) ⁻¹' A i
  have hB : ∀ i, μ (B i) = μ (A i) := by
    intro i
    have h1 := Measure.map_apply (μ := μ) (measurable_const_smul ((i.2 : Γ)⁻¹)) (hm i)
    rw [hμ] at h1
    exact h1.symm
  have hBm : ∀ i, MeasurableSet (B i) := fun i => measurable_const_smul ((i.2 : Γ)⁻¹) (hm i)
  -- membership in the pieces
  have hsrc : ∀ l x (g : M), x ∈ A (l, g) ↔
      (ThreeSheets.source l, x) ∈ piece (sheetMove M) P ((l, g), true) := fun _ _ _ => Iff.rfl
  have htgt : ∀ z i, z ∈ B i ↔ (ThreeSheets.target, z) ∈ piece (sheetMove M) P (i, false) := by
    intro z i
    constructor
    · intro hz
      exact ⟨(ThreeSheets.source i.1, (i.2 : Γ)⁻¹ • z), hz, Prod.ext rfl (smul_inv_smul _ z)⟩
    · rintro ⟨⟨a, x⟩, hx, h⟩
      have h1 : a = ThreeSheets.source i.1 := hP i hx
      have h2 : (i.2 : Γ) • x = z := congrArg Prod.snd h
      subst h1
      change (ThreeSheets.source i.1, (i.2 : Γ)⁻¹ • z) ∈ P i
      rw [← h2, inv_smul_smul]
      exact hx
  -- each source sheet has mass 1
  have h1 : ∀ l, ∑ g : M, μ (A (l, g)) = 1 := by
    intro l
    have h2 : (⋃ g : M, A (l, g)) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨⟨⟨l', g⟩, _ | _⟩, h3, _⟩ := hu (ThreeSheets.source l, x)
      · obtain ⟨p, _, h4⟩ := h3
        exact ThreeSheets.noConfusion (congrArg Prod.fst h4)
      · have h4 : ThreeSheets.source l = ThreeSheets.source l' := hP _ h3
        obtain rfl : l = l' := ThreeSheets.source.inj h4
        exact Set.mem_iUnion.2 ⟨g, h3⟩
    have h3 := measure_iUnion (μ := μ) (f := fun g : M => A (l, g)) (fun g g' hne =>
      Set.disjoint_left.2 fun x hx hx' => hne (by
        have h4 := (hu (ThreeSheets.source l, x)).unique ((hsrc l x g).1 hx) ((hsrc l x g').1 hx')
        exact congrArg (fun s : (Bool × M) × Bool => s.1.2) h4)) fun g => hm (l, g)
    rwa [h2, measure_univ, tsum_fintype, eq_comm] at h3
  -- the target sheet has mass 1
  have h2 : ∑ i, μ (B i) = 1 := by
    have h3 : (⋃ i, B i) = Set.univ := by
      refine Set.eq_univ_of_forall fun z => ?_
      obtain ⟨⟨i, _ | _⟩, h4, _⟩ := hu (ThreeSheets.target, z)
      · exact Set.mem_iUnion.2 ⟨i, (htgt z i).2 h4⟩
      · have h5 : ThreeSheets.target = ThreeSheets.source i.1 := hP _ h4
        exact ThreeSheets.noConfusion h5
    have h4 := measure_iUnion (μ := μ) (f := B) (fun i i' hne =>
      Set.disjoint_left.2 fun z hz hz' => hne (by
        have h5 := (hu (ThreeSheets.target, z)).unique ((htgt z i).1 hz) ((htgt z i').1 hz')
        exact congrArg (fun s : (Bool × M) × Bool => s.1) h5)) hBm
    rwa [h3, measure_univ, tsum_fintype, eq_comm] at h4
  simp only [hB] at h2
  rw [Fintype.sum_prod_type, Fintype.sum_bool, h1, h1] at h2
  norm_num at h2

/-- **Why a fixed distance would fail** (end of Section 6.6). The free group on two letters acts freely on
the Cantor space `PermGroup` and preserves a Borel probability. The graph of Section 6.5 over this space
satisfies `T(1/3, 1)`. For every distance `s` finitely many clopen sets, in which distinct points have
distance greater than `s`, cover the whole space. But the labels have no perfect matching with clopen pieces, and
not even one with Borel pieces. A piece lies on one source sheet, so it is Borel if its copy in the space is. -/
theorem fixed_distance_fails :
    (IsCantor PermGroup ∧ IsFreeAction (FreeGroup Bool) PermGroup ∧
      ∃ μ : Measure PermGroup, IsProbabilityMeasure μ ∧
        ∀ g : FreeGroup Bool, μ.map (fun x => g • x) = μ) ∧
    T (sheetGraph (X := PermGroup) twoMoves) (1 / 3) 1 ∧
    (∀ s : ℕ, ∃ 𝒦 : Set (Set (ThreeSheets × PermGroup)), 𝒦.Finite ∧ (∀ K ∈ 𝒦, IsClopen K) ∧
      ⋃₀ 𝒦 = Set.univ ∧ ∀ K ∈ 𝒦, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
        (s : ℕ∞) < (sheetGraph (X := PermGroup) twoMoves).edist x y) ∧
    (¬∃ P : Bool × twoMoves → Set (ThreeSheets × PermGroup),
      (∀ i, P i ⊆ (sheetMove twoMoves i).source ∧
        MeasurableSet {x | (ThreeSheets.source i.1, x) ∈ P i}) ∧
      ∀ v, ∃! s, v ∈ piece (sheetMove twoMoves) P s) ∧
    ¬∃ P : Bool × twoMoves → Set (ThreeSheets × PermGroup),
      (∀ i, P i ⊆ (sheetMove twoMoves i).source ∧ IsClopen (P i) ∧
        IsClopen (sheetMove twoMoves i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece (sheetMove twoMoves) P s := by
  have hBorel : ¬∃ P : Bool × twoMoves → Set (ThreeSheets × PermGroup),
      (∀ i, P i ⊆ (sheetMove twoMoves i).source ∧
        MeasurableSet {x | (ThreeSheets.source i.1, x) ∈ P i}) ∧
      ∀ v, ∃! s, v ∈ piece (sheetMove twoMoves) P s := by
    rintro ⟨P, hP, hu⟩
    obtain ⟨μ, hμ, hinv⟩ := PermGroup.exists_invariant
    exact not_matching_of_invariant hinv (fun i => (hP i).1) (fun i => (hP i).2) hu
  refine ⟨⟨inferInstance, PermGroup.isFreeAction, PermGroup.exists_invariant⟩, ?_,
    exists_finite_cover PermGroup.isFreeAction, hBorel, ?_⟩
  · have h := tutteMargin_sheetGraph (basicMoves_subset one_mem_basicMoves)
      fun E Z : Finset PermGroup => (card_moves_of_free PermGroup.isFreeAction E Z).2
    rw [T_iff, cutoffMargin_one_iff (by norm_num)]
    norm_num at h
    exact h
  · rintro ⟨P, hP, hu⟩
    exact hBorel ⟨P, fun i => ⟨(hP i).1, ((hP i).2.1.preimage
      (continuous_const.prodMk continuous_id :
        Continuous fun x : PermGroup => (ThreeSheets.source i.1, x))).2.measurableSet⟩, hu⟩

end Paper1
