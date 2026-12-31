import Paper11.EventMass
import Paper11.Extension
import Paper11.LemmaNine

/-!
# Paper 11: the unmarked measure (Section 6.3)

The weights of Lemma 9 define a charge on the unmarked trees by the construction of Paper 3 (`mkTreeMarkovCharge`): the root star is drawn with the given
weights, and the tree is continued independently at each edge. The charge is rational, invariant under the old edges, and positive on nonempty clopen sets.
Its extension to the Borel sets is the measure `base i`. Level `j` has the mass `N_j`, and the cell `(c, z)` has the mass `d π(c, z)`.
-/

namespace Paper11

open Finset Paper3 PartialForests BlockTreeSpec Charges TreeSpec TreeMarkov MeasureTheory
open scoped ENNReal

/-- A charge of Paper 3 as a charge of this paper. -/
noncomputable def Charge.ofPaper3 {X A : Type*} [TopologicalSpace X] [AddCommGroup A] (μ : ClopenCharge X A) : Charge X A where
  toFun U := open Classical in if h : IsClopen U then μ.val ⟨U, h⟩ else 0
  union' U V hU hV h := by
    rw [dite_eq_left hU, dite_eq_left hV, dite_eq_left (hU.union hV)]
    exact μ.add_disjoint ⟨U, hU⟩ ⟨V, hV⟩ h

theorem Charge.ofPaper3_apply {X A : Type*} [TopologicalSpace X] [AddCommGroup A] (μ : ClopenCharge X A) {U : Set X} (hU : IsClopen U) :
    Charge.ofPaper3 μ U = μ.val ⟨U, hU⟩ := dite_eq_left hU

namespace Par

variable (p : Par) (i : Bool)

instance : MeasurableSpace (p.kind i).T := Kind.instMeasurableT
instance : BorelSpace (p.kind i).T := Kind.instBorelT

theorem exists_weight_pos : ∃ j L, 0 < p.ω i j L := by
  classical
  obtain ⟨L, hL⟩ := fullLists_nonempty (a0 := p.a0) (a1 := p.a1) (g := p.g) (Block := Unit) p.three_le
  exact ⟨p.top, L, fullPlusDeficitWeight_pos_of_full _ i _ (mem_filter.1 hL).2⟩

theorem star_allowed (j : Fin (2 * p.m + 1)) (L : p.OList) (h : 0 < p.ω i j L) :
    ordStar p.three_le p.one_le (fun v (_ : Unit) _ => v) j L ∈ (p.spec i).allowedStar := by
  refine ordStar_mem_visTreeSpec p.three_le p.one_le j ?_
  by_contra hno
  rw [not_or] at hno
  exact absurd (fullPlusDeficitWeight_eq_zero_of_other p.three_le i hno.1 hno.2) h.ne'

/-- The stars with their weights. -/
noncomputable def stars : BalancedStars (p.spec i) :=
  ordListToBalancedStars p.three_le p.one_le (p.spec i).side (p.spec i).allowedStar (p.spec i).isClosed_allowedStar (p.spec i).nonempty_allowedStar
    (p.spec i).star_bipartite (p.spec i).star_deg (p.spec i).star_extend (fun v (_ : Unit) _ => v) (p.ω i) (fullPlusDeficitWeight_nonneg _ i)
    (p.exists_weight_pos i) (p.star_allowed i) (fullPlusDeficitWeight_balanced _ _ i)

/-- **Every allowed star has positive weight.** -/
theorem mem_stars {s : (p.spec i).StarData} (hs : s ∈ (p.spec i).allowedStar) : s ∈ (p.stars i).stars := by
  obtain ⟨C, V, hCV, hmk⟩ := exists_ordList_of_partialVisStar p.three_le p.one_le hs
  let L : p.OList := (C, V, (), Equiv.refl _)
  have hL : 0 < p.ω i s.1 L := by
    rcases hCV with hf | hdef
    · exact fullPlusDeficitWeight_pos_of_full _ i s.1 hf
    · exact fullPlusDeficitWeight_pos_of_deficient _ i hdef
  have h1 : ordStar p.three_le p.one_le (fun v (_ : Unit) _ => v) s.1 L = s := hmk
  rw [← h1]
  exact mem_ordListToBalancedStars_stars p.three_le p.one_le (p.spec i).side (p.spec i).allowedStar (p.spec i).isClosed_allowedStar
    (p.spec i).nonempty_allowedStar (p.spec i).star_bipartite (p.spec i).star_deg (p.spec i).star_extend (fun v (_ : Unit) _ => v) (p.ω i)
    (fullPlusDeficitWeight_nonneg _ i) (p.exists_weight_pos i) (p.star_allowed i) (fullPlusDeficitWeight_balanced _ _ i) s.1 L hL

/-- The rational charge on the unmarked trees. -/
noncomputable def baseCharge : Charge (p.kind i).T ℚ := Charge.ofPaper3 (p.stars i).mkTreeMarkovCharge

variable {p i}

theorem baseCharge_nonneg {U : Set (p.kind i).T} (hU : IsClopen U) : 0 ≤ p.baseCharge i U := by
  rw [baseCharge, Charge.ofPaper3_apply _ hU]; exact (p.stars i).mkTreeMarkovCharge_nonneg _

/-- Every nonempty clopen set has positive charge. -/
theorem baseCharge_pos {U : Set (p.kind i).T} (hU : IsClopen U) (hne : U.Nonempty) : 0 < p.baseCharge i U := by
  obtain ⟨x, hx⟩ := hne
  rw [baseCharge, Charge.ofPaper3_apply _ hU]
  exact (p.stars i).mkTreeMarkovCharge_pos_of_mem_supp hU hx fun u hu => p.mem_stars i (x.2.1.2.2.2.2 u hu)

/-- The charge is invariant under the old edges. -/
theorem baseCharge_turn (c : (p.kind i).Col) {U : Set (p.kind i).T} (hU : IsClopen U) :
    p.baseCharge i ((p.spec i).fullTurn c ⁻¹' U) = p.baseCharge i U := by
  have hU' : IsClopen ((p.spec i).fullTurn c ⁻¹' U) := hU.preimage ((p.spec i).fullTurn c).continuous
  have h1 := (p.stars i).mkTreeMarkovCharge_invariant c ⟨_, hU'⟩
  rw [baseCharge, Charge.ofPaper3_apply _ hU', Charge.ofPaper3_apply _ hU, ← h1]
  exact ClopenCharge.val_eq_of_eq _ _ _ (Set.image_preimage_eq U ((p.spec i).fullTurn c).surjective)

open Classical in
/-- The charge of a condition on the star at the root is the total weight of the lists that satisfy it. -/
theorem baseCharge_star (Q : (p.spec i).StarData → Prop) (hQ : IsClopen {x : (p.kind i).T | Q (rootStar x)}) :
    p.baseCharge i {x | Q (rootStar x)} =
      ∑ j, ∑ L : p.OList, if Q (ordStar p.three_le p.one_le (fun v (_ : Unit) _ => v) j L) then p.ω i j L else 0 := by
  rw [baseCharge, Charge.ofPaper3_apply _ hQ]
  exact ordListToBalancedStars_rootStar p.three_le p.one_le (p.spec i).side (p.spec i).allowedStar (p.spec i).isClosed_allowedStar
    (p.spec i).nonempty_allowedStar (p.spec i).star_bipartite (p.spec i).star_deg (p.spec i).star_extend (fun v (_ : Unit) _ => v) (p.ω i)
    (fullPlusDeficitWeight_nonneg _ i) (p.exists_weight_pos i) (p.star_allowed i) (fullPlusDeficitWeight_balanced _ _ i) Q hQ

theorem isClopen_star (Q : (p.spec i).StarData → Prop) : IsClopen {x : (p.kind i).T | Q (rootStar x)} :=
  (isClopen_discrete {s | Q s}).preimage (((p.spec i).continuous_bareStarAt RWord.nil).comp (continuous_fst.comp continuous_subtypeVal))

/-- **Level `j` has the mass `N_j`.** -/
theorem baseCharge_level (j : Fin (2 * p.m + 1)) : p.baseCharge i {x | level x = j} = p.mass j := by
  classical
  refine (baseCharge_star (fun s => s.1 = j) (isClopen_star fun s => s.1 = j)).trans ?_
  rw [Fintype.sum_eq_single j]
  · refine Eq.trans (sum_congr rfl fun L _ => ite_eq_left rfl) ?_
    exact fullPlusDeficitWeight_total _ i j
  · intro j' hj'
    exact sum_eq_zero fun L _ => ite_eq_right hj'

/-- What the kept slots show determines the cell. -/
theorem cell_congr {L L' : p.OList} (h : seen L = seen L') :
    termColor p.d p.three_le (mkLevelVisStar p.one_le p.top L.1.1 L.2.1 (rLast p.three_le)) =
      termColor p.d p.three_le (mkLevelVisStar p.one_le p.top L'.1.1 L'.2.1 (rLast p.three_le)) ∧
    termDeficit (mkLevelVisStar p.one_le p.top L.1.1 L.2.1 (rLast p.three_le)) =
      termDeficit (mkLevelVisStar p.one_le p.top L'.1.1 L'.2.1 (rLast p.three_le)) := by
  classical
  have h0 : (p.top : Fin (2 * p.m + 1)).1 ≠ 0 := by have := p.one_le; change 2 * p.m ≠ 0; omega
  -- a color occurs at the terminal if and only if it stands in a kept slot
  have h1 : ∀ (L : p.OList) (c : Fin (p.d + 1)), ((mkLevelVisStar p.one_le p.top L.1.1 L.2.1 (rLast p.three_le)).2 c).isRight = true ↔
      ∃ r : {r // r ≠ rLast p.three_le}, L.1.1 r = c := fun L c => by
    by_cases hc : ∃ r, L.1.1 r = c
    · obtain ⟨r, rfl⟩ := hc
      rw [mkLevelVisStar_apply p.one_le p.top L.1.2 L.2.1 (rLast p.three_le) r, dite_eq_right h0, dite_eq_left rfl]
      by_cases hr : r = rLast p.three_le
      · rw [ite_eq_left hr]
        exact iff_of_false (by simp) fun ⟨r', hr'⟩ => r'.2 ((L.1.2 hr').trans hr)
      · rw [ite_eq_right hr]
        exact iff_of_true rfl ⟨⟨r, hr⟩, rfl⟩
    · rw [mkLevelVisStar_apply_not_mem p.one_le p.top L.1.1 L.2.1 (rLast p.three_le) fun r hr => hc ⟨r, hr⟩]
      exact iff_of_false (by simp) fun ⟨r, hr⟩ => hc ⟨r, hr⟩
  have h2 : ∀ c, ((mkLevelVisStar p.one_le p.top L.1.1 L.2.1 (rLast p.three_le)).2 c).isRight =
      ((mkLevelVisStar p.one_le p.top L'.1.1 L'.2.1 (rLast p.three_le)).2 c).isRight := fun c => by
    rw [Bool.eq_iff_iff, h1, h1]
    exact exists_congr fun r => by rw [show L.1.1 r = L'.1.1 r from congrArg Prod.fst (congrFun h r)]
  constructor
  · have h3 : missingColors (mkLevelVisStar p.one_le p.top L.1.1 L.2.1 (rLast p.three_le)) =
        missingColors (mkLevelVisStar p.one_le p.top L'.1.1 L'.2.1 (rLast p.three_le)) := by
      rw [missingColors, missingColors]
      exact filter_congr fun c _ => by rw [h2 c]
    rw [termColor, termColor, h3]
  · funext t
    refine Fin.ext ?_
    change p.g t - starVisSum _ _ = p.g t - starVisSum _ _
    rw [starVisSum_mkLevelVisStar_term p.one_le rfl L.1.2, starVisSum_mkLevelVisStar_term p.one_le rfl L'.1.2]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    have h3 : gBlock (L.2.1 r) = gBlock (L'.2.1 r) := congrArg Prod.snd (congrFun h ⟨r, ne_of_mem_erase hr⟩)
    exact congrArg Fin.val (congrFun h3 t)

variable (p)

/-- The kept slots of the list form a terminal star in the cell `(c, z)`. -/
def InCell (c : Fin (p.d + 1)) (z : GBox p.g) (L : p.OList) : Prop :=
  termColor p.d p.three_le (mkLevelVisStar p.one_le p.top L.1.1 L.2.1 (rLast p.three_le)) = c ∧
    termDeficit (mkLevelVisStar p.one_le p.top L.1.1 L.2.1 (rLast p.three_le)) = z

open Classical in
/-- **The proportion `π(c, z)`** of the ordered full lists whose first `h` entries form a terminal star in the cell `(c, z)`. It does not depend on `i`. -/
noncomputable def prop (c : Fin (p.d + 1)) (z : GBox p.g) : ℚ := (univ.filter fun L : p.OList => isFullList L ∧ p.InCell c z L).card / p.numFull

variable {p}

/-- **Formula (1).** The cell `(c, z)` has the mass `d π(c, z)`. -/
theorem baseCharge_cell (c : Fin (p.d + 1)) (z : GBox p.g) : p.baseCharge i (p.cell i c z) = p.d * p.prop c z := by
  classical
  let Q : (p.spec i).StarData → Prop := fun s => s.1.1 = 2 * p.m ∧ termColor p.d p.three_le s = c ∧ termDeficit s = z
  refine (baseCharge_star Q (isClopen_star Q)).trans ?_
  rw [Fintype.sum_eq_single p.top]
  · have h1 := (p.lemma9 i).2.2.2.2 (p.InCell c z) fun L L' h => by rw [InCell, InCell, (cell_congr h).1, (cell_congr h).2]
    refine Eq.trans (sum_congr rfl fun L _ => ?_) (h1.trans ?_)
    · have h2 : ((ordStar p.three_le p.one_le (fun v (_ : Unit) _ => v) p.top L).1.1 = 2 * p.m ∧
          termColor p.d p.three_le (ordStar p.three_le p.one_le (fun v (_ : Unit) _ => v) p.top L) = c ∧
          termDeficit (ordStar p.three_le p.one_le (fun v (_ : Unit) _ => v) p.top L) = z) ↔ p.InCell c z L := and_iff_right rfl
      by_cases h3 : p.InCell c z L
      · rw [ite_eq_left (h2.2 h3), ite_eq_left h3]
      · rw [ite_eq_right fun h => h3 (h2.1 h), ite_eq_right h3]
    · rw [prop]; ring
  · intro j hj
    exact sum_eq_zero fun L _ => ite_eq_right fun h => hj (Fin.ext h.1)

theorem prop_pos {c : Fin (p.d + 1)} (hc : c ≠ p.three) (z : GBox p.g) : 0 < p.prop c z := by
  have h1 := baseCharge_pos (i := false) (isClopen_cell c z) (cell_nonempty hc z)
  rw [baseCharge_cell] at h1
  exact pos_of_mul_pos_right h1 (Nat.cast_nonneg _)

/-! ### The Borel measure -/

variable (p i)

theorem exists_base : ∃ μ : Measure (p.kind i).T, IsFiniteMeasure μ ∧ ∀ U, IsClopen U → μ U = ENNReal.ofReal (p.baseCharge i U : ℚ) :=
  exists_measure ((p.baseCharge i).map (Rat.castHom ℝ).toAddMonoidHom) fun _ hU => by
    change (0 : ℝ) ≤ ((p.baseCharge i _ : ℚ) : ℝ)
    exact_mod_cast baseCharge_nonneg hU

/-- **The unmarked measure.** -/
noncomputable def base : Measure (p.kind i).T := (p.exists_base i).choose

instance : IsFiniteMeasure (p.base i) := (p.exists_base i).choose_spec.1

variable {p i}

theorem base_apply {U : Set (p.kind i).T} (hU : IsClopen U) : p.base i U = ENNReal.ofReal (p.baseCharge i U : ℚ) :=
  (p.exists_base i).choose_spec.2 U hU

/-- The unmarked measure is invariant under the old edges. -/
theorem base_turn (c : (p.kind i).Col) : (p.base i).map ((p.spec i).fullTurn c) = p.base i :=
  map_eq_of_clopen ((p.spec i).fullTurn c).continuous fun U hU => by
    rw [base_apply hU, base_apply (hU.preimage ((p.spec i).fullTurn c).continuous), baseCharge_turn c hU]

theorem isRat_base {U : Set (p.kind i).T} (hU : IsClopen U) : IsRat (p.base i U) := ⟨_, baseCharge_nonneg hU, base_apply hU⟩

theorem base_pos {U : Set (p.kind i).T} (hU : IsClopen U) (hne : U.Nonempty) : 0 < p.base i U := by
  rw [base_apply hU, ENNReal.ofReal_pos]; exact_mod_cast baseCharge_pos hU hne

end Par

end Paper11
