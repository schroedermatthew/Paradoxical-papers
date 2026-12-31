import Mathlib.Analysis.Convex.PathConnected
import Paper5.Charges

/-!
# The Euler valuation needed in Proposition 6

Given compact convex K in a product of real lines, assign value one to
a nonempty intersection of K with finitely many coordinate half spaces.
The assignment respects all pointwise integral relations among their
indicators. The induction removes a test by cutting just below its threshold.
-/

noncomputable section

namespace Paper5.Euler

open Filter Topology
open scoped Classical

variable {I : Type*}

def Sat (s : Finset I) (x : I → ℝ) : Prop := ∀ i ∈ s, 0 ≤ x i

def atom (s : Finset I) (c : ℤ) (x : I → ℝ) : ℤ := if Sat s x then c else 0

def hit (K : Set (I → ℝ)) (s : Finset I) (c : ℤ) : ℤ :=
  if ∃ x ∈ K, Sat s x then c else 0

theorem compact_region {K : Set (I → ℝ)} (hK : IsCompact K) (s : Finset I) :
    IsCompact (K ∩ {x | Sat s x}) := by
  apply hK.inter_right
  have e : {x | Sat s x} = ⋂ i ∈ s, {x | 0 ≤ x i} := by
    ext x
    simp [Sat]
  rw [e]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply i)

theorem linear_coord (i : I) : IsLinearMap ℝ (fun x : I → ℝ => x i) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem convex_region {K : Set (I → ℝ)} (hK : Convex ℝ K) (s : Finset I) :
    Convex ℝ (K ∩ {x | Sat s x}) := by
  apply hK.inter
  have e : {x | Sat s x} = ⋂ i ∈ s, {x | 0 ≤ x i} := by
    ext x
    simp [Sat]
  rw [e]
  exact convex_iInter fun i => convex_iInter fun _ => convex_halfSpace_ge (linear_coord i) 0

/-- For a closed convex region the difference between the lower part and
the cut is one exactly when the whole nonempty region lies below the test. -/
theorem cut {K : Set (I → ℝ)} (hk : IsCompact K) (hc : Convex ℝ K)
    (s : Finset I) (i : I) (c : ℤ) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ),
    hit K s c = hit (K ∩ {x | 0 ≤ x i}) s c +
      hit (K ∩ {x | x i ≤ t}) s c - hit (K ∩ {x | x i = t}) s c := by
  let D := {x | x ∈ K ∧ Sat s x}
  by_cases hd : D.Nonempty
  · obtain ⟨a, ha, hm⟩ := (compact_region hk s).exists_isMaxOn hd
      (continuous_apply i).continuousOn
    have hn : ∃ x ∈ K, Sat s x := ⟨a, ha.1, ha.2⟩
    by_cases h : 0 ≤ a i
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have he : (∃ x ∈ K ∩ {x | x i ≤ t}, Sat s x) ↔
          ∃ x ∈ K ∩ {x | x i = t}, Sat s x := by
        constructor
        · rintro ⟨b, ⟨hb, hbt⟩, hs⟩
          obtain ⟨p, hp, he⟩ := (convex_region hc s).isPreconnected.intermediate_value
            (show b ∈ D from ⟨hb, hs⟩) ha (continuous_apply i).continuousOn
            (show t ∈ Set.Icc (b i) (a i) from ⟨hbt, le_trans (le_of_lt ht) h⟩)
          exact ⟨p, ⟨hp.1, he⟩, hp.2⟩
        · rintro ⟨b, ⟨hb, he⟩, hs⟩
          exact ⟨b, ⟨hb, le_of_eq he⟩, hs⟩
      have hp : ∃ x ∈ K ∩ {x | 0 ≤ x i}, Sat s x := ⟨a, ⟨ha.1, h⟩, ha.2⟩
      simp only [hit, hn, hp, he, ite_true, add_sub_cancel_right]
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds (lt_of_not_ge h))] with t ht
      have hp : ¬ ∃ x ∈ K ∩ {x | 0 ≤ x i}, Sat s x := by
        rintro ⟨b, ⟨hb, hb'⟩, hs⟩
        exact h (le_trans hb' (hm (show b ∈ D from ⟨hb, hs⟩)))
      have hl : ∃ x ∈ K ∩ {x | x i ≤ t}, Sat s x := ⟨a, ⟨ha.1, ht.le⟩, ha.2⟩
      have he : ¬ ∃ x ∈ K ∩ {x | x i = t}, Sat s x := by
        rintro ⟨b, ⟨hb, he⟩, hs⟩
        exact ht.not_ge ((show b i = t from he).ge.trans (hm (show b ∈ D from ⟨hb, hs⟩)))
      simp only [hit, hn, hp, hl, he, ite_true, ite_false, zero_add, sub_zero]
  · have hz (L : Set (I → ℝ)) (hl : L ⊆ K) : hit L s c = 0 :=
      ite_eq_right fun ⟨x, hx, hs⟩ => hd ⟨x, hl hx, hs⟩
    exact Eventually.of_forall fun _ => by
      rw [hz K Set.Subset.rfl, hz _ Set.inter_subset_left, hz _ Set.inter_subset_left,
        hz _ Set.inter_subset_left]; simp


theorem positive_atom {x : I → ℝ} {i : I} (hx : 0 ≤ x i) (s : Finset I) (c : ℤ) :
    atom (s.erase i) c x = atom s c x := by
  have he : Sat (s.erase i) x ↔ Sat s x := by
    refine ⟨fun h j hj => ?_, fun h j hj => h j (Finset.mem_of_mem_erase hj)⟩
    by_cases hji : j = i
    · rwa [hji]
    · exact h j (Finset.mem_erase.mpr ⟨hji, hj⟩)
  simp only [atom, he]

theorem negative_atom {x : I → ℝ} {i : I} (hx : x i < 0) (s : Finset I) (c : ℤ) :
    atom (s.erase i) (if i ∈ s then 0 else c) x = atom s c x := by
  by_cases h : i ∈ s
  · simp [atom, h, show ¬ Sat s x from fun hs => hx.not_ge (hs i h)]
  · simp [h]

theorem cut_atom {K : Set (I → ℝ)} (hk : IsCompact K) (hc : Convex ℝ K)
    (s : Finset I) (i : I) (c : ℤ) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ),
    hit K s c = hit (K ∩ {x | 0 ≤ x i}) (s.erase i) c +
      hit (K ∩ {x | x i ≤ t}) (s.erase i) (if i ∈ s then 0 else c) -
      hit (K ∩ {x | x i = t}) (s.erase i) (if i ∈ s then 0 else c) := by
  by_cases h : i ∈ s
  · have he : (∃ x ∈ K, Sat s x) ↔ ∃ x ∈ K ∩ {x | 0 ≤ x i}, Sat (s.erase i) x := by
      constructor
      · exact fun ⟨x, hx, hs⟩ => ⟨x, ⟨hx, hs i h⟩, fun j hj => hs j (Finset.mem_of_mem_erase hj)⟩
      · rintro ⟨x, ⟨hx, hi⟩, hs⟩
        refine ⟨x, hx, fun j hj => ?_⟩
        by_cases hji : j = i
        · subst j; exact hi
        · exact hs j (Finset.mem_erase.mpr ⟨hji, hj⟩)
    exact Eventually.of_forall fun _ => by simp [hit, he, h]
  · simpa [h, Finset.erase_eq_of_notMem h] using cut hk hc s i c


theorem valuation {J : Type*} [Fintype J] (u : Finset I) (s : J → Finset I) (c : J → ℤ)
    (hs : ∀ j, s j ⊆ u) {K : Set (I → ℝ)} (hk : IsCompact K) (hc : Convex ℝ K)
    (hz : ∀ x ∈ K, ∑ j, atom (s j) (c j) x = 0) :
    ∑ j, hit K (s j) (c j) = 0 := by
  induction u using Finset.induction_on generalizing s c K with
  | empty =>
    by_cases h : K.Nonempty
    · obtain ⟨x, hx⟩ := h
      have he (j : J) : s j = ∅ := Finset.subset_empty.mp (hs j)
      simpa [hit, atom, he, Sat, show (∃ x, x ∈ K) from ⟨x, hx⟩, show K.Nonempty from ⟨x, hx⟩] using hz x hx
    · simp [hit, Set.not_nonempty_iff_eq_empty.mp h]
  | @insert i u _ ih =>
    let p := fun j => (s j).erase i
    let d := fun j => if i ∈ s j then 0 else c j
    have hp : ∀ j, p j ⊆ u := by
      intro j a ha
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp ha
      exact (Finset.mem_insert.mp (hs j hj)).resolve_left hne
    have hn : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
    obtain ⟨t, ht, he⟩ := (hn.and
        (eventually_all.mpr fun j => cut_atom hk hc (s j) i (c j))).exists
    have ha : ∑ j, hit (K ∩ {x | 0 ≤ x i}) (p j) (c j) = 0 := by
      apply ih p c hp (hk.inter_right (isClosed_le continuous_const (continuous_apply i)))
        (hc.inter (convex_halfSpace_ge (linear_coord i) 0))
      intro x hx
      simp_rw [p, positive_atom hx.2]
      exact hz x hx.1
    have hb : ∑ j, hit (K ∩ {x | x i ≤ t}) (p j) (d j) = 0 := by
      apply ih p d hp (hk.inter_right (isClosed_le (continuous_apply i) continuous_const))
        (hc.inter (convex_halfSpace_le (linear_coord i) t))
      intro x hx
      simp_rw [p, d, negative_atom (lt_of_le_of_lt hx.2 ht)]
      exact hz x hx.1
    have hd : ∑ j, hit (K ∩ {x | x i = t}) (p j) (d j) = 0 := by
      apply ih p d hp (hk.inter_right (isClosed_eq (continuous_apply i) continuous_const))
        (hc.inter (convex_hyperplane (linear_coord i) t))
      intro x hx
      simp_rw [p, d, negative_atom (lt_of_eq_of_lt hx.2 ht)]
      exact hz x hx.1
    simp_rw [he]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ha, hb, hd]
    simp

end Paper5.Euler

