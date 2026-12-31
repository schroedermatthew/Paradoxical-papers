import Paper1.Local
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Paper 1: the limit argument for single points, and Theorem O (Sections 2.4 and 5.3)
-/

namespace Paper1

open Topology

variable {V σ : Type*} [TopologicalSpace V]

/-- A countable regular Hausdorff space has a base of clopen sets (Section 2.4). -/
theorem exists_clopen_base [T2Space V] [RegularSpace V] [Countable V] :
    ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U := by
  intro x U hU hx
  haveI : NormalSpace V := inferInstance
  haveI : ZeroDimensionalSpace V := inferInstance
  obtain ⟨C, hC, hxC, hCU⟩ :=
    (isTopologicalBasis_isClopen (X := V)).exists_subset_of_mem_open hx hU
  exact ⟨C, hC, hxC, hCU⟩

/-- **Theorem O** for signed labels, on a clopen subset `W₀` of the space. -/
theorem clopen_tutte_labels_on (L : Labels V σ) [Nonempty σ] [T2Space V] [RegularSpace V]
    [Countable V] {W₀ : Set V} (hW₀ : IsClopen W₀) {e : ℝ} (he : 0 < e)
    (hT : TutteMargin L.graph W₀ e) : ∃ c : V → σ, IsClopenMatching L W₀ c := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun v => (hV.false v).elim, fun v => (hV.false v).elim, fun v => (hV.false v).elim,
      fun v => (hV.false v).elim, fun v => (hV.false v).elim⟩
  -- a stage: a clopen set of remaining vertices with a positive margin
  let Stage := {W : Set V // IsClopen W ∧ ∃ e : ℝ, 0 < e ∧ TutteMargin L.graph W e}
  have step : ∀ (s : Stage) (v : V), ∃ (Z : Set V) (c : V → σ) (s' : Stage),
      IsClopenMatching L Z c ∧ Z ⊆ s.1 ∧ s'.1 = s.1 \ Z ∧ v ∉ s'.1 := by
    rintro ⟨W, hW, e, he, hT⟩ v
    by_cases hv : v ∈ W
    · obtain ⟨U, hU, hvU, _, M, δ, hδ, _, h⟩ := local_removal L exists_clopen_base hW he hT hv
      obtain ⟨Z, hZ, hUZ, hZb, ⟨c, hc, _⟩, hZT⟩ := h U hU Set.Subset.rfl
      have hZW : Z ⊆ W := hZb.trans
        (fun z hz => by
          have : ∀ r, ball L.graph W U r ⊆ W := by
            intro r
            induction r with
            | zero => assumption
            | succ r ih => exact Set.union_subset ih fun z hz => hz.1
          exact this M hz)
      exact ⟨Z, c, ⟨W \ Z, hW.diff hZ, δ, hδ, hZT⟩, hc, hZW, rfl, fun h => h.2 (hUZ hvU)⟩
    · refine ⟨∅, fun _ => Classical.arbitrary σ, ⟨W, hW, e, he, hT⟩, ?_, Set.empty_subset _,
        by simp, hv⟩
      exact ⟨fun u hu => hu.elim, fun u hu => hu.elim, fun u hu => hu.elim, fun u hu => hu.elim⟩
  choose Z c nxt hc hZ hnxt hv using step
  obtain ⟨f, hf⟩ := exists_surjective_nat V
  let st : ℕ → Stage := fun n =>
    Nat.rec ⟨W₀, hW₀, e, he, hT⟩ (fun n s => nxt s (f n)) n
  have hst : ∀ n, (st (n + 1)).1 = (st n).1 \ Z (st n) (f n) := fun n => hnxt (st n) (f n)
  have hstv : ∀ n, f n ∉ (st (n + 1)).1 := fun n => hv (st n) (f n)
  have hanti : ∀ a b, a ≤ b → (st b).1 ⊆ (st a).1 := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.Subset.trans (by rw [hst]; exact Set.diff_subset) ih
  have hcover : ∀ v ∈ W₀, ∃ n, v ∈ Z (st n) (f n) := by
    intro v hv₀
    obtain ⟨N, rfl⟩ := hf v
    have hex : ∃ n, f N ∉ (st n).1 := ⟨N + 1, hstv N⟩
    have hmin := Nat.find_spec hex
    have h0 : Nat.find hex ≠ 0 := fun h => by
      rw [h] at hmin
      exact hmin hv₀
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hin : f N ∈ (st n).1 := by
      by_contra h
      have := Nat.find_min' hex h
      omega
    rw [hn, Nat.succ_eq_add_one, hst] at hmin
    exact ⟨n, by_contra fun h => hmin ⟨hin, h⟩⟩
  have huniq : ∀ v a b, v ∈ Z (st a) (f a) → v ∈ Z (st b) (f b) → a = b := by
    have aux : ∀ v a b, a < b → v ∈ Z (st a) (f a) → v ∉ Z (st b) (f b) := by
      intro v a b hab ha hb
      have h := hanti (a + 1) b hab (hZ _ _ hb)
      rw [hst] at h
      exact h.2 ha
    intro v a b ha hb
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hb (aux v a b h ha)
    · exact h
    · exact absurd ha (aux v b a h hb)
  have hin : ∀ k v, v ∈ Z (st k) (f k) → v ∈ W₀ := fun k v hv => hanti 0 k (Nat.zero_le k) (hZ _ _ hv)
  choose! n hn using hcover
  let c' : V → σ := fun v => c (st (n v)) (f (n v)) v
  have hc' : ∀ k v, v ∈ Z (st k) (f k) → c' v = c (st k) (f k) v := fun k v hk => by
    simp only [c', huniq v (n v) k (hn v (hin k v hk)) hk]
  refine ⟨c', fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · exact (hc _ _).dom v (hn v hv)
  · rw [hc' (n v) v (hn v hv)]
    exact hin (n v) _ ((hc _ _).mem v (hn v hv))
  · have h1 := hc' (n v) v (hn v hv)
    have h2 := (hc (st (n v)) (f (n v))).mem v (hn v hv)
    rw [h1, hc' (n v) _ h2]
    exact (hc _ _).inv v (hn v hv)
  · filter_upwards [(hc (st (n v)) (f (n v))).loc v (hn v hv)] with u hu
    refine ⟨hin (n v) u hu.1, ?_⟩
    rw [hc' (n v) u hu.1, hc' (n v) v (hn v hv)]
    exact hu.2

/-- **Theorem O** for signed labels. -/
theorem clopen_tutte_labels (L : Labels V σ) [T2Space V] [RegularSpace V] [Countable V] {e : ℝ}
    (he : 0 < e) (hT : TutteMargin L.graph Set.univ e) :
    ∃ c : V → σ, IsClopenMatching L Set.univ c := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun v => (hV.false v).elim, fun v => (hV.false v).elim, fun v => (hV.false v).elim,
      fun v => (hV.false v).elim, fun v => (hV.false v).elim⟩
  haveI : Nonempty σ := by
    obtain ⟨m, hm⟩ := exists_matching_of_tutte (fun a _ => L.locFinite Set.univ a) (hT.tutte he.le)
    obtain ⟨s, _⟩ := hm.adj hV.some (Set.mem_univ _)
    exact ⟨s⟩
  exact clopen_tutte_labels_on L isClopen_univ he hT

end Paper1
