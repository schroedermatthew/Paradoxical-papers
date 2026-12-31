import Paper1.Cells
import Paper1.Compact
import Paper1.Pairs
import Paper1.Local

/-!
# Paper 1: matching a neighborhood of one closed set (Sections 6.3 and 6.4)
-/

namespace Paper1

open Topology

variable {V σ : Type*} [TopologicalSpace V]

/-- **One step of Theorem C(c).** `K` is closed with distinct points at distance greater than `s` in
`G ↾ W`, and near each point of `K` at most `m` points return within `s` steps. Then a clopen set
`Z ⊇ K` with a clopen matching can be removed. The margin drops by `2 m / t` and the cutoff becomes
`t`. The paper takes `s = 2 t`, and `t ≥ 2` gives `s ≥ t + 2`. -/
theorem cutoff_step (L : Labels V σ) [T2Space V] [SecondCountableTopology V] [Nonempty σ]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {W K : Set V} (hW : IsClopen W) {e : ℝ} {t₀ t m s : ℕ} (hT : CutoffMargin L.graph W e t₀)
    (ht₀ : t₀ ≤ t) (ht : 1 ≤ t) (hs : 2 * t ≤ s) (hs' : t + 2 ≤ s) (he : 2 * (m : ℝ) / t ≤ e)
    (hK : IsClosed K) (hKW : K ⊆ W)
    (hsep : ∀ x ∈ K, ∀ y ∈ K, y ∈ ball L.graph W {x} s → y = x)
    (hret : ∀ x ∈ K, ∃ Q ∈ 𝓝 x, ∀ y ∈ Q, ∀ E : Finset V,
      (∀ z ∈ E, z ∈ Q ∧ z ∈ ball L.graph W {y} s) → E.card ≤ m) :
    ∃ (Z : Set V) (c : V → σ), IsClopen Z ∧ Z ⊆ W ∧ K ⊆ Z ∧ IsClopenMatching L Z c ∧
      CutoffMargin L.graph (W \ Z) (e - 2 * m / t) t := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨∅, fun _ => Classical.arbitrary σ, isClopen_empty, Set.empty_subset _,
      Set.Subset.rfl, ⟨fun u hu => hu.elim, fun u hu => hu.elim, fun u hu => hu.elim,
        fun u hu => hu.elim⟩, ?_⟩
    rw [Set.diff_empty]
    have h : 0 ≤ 2 * (m : ℝ) / t := by positivity
    exact hT.mono (by linarith) ht₀
  haveI : Nonempty V := ⟨x₀⟩
  have hlf : ∀ a ∈ W, {b | b ∈ W ∧ L.graph.Adj a b}.Finite := fun a _ => L.locFinite W a
  -- one ordinary perfect matching, one label for each edge, and lifts of the walks from each point of `K`
  obtain ⟨μ, hμ⟩ := exists_matching_of_tutte hlf hT.tutte
  obtain ⟨lab, hlab⟩ := L.exists_lab
  have hlift : ∀ x, ∃ N : ℕ → V → Set V, x ∈ K →
      Lift L.graph W N (fun a b z => L.act (lab a b) z) ∧ (∀ j y, IsClopen (N j y)) ∧
      (∀ y, ∀ z ∈ N 0 y, ∀ s, z ∈ L.dom s ↔ y ∈ L.dom s) ∧ x ∈ N (t + 1) x := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨N, h1, h2, h4, h5, -⟩ := L.exists_lift hbase hlab hW (Q := {x})
        (fun q hq => by rw [Finset.mem_singleton.1 hq]; exact hKW hx) (t + 1)
      exact ⟨N, fun _ => ⟨h1, h2, h4, h5 (t + 1) 0 (by omega) x
        (Finset.mem_coe.2 (Finset.mem_singleton_self x))⟩⟩
    · exact ⟨fun _ _ => ∅, fun h => absurd h hx⟩
  choose N hlift using hlift
  choose! Q hQ hQret using hret
  -- Lemma 6.1 for these neighborhoods. For each `P i` fix the point of `K` whose neighborhood contains it
  obtain ⟨P, hP, hKP, hPO, hPsep, hPfin⟩ := lemma61 L hbase hW hK hKW hsep
    (fun x => N x (t + 1) x ∩ Q x) fun x hx =>
      Filter.inter_mem (((hlift x hx).2.1 _ _).2.mem_nhds (hlift x hx).2.2.2) (hQ x hx)
  have hx : ∀ i, ∃ x ∈ K, P i ⊆ N x (t + 1) x ∩ Q x := fun i => by
    rcases hPO i with h | h
    · exact ⟨x₀, hx₀, h ▸ Set.empty_subset _⟩
    · exact h
  choose x hxK hPx using hx
  -- every center in `P i` uses the label `lb i` that leads from `x i` to its partner
  let lb : ℕ → σ := fun i => lab (x i) (μ (x i))
  have hxW : ∀ i, x i ∈ W := fun i => hKW (hxK i)
  have hxadj : ∀ i, L.graph.Adj (x i) (μ (x i)) := fun i => hμ.adj _ (hxW i)
  have hPdom : ∀ i, P i ⊆ L.dom (lb i) := fun i z hz => by
    obtain ⟨h1, _, h2, _⟩ := hlift _ (hxK i)
    exact (h2 _ z (h1.mono (Nat.zero_le _) _ (hPx i hz).1) _).2 (hlab _ _ (hxadj i)).1
  have hPN : ∀ i, ∀ z ∈ P i, L.act (lb i) z ∈ N (x i) t (μ (x i)) := fun i z hz =>
    (hlift _ (hxK i)).1.step t _ _ z (hxW i) (hμ.mem _ (hxW i)) (hxadj i) (hPx i hz).1
  have hPW : ∀ i, P i ⊆ W := fun i z hz => (hlift _ (hxK i)).1.sub _ _ (hPx i hz).1
  have hpair : ∀ i, ∀ z ∈ P i, L.act (lb i) z ∈ W ∧ L.graph.Adj z (L.act (lb i) z) := fun i z hz =>
    ⟨(hlift _ (hxK i)).1.sub _ _ (hPN i z hz), lb i, hPdom i hz, rfl⟩
  -- the image of `P i` misses `P i`, because its points lie over the partner of `x i`
  have hdisj : ∀ i, ∀ z ∈ P i, L.act (lb i) z ∉ P i := fun i z hz h => by
    have hN := (hlift _ (hxK i)).1
    exact (hxadj i).ne (hN.disj _ _ _ (hN.mono (Nat.zero_le _) _ (hPx i h).1)
      (hN.mono (Nat.zero_le _) _ (hPN i z hz)))
  -- the endpoint sets are clopen and lie in the balls of radius 1
  let Z : ℕ → Set V := fun i => P i ∪ L.act (lb i) '' P i
  have hZc : ∀ i, IsClopen (Z i) := fun i => (hP i).union (L.isClopen_image _ (hP i) (hPdom i))
  have hZb : ∀ i, Z i ⊆ ball L.graph W (P i) 1 := by
    rintro i _ (hz | ⟨z, hz, rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨(hpair i z hz).1, z, hz, (hpair i z hz).2⟩
  have hZW : ∀ i, Z i ⊆ W := fun i => (hZb i).trans (ball_subset (hPW i) 1)
  -- a collision would bring centers from different sets within two steps
  have hcross : ∀ v i j, v ∈ Z i → v ∈ Z j → i = j := by
    intro v i j hi hj
    by_contra hij
    obtain ⟨a, ha, hva⟩ := mem_ball_iff.1 (hZb i hi)
    obtain ⟨b, hb, hvb⟩ := mem_ball_iff.1 (hZb j hj)
    exact hPsep i j hij a ha b hb (ball_mono (by omega) (ball_add hva (ball_symm (hPW j hb) hvb)))
  -- match every center to its image
  have hcm : ∀ i, IsClopenMatching L (Z i) fun v => if v ∈ P i then lb i else L.inv (lb i) := by
    intro i
    have h1 : ∀ z ∈ P i, (if z ∈ P i then lb i else L.inv (lb i)) = lb i := fun z hz => if_pos hz
    have h2 : ∀ z ∈ P i, (if L.act (lb i) z ∈ P i then lb i else L.inv (lb i)) = L.inv (lb i) :=
      fun z hz => if_neg (hdisj i z hz)
    have h3 : ∀ z ∈ P i, L.act (L.inv (lb i)) (L.act (lb i) z) = z := fun z hz =>
      L.act_inv _ z (hPdom i hz)
    refine ⟨?_, ?_, ?_, fun v hv => ?_⟩
    · rintro _ (hz | ⟨z, hz, rfl⟩)
      · rw [h1 _ hz]
        exact hPdom i hz
      · rw [h2 z hz]
        exact L.act_mem _ z (hPdom i hz)
    · rintro _ (hz | ⟨z, hz, rfl⟩)
      · rw [h1 _ hz]
        exact Or.inr ⟨_, hz, rfl⟩
      · rw [h2 z hz, h3 z hz]
        exact Or.inl hz
    · rintro _ (hz | ⟨z, hz, rfl⟩)
      · rw [h1 _ hz]
        exact h2 _ hz
      · rw [h2 z hz, h3 z hz, h1 z hz, L.inv_inv]
    · filter_upwards [(hZc i).2.mem_nhds hv, eventually_mem_iff (hP i) v] with u hu huP
      exact ⟨hu, if_congr huP rfl rfl⟩
  obtain ⟨c, hc⟩ := exists_matching_iUnion hcm hcross
  -- the union is clopen by local finiteness, as in Section 6.2
  have hZ : IsClopen (⋃ i, Z i) := isClopen_iUnion_of_locallyFinite hW (hPfin 1) hZc hZb hZW
  refine ⟨⋃ i, Z i, c, hZ, Set.iUnion_subset hZW,
    hKP.trans (Set.iUnion_mono fun i => Set.subset_union_left), hc, ?_⟩
  -- the count of Section 6.4 for all the centers, where `p` gives the partner of each center
  let f : V → ℕ := fun v => if h : ∃ i, v ∈ P i then h.choose else 0
  have hf : ∀ i, ∀ z ∈ P i, f z = i := fun i z hz => by
    have h : ∃ i, z ∈ P i := ⟨i, hz⟩
    have h1 : f z = h.choose := dif_pos h
    rw [h1]
    exact hcross z _ _ (Or.inl h.choose_spec) (Or.inl hz)
  let p : V → V := fun v => L.act (lb (f v)) v
  have hpf : ∀ i, ∀ z ∈ P i, p z = L.act (lb i) z := fun i z hz => by
    change L.act (lb (f z)) z = _
    rw [hf i z hz]
  have hYZ : (⋃ i, P i) ∪ p '' (⋃ i, P i) = ⋃ i, Z i := by
    ext v
    constructor
    · rintro (h | ⟨z, h, rfl⟩)
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
        exact Set.mem_iUnion.2 ⟨i, Or.inl hi⟩
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
        exact Set.mem_iUnion.2 ⟨i, Or.inr ⟨z, hi, (hpf i z hi).symm⟩⟩
    · intro h
      obtain ⟨i, hi | ⟨z, hz, rfl⟩⟩ := Set.mem_iUnion.1 h
      · exact Or.inl (Set.mem_iUnion.2 ⟨i, hi⟩)
      · exact Or.inr ⟨z, Set.mem_iUnion.2 ⟨i, hz⟩, hpf i z hz⟩
  -- centers within `s` steps of a center in `P i` lie in `P i`
  have hnear : ∀ i, ∀ z ∈ P i, ∀ y ∈ ⋃ j, P j, y ∈ ball L.graph W {z} s → y ∈ P i := by
    intro i z hz y hy hyz
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
    by_cases hij : i = j
    · exact hij ▸ hj
    · exact absurd hyz (hPsep i j hij z hz y hj)
  rw [← hYZ]
  refine cutoff_after_pairs hlf hT ht₀ ht hs he hμ (Set.iUnion_subset hPW) ?_ ?_ ?_
  · intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
    rw [hpf i z hi]
    exact hpair i z hi
  · intro z hz E hE
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
    exact hQret _ (hxK i) z (hPx i hi).2 E fun y hy =>
      ⟨(hPx i (hnear i z hi y (hE y hy).1 (hE y hy).2)).2, (hE y hy).2⟩
  · intro z₀ hz₀
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz₀
    refine ⟨N (x i), fun a b z => L.act (lab a b) z, x i, (hlift _ (hxK i)).1, hxW i, (hPx i hi).1,
      fun z hz hzb => ?_⟩
    have h1 := hnear i z₀ hi z hz (ball_mono (by omega) hzb)
    exact ⟨(hPx i h1).1, hpf i z h1⟩

end Paper1
