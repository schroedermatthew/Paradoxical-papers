import Paper1.Split
import Paper1.Local

/-!
# Paper 1: the limit of countably many removals (Section 5.3)
-/

namespace Paper1

open Topology

variable {V σ : Type*} [TopologicalSpace V]

/-- **The limit argument** (Section 5.3). Matched sets `Z n` are removed one after another, and
ordinary Tutte holds for each remaining set `W n`. Then the union `U` of the matched sets is open and
has a clopen matching, and ordinary Tutte holds outside `U`. -/
theorem exists_limit (L : Labels V σ) [Nonempty σ] {W Z : ℕ → Set V} {c : ℕ → V → σ}
    (h0 : W 0 = Set.univ) (hstep : ∀ n, W (n + 1) = W n \ Z n) (hZW : ∀ n, Z n ⊆ W n)
    (hc : ∀ n, IsClopenMatching L (Z n) (c n)) (hT : ∀ n, Tutte L.graph (W n)) :
    IsOpen (⋃ n, Z n) ∧ (∃ c', IsClopenMatching L (⋃ n, Z n) c') ∧
      Tutte L.graph (⋃ n, Z n)ᶜ := by
  classical
  have hanti : ∀ a b, a ≤ b → W b ⊆ W a := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.Subset.trans (by rw [hstep]; exact Set.diff_subset) ih
  have hout : ∀ k n v, k < n → v ∈ Z k → v ∉ W n := by
    intro k n v hkn hv h
    have h1 := hanti (k + 1) n hkn h
    rw [hstep] at h1
    exact h1.2 hv
  have huniq : ∀ v a b, v ∈ Z a → v ∈ Z b → a = b := by
    intro v a b ha hb
    rcases lt_trichotomy a b with h | h | h
    · exact absurd (hZW b hb) (hout a b v h ha)
    · exact h
    · exact absurd (hZW a ha) (hout b a v h hb)
  let c' : V → σ := fun v => if h : ∃ n, v ∈ Z n then c h.choose v else Classical.arbitrary σ
  have hc' : ∀ k v, v ∈ Z k → c' v = c k v := by
    intro k v hk
    have h : ∃ n, v ∈ Z n := ⟨k, hk⟩
    have e : h.choose = k := huniq v _ _ h.choose_spec hk
    simp only [c', dif_pos h, e]
  have hloc : ∀ v ∈ ⋃ n, Z n, ∀ᶠ u in 𝓝 v, u ∈ (⋃ n, Z n) ∧ c' u = c' v := by
    intro v hv
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hv
    filter_upwards [(hc n).loc v hn] with u hu
    exact ⟨Set.mem_iUnion.2 ⟨n, hu.1⟩, by rw [hc' n u hu.1, hc' n v hn, hu.2]⟩
  refine ⟨isOpen_iff_mem_nhds.2 fun v hv => (hloc v hv).mono fun u hu => hu.1,
    ⟨c', fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, hloc⟩, ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hv
    rw [hc' n v hn]
    exact (hc n).dom v hn
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hv
    rw [hc' n v hn]
    exact Set.mem_iUnion.2 ⟨n, (hc n).mem v hn⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hv
    rw [hc' n v hn, hc' n _ ((hc n).mem v hn)]
    exact (hc n).inv v hn
  -- ordinary Tutte outside `U`: go to a stage where the neighbors in `U` of the test are gone
  intro S C hS hC
  have hUW : ∀ n v, v ∉ ⋃ n, Z n → v ∈ W n := by
    intro n v hv
    induction n with
    | zero =>
      rw [h0]
      exact Set.mem_univ v
    | succ n ih =>
      rw [hstep]
      exact ⟨ih, fun h => hv (Set.mem_iUnion.2 ⟨n, h⟩)⟩
  let nb : V → Finset V := fun a => (L.locFinite Set.univ a).toFinset
  have hnb : ∀ a b, L.graph.Adj a b → b ∈ nb a := fun a b h =>
    (L.locFinite Set.univ a).mem_toFinset.2 ⟨Set.mem_univ _, h⟩
  have hk : ∀ v, ∃ k, v ∈ (⋃ n, Z n) → v ∈ Z k := by
    intro v
    by_cases hv : v ∈ ⋃ n, Z n
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hv
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose k hk using hk
  let n := ((C.biUnion id).biUnion nb).sup k + 1
  refine hT n S C (fun x hx => hUW n x (hS x hx)) fun c hc => ?_
  have h := hC c hc
  refine ⟨h.odd, fun x hx => hUW n x (h.sub x hx), h.disj, h.conn, fun x hx y hy hxy => ?_⟩
  refine h.closed x hx y (fun hyU => ?_) hxy
  have hyN : y ∈ (C.biUnion id).biUnion nb :=
    Finset.mem_biUnion.2 ⟨x, Finset.mem_biUnion.2 ⟨c, hc, hx⟩, hnb x y hxy⟩
  exact hout (k y) n y (Nat.lt_succ_of_le (Finset.le_sup (f := k) hyN)) (hk y hyU) hy

end Paper1
