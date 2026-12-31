import Paper10.Exchange
import Paper10.TutteBerge

/-!
# Paper 10: the two deletions in the fiber (proof of Proposition 14)

`H` is a finite graph with a set `P` of ports. Suppose that some matching covers all vertices outside `P`, and that every such matching leaves
exactly `r` vertices uncovered. Then such a matching is maximum, no two ports are matched to each other, and its restriction to `H - P` leaves
`|P| - r` vertices uncovered and is maximum as well. The Tutte–Berge formula gives a set `S₁` with `|S₁| + r` odd components of `H - S₁`, and
a set `S₀` outside `P` with `|S₀| + |P| - r` odd components of `H - (P ∪ S₀)`.
-/

namespace Paper10

open Set Function

variable {V : Type*} [Finite V] {H : SimpleGraph V} {P : Set V} {m : V → V} {r : ℕ}

/-- A matching that covers all nonports is maximum. -/
theorem max_of_fixed (hr : ∀ n, IsMatching H n → (∀ v ∉ P, n v ≠ v) → {v | n v = v}.ncard = r) (hm : IsMatching H m) (hmP : ∀ v ∉ P, m v ≠ v) :
    ∀ n, IsMatching H n → {v | m v = v}.ncard ≤ {v | n v = v}.ncard := by
  intro n hn
  by_contra! h
  obtain ⟨m', hm', h1, v, h2, h3⟩ := exchange hm hn h
  have h4 := hr m' hm' fun v hv => h1 v (hmP v hv)
  have h5 : {v | m' v = v} ⊂ {v | m v = v} :=
    ⟨fun v hv => by_contra fun h => h1 v h hv, fun h => h3 (h (show v ∈ {v | m v = v} from h2))⟩
  have h6 := ncard_lt_ncard h5 (toFinite _)
  rw [h4, hr m hm hmP] at h6
  exact lt_irrefl _ h6

/-- No two ports are matched to each other. -/
theorem no_port_pair (hr : ∀ n, IsMatching H n → (∀ v ∉ P, n v ≠ v) → {v | n v = v}.ncard = r) (hm : IsMatching H m)
    (hmP : ∀ v ∉ P, m v ≠ v) {p : V} (hp : p ∈ P) (hpm : m p ≠ p) : m p ∉ P := by
  classical
  intro hq
  -- deleting this edge would leave two more vertices uncovered
  let m' : V → V := fun v => if v = p ∨ v = m p then v else m v
  have h0 : ∀ v, ¬(v = p ∨ v = m p) → ¬(m v = p ∨ m v = m p) := by
    rintro v hv (h | h)
    · exact hv (.inr (by rw [← h, hm.invol]))
    · exact hv (.inl (hm.injective h))
  have hm' : IsMatching H m' := by
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · by_cases hv : v = p ∨ v = m p
      · simp only [m', ite_eq_left hv]
      · simp only [m', ite_eq_right hv, ite_eq_right (h0 v hv), hm.invol]
    · by_cases h : v = p ∨ v = m p
      · simp only [m', ite_eq_left h] at hv; exact absurd rfl hv
      · simp only [m', ite_eq_right h] at hv ⊢; exact hm.adj v hv
  have h1 : ∀ v ∉ P, m' v ≠ v := fun v hv => by
    have h : ¬(v = p ∨ v = m p) := fun h => hv (h.elim (fun h => h ▸ hp) fun h => h ▸ hq)
    simp only [m', ite_eq_right h]; exact hmP v hv
  have h2 := hr m' hm' h1
  rw [← hr m hm hmP] at h2
  have h3 : {v | m v = v} ⊂ {v | m' v = v} := by
    refine ⟨fun v (hv : m v = v) => ?_, fun h => hpm (h (show p ∈ {v | m' v = v} from by simp [m']))⟩
    change m' v = v
    simp only [m']; split_ifs
    · rfl
    · exact hv
  exact absurd h2 (ncard_lt_ncard h3 (toFinite _)).ne'

/-- **The two deletions.** -/
theorem exists_deletions (hr : ∀ n, IsMatching H n → (∀ v ∉ P, n v ≠ v) → {v | n v = v}.ncard = r) (hm : IsMatching H m)
    (hmP : ∀ v ∉ P, m v ≠ v) : ∃ S₁ S₀ : Set V, (oddComps H S₁).ncard = S₁.ncard + r ∧ Disjoint S₀ P ∧
      (oddComps H (P ∪ S₀)).ncard + r = S₀.ncard + P.ncard := by
  classical
  have hrm := hr m hm hmP
  obtain ⟨S₁, hS₁⟩ := tutte_berge hm (max_of_fixed hr hm hmP)
  rw [hrm] at hS₁
  -- the graph of the nonports
  let W : Type _ := {v // v ∉ P}
  let H₀ : SimpleGraph W := H.comap Subtype.val
  let m₀ : W → W := fun w => if h : m w ∉ P then ⟨m w, h⟩ else w
  have hm₀1 : ∀ w : W, ∀ h : m w ∉ P, m₀ w = ⟨m w, h⟩ := fun w h => dite_eq_left h
  have hm₀2 : ∀ w : W, m w ∈ P → m₀ w = w := fun w h => dite_eq_right (not_not.2 h)
  have hm₀ : IsMatching H₀ m₀ := by
    refine ⟨fun w => ?_, fun w hw => ?_⟩
    · by_cases h : m w ∈ P
      · rw [hm₀2 w h, hm₀2 w h]
      · rw [hm₀1 w h, hm₀1 ⟨m w, h⟩ (by simp only [hm.invol]; exact w.2)]
        exact Subtype.ext (hm.invol _)
    · by_cases h : m w ∈ P
      · exact absurd (hm₀2 w h) hw
      · rw [hm₀1 w h]; exact hm.adj _ (hmP w w.2)
  have hfix : ∀ w : W, m₀ w = w ↔ m w ∈ P := fun w =>
    ⟨fun h => by_contra fun h' => hmP w w.2 (congrArg Subtype.val ((hm₀1 w h').symm.trans h)), hm₀2 w⟩
  -- the uncovered nonports correspond to the covered ports
  have hUP : {v | m v = v} ⊆ P := fun v hv => by_contra fun h => hmP v h hv
  have hcount : {w | m₀ w = w}.ncard + r = P.ncard := by
    have h1 : (fun w : W => m w) '' {w | m₀ w = w} = P \ {v | m v = v} := by
      ext p
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨(hfix w).1 hw, fun h => ?_⟩
        have h2 : m w = w := by
          have h3 : m (m w) = m w := h
          rw [hm.invol] at h3; exact h3.symm
        exact hmP w w.2 h2
      · rintro ⟨hp, hpm⟩
        have h2 := no_port_pair hr hm hmP hp hpm
        exact ⟨⟨m p, h2⟩, (hfix _).2 (by simp only [hm.invol]; exact hp), hm.invol p⟩
    have h2 := ncard_image_of_injective {w | m₀ w = w} (show Injective fun w : W => m w from fun u v h => Subtype.ext (hm.injective h))
    rw [h1] at h2
    have h3 := ncard_sdiff_add_ncard_of_subset hUP (toFinite _)
    rw [hrm] at h3; omega
  -- the restriction is maximum
  have hmax₀ : ∀ n, IsMatching H₀ n → {w | m₀ w = w}.ncard ≤ {w | n w = w}.ncard := by
    intro n hn
    by_contra! h
    obtain ⟨n', hn', h1, w₀, h2, h3⟩ := exchange hm₀ hn h
    -- keep the edges to the ports at the vertices that are still uncovered
    have key : ∀ w : W, n' w = w → m w ∈ P := fun w hw => (hfix w).1 (by_contra fun h' => h1 w h' hw)
    let M : V → V := fun v => if hv : v ∉ P then (if n' ⟨v, hv⟩ = ⟨v, hv⟩ then m v else n' ⟨v, hv⟩) else
      if h : ∃ hv : m v ∉ P, n' ⟨m v, hv⟩ = ⟨m v, hv⟩ then m v else v
    have hM1 : ∀ v (hv : v ∉ P), n' ⟨v, hv⟩ = ⟨v, hv⟩ → M v = m v := fun v hv h => by simp only [M, dite_eq_left hv, ite_eq_left h]
    have hM2 : ∀ v (hv : v ∉ P), n' ⟨v, hv⟩ ≠ ⟨v, hv⟩ → M v = n' ⟨v, hv⟩ := fun v hv h => by simp only [M, dite_eq_left hv, ite_eq_right h]
    have hM3 : ∀ v, v ∈ P → (∃ hv : m v ∉ P, n' ⟨m v, hv⟩ = ⟨m v, hv⟩) → M v = m v := fun v hv h => by
      simp only [M, dite_eq_right (not_not.2 hv), dite_eq_left h]
    have hM4 : ∀ v, v ∈ P → ¬(∃ hv : m v ∉ P, n' ⟨m v, hv⟩ = ⟨m v, hv⟩) → M v = v := fun v hv h => by
      simp only [M, dite_eq_right (not_not.2 hv), dite_eq_right h]
    have hM : IsMatching H M := by
      refine ⟨fun v => ?_, fun v hv => ?_⟩
      · by_cases hvP : v ∈ P
        · by_cases h4 : ∃ hv : m v ∉ P, n' ⟨m v, hv⟩ = ⟨m v, hv⟩
          · rw [hM3 v hvP h4]; obtain ⟨h5, h6⟩ := h4
            rw [hM1 _ h5 h6, hm.invol]
          · rw [hM4 v hvP h4, hM4 v hvP h4]
        · by_cases h4 : n' ⟨v, hvP⟩ = ⟨v, hvP⟩
          · rw [hM1 v hvP h4, hM3 _ (key _ h4) ⟨by rw [hm.invol]; exact hvP, by simp only [hm.invol]; exact h4⟩, hm.invol]
          · rw [hM2 v hvP h4]
            have h5 : n' (n' ⟨v, hvP⟩) ≠ n' ⟨v, hvP⟩ := fun h5 => h4 (hn'.injective h5)
            rw [hM2 _ (n' ⟨v, hvP⟩).2 h5]
            exact congrArg Subtype.val (hn'.invol ⟨v, hvP⟩)
      · by_cases hvP : v ∈ P
        · by_cases h4 : ∃ hv : m v ∉ P, n' ⟨m v, hv⟩ = ⟨m v, hv⟩
          · rw [hM3 v hvP h4] at hv ⊢; exact hm.adj v hv
          · exact absurd (hM4 v hvP h4) hv
        · by_cases h4 : n' ⟨v, hvP⟩ = ⟨v, hvP⟩
          · rw [hM1 v hvP h4]; exact hm.adj v (hmP v hvP)
          · rw [hM2 v hvP h4]; exact hn'.adj ⟨v, hvP⟩ h4
    have hMP : ∀ v ∉ P, M v ≠ v := fun v hvP => by
      by_cases h4 : n' ⟨v, hvP⟩ = ⟨v, hvP⟩
      · rw [hM1 v hvP h4]; exact hmP v hvP
      · rw [hM2 v hvP h4]; exact fun h => h4 (Subtype.ext h)
    -- the port that was matched to `w₀` is now uncovered as well
    have h4 := hr M hM hMP
    rw [← hrm] at h4
    have h5 : {v | m v = v} ⊂ {v | M v = v} := by
      refine ⟨fun v (hv : m v = v) => ?_, fun h5 => ?_⟩
      · exact hM4 v (hUP hv) fun ⟨h6, _⟩ => h6 (by rw [hv]; exact hUP hv)
      · have h6 : m w₀ ∈ P := (hfix w₀).1 h2
        have h7 : M (m w₀) = m w₀ := hM4 _ h6 fun ⟨h8, h9⟩ => h3 (by
          have h10 : (⟨m (m w₀), h8⟩ : W) = w₀ := Subtype.ext (hm.invol _)
          rwa [h10] at h9)
        have h8 : m (m w₀) = m w₀ := h5 h7
        rw [hm.invol] at h8
        exact hmP w₀ w₀.2 h8.symm
    exact absurd h4 (ncard_lt_ncard h5 (toFinite _)).ne'
  obtain ⟨S, hS⟩ := tutte_berge hm₀ hmax₀
  refine ⟨S₁, Subtype.val '' S, hS₁, Set.disjoint_left.2 (by rintro _ ⟨w, _, rfl⟩; exact w.2), ?_⟩
  have h1 : (oddComps H (P ∪ Subtype.val '' S)).ncard = (oddComps H₀ S).ncard := by
    refine ncard_oddComps_image (f := (Subtype.val : W → V)) Subtype.val_injective ?_ fun v hv => .inl (by_contra fun h => hv ⟨⟨v, h⟩, rfl⟩)
    ext w
    constructor
    · rintro (h | ⟨w', h, h2⟩)
      · exact absurd h w.2
      · exact Subtype.ext h2 ▸ h
    · exact fun h => .inr ⟨w, h, rfl⟩
  rw [h1, hS, ncard_image_of_injective _ Subtype.val_injective]; omega

end Paper10
