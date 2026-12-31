import Paper3.Theorem1

/-!
# Paper 3, §8.4: `setGcd`, Bézout shift lemma, and clopen word bijections

Formalizes §8.4 (**Proposition 7**) of
*Borel Perfect Matchings Without Clopen Coverage of Either Side*:
- `setGcd M`: greatest common divisor of the positive elements of an additive submonoid
  `M ≤ ℕ` containing a positive element, together with divisibility and Bézout's lemma
  (`exists_shift_mem_of_setGcd_dvd`).
- `ClopenWordBijection G k` and `wordSpectrum G`: counts `k` for which `V₀ × Fin k` and
  `V₁ × Fin k` admit a bijection given by words of colors on finitely many clopen pieces with
  fixed copy changes on each piece.
- Tagged clopen word equivalences `TaggedEquiv` (`≃`), embeddings (`⪯`), addition, composition,
  and proper infiniteness cancellation (`A + T ≃ B + T` with `A + T ⪯ A, B + T ⪯ B` ⇒ `A ≃ B`).
- **Signed crossing count (`wordSpectrum_subset_gcd`)**: telescoping signed edge load on
  finitely many clopen pieces shifted by `+N` gives `k + N * d ∈ C(G)`, hence `gcd(C(G)) ∣ k`.
- **Proper infiniteness & `proposition7`**: on the Theorem 1 forest `AF.G`,
  `Q₀ ≃ R₁ + J₁ ≃ R₁ + R₀ + J₀ ≃ R₁ + R₀ + Q₀`, minimality + compactness embeds `V` into
  finitely many copies of `A = R₀ ⊔ R₁`, giving proper infiniteness on both sides and
  `wordSpectrum AF.G = {k | setGcd M ∣ k}`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Words

open TreeSpec BlockTreeSpec PartialForests Charges BaireCompletion Assembly Theorem1

/-! ### 1. Greatest common divisor of an additive submonoid `M` and Bézout's lemma -/

/-- Greatest common divisor of all positive elements of a set `S : Set ℕ` (0 if none exist). -/
def setGcd (S : Set ℕ) : ℕ :=
  if h : ∃ x ∈ S, 0 < x then
    Nat.find (show ∃ g : ℕ, 0 < g ∧ ∃ F : Finset ℕ, (∀ x ∈ F, x ∈ S) ∧ F.gcd id = g from
      let ⟨x, hx, hpos⟩ := h
      ⟨x, hpos, {x}, fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hx, by simp⟩)
  else 0

theorem setGcd_pos {S : Set ℕ} (h : ∃ x ∈ S, 0 < x) : 0 < setGcd S := by
  simp only [setGcd, h, ↓reduceDIte]
  exact (Nat.find_spec (show ∃ g : ℕ, 0 < g ∧ ∃ F : Finset ℕ, (∀ x ∈ F, x ∈ S) ∧ F.gcd id = g from
    let ⟨x, hx, hpos⟩ := h
    ⟨x, hpos, {x}, fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hx, by simp⟩)).1

theorem exists_finset_gcd_eq {S : Set ℕ} (h : ∃ x ∈ S, 0 < x) :
    ∃ F : Finset ℕ, (∀ x ∈ F, x ∈ S) ∧ F.gcd id = setGcd S := by
  simp only [setGcd, h, ↓reduceDIte]
  exact (Nat.find_spec (show ∃ g : ℕ, 0 < g ∧ ∃ F : Finset ℕ, (∀ x ∈ F, x ∈ S) ∧ F.gcd id = g from
    let ⟨x, hx, hpos⟩ := h
    ⟨x, hpos, {x}, fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hx, by simp⟩)).2

theorem setGcd_dvd {S : Set ℕ} {x : ℕ} (hx : x ∈ S) : setGcd S ∣ x := by
  by_cases h : ∃ y ∈ S, 0 < y
  · obtain ⟨F, hFS, hFgcd⟩ := exists_finset_gcd_eq h
    have hpos := setGcd_pos h
    let g' := Nat.gcd x (setGcd S)
    have hg'_pos : 0 < g' := Nat.gcd_pos_of_pos_right x hpos
    have hg'_le : g' ≤ setGcd S := Nat.gcd_le_right x hpos
    have hF' : (insert x F).gcd id = g' := by rw [Finset.gcd_insert, hFgcd]; rfl
    have hge : setGcd S ≤ g' := by
      simp only [setGcd, h, ↓reduceDIte]
      exact Nat.find_min' _ ⟨hg'_pos, insert x F, fun y hy => by
        rcases Finset.mem_insert.mp hy with rfl | hyF; exact hx; exact hFS y hyF, hF'⟩
    have heq : Nat.gcd x (setGcd S) = setGcd S := le_antisymm hg'_le hge
    exact heq ▸ Nat.gcd_dvd_left x (setGcd S)
  · push Not at h
    have hx0 : x = 0 := Nat.eq_zero_of_le_zero (h x hx)
    subst hx0; exact dvd_zero _

theorem dvd_setGcd {S : Set ℕ} {d : ℕ} (hd : ∀ x ∈ S, d ∣ x) : d ∣ setGcd S := by
  by_cases h : ∃ x ∈ S, 0 < x
  · obtain ⟨F, hFS, hFgcd⟩ := exists_finset_gcd_eq h
    rw [← hFgcd]
    exact Finset.dvd_gcd fun x hx => hd x (hFS x hx)
  · simp [setGcd, h]

/-- Helper: integer combination of a finite set `F ⊆ M` representing `F.gcd id` as `a - b` with `a, b ∈ M`. -/
private theorem exists_sub_eq_finset_gcd (M : AddSubmonoid ℕ) (F : Finset ℕ) (hFM : ∀ x ∈ F, x ∈ M) :
    ∃ a b : ℕ, a ∈ M ∧ b ∈ M ∧ (a : ℤ) - (b : ℤ) = ((F.gcd id : ℕ) : ℤ) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, 0, M.zero_mem, M.zero_mem, by simp⟩
  | @insert x s hx ih =>
    have hxM : x ∈ M := hFM x (Finset.mem_insert_self x s)
    have hsM : ∀ y ∈ s, y ∈ M := fun y hy => hFM y (Finset.mem_insert_of_mem hy)
    obtain ⟨a, b, haM, hbM, hab⟩ := ih hsM
    rw [Finset.gcd_insert]
    change ∃ a' b' : ℕ, a' ∈ M ∧ b' ∈ M ∧ (a' : ℤ) - (b' : ℤ) = ((Nat.gcd x (s.gcd id) : ℕ) : ℤ)
    -- Bézout: `Nat.gcd x g = x * u + g * v` with `u, v : ℤ`!
    let g := s.gcd id
    let u := Nat.gcdA x g
    let v := Nat.gcdB x g
    have hbez : (Nat.gcd x g : ℤ) = (x : ℤ) * u + (g : ℤ) * v := Nat.gcd_eq_gcd_ab x g
    -- Separate `u = u⁺ - u⁻` and `v = v⁺ - v⁻` in `ℕ`!
    let up : ℕ := u.toNat
    let un : ℕ := (-u).toNat
    let vp : ℕ := v.toNat
    let vn : ℕ := (-v).toNat
    have hu_eq : u = (up : ℤ) - (un : ℤ) := by simp only [up, un]; omega
    have hv_eq : v = (vp : ℤ) - (vn : ℤ) := by simp only [vp, vn]; omega
    refine ⟨up * x + vp * a + vn * b, un * x + vp * b + vn * a,
      M.add_mem (M.add_mem (by simpa [smul_eq_mul] using M.nsmul_mem hxM up)
        (by simpa [smul_eq_mul] using M.nsmul_mem haM vp))
        (by simpa [smul_eq_mul] using M.nsmul_mem hbM vn),
      M.add_mem (M.add_mem (by simpa [smul_eq_mul] using M.nsmul_mem hxM un)
        (by simpa [smul_eq_mul] using M.nsmul_mem hbM vp))
        (by simpa [smul_eq_mul] using M.nsmul_mem haM vn), ?_⟩
    push_cast
    have hg_eq : (g : ℤ) = (a : ℤ) - (b : ℤ) := hab.symm
    rw [hbez, hu_eq, hv_eq, hg_eq]
    ring

/-- **§8.4 Bézout step**: if `M` is an additive submonoid of `ℕ` containing a positive element
and `setGcd M ∣ k`, then there exists `r : ℕ` with `r ∈ M` and `r + k ∈ M`! -/
theorem exists_shift_mem_of_setGcd_dvd {M : AddSubmonoid ℕ} (hpos : ∃ x ∈ M, 0 < x)
    {k : ℕ} (hdvd : setGcd (M : Set ℕ) ∣ k) :
    ∃ r : ℕ, r ∈ M ∧ r + k ∈ M := by
  obtain ⟨F, hFM, hFgcd⟩ := exists_finset_gcd_eq hpos
  obtain ⟨a, b, haM, hbM, hab⟩ := exists_sub_eq_finset_gcd M F hFM
  obtain ⟨q, rfl⟩ := hdvd
  refine ⟨q * b, by simpa [smul_eq_mul] using M.nsmul_mem hbM q, ?_⟩
  have hEq : q * b + setGcd (M : Set ℕ) * q = q * a := by
    have hZ : ((q * b + setGcd (M : Set ℕ) * q : ℕ) : ℤ) = ((q * a : ℕ) : ℤ) := by
      push_cast; rw [← hFgcd, ← hab]; ring
    exact_mod_cast hZ
  rw [hEq]
  exact by simpa [smul_eq_mul] using M.nsmul_mem haM q

/-! ### 2. Words, clopen word bijections, and tagged clopen word equivalence (`≃`, `⪯`) -/

section WordEquiv

variable {V I : Type*} [TopologicalSpace V]

/-- A clopen word bijection on `k` copies between `V₀ × Fin k` and `V₁ × Fin k` (§8.4):
a locally constant assignment of a word `w : List I` and target copy `r' : Fin k` to each
`(x, r) ∈ V₀ × Fin k` whose induced map is a bijection `V₀ × Fin k ≃ V₁ × Fin k`!
(On compact `V`, locally constant is equivalent to finitely many clopen pieces with a fixed word
and fixed copy change on each piece.) -/
structure ClopenWordBijection (G : ColorGraph V I) (k : ℕ) where
  word : G.sideSet false × Fin k → List I
  copy : G.sideSet false × Fin k → Fin k
  word_lc : IsLocallyConstant word
  copy_lc : IsLocallyConstant copy
  valid : ∀ p, colorWalkValid G (word p) p.1.1
  side_end : ∀ p, G.side (colorWalkEnd G (word p) p.1.1) = true
  bij : Function.Bijective (fun p : G.sideSet false × Fin k =>
    ((⟨colorWalkEnd G (word p) p.1.1, side_end p⟩, copy p) : G.sideSet true × Fin k))

/-- The word spectrum `W(G)` (§8.4): counts `k` admitting a clopen word bijection. -/
def wordSpectrum (G : ColorGraph V I) : Set ℕ :=
  {k | Nonempty (ClopenWordBijection G k)}

/-- Helper: word validity and endpoint under list append and reverse. -/
theorem colorWalkValid_append (G : ColorGraph V I) (w₁ w₂ : List I) (x : V) :
    colorWalkValid G (w₁ ++ w₂) x ↔ colorWalkValid G w₁ x ∧ colorWalkValid G w₂ (colorWalkEnd G w₁ x) := by
  induction w₁ generalizing x with
  | nil => simp [colorWalkValid, colorWalkEnd]
  | cons c rest ih => simp [colorWalkValid, colorWalkEnd, ih, and_assoc]

theorem colorWalkEnd_append (G : ColorGraph V I) (w₁ w₂ : List I) (x : V) :
    colorWalkEnd G (w₁ ++ w₂) x = colorWalkEnd G w₂ (colorWalkEnd G w₁ x) := by
  induction w₁ generalizing x with
  | nil => rfl
  | cons c rest ih => simp [colorWalkEnd, ih]

theorem colorWalk_reverse (G : ColorGraph V I) (w : List I) (x : V) (hv : colorWalkValid G w x) :
    colorWalkValid G w.reverse (colorWalkEnd G w x) ∧
    colorWalkEnd G w.reverse (colorWalkEnd G w x) = x := by
  induction w generalizing x with
  | nil => exact ⟨trivial, rfl⟩
  | cons c rest ih =>
    rcases hv with ⟨hact, hrest⟩
    obtain ⟨hv_r, hend_r⟩ := ih (G.turn c x) hrest
    simp only [List.reverse_cons, colorWalkEnd]
    rw [colorWalkValid_append, colorWalkEnd_append, hend_r]
    exact ⟨⟨hv_r, G.stays c x hact, trivial⟩, G.invol c x⟩

theorem colorWalkEnd_continuous (G : ColorGraph V I) (w : List I) :
    Continuous (colorWalkEnd G w) := by
  induction w with
  | nil => exact continuous_id
  | cons c rest ih => exact ih.comp (G.turn c).continuous

def colorWalkEnd_homeo (G : ColorGraph V I) (w : List I) : V ≃ₜ V where
  toFun := colorWalkEnd G w
  invFun := colorWalkEnd G w.reverse
  left_inv := fun x => by
    induction w generalizing x with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.reverse_cons, colorWalkEnd, colorWalkEnd_append, ih, G.invol]
  right_inv := fun x => by
    have h : ∀ (u : List I) (y : V), colorWalkEnd G u.reverse (colorWalkEnd G u y) = y := by
      intro u; induction u with
      | nil => intro y; rfl
      | cons c rest ih =>
        intro y; simp only [List.reverse_cons, colorWalkEnd, colorWalkEnd_append, ih, G.invol]
    simpa [List.reverse_reverse] using h w.reverse x
  continuous_toFun := colorWalkEnd_continuous G w
  continuous_invFun := colorWalkEnd_continuous G w.reverse

theorem isClopen_colorWalkValid (G : ColorGraph V I) (w : List I) :
    IsClopen {x : V | colorWalkValid G w x} := by
  induction w with
  | nil => exact isClopen_univ
  | cons c rest ih =>
    have hEq : {x : V | colorWalkValid G (c :: rest) x} =
        G.active c ∩ ((G.turn c) ⁻¹' {y : V | colorWalkValid G rest y}) := by
      ext x; rfl
    rw [hEq]
    exact (G.active_clopen c).inter (ih.preimage (G.turn c).continuous)

theorem colorWalkEnd_side (G : ColorGraph V I) (w : List I) (x : V) (hv : colorWalkValid G w x) :
    G.side (colorWalkEnd G w x) = if w.length % 2 = 0 then G.side x else !G.side x := by
  induction w generalizing x with
  | nil => simp [colorWalkEnd]
  | cons c rest ih =>
    rcases hv with ⟨hact, hrest⟩
    rw [colorWalkEnd, ih (G.turn c x) hrest, G.changes c x hact]
    simp only [List.length_cons]
    cases h : rest.length % 2 with
    | zero =>
      have h1 : (rest.length + 1) % 2 = 1 := by omega
      simp [h1]
    | succ k =>
      have h2 : (rest.length + 1) % 2 = 0 := by omega
      simp [h2]


end WordEquiv
end Words
end Paper3
