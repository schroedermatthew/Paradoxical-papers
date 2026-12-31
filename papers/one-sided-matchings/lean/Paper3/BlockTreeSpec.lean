import Mathlib.Topology.Instances.ZMod
import Paper3.MarkSpace
import Paper3.TreeSpace

/-!
# Paper 3, §3.3: Block tree specifications (`BlockTreeSpec`, `kTreeSpec`, `cyclicTreeSpec`)

Given any `BlockTreeSpec d` (finite vertex types, finite visible edge data `Vis`, allowed
visible stars of degree `∈ [2, d]` extending at either end, and independent `d`-block or
deleted-`d`-block constraint on the extra mark):
- `spec.kTreeSpec : TreeSpec d` equips edges with `Vis × KMark d`.
- `spec.cyclicTreeSpec N : TreeSpec d` equips edges with `Vis × ZMod (2 * N + 1)`.
- `lemma5_general` transfers every visible-star sum constraint to all sufficiently large multiples of `d`.
- **`lemma5_finite_observations`** (§3.3): any locally constant valid load in `{0, ..., k}`
  on `FullTree spec.kTreeSpec` obeying star-only lower bounds at sources and upper bounds at
  targets transfers to a locally constant valid load in `{0, ..., k}` on
  `FullTree (spec.cyclicTreeSpec N)` obeying the same bounds, for some `N > 0` with `d ∣ N`
  (so `q = 2 * N + 1` is coprime to `d`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3

/-! ### Symmetric integer representative on `ZMod (2 * N + 1)` and tail-label congruence -/

/-- Canonical integer representative in `[-N, N]` for `t : ZMod (2 * N + 1)`. -/
def toSymInt (N : ℕ) (t : ZMod (2 * N + 1)) : ℤ :=
  if t.val ≤ N then (t.val : ℤ) else (t.val : ℤ) - (2 * N + 1 : ℤ)

theorem toSymInt_zero (N : ℕ) : toSymInt N 0 = 0 := by
  simp [toSymInt]

theorem toSymInt_bounds (N : ℕ) (t : ZMod (2 * N + 1)) :
    -(N : ℤ) ≤ toSymInt N t ∧ toSymInt N t ≤ (N : ℤ) := by
  have hlt : t.val < 2 * N + 1 := t.val_lt
  simp only [toSymInt]
  split_ifs with h <;> omega

theorem toSymInt_abs_le (N : ℕ) (t : ZMod (2 * N + 1)) : |toSymInt N t| ≤ (N : ℤ) :=
  abs_le.mpr (toSymInt_bounds N t)

theorem cast_toSymInt (N : ℕ) (t : ZMod (2 * N + 1)) :
    ((toSymInt N t : ℤ) : ZMod (2 * N + 1)) = t := by
  simp only [toSymInt]
  split_ifs
  · simp
  · push_cast
    have hq' : (2 : ZMod (2 * N + 1)) * (N : ZMod (2 * N + 1)) + 1 = 0 := by
      have hq : ((2 * N + 1 : ℕ) : ZMod (2 * N + 1)) = 0 := ZMod.natCast_self (2 * N + 1)
      push_cast at hq
      exact hq
    rw [hq', sub_zero, ZMod.natCast_zmod_val]

/-- If `z ∈ [-N - D, N + D]` with `b + D < N` and `d ∣ N`, then either `z = toSymInt N z`
or both `z` and `toSymInt N z` have absolute value `> b` and equal `tailLabel d` (§3.3). -/
theorem toSymInt_tail_agree {d : ℕ} [NeZero d] {N D b : ℕ}
    (hdvd : d ∣ N) (hN : b + D < N) {z : ℤ}
    (hz : -(N : ℤ) - (D : ℤ) ≤ z ∧ z ≤ (N : ℤ) + (D : ℤ)) :
    z = toSymInt N (z : ZMod (2 * N + 1)) ∨
    ((b : ℤ) < |z| ∧ (b : ℤ) < |toSymInt N (z : ZMod (2 * N + 1))| ∧
      tailLabel d z = tailLabel d (toSymInt N (z : ZMod (2 * N + 1)))) := by
  set q : ℕ := 2 * N + 1
  set s : ℤ := toSymInt N (z : ZMod q)
  have hs_bnd := toSymInt_bounds N (z : ZMod q)
  have hcast : (s : ZMod q) = (z : ZMod q) := cast_toSymInt N (z : ZMod q)
  have hsub0 : ((z - s : ℤ) : ZMod q) = 0 := by push_cast; rw [hcast, sub_self]
  have hqdvd : (q : ℤ) ∣ (z - s) := (ZMod.intCast_zmod_eq_zero_iff_dvd (z - s) q).mp hsub0
  obtain ⟨m, hm⟩ := hqdvd
  -- Bound `m`: since `|z - s| ≤ 2N + D < 3N + 1 < 2q`, `m ∈ {-1, 0, 1}`.
  have hm_bnd : m = -1 ∨ m = 0 ∨ m = 1 := by
    have hq_eq : (q : ℤ) = 2 * (N : ℤ) + 1 := by simp [q]
    have hle : -(2 * (N : ℤ) + (D : ℤ)) ≤ z - s ∧ z - s ≤ 2 * (N : ℤ) + (D : ℤ) := by omega
    rw [hm, hq_eq] at hle
    have h2 : (D : ℤ) < (N : ℤ) := by omega
    have hNpos : (0 : ℤ) < (N : ℤ) := by omega
    by_cases hm0 : m = 0
    · exact Or.inr (Or.inl hm0)
    · by_cases hm1 : m = 1
      · exact Or.inr (Or.inr hm1)
      · by_cases hmm1 : m = -1
        · exact Or.inl hmm1
        · exfalso
          rcases lt_or_gt_of_ne hm0 with hlt | hgt
          · have hle2 : m ≤ -2 := by omega
            nlinarith
          · have hge2 : 2 ≤ m := by omega
            nlinarith
  have hd_q1 : (d : ℤ) ∣ (q - 1 : ℤ) := by
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨2 * (t : ℤ), ?_⟩
    simp only [q, ht]; push_cast; ring
  have hzmod_eq_of_dvd : ∀ x y : ℤ, (d : ℤ) ∣ (x - y) → zModFin d x = zModFin d y := by
    intro x y hdxy
    ext
    simp only [zModFin]
    have hmod : x % (d : ℤ) = y % (d : ℤ) := by
      obtain ⟨k, hk⟩ := hdxy
      have hx : x = y + (d : ℤ) * k := by omega
      rw [hx, Int.add_mul_emod_self_left]
    rw [hmod]
  rcases hm_bnd with rfl | rfl | rfl
  · -- `z - s = -q`, i.e., `z = s - q < -N` and `s = z + q > N - D > b`.
    right
    have hz_eq : z = s - (q : ℤ) := by omega
    have hs_eq : s = z + (q : ℤ) := by omega
    have hz_neg : z < 0 := by omega
    have hs_pos : 0 < s := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_neg hz_neg]; omega
    · rw [abs_of_pos hs_pos]; omega
    · rw [tailLabel_neg d hz_neg, tailLabel_nonneg d (le_of_lt hs_pos)]
      apply hzmod_eq_of_dvd
      have : z - (s - 1) = -((q : ℤ) - 1) := by omega
      rw [this]
      exact dvd_neg.mpr hd_q1
  · -- `z = s`.
    left; omega
  · -- `z - s = q`, i.e., `z = s + q > N` and `s = z - q < -N + D < -b`.
    right
    have hz_eq : z = s + (q : ℤ) := by omega
    have hs_eq : s = z - (q : ℤ) := by omega
    have hz_pos : 0 < z := by omega
    have hs_neg : s < 0 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_pos hz_pos]; omega
    · rw [abs_of_neg hs_neg]; omega
    · rw [tailLabel_nonneg d (le_of_lt hz_pos), tailLabel_neg d hs_neg]
      apply hzmod_eq_of_dvd
      have : (z - 1) - s = (q : ℤ) - 1 := by omega
      rw [this]
      exact hd_q1

/-! ### `BlockTreeSpec d`: visible star specification with independent `d`-block edge marks -/

/-- A finite visible star specification for §3.3, §3.4, §4–§5, and §9.2:
independent `KMark d` blocks (or deleted blocks at degree `< d`) can be attached to every
visible star, and replaced by cyclic `ZMod (2 * N + 1)` blocks in Lemma 5. -/
structure BlockTreeSpec (d : ℕ) [NeZero d] where
  Col : Type
  [finCol : Fintype Col]
  [decCol : DecidableEq Col]
  VType : Type
  [finVType : Fintype VType]
  [decVType : DecidableEq VType]
  [inhVType : Inhabited VType]
  [topVType : TopologicalSpace VType]
  [discVType : DiscreteTopology VType]
  side : VType → Bool
  Vis : Type
  [finVis : Fintype Vis]
  [decVis : DecidableEq Vis]
  [inhVis : Inhabited Vis]
  [topVis : TopologicalSpace Vis]
  [discVis : DiscreteTopology Vis]
  visStar : Set (VType × (Col → Unit ⊕ (VType × Vis)))
  nonempty_visStar : visStar.Nonempty
  visStar_bipartite : ∀ s ∈ visStar, ∀ c t' v, s.2 c = Sum.inr (t', v) → side t' = !side s.1
  visStar_deg : ∀ s ∈ visStar,
    2 ≤ (Finset.univ.filter fun c => (s.2 c).isRight).card ∧
    (Finset.univ.filter fun c => (s.2 c).isRight).card ≤ d
  visStar_extend : ∀ s ∈ visStar, ∀ c t' v, s.2 c = Sum.inr (t', v) →
    ∃ s' ∈ visStar, s'.1 = t' ∧ s'.2 c = Sum.inr (s.1, v)

attribute [instance] BlockTreeSpec.finCol BlockTreeSpec.decCol BlockTreeSpec.finVType
  BlockTreeSpec.decVType BlockTreeSpec.inhVType BlockTreeSpec.topVType BlockTreeSpec.discVType
  BlockTreeSpec.finVis BlockTreeSpec.decVis BlockTreeSpec.inhVis
  BlockTreeSpec.topVis BlockTreeSpec.discVis

namespace BlockTreeSpec

variable {d : ℕ} [NeZero d] (spec : BlockTreeSpec d)

abbrev VisStar := spec.VType × (spec.Col → Unit ⊕ (spec.VType × spec.Vis))

/-- Project any `(Vis × M)`-marked star to its finite visible star. -/
def projStar {M : Type} (s : spec.VType × (spec.Col → Unit ⊕ (spec.VType × (spec.Vis × M)))) :
    spec.VisStar :=
  (s.1, fun c => match s.2 c with
    | Sum.inl () => Sum.inl ()
    | Sum.inr (t', (v, _)) => Sum.inr (t', v))

/-- Helper: assign distinct positions in `Fin d` to all active colors of a visible star,
putting a designated active color `c₀` at position `0`. -/
theorem exists_pos_inj_at (sv : spec.VisStar) (hsv : sv ∈ spec.visStar)
    (c₀ : spec.Col) (hc₀ : (sv.2 c₀).isRight = true) :
    ∃ pos : spec.Col → Fin d,
      pos c₀ = ⟨0, NeZero.pos d⟩ ∧
      ∀ c₁ c₂, (sv.2 c₁).isRight = true → (sv.2 c₂).isRight = true → c₁ ≠ c₂ → pos c₁ ≠ pos c₂ := by
  let A : Finset spec.Col := Finset.univ.filter fun c => (sv.2 c).isRight
  let B : Finset spec.Col := A.erase c₀
  have hAcard : A.card ≤ d := (spec.visStar_deg sv hsv).2
  have hc₀A : c₀ ∈ A := by simp [A, hc₀]
  have hBcard : B.card = A.card - 1 := Finset.card_erase_of_mem hc₀A
  have hApos : 0 < A.card := Finset.card_pos.mpr ⟨c₀, hc₀A⟩
  let e : B ≃ Fin B.card := B.equivFin
  let pos (c : spec.Col) : Fin d :=
    if h : c ∈ B then
      ⟨(e ⟨c, h⟩).1 + 1, by have := (e ⟨c, h⟩).2; omega⟩
    else ⟨0, NeZero.pos d⟩
  refine ⟨pos, by simp [pos, B], fun c₁ c₂ h1 h2 hne => ?_⟩
  have h1A : c₁ ∈ A := by simp [A, h1]
  have h2A : c₂ ∈ A := by simp [A, h2]
  by_cases h1c : c₁ = c₀
  · subst h1c
    have h2B : c₂ ∈ B := Finset.mem_erase.mpr ⟨hne.symm, h2A⟩
    have h1nB : c₁ ∉ B := Finset.notMem_erase c₁ A
    simp only [pos, h1nB, ↓reduceDIte, h2B]
    intro heq
    have := congrArg Fin.val heq
    simp at this
  · have h1B : c₁ ∈ B := Finset.mem_erase.mpr ⟨h1c, h1A⟩
    by_cases h2c : c₂ = c₀
    · subst h2c
      have h2nB : c₂ ∉ B := Finset.notMem_erase c₂ A
      simp only [pos, h1B, h2nB, ↓reduceDIte]
      intro heq
      have := congrArg Fin.val heq
      simp at this
    · have h2B : c₂ ∈ B := Finset.mem_erase.mpr ⟨h2c, h2A⟩
      simp only [pos, h1B, h2B, ↓reduceDIte]
      intro heq
      have hval : (e ⟨c₁, h1B⟩).1 = (e ⟨c₂, h2B⟩).1 := by
        have := congrArg Fin.val heq; simp at this; omega
      have hsub := e.injective (Fin.ext hval)
      exact hne (congrArg Subtype.val hsub)

/-- Attach `KMark d` block entries `(shift^[pos c]) v` to a visible star `sv`. -/
def mkKStar (sv : spec.VisStar) (pos : spec.Col → Fin d) (v : KMark d) :
    spec.VType × (spec.Col → Unit ⊕ (spec.VType × (spec.Vis × KMark d))) :=
  (sv.1, fun c => match sv.2 c with
    | Sum.inl () => Sum.inl ()
    | Sum.inr (t', vis) => Sum.inr (t', (vis, (KMark.shift (d := d))^[pos c] v)))

/-- Allowed stars in the `(K, L)` tree space: visible star in `spec.visStar` plus an independent
`d`-block (or deleted `d`-block) from `(KMark d, KMark.shift)`. -/
def kAllowedStar : Set (spec.VType × (spec.Col → Unit ⊕ (spec.VType × (spec.Vis × KMark d)))) :=
  {s | spec.projStar s ∈ spec.visStar ∧
    ∃ (v : KMark d) (pos : spec.Col → Fin d),
      (∀ c₁ c₂, (s.2 c₁).isRight = true → (s.2 c₂).isRight = true → c₁ ≠ c₂ → pos c₁ ≠ pos c₂) ∧
      ∀ c t' vis m, s.2 c = Sum.inr (t', (vis, m)) → m = (KMark.shift (d := d))^[pos c] v}

/-- `TreeSpec d` with edge marks `Vis × KMark d` (§3.2–§3.3). -/
@[reducible] def kTreeSpec : TreeSpec d where
  Col := spec.Col
  VType := spec.VType
  side := spec.side
  E := spec.Vis × KMark d
  inhE := ⟨(default, KMark.pt 0)⟩
  allowedStar := spec.kAllowedStar
  isClosed_allowedStar := by
    let goodPair := {p : spec.VisStar × (spec.Col → Fin d) //
      p.1 ∈ spec.visStar ∧
      ∀ c₁ c₂, (p.1.2 c₁).isRight = true → (p.1.2 c₂).isRight = true → c₁ ≠ c₂ → p.2 c₁ ≠ p.2 c₂}
    have hEq : spec.kAllowedStar = ⋃ p : goodPair, Set.range (spec.mkKStar p.1.1 p.1.2) := by
      ext s
      simp only [kAllowedStar, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range]
      constructor
      · rintro ⟨hsv, v, pos, hinj, hmark⟩
        have hinj' : ∀ c₁ c₂, ((spec.projStar s).2 c₁).isRight = true →
            ((spec.projStar s).2 c₂).isRight = true → c₁ ≠ c₂ → pos c₁ ≠ pos c₂ := by
          intro c₁ c₂ h1 h2 hne
          apply hinj c₁ c₂ _ _ hne
          · simp only [projStar] at h1; cases hs1 : s.2 c₁ <;> simp [hs1] at h1 ⊢
          · simp only [projStar] at h2; cases hs2 : s.2 c₂ <;> simp [hs2] at h2 ⊢
        refine ⟨⟨(spec.projStar s, pos), hsv, hinj'⟩, v, ?_⟩
        refine Prod.ext rfl (funext fun c => ?_)
        simp only [mkKStar, projStar]
        cases hsc : s.2 c with
        | inl u => cases u; rfl
        | inr p =>
          obtain ⟨t', vis, m⟩ := p
          simp [hmark c t' vis m hsc]
      · rintro ⟨⟨⟨sv, pos⟩, hsv, hinj⟩, v, rfl⟩
        have hproj : spec.projStar (spec.mkKStar sv pos v) = sv := by
          refine Prod.ext rfl (funext fun c => ?_)
          simp only [projStar, mkKStar]
          cases sv.2 c with
          | inl u => cases u; rfl
          | inr p => rfl
        refine ⟨hproj.symm ▸ hsv, v, pos, ?_, ?_⟩
        · intro c₁ c₂ h1 h2 hne
          apply hinj c₁ c₂ _ _ hne
          · simp only [mkKStar] at h1; cases h : sv.2 c₁ <;> simp [h] at h1 ⊢
          · simp only [mkKStar] at h2; cases h : sv.2 c₂ <;> simp [h] at h2 ⊢
        · intro c t' vis m hm
          simp only [mkKStar] at hm
          cases h : sv.2 c with
          | inl u => rw [h] at hm; cases hm
          | inr p =>
            rw [h] at hm
            simp only [Sum.inr.injEq, Prod.mk.injEq] at hm
            exact hm.2.2.symm
    rw [hEq]
    refine isClosed_iUnion_of_finite fun p => ?_
    have hcont : Continuous (spec.mkKStar p.1.1 p.1.2) := by
      refine continuous_const.prodMk (continuous_pi fun c => ?_)
      cases h : p.1.1.2 c with
      | inl u => exact continuous_const
      | inr q =>
        exact continuous_inr.comp (continuous_const.prodMk
          (continuous_const.prodMk ((KMark.shift (d := d)).continuous.iterate _)))
    exact (isCompact_range hcont).isClosed
  nonempty_allowedStar := by
    obtain ⟨sv, hsv⟩ := spec.nonempty_visStar
    have hdeg := (spec.visStar_deg sv hsv).1
    have hne : (Finset.univ.filter fun c => (sv.2 c).isRight).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨c₀, hc₀⟩ := hne
    obtain ⟨pos, _, hinj⟩ := spec.exists_pos_inj_at sv hsv c₀ (by simpa using hc₀)
    refine ⟨spec.mkKStar sv pos (KMark.pt 0), ?_, KMark.pt 0, pos, ?_, ?_⟩
    · have hproj : spec.projStar (spec.mkKStar sv pos (KMark.pt 0)) = sv := by
        refine Prod.ext rfl (funext fun c => ?_)
        simp only [projStar, mkKStar]; cases sv.2 c with | inl u => cases u; rfl | inr _ => rfl
      rwa [hproj]
    · intro c₁ c₂ h1 h2 hne'
      apply hinj c₁ c₂ _ _ hne'
      · simp only [mkKStar] at h1; cases h : sv.2 c₁ <;> simp [h] at h1 ⊢
      · simp only [mkKStar] at h2; cases h : sv.2 c₂ <;> simp [h] at h2 ⊢
    · intro c t' vis m hm
      simp only [mkKStar] at hm
      cases h : sv.2 c with
      | inl u => rw [h] at hm; cases hm
      | inr p => rw [h] at hm; simp only [Sum.inr.injEq, Prod.mk.injEq] at hm; exact hm.2.2.symm
  star_bipartite := fun s hs c t' e hsc => by
    have hproj : (spec.projStar s).2 c = Sum.inr (t', e.1) := by simp [projStar, hsc]
    exact spec.visStar_bipartite _ hs.1 c t' e.1 hproj
  star_deg := fun s hs => by
    have hEq : (Finset.univ.filter fun c : spec.Col => (s.2 c).isRight) =
        (Finset.univ.filter fun c : spec.Col => ((spec.projStar s).2 c).isRight) := by
      refine Finset.filter_congr fun c _ => ?_
      simp only [projStar]; cases s.2 c <;> simp
    rw [hEq]
    exact spec.visStar_deg _ hs.1
  star_extend := fun s hs c t' e hsc => by
    have hproj : (spec.projStar s).2 c = Sum.inr (t', e.1) := by simp [projStar, hsc]
    obtain ⟨sv', hsv', hvt', hsc'⟩ := spec.visStar_extend _ hs.1 c t' e.1 hproj
    have hc'_act : (sv'.2 c).isRight = true := by simp [hsc']
    obtain ⟨pos, hpos0, hinj⟩ := spec.exists_pos_inj_at sv' hsv' c hc'_act
    refine ⟨spec.mkKStar sv' pos e.2, ⟨?_, e.2, pos, ?_, ?_⟩, hvt', ?_⟩
    · have hp : spec.projStar (spec.mkKStar sv' pos e.2) = sv' := by
        refine Prod.ext rfl (funext fun c' => ?_)
        simp only [projStar, mkKStar]; cases sv'.2 c' with | inl u => cases u; rfl | inr _ => rfl
      rwa [hp]
    · intro c₁ c₂ h1 h2 hne
      apply hinj c₁ c₂ _ _ hne
      · simp only [mkKStar] at h1; cases h : sv'.2 c₁ <;> simp [h] at h1 ⊢
      · simp only [mkKStar] at h2; cases h : sv'.2 c₂ <;> simp [h] at h2 ⊢
    · intro c' t'' vis m hm
      simp only [mkKStar] at hm
      cases h : sv'.2 c' with
      | inl u => rw [h] at hm; cases hm
      | inr p => rw [h] at hm; simp only [Sum.inr.injEq, Prod.mk.injEq] at hm; exact hm.2.2.symm
    · simp [mkKStar, projStar, hsc', hpos0]

/-- Attach cyclic `ZMod (2 * N + 1)` block entries `base + pos c` to a visible star `sv`. -/
def mkCycStar (N : ℕ) (sv : spec.VisStar) (pos : spec.Col → Fin d) (base : ZMod (2 * N + 1)) :
    spec.VType × (spec.Col → Unit ⊕ (spec.VType × (spec.Vis × ZMod (2 * N + 1)))) :=
  (sv.1, fun c => match sv.2 c with
    | Sum.inl () => Sum.inl ()
    | Sum.inr (t', vis) => Sum.inr (t', (vis, base + ((pos c).1 : ZMod (2 * N + 1)))))

/-- Allowed stars in the cyclic `ZMod (2 * N + 1)` tree space (§3.3). -/
def cycAllowedStar (N : ℕ) :
    Set (spec.VType × (spec.Col → Unit ⊕ (spec.VType × (spec.Vis × ZMod (2 * N + 1))))) :=
  {s | spec.projStar s ∈ spec.visStar ∧
    ∃ (base : ZMod (2 * N + 1)) (pos : spec.Col → Fin d),
      (∀ c₁ c₂, (s.2 c₁).isRight = true → (s.2 c₂).isRight = true → c₁ ≠ c₂ → pos c₁ ≠ pos c₂) ∧
      ∀ c t' vis m, s.2 c = Sum.inr (t', (vis, m)) → m = base + ((pos c).1 : ZMod (2 * N + 1))}

/-- `TreeSpec d` with edge marks `Vis × ZMod (2 * N + 1)` (§3.3). -/
@[reducible] def cyclicTreeSpec (N : ℕ) : TreeSpec d where
  Col := spec.Col
  VType := spec.VType
  side := spec.side
  E := spec.Vis × ZMod (2 * N + 1)
  inhE := ⟨(default, 0)⟩
  allowedStar := spec.cycAllowedStar N
  isClosed_allowedStar := isClosed_discrete _
  nonempty_allowedStar := by
    obtain ⟨sv, hsv⟩ := spec.nonempty_visStar
    have hdeg := (spec.visStar_deg sv hsv).1
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun c => (sv.2 c).isRight).card)
    obtain ⟨pos, _, hinj⟩ := spec.exists_pos_inj_at sv hsv c₀ (by simpa using hc₀)
    refine ⟨spec.mkCycStar N sv pos 0, ?_, 0, pos, ?_, ?_⟩
    · have hproj : spec.projStar (spec.mkCycStar N sv pos 0) = sv := by
        refine Prod.ext rfl (funext fun c => ?_)
        simp only [projStar, mkCycStar]; cases sv.2 c with | inl u => cases u; rfl | inr _ => rfl
      rwa [hproj]
    · intro c₁ c₂ h1 h2 hne
      apply hinj c₁ c₂ _ _ hne
      · simp only [mkCycStar] at h1; cases h : sv.2 c₁ <;> simp [h] at h1 ⊢
      · simp only [mkCycStar] at h2; cases h : sv.2 c₂ <;> simp [h] at h2 ⊢
    · intro c t' vis m hm
      simp only [mkCycStar] at hm
      cases h : sv.2 c with
      | inl u => rw [h] at hm; cases hm
      | inr p => rw [h] at hm; simp only [Sum.inr.injEq, Prod.mk.injEq] at hm; exact hm.2.2.symm
  star_bipartite := fun s hs c t' e hsc => by
    have hproj : (spec.projStar s).2 c = Sum.inr (t', e.1) := by simp [projStar, hsc]
    exact spec.visStar_bipartite _ hs.1 c t' e.1 hproj
  star_deg := fun s hs => by
    have hEq : (Finset.univ.filter fun c : spec.Col => (s.2 c).isRight) =
        (Finset.univ.filter fun c : spec.Col => ((spec.projStar s).2 c).isRight) := by
      refine Finset.filter_congr fun c _ => ?_
      simp only [projStar]; cases s.2 c <;> simp
    rw [hEq]
    exact spec.visStar_deg _ hs.1
  star_extend := fun s hs c t' e hsc => by
    have hproj : (spec.projStar s).2 c = Sum.inr (t', e.1) := by simp [projStar, hsc]
    obtain ⟨sv', hsv', hvt', hsc'⟩ := spec.visStar_extend _ hs.1 c t' e.1 hproj
    have hc'_act : (sv'.2 c).isRight = true := by simp [hsc']
    obtain ⟨pos, hpos0, hinj⟩ := spec.exists_pos_inj_at sv' hsv' c hc'_act
    refine ⟨spec.mkCycStar N sv' pos e.2, ⟨?_, e.2, pos, ?_, ?_⟩, hvt', ?_⟩
    · have hp : spec.projStar (spec.mkCycStar N sv' pos e.2) = sv' := by
        refine Prod.ext rfl (funext fun c' => ?_)
        simp only [projStar, mkCycStar]; cases sv'.2 c' with | inl u => cases u; rfl | inr _ => rfl
      rwa [hp]
    · intro c₁ c₂ h1 h2 hne
      apply hinj c₁ c₂ _ _ hne
      · simp only [mkCycStar] at h1; cases h : sv'.2 c₁ <;> simp [h] at h1 ⊢
      · simp only [mkCycStar] at h2; cases h : sv'.2 c₂ <;> simp [h] at h2 ⊢
    · intro c' t'' vis m hm
      simp only [mkCycStar] at hm
      cases h : sv'.2 c' with
      | inl u => rw [h] at hm; cases hm
      | inr p => rw [h] at hm; simp only [Sum.inr.injEq, Prod.mk.injEq] at hm; exact hm.2.2.symm
    · simp [mkCycStar, projStar, hsc', hpos0]


end BlockTreeSpec
end Paper3
