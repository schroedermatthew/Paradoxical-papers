import Paper11.StarMeasure
import Paper11.ThreeZones

/-!
# Paper 11: the null part (Section 13.3)

The trees with infinite marks, the copies of their terminals, and the points of `S` over the two lines and over the last point form a closed set. It lies in clopen sets of arbitrarily
small mass, by Proposition 7 and by the measure of Lemma 6.
-/

namespace Paper11

open Set Function MeasureTheory Paper3 PartialForests BlockTreeSpec Charges Topology Filter

/-- **The lines and the last point have mass zero** in the measure of Lemma 6: they lie in clopen sets of arbitrarily small mass. -/
theorem Weights.exists_small_ends (w : Weights) {ε : ℝ} (hε : 0 < ε) : ∃ W : Set D, IsClopen W ∧ (∀ v, D.part v ≠ 0 → v ∈ W) ∧ ((w.ν W : ℚ) : ℝ) < ε := by
  classical
  have h1 := (w.hasSum_ν isClopen_univ).tendsto_sum_nat
  obtain ⟨N, hN⟩ := (h1.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  -- the first cycles
  let F : Set D := {v | ∃ n < N, ∃ j, v = D.cyc n j}
  have hF : F = ⋃ n ∈ Finset.range N, ⋃ j : ZMod (2 * (n + 2)), {D.cyc n j} := by
    ext v
    simp only [F, mem_ofPred_eq, mem_iUnion, Finset.mem_range, mem_singleton_iff, exists_prop]
  have hfin : ∀ n, Finite (ZMod (2 * (n + 2))) := fun n => @Finite.of_fintype _ (ZMod.fintype _)
  have hFc : IsClopen F := by
    rw [hF]
    refine (Finset.range N).finite_toSet.isClopen_biUnion fun n _ => ?_
    exact isClopen_iUnion_of_finite fun j => ⟨isClosed_singleton, D.isOpen_cyc n j⟩
  have hcnt : ∀ n, D.cnt n F = if n < N then D.cnt n univ else 0 := fun n => by
    by_cases hn : n < N
    · rw [ite_eq_left hn]
      change Set.ncard _ = Set.ncard _
      congr 1
      ext j
      exact ⟨fun _ => mem_univ _, fun _ => ⟨n, hn, j, rfl⟩⟩
    · rw [ite_eq_right hn]
      change Set.ncard _ = 0
      rw [show {j | D.cyc n j ∈ F} = ∅ from eq_empty_of_forall_notMem fun j => ?_, Set.ncard_empty]
      rintro ⟨n', hn', j', h⟩
      cases h; exact hn hn'
  have hνF : w.ν F = ∑ n ∈ Finset.range N, w.m n * D.cnt n univ := by
    refine w.ν_eq hFc ?_
    have h2 : HasSum (fun n => (w.m n : ℝ) * D.cnt n F) (∑ n ∈ Finset.range N, (w.m n : ℝ) * D.cnt n F) := hasSum_sum_of_ne_finset_zero fun n hn => by
      rw [hcnt, ite_eq_right fun h => hn (Finset.mem_range.2 h), Nat.cast_zero, mul_zero]
    convert h2 using 1
    push_cast
    exact Finset.sum_congr rfl fun n hn => by rw [hcnt, ite_eq_left (Finset.mem_range.1 hn)]
  refine ⟨Fᶜ, hFc.compl, fun v hv h => ?_, ?_⟩
  · obtain ⟨n, -, j, rfl⟩ := h
    exact hv rfl
  · rw [w.ν.compl hFc, hνF]
    push_cast
    linarith

namespace Frame

variable {p : Par} (S : Frame p)

/-- A set is negligible when it lies in clopen sets of arbitrarily small mass. -/
def Negl (A : Set S.Y) : Prop := ∀ ε : ℝ, 0 < ε → ∃ U, IsClopen U ∧ A ⊆ U ∧ (((S.κ U).1 : S.B.K) : ℝ) < ε

variable {S}

theorem Negl.mono {A A' : Set S.Y} (h : S.Negl A') (hA : A ⊆ A') : S.Negl A := fun ε hε => by
  obtain ⟨U, h1, h2, h3⟩ := h ε hε
  exact ⟨U, h1, hA.trans h2, h3⟩

theorem Negl.union {A A' : Set S.Y} (h : S.Negl A) (h' : S.Negl A') : S.Negl (A ∪ A') := fun ε hε => by
  obtain ⟨U, h1, h2, h3⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨U', h1', h2', h3'⟩ := h' (ε / 2) (half_pos hε)
  refine ⟨U ∪ U', h1.union h1', union_subset_union h2 h2', ?_⟩
  have h4 : (S.κ (U ∪ U')).1 ≤ (S.κ U).1 + (S.κ U').1 := by
    have h5 := S.κ.union h1 (h1'.diff h1) disjoint_sdiff_right
    rw [union_sdiff_self] at h5
    rw [h5]
    exact add_le_add le_rfl (S.fillsOn.mass_mono (subset_univ _) (h1'.diff h1) h1' sdiff_subset)
  have h5 : (((S.κ (U ∪ U')).1 : S.B.K) : ℝ) ≤ (((S.κ U).1 : S.B.K) : ℝ) + (((S.κ U').1 : S.B.K) : ℝ) := by exact_mod_cast h4
  linarith

variable (S)

/-- The trees with infinite marks lie in clopen sets of small mass. -/
theorem exists_small_zset (p : Par) (i : Bool) {ε : ℝ} (hε : 0 < ε) : ∃ U : Set (p.kind i).H, IsClopen U ∧ Kind.zset ⊆ U ∧ ((p.treeMass i U : ℚ) : ℝ) < ε := by
  obtain ⟨U, hU, hzU, h1⟩ := exists_clopen_near (p.nu i) (Kind.isClosed_zset (K := p.kind i)) (ENNReal.ofReal_pos.2 hε).ne'
  refine ⟨U, hU, hzU, ?_⟩
  have h2 : p.nu i U < ENNReal.ofReal ε := by
    have h3 : p.nu i U = p.nu i (U \ Kind.zset) := by
      rw [measure_sdiff_null]
      exact Par.proposition7_one.2.2.1
    rw [h3]; exact h1
  rw [Par.nu_eq hU] at h2
  exact (ENNReal.ofReal_lt_ofReal_iff hε).1 h2

theorem negl_old (i : Bool) : S.Negl (S.old i '' {q | q.1 ∈ Kind.zset}) := fun ε hε => by
  obtain ⟨U, hU, hzU, h1⟩ := exists_small_zset p i hε
  refine ⟨S.old i '' (U ×ˢ univ), (S.emb_old i).isClopen_image (hU.prod isClopen_univ), image_mono fun q hq => ⟨hzU hq, mem_univ _⟩, ?_⟩
  rw [κ_old]
  change ((massProd (p.treeMass i) S.B.ν (U ×ˢ univ) : S.B.K) : ℝ) < ε
  rw [massProd_rect _ _ hU, S.B.ν_univ, mul_one, eq_ratCast]
  push_cast; exact h1

theorem negl_xx (i s : Bool) : S.Negl (S.xx i s '' {z | z.1.1 ∈ Kind.zset}) := fun ε hε => by
  obtain ⟨U, hU, hzU, h1⟩ := exists_small_zset p i hε
  let W : Set (p.Th i × S.B.P) := {z | z.1.1 ∈ U}
  have hW : IsClopen W := hU.preimage (continuous_subtypeVal.comp continuous_fst)
  refine ⟨S.xx i s '' W, (S.emb_xx i s).isClopen_image hW, image_mono fun q hq => hzU hq, ?_⟩
  rw [κ_xx]
  have h2 : (S.oldPair i (S.incl i '' W)).1 ≤ (S.oldPair i (U ×ˢ univ)).1 :=
    (S.fillsOn_oldPair i).mass_mono (subset_univ _) ((S.emb_incl i).isClopen_image hW) (hU.prod isClopen_univ) (by rintro _ ⟨z, hz, rfl⟩; exact ⟨hz, mem_univ _⟩)
  have h3 : (S.oldPair i (U ×ˢ univ)).1 = ((p.treeMass i U : ℚ) : S.B.K) := by
    change massProd (p.treeMass i) S.B.ν (U ×ˢ univ) = _
    rw [massProd_rect _ _ hU, S.B.ν_univ, mul_one, eq_ratCast]
  have h4 : (((S.oldPair i (S.incl i '' W)).1 : S.B.K) : ℝ) ≤ ((p.treeMass i U : ℚ) : ℝ) := by
    have h5 := h2
    rw [h3] at h5
    have h6 : (((S.oldPair i (S.incl i '' W)).1 : S.B.K) : ℝ) ≤ (((p.treeMass i U : ℚ) : S.B.K) : ℝ) := h5
    refine h6.trans (le_of_eq ?_)
    push_cast; rfl
  exact lt_of_le_of_lt h4 h1

theorem negl_ss (s : Bool) : S.Negl (S.ss s '' {u | D.part u.1.1 ≠ 0}) := fun ε hε => by
  have hd : (0 : ℝ) < p.d := by have h := p.three_le; exact_mod_cast (by omega : 0 < p.d)
  obtain ⟨W, hW, hpW, h1⟩ := p.weights.exists_small_ends (div_pos hε hd)
  have hWc : IsClopen ((W ×ˢ univ) ×ˢ univ : Set (SSpace S.B (p.Qu false))) := (hW.prod isClopen_univ).prod isClopen_univ
  refine ⟨S.ss s '' ((W ×ˢ univ) ×ˢ univ), (S.emb_ss s).isClopen_image hWc, image_mono fun u hu => ⟨⟨hpW _ hu, mem_univ _⟩, mem_univ _⟩, ?_⟩
  rw [κ_ss]
  change ((SSpace.mass S.B p.weights (quMass p false) ((W ×ˢ univ) ×ˢ univ) : S.B.K) : ℝ) < ε
  have h2 : quMass p false univ = p.d := by
    change p.baseCharge false (Subtype.val '' univ) = _
    rw [image_univ, Subtype.range_coe]; exact Par.baseCharge_terminals
  rw [SSpace.mass, massProd_rect _ _ (hW.prod isClopen_univ), S.B.ν_univ, mul_one, SSpace.base, mulCharge_rect _ _ hW, h2, eq_ratCast]
  push_cast
  exact (lt_div_iff₀ hd).1 h1

/-! ### The good zone -/

/-- **The good zone** (Section 13.3): the trees with finite marks, the copies of their terminals, the points of `S` over the cycles, and the layers. -/
def goodZone : Zone S := ⟨(S.zone 0).old, (S.zone 0).ss, univ, (S.zone 0).step⟩

/-- **The bad part**: the trees with infinite marks, the copies of their terminals, and the points of `S` over the lines and the last point. -/
def bad : Set S.Y := (S.goodZone.set)ᶜ

theorem mem_bad_old {i : Bool} {q : (p.kind i).H × S.B.P} : S.old i q ∈ S.bad ↔ q.1 ∈ Kind.zset := by
  change ¬ (markZone q.1 = 0) ↔ _
  rw [markZone_zero, not_not]

theorem mem_bad_xx {i s : Bool} {z : p.Th i × S.B.P} : S.xx i s z ∈ S.bad ↔ z.1.1 ∈ Kind.zset := by
  change ¬ (markZone z.1.1 = 0) ↔ _
  rw [markZone_zero, not_not]

theorem mem_bad_ss {s : Bool} {u : SSpace S.B (p.Qu false)} : S.ss s u ∈ S.bad ↔ D.part u.1.1 ≠ 0 := Iff.rfl

theorem notMem_bad_kk {s : Bool} {x : Fin (S.L + 1) × S.B.P} : S.kk s x ∉ S.bad := fun h => h (show x ∈ (univ : Set (Fin (S.L + 1) × S.B.P)) from mem_univ x)

/-- The points of the cycles form an open set. -/
theorem isOpen_cycles : IsOpen {v : D | D.part v = 0} := by
  have h1 : {v : D | D.part v = 0} = ⋃ n, ⋃ j : ZMod (2 * (n + 2)), {D.cyc n j} := by
    ext v
    simp only [mem_ofPred_eq, mem_iUnion, mem_singleton_iff]
    constructor
    · intro h
      rcases v with ⟨n, j⟩ | ⟨e, j⟩ | _
      · exact ⟨n, j, rfl⟩
      · exact absurd h (by change ¬ ((1 : Fin 3) = 0); decide)
      · exact absurd h (by change ¬ ((2 : Fin 3) = 0); decide)
    · rintro ⟨n, j, rfl⟩; rfl
  rw [h1]
  exact isOpen_iUnion fun n => isOpen_iUnion fun j => D.isOpen_cyc n j

/-- The bad part is closed. -/
theorem isClosed_bad : IsClosed S.bad := isClosed_sigma_iff.2 fun
  | .old i => (congrArg IsClosed (Set.ext fun q => S.mem_bad_old (i := i) (q := q))).mpr (Kind.isClosed_zset.preimage continuous_fst)
  | .xx i s => (congrArg IsClosed (Set.ext fun z => S.mem_bad_xx (i := i) (s := s) (z := z))).mpr (Kind.isClosed_zset.preimage (continuous_subtypeVal.comp continuous_fst))
  | .ss s => by
    have h1 : IsClosed {u : SSpace S.B (p.Qu false) | D.part u.1.1 = 0}ᶜ := (isOpen_cycles.preimage (continuous_fst.comp continuous_fst)).isClosed_compl
    exact h1
  | .kk s => (congrArg IsClosed (eq_empty_of_forall_notMem fun x hx => S.notMem_bad_kk (s := s) (x := x) hx)).mpr isClosed_empty

/-- **The bad part is negligible.** -/
theorem negl_bad : S.Negl S.bad := by
  have h1 : S.bad ⊆ ((S.old false '' {q | q.1 ∈ Kind.zset} ∪ S.old true '' {q | q.1 ∈ Kind.zset}) ∪
      ((S.xx false false '' {z | z.1.1 ∈ Kind.zset} ∪ S.xx false true '' {z | z.1.1 ∈ Kind.zset}) ∪
        (S.xx true false '' {z | z.1.1 ∈ Kind.zset} ∪ S.xx true true '' {z | z.1.1 ∈ Kind.zset}))) ∪
          (S.ss false '' {u | D.part u.1.1 ≠ 0} ∪ S.ss true '' {u | D.part u.1.1 ≠ 0}) := fun y hy => by
    rcases S.cases_Y y with ⟨i, q, rfl⟩ | ⟨i, s, z, rfl⟩ | ⟨s, u, rfl⟩ | ⟨s, x, rfl⟩
    · have h2 := S.mem_bad_old.1 hy
      cases i
      · exact Or.inl (Or.inl (Or.inl ⟨q, h2, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨q, h2, rfl⟩))
    · have h2 := S.mem_bad_xx.1 hy
      cases i <;> cases s
      · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨z, h2, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨z, h2, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨z, h2, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨z, h2, rfl⟩)))
    · cases s
      · exact Or.inr (Or.inl ⟨u, hy, rfl⟩)
      · exact Or.inr (Or.inr ⟨u, hy, rfl⟩)
    · exact absurd hy S.notMem_bad_kk
  exact (((S.negl_old false).union (S.negl_old true)).union (((S.negl_xx false false).union (S.negl_xx false true)).union ((S.negl_xx true false).union (S.negl_xx true true)))).union
    ((S.negl_ss false).union (S.negl_ss true)) |>.mono h1

end Frame

end Paper11
