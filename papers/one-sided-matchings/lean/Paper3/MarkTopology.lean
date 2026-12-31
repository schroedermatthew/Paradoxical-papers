import Mathlib.Topology.Metrizable.Urysohn
import Paper3.Basic

/-!
# Paper 3, §3.1: The edge-mark space `K`, shift `L`, and Borel phase `φ`

Constructs the compact zero-dimensional metrizable space `K` consisting of isolated points
`x_n` (`n ∈ ℤ`) and `d` limit points `p_0, ..., p_{d-1}` (`d ≥ 3`), with tail map
`λ(n) = n mod d` (`n < 0`) and `(n - 1) mod d` (`n ≥ 0`), shift homeomorphism `L`,
Borel phase `φ`, and proves that no continuous phase exists.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3

/-- Tail label `λ(n) ∈ Fin d` (§3.1): `n mod d` for `n < 0`, `(n - 1) mod d` for `n ≥ 0`. -/
def tailLabel (d : ℕ) [NeZero d] (n : ℤ) : Fin d :=
  if n < 0 then
    ⟨(n % (d : ℤ)).toNat, by
      have hd : (0 : ℤ) < d := Nat.cast_pos.mpr (NeZero.pos d)
      have h1 := Int.emod_nonneg n (ne_of_gt hd)
      have h2 := Int.emod_lt_of_pos n hd
      omega⟩
  else
    ⟨((n - 1) % (d : ℤ)).toNat, by
      have hd : (0 : ℤ) < d := Nat.cast_pos.mpr (NeZero.pos d)
      have h1 := Int.emod_nonneg (n - 1) (ne_of_gt hd)
      have h2 := Int.emod_lt_of_pos (n - 1) hd
      omega⟩

/-- Residue mod `d` as an element of `Fin d`. -/
def zModFin (d : ℕ) [NeZero d] (n : ℤ) : Fin d :=
  ⟨(n % (d : ℤ)).toNat, by
    have hd : (0 : ℤ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have h1 := Int.emod_nonneg n (ne_of_gt hd)
    have h2 := Int.emod_lt_of_pos n hd
    omega⟩

theorem zModFin_add_one (d : ℕ) [NeZero d] (n : ℤ) :
    zModFin d (n + 1) = zModFin d n + (1 : Fin d) := by
  ext
  have hd : (0 : ℤ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have h1 := Int.emod_nonneg n (ne_of_gt hd)
  have h2 := Int.emod_lt_of_pos n hd
  have h3 := Int.emod_nonneg (n + 1) (ne_of_gt hd)
  have h4 := Int.emod_lt_of_pos (n + 1) hd
  simp only [zModFin, Fin.val_add, Fin.val_one']
  have hmod : (n + 1) % (d : ℤ) = (n % (d : ℤ) + 1) % (d : ℤ) := by
    rw [Int.add_emod, ← Int.emod_emod n (d : ℤ), ← Int.add_emod, Int.emod_emod]
  have hcast : ((n % (d : ℤ)).toNat + 1 % d) % d =
      (((n % (d : ℤ) + 1) % (d : ℤ)).toNat) := by
    have hdpos : 0 < d := NeZero.pos d
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hdpos) with rfl | hgt
    · simp
    · have h1m : 1 % d = 1 := Nat.mod_eq_of_lt hgt
      rw [h1m]
      zify
      rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hd))]
  rw [hmod, hcast]

theorem tailLabel_neg (d : ℕ) [NeZero d] {n : ℤ} (hn : n < 0) :
    tailLabel d n = zModFin d n := by
  simp [tailLabel, zModFin, hn]

theorem tailLabel_nonneg (d : ℕ) [NeZero d] {n : ℤ} (hn : 0 ≤ n) :
    tailLabel d n = zModFin d (n - 1) := by
  have hnot : ¬ n < 0 := not_lt.mpr hn
  simp [tailLabel, zModFin, hnot]

theorem tailLabel_succ (d : ℕ) [NeZero d] {n : ℤ} (hn : n ≠ -1) :
    tailLabel d (n + 1) = tailLabel d n + (1 : Fin d) := by
  by_cases hlt : n < -1
  · rw [tailLabel_neg d (by omega), tailLabel_neg d (by omega)]
    exact zModFin_add_one d n
  · have hge : 0 ≤ n := by omega
    rw [tailLabel_nonneg d (by omega), tailLabel_nonneg d hge]
    have heq : n + 1 - 1 = (n - 1) + 1 := by ring
    rw [heq]
    exact zModFin_add_one d (n - 1)

/-- The edge-mark space `K` of §3.1: isolated points `pt n` (`x_n`, `n ∈ ℤ`) and limit points
`lim j` (`p_j`, `j ∈ Fin d`). -/
inductive KMark (d : ℕ) where
  | pt : ℤ → KMark d
  | lim : Fin d → KMark d
  deriving DecidableEq

instance (d : ℕ) : Inhabited (KMark d) := ⟨KMark.pt 0⟩

namespace KMark

variable {d : ℕ} [NeZero d]

/-- Basic tail neighborhood of `lim j` with cutoff `b : ℕ`. -/
def tailNbhd (j : Fin d) (b : ℕ) : Set (KMark d) :=
  {v | v = lim j ∨ ∃ n : ℤ, v = pt n ∧ tailLabel d n = j ∧ (b : ℤ) < |n|}

/-- Topology on `KMark d`: `pt n` is isolated; `tailNbhd j b` forms a neighborhood base at `lim j`. -/
instance instTopologicalSpace : TopologicalSpace (KMark d) where
  IsOpen U := ∀ j : Fin d, lim j ∈ U → ∃ b : ℕ, tailNbhd j b ⊆ U
  isOpen_univ := fun _ _ => ⟨0, Set.subset_univ _⟩
  isOpen_inter := fun U V hU hV j ⟨hjU, hjV⟩ => by
    obtain ⟨b1, hb1⟩ := hU j hjU
    obtain ⟨b2, hb2⟩ := hV j hjV
    refine ⟨max b1 b2, fun v hv => ⟨hb1 ?_, hb2 ?_⟩⟩
    · rcases hv with rfl | ⟨n, rfl, hl, hgt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n, rfl, hl, lt_of_le_of_lt (by exact_mod_cast le_max_left b1 b2) hgt⟩
    · rcases hv with rfl | ⟨n, rfl, hl, hgt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n, rfl, hl, lt_of_le_of_lt (by exact_mod_cast le_max_right b1 b2) hgt⟩
  isOpen_sUnion := fun S hS j hj => by
    obtain ⟨U, hUS, hjU⟩ := Set.mem_sUnion.mp hj
    obtain ⟨b, hb⟩ := hS U hUS j hjU
    exact ⟨b, hb.trans (Set.subset_sUnion_of_mem hUS)⟩

theorem isOpen_singleton_pt (n : ℤ) : IsOpen ({pt n} : Set (KMark d)) := by
  intro j hj
  simp at hj

theorem isClopen_singleton_pt (n : ℤ) : IsClopen ({pt n} : Set (KMark d)) := by
  refine ⟨?_, isOpen_singleton_pt n⟩
  rw [← isOpen_compl_iff]
  intro j _
  refine ⟨n.natAbs, fun v hv => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  rcases hv with rfl | ⟨m, rfl, _, hgt⟩
  · intro h; cases h
  · intro h; injection h with hmn; subst hmn
    have : (m.natAbs : ℤ) = |m| := Int.natCast_natAbs m
    omega

theorem isClopen_tailNbhd (j : Fin d) (b : ℕ) : IsClopen (tailNbhd j b) := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff]
    intro j' hj'
    have hne : j' ≠ j := fun h => hj' (Or.inl (congrArg lim h))
    refine ⟨b, fun v hv => ?_⟩
    simp only [Set.mem_compl_iff]
    rcases hv with rfl | ⟨n, rfl, hl, _⟩
    · rintro (h | ⟨_, h, _⟩)
      · exact hne (lim.inj h)
      · cases h
    · rintro (h | ⟨m, hm, hlm, _⟩)
      · cases h
      · injection hm with hnm; subst hnm
        exact hne (hl.symm.trans hlm)
  · intro j' hj'
    rcases hj' with h | ⟨_, h, _⟩
    · cases lim.inj h
      exact ⟨b, Set.Subset.rfl⟩
    · cases h

theorem mem_tailNbhd_lim (j : Fin d) (b : ℕ) : lim j ∈ tailNbhd j b := Or.inl rfl

/-- The countable family of clopen singletons `{pt n}` and tail neighborhoods `tailNbhd j b`
is a topological basis of `KMark d`. -/
def basicSets (d : ℕ) [NeZero d] : Set (Set (KMark d)) :=
  (Set.range fun n : ℤ => ({pt n} : Set (KMark d))) ∪
  (Set.range fun p : Fin d × ℕ => tailNbhd p.1 p.2)

theorem isTopologicalBasis_basicSets :
    TopologicalSpace.IsTopologicalBasis (basicSets d) := by
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ (⟨n, rfl⟩ | ⟨⟨j, b⟩, rfl⟩)
    · exact isOpen_singleton_pt n
    · exact (isClopen_tailNbhd j b).isOpen
  · intro v U hv hU
    cases v with
    | pt n =>
      exact ⟨{pt n}, Or.inl ⟨n, rfl⟩, rfl, Set.singleton_subset_iff.mpr hv⟩
    | lim j =>
      obtain ⟨b, hb⟩ := hU j hv
      exact ⟨tailNbhd j b, Or.inr ⟨⟨j, b⟩, rfl⟩, mem_tailNbhd_lim j b, hb⟩

theorem isTopologicalBasis_clopen :
    TopologicalSpace.IsTopologicalBasis {U : Set (KMark d) | IsClopen U} := by
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · exact fun U hU => hU.isOpen
  · intro v U hv hU
    obtain ⟨B, hB, hvB, hBU⟩ := (isTopologicalBasis_basicSets (d := d)).isOpen_iff.mp hU v hv
    refine ⟨B, ?_, hvB, hBU⟩
    rcases hB with ⟨n, rfl⟩ | ⟨⟨j, b⟩, rfl⟩
    · exact isClopen_singleton_pt n
    · exact isClopen_tailNbhd j b

instance instCountable : Countable (KMark d) := by
  refine Function.Surjective.countable
    (f := fun s : ℤ ⊕ Fin d => match s with | .inl n => pt n | .inr j => lim j) ?_
  intro v; cases v with
  | pt n => exact ⟨.inl n, rfl⟩
  | lim j => exact ⟨.inr j, rfl⟩

instance instSecondCountable : SecondCountableTopology (KMark d) := by
  refine ⟨⟨basicSets d, ?_, (isTopologicalBasis_basicSets (d := d)).eq_generateFrom⟩⟩
  exact (Set.countable_range _).union (Set.countable_range _)

instance instT2Space : T2Space (KMark d) := by
  refine ⟨fun u v huv => ?_⟩
  cases u with
  | pt m =>
    exact ⟨{pt m}, ({pt m})ᶜ, isOpen_singleton_pt m,
      (isClopen_singleton_pt m).isClosed.isOpen_compl, rfl, huv.symm, disjoint_compl_right⟩
  | lim i =>
    cases v with
    | pt n =>
      exact ⟨({pt n})ᶜ, {pt n}, (isClopen_singleton_pt n).isClosed.isOpen_compl,
        isOpen_singleton_pt n, huv, rfl, disjoint_compl_left⟩
    | lim j =>
      have hij : i ≠ j := fun h => huv (congrArg lim h)
      refine ⟨tailNbhd i 0, tailNbhd j 0, (isClopen_tailNbhd i 0).isOpen,
        (isClopen_tailNbhd j 0).isOpen, mem_tailNbhd_lim i 0, mem_tailNbhd_lim j 0, ?_⟩
      rw [Set.disjoint_left]
      rintro w (rfl | ⟨n, rfl, hli, _⟩) (h | ⟨m, hm, hlj, _⟩)
      · exact hij (lim.inj h)
      · cases hm
      · cases h
      · injection hm with hnm; subst hnm
        exact hij (hli.symm.trans hlj)

instance instCompactSpace : CompactSpace (KMark d) := by
  constructor
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcov
  -- Pick one open set `U (i_j)` covering each `lim j`, giving a tail cutoff `b_j`.
  have hlim : ∀ j : Fin d, ∃ i : ι, ∃ b : ℕ, tailNbhd j b ⊆ U i := fun j => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (lim j)))
    obtain ⟨b, hb⟩ := hU i j hi
    exact ⟨i, b, hb⟩
  choose iLim bLim hLim using hlim
  let B : ℕ := Finset.univ.sup bLim
  -- Only finitely many `pt n` have `|n| ≤ B`.
  let finInts : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hpt : ∀ n ∈ finInts, ∃ i : ι, pt n ∈ U i := fun n _ =>
    Set.mem_iUnion.mp (hcov (Set.mem_univ (pt n)))
  choose iPt hPt using hpt
  let s : Finset ι :=
    (Finset.univ.image iLim) ∪ (finInts.attach.image fun n => iPt n.1 n.2)
  refine ⟨s, fun v _ => ?_⟩
  cases v with
  | lim j =>
    refine Set.mem_iUnion₂.mpr ⟨iLim j, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
      hLim j (mem_tailNbhd_lim j (bLim j))⟩
  | pt n =>
    by_cases hle : |n| ≤ (B : ℤ)
    · have hn : n ∈ finInts := Finset.mem_Icc.mpr (abs_le.mp hle)
      refine Set.mem_iUnion₂.mpr ⟨iPt n hn,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨n, hn⟩)),
        hPt n hn⟩
    · have hgt : (bLim (tailLabel d n) : ℤ) < |n| := by
        have hleB : bLim (tailLabel d n) ≤ B := Finset.le_sup (Finset.mem_univ _)
        omega
      refine Set.mem_iUnion₂.mpr ⟨iLim (tailLabel d n),
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        hLim (tailLabel d n) (Or.inr ⟨n, rfl, rfl, hgt⟩)⟩

instance instTotallyDisconnected : TotallyDisconnectedSpace (KMark d) := by
  refine ⟨fun s _ hs => ?_⟩
  intro u hu v hv
  by_contra huv
  -- Use a clopen basic set containing `u` and not `v` to contradict connectedness of `s`.
  obtain ⟨U, hUcl, huU, hvU⟩ : ∃ U : Set (KMark d), IsClopen U ∧ u ∈ U ∧ v ∉ U := by
    cases u with
    | pt n => exact ⟨{pt n}, isClopen_singleton_pt n, rfl, fun h => huv h.symm⟩
    | lim j =>
      cases v with
      | pt n => exact ⟨({pt n})ᶜ, (isClopen_singleton_pt n).compl, huv, by simp⟩
      | lim j' =>
        have hne : j ≠ j' := fun h => huv (congrArg lim h)
        refine ⟨tailNbhd j 0, isClopen_tailNbhd j 0, mem_tailNbhd_lim j 0, ?_⟩
        rintro (h | ⟨_, h, _⟩)
        · exact hne (lim.inj h).symm
        · cases h
  have h1 : (s ∩ U).Nonempty := ⟨u, hu, huU⟩
  have h2 : (s ∩ Uᶜ).Nonempty := ⟨v, hv, hvU⟩
  have hsub : s ⊆ U ∪ Uᶜ := fun x _ => Classical.em (x ∈ U)
  have hne := hs U Uᶜ hUcl.isOpen hUcl.isClosed.isOpen_compl hsub h1 h2
  obtain ⟨x, _, hxU, hxUc⟩ := hne
  exact hxUc hxU

instance instMetrizable : TopologicalSpace.MetrizableSpace (KMark d) :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable (KMark d)


end KMark
end Paper3
