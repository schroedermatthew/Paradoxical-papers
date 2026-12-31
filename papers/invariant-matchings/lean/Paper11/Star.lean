import Paper11.LemmaFourteen
import Paper11.StageThree
import Paper11.StarFrame
import Paper11.Thick

/-!
# Paper 11: the choices of Section 9

We collect the forest `Y'` with its extra layers, the two partitions of the layers, the closed nowhere dense set `F` in the first extra layer, and the new coordinate `Z`.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges

/-- **The choices of Sections 9.2 and 9.3.** Here `d = q n`. The layer of the arm `j` is `lay j`, the function `idx b` gives the index of a point of the extra layers in the
partition for the sign `b`, and `ω₀` is the point `ϖ_*`. -/
structure Star (p : Par) (n q : ℕ) where
  hd : p.d = q * n
  hq : 1 < q
  hn : 0 < n
  S : Frame p
  J : S.Join
  ε : S.B.K
  ε_pos : 0 < ε
  lay : Fin p.d → Fin (S.L + 1)
  num : Fin (S.L + 1) → Fin p.d
  num_lay : ∀ j, num (lay j) = j
  lay_num : ∀ l, l ≠ 0 → lay (num l) = l
  lay_ne : ∀ j, lay j ≠ 0
  idx : Bool → Fin (S.L + 1) × S.B.P → Fin p.d
  idx_lc : ∀ b, IsLocallyConstant (idx b)
  idx_grp : ∀ b j x, grp n (idx b (lay j, x)) = grp n j
  idx_mass : ∀ b j, S.kkPair {x | x.1 ≠ 0 ∧ idx b x = j} = ((bracket p.d : S.B.K) + (coef n j : S.B.K) * (sgn S.B.K b * ε), -(p.d : ℚ) • p.one)
  pal_lay : ∀ j x i, S.pal (S.pc (lay j, x)) i ≠ Fin.castSucc j
  pal_idx : ∀ b j x i, S.pal (S.pc (lay j, x)) i ≠ Fin.castSucc (idx b (lay j, x))
  F : Set S.B.P
  F_closed : IsClosed F
  F_thin : ∀ U : Set S.B.P, IsOpen U → U.Nonempty → ∃ V ⊆ U, IsClopen V ∧ V.Nonempty ∧ Disjoint V F
  F_idx : ∀ b, ∀ x ∈ F, idx b (lay 0, x) = 0
  δ : ℝ
  δ_pos : 0 < δ
  F_mass : ∀ U, IsClopen U → F ⊆ U → δ ≤ S.B.ν U
  N : NewCoord S.B.K p.Fam F ε
  ω₀ : Cube

/-- The values on the extra layers are the sums over the layers. -/
theorem Frame.kkPair_sections {p : Par} (S : Frame p) (W : Set (Fin (S.L + 1) × S.B.P)) : S.kkPair W = ∑ l, S.layerPair {x | (l, x) ∈ W} := rfl

/-- **The choices exist** for every divisor `q > 1` of the degree. -/
theorem exists_star (p : Par) {n q : ℕ} (hd : p.d = q * n) (hq : 1 < q) (hn : 0 < n) : Nonempty (Star p n q) := by
  classical
  obtain ⟨B⟩ : Nonempty (Base p.Fam) := lemma3
  obtain ⟨p₀⟩ : Nonempty B.P := inferInstance
  obtain ⟨R⟩ := exists_reserve B hn
  have hq0 : 0 < q := by omega
  let S : Frame p := R.frame hd hq0 hn p₀
  obtain ⟨J⟩ := S.exists_join
  -- the remainder and the closed set
  let W : Set B.P := (⋃ j, R.Q j)ᶜ
  have hW : IsClopen W := (isClopen_iUnion_of_finite R.clopen).compl
  have hWne : W.Nonempty := by
    rw [nonempty_compl]
    intro h
    have h1 : layerVal B (⋃ j, R.Q j) = ∑ j, layerVal B (R.Q j) := (layerVal B).iUnion _ R.clopen R.disj
    rw [h, layerVal_univ, Finset.sum_congr rfl fun j _ => R.value j, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : (bracket p.d : B.K) = p.d • ((n * R.ε : ℚ) : B.K) := congrArg Prod.fst h1
    rw [nsmul_eq_mul] at h2
    have h3 : bracket p.d = p.d * (n * R.ε) := by exact_mod_cast h2
    have h4 := R.small
    have h5 := bracket_pos p.one_le_d
    nlinarith
  let : MeasurableSpace B.P := borel B.P
  have : BorelSpace B.P := ⟨rfl⟩
  have hf0 := B.fills 0
  obtain ⟨m, hm, hmU⟩ := exists_measure (X := B.P) (B.ν.map (B.K.subtype : B.K →+ ℝ)) fun U hU => by
    by_cases hne : U.Nonempty
    · have h1 : 0 < B.ν U := hf0.pos U (subset_univ _) hU hne
      exact h1.le
    · rw [not_nonempty_iff_eq_empty.1 hne, Charge.empty]
  obtain ⟨F, hFW, hFc, hFm, hFt⟩ := exists_thick hf0 (φ := B.K.subtype) (fun a b h => h) m (fun U hU => hmU U hU) hW hWne
  have hFne : F.Nonempty := MeasureTheory.nonempty_of_measure_ne_zero hFm.ne'
  have : CompactSpace F := isCompact_iff_compactSpace.1 hFc.isCompact
  have : SecondCountableTopology F := TreeSpec.subtype_secondCountable _
  obtain ⟨N⟩ := lemma14 B.K p.Fam F ((R.ε : ℚ) : B.K)
  have hε : (0 : B.K) < ((R.ε : ℚ) : B.K) := by exact_mod_cast R.pos
  let idx : Bool → Fin (S.L + 1) × S.B.P → Fin p.d := fun b x => Fin.cases (0 : Fin p.d) (fun i => R.idx hd hq0 hn b i x.2) x.1
  have hidx : ∀ b j x, idx b ((Fin.succ j : Fin (p.d + 1)), x) = R.idx hd hq0 hn b j x := fun _ _ _ => rfl
  let num : Fin (S.L + 1) → Fin p.d := fun l => Fin.cases (0 : Fin p.d) (fun i => i) l
  refine ⟨{ hd := hd, hq := hq, hn := hn, S := S, J := J, ε := ((R.ε : ℚ) : B.K), ε_pos := hε
            lay := fun j => (Fin.succ j : Fin (p.d + 1)), num := num, num_lay := fun j => rfl, lay_num := fun l hl => ?_, lay_ne := fun j => Fin.succ_ne_zero j
            idx := idx, idx_lc := fun b => ?_, idx_grp := fun b j x => R.grp_idx hd hq0 hn b j x, idx_mass := fun b j => ?_
            pal_lay := fun j x i => (R.pal_ne hd hq0 hn p₀ j x i).1, pal_idx := fun b j x i => (R.pal_ne hd hq0 hn p₀ j x i).2 b
            F := F, F_closed := hFc, F_thin := hFt, F_idx := fun b x hx => ?_, δ := (m F).toReal, δ_pos := ENNReal.toReal_pos hFm.ne' (MeasureTheory.measure_ne_top m F)
            F_mass := fun U hU hFU => ?_, N := N, ω₀ := fun _ => false }⟩
  · revert hl
    refine Fin.cases (fun h => absurd rfl h) (fun i _ => rfl) l
  · refine locallyConstant_layers (n := p.d + 1) fun l => ?_
    refine Fin.cases ?_ (fun i => ?_) l
    · exact IsLocallyConstant.const (0 : Fin p.d)
    · exact R.idx_lc hd hq0 hn b i
  · have h1 : S.kkPair {x | x.1 ≠ 0 ∧ idx b x = j} = ∑ i, layerVal B {x | R.idx hd hq0 hn b i x = j} := by
      have h2 := Fin.sum_univ_succ (n := p.d) fun l : Fin (p.d + 1) => layerVal B {x | l ≠ 0 ∧ idx b (l, x) = j}
      have h3 : layerVal B {x | (0 : Fin (p.d + 1)) ≠ 0 ∧ idx b ((0 : Fin (p.d + 1)), x) = j} = 0 :=
        (congrArg (layerVal B) (eq_empty_of_forall_notMem fun x (hx : (0 : Fin (p.d + 1)) ≠ 0 ∧ _) => hx.1 rfl)).trans (layerVal B).empty
      have h4 : ∀ i : Fin p.d, layerVal B {x | (Fin.succ i : Fin (p.d + 1)) ≠ 0 ∧ idx b ((Fin.succ i : Fin (p.d + 1)), x) = j} =
          layerVal B {x | R.idx hd hq0 hn b i x = j} := fun i => congrArg (layerVal B) (Set.ext fun x => ⟨fun h => h.2, fun h => ⟨Fin.succ_ne_zero i, h⟩⟩)
      exact h2.trans ((congrArg₂ (· + ·) h3 (Finset.sum_congr rfl fun i _ => h4 i)).trans (zero_add _))
    rw [h1]
    cases b
    · rw [R.value_false hd hq0 hn]
      refine Prod.ext ?_ rfl
      change ((bracket p.d - coef n j * R.ε : ℚ) : B.K) = (bracket p.d : B.K) + (coef n j : B.K) * (-1 * ((R.ε : ℚ) : B.K))
      push_cast; ring
    · rw [R.value_true hd hq0 hn]
      refine Prod.ext ?_ rfl
      change ((bracket p.d + coef n j * R.ε : ℚ) : B.K) = (bracket p.d : B.K) + (coef n j : B.K) * (1 * ((R.ε : ℚ) : B.K))
      push_cast; ring
  · have h1 : ∀ i, x ∉ R.Q i := fun i h => (hFW hx) (mem_iUnion.2 ⟨i, h⟩)
    change R.idx hd hq0 hn b 0 x = 0
    cases b
    · refine (R.idx_false hd hq0 hn 0 0 x).2 (Or.inr ⟨?_, rfl⟩)
      rintro ⟨j, -, -, h⟩
      exact h1 j h
    · exact (R.idx_true hd hq0 hn 0 0 x).2 (Or.inr ⟨fun h => h1 _ h.2, rfl⟩)
  · have h1 : m F ≤ m U := MeasureTheory.measure_mono hFU
    rw [hmU U hU] at h1
    refine ENNReal.toReal_le_of_le_ofReal ?_ h1
    by_cases hne : U.Nonempty
    · exact (hf0.pos U (subset_univ _) hU hne).le
    · rw [not_nonempty_iff_eq_empty.1 hne]
      have h2 : B.ν ∅ = 0 := B.ν.empty
      change (0 : ℝ) ≤ ((B.ν ∅ : B.K) : ℝ)
      rw [h2]; exact le_rfl

end Paper11
