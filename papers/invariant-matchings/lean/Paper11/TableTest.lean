import Paper11.Kinds
import Paper11.Params
import Paper11.TableNumbers
import Paper3.PartialForests

/-!
# Paper 11: the test on finite tables (Section 3)

The integer edge games of Paper 3 turn a Borel load that covers the `A`-levels into a table of numbers on the edge kinds. The table satisfies the inequalities at
every allowed star. For `k < h ^ (2 m)` we show that `k` belongs to the monoid `T_s`. The bound is better than the one of Paper 3 by a factor `h`. For this the text
uses the individual stars at `A_0`.
-/

namespace Paper11

open Set Paper3 PartialForests BlockTreeSpec TableAlgebra TreeSpec

/-- The three monoids and their generating vectors: `T_0` contains `d` and the entries of `a_0` and `g`, `T_1` contains `d` and the entries of `a_1` and `g`, and
multiplication by `h = d - 1` takes each monoid into the other. -/
structure Par.Fits (p : Par) (T : Bool → AddSubmonoid ℕ) : Prop where
  d_mem : ∀ s, p.d ∈ T s
  a0_mem : ∀ r, p.a0 r ∈ T false
  a1_mem : ∀ r, p.a1 r ∈ T true
  g_mem : ∀ s r, p.g r ∈ T s
  mul_mem : ∀ s, ∀ x ∈ T s, p.h * x ∈ T (!s)

/-- **Lemma 2** (Section 3.1). A function on the box of vectors that sums to `k` on every full list and to at least `k` on every list that is admissible on side `s`
exists only for `k` in `T_s`. The upper bound on the lists that are admissible on the other side is not needed. -/
theorem lemma2 {p : Par} {T : Bool → AddSubmonoid ℕ} (hT : p.Fits T) (s : Bool) {k : ℕ} (f : (ThreeIdx p.d p.d p.d → ℕ) → ℕ)
    (hfull : ∀ V : Fin p.d → ThreeIdx p.d p.d p.d → ℕ, (∑ j, V j) = ThreeTotal p.a0 p.a1 p.g → ∑ j, f (V j) = k)
    (hsrc : ∀ V : Fin p.d → ThreeIdx p.d p.d p.d → ℕ, VisAdmissible p.a0 p.a1 p.g s V → k ≤ ∑ j, f (V j)) : k ∈ T s := by
  have h := mem_side_monoid_of_box (D0 := T false) (D1 := T true) p.three_le s (hT.d_mem _) (hT.d_mem _) hT.a0_mem hT.a1_mem (hT.g_mem _) (hT.g_mem _)
    (hT.mul_mem false) (hT.mul_mem true) f hfull hsrc
  cases s
  · exact h
  · exact h

/-- **Lemma 2, the last assertion.** With the block `g` alone, a function that sums to `k` on every full list exists only for `k` in the monoid that `d` and the
entries of `g` generate. -/
theorem lemma2_last {p : Par} {k : ℕ} (f : (Fin p.d → ℕ) → ℕ) (hfull : ∀ V : Fin p.d → Fin p.d → ℕ, (∑ j, V j) = p.g → ∑ j, f (V j) = k) :
    k ∈ AddSubmonoid.closure (insert p.d (Set.range p.g)) := monoid_of_exact_box p.three_le p.g f hfull

/-- A table: the numbers `x_j` on the edges between `P_j` and `A_j` and the numbers `y_j` on the edges between `A_j` and `P_{j+1}`, for each color and vector. The
requirements are the inequalities at the stars of `P_0`, of the levels `A_j`, and of the levels `P_{j+1}` with full lists. -/
structure Table (p : Par) (s : Bool) (k : ℕ) where
  x : Fin p.m → Fin (p.d + 1) → ThreeBox p.a0 p.a1 p.g → ℕ
  y : Fin p.m → Fin (p.d + 1) → ThreeBox p.a0 p.a1 p.g → ℕ
  start : ∀ {C : Fin p.d → Fin (p.d + 1)}, Function.Injective C → ∀ {V : Fin p.d → ThreeBox p.a0 p.a1 p.g},
    VisAdmissible p.a0 p.a1 p.g (!s) (fun r => visBoxVal (V r)) → ∑ r, x ⟨0, p.one_le⟩ (C r) (V r) ≤ k
  source : ∀ (j : Fin p.m) {C : Fin p.d → Fin (p.d + 1)}, Function.Injective C → ∀ {V : Fin p.d → ThreeBox p.a0 p.a1 p.g},
    VisAdmissible p.a0 p.a1 p.g s (fun r => visBoxVal (V r)) → ∀ a, k ≤ ∑ r ∈ Finset.univ.erase a, x j (C r) (V r) + y j (C a) (V a)
  target : ∀ (j : Fin p.m) {C : Fin p.d → Fin (p.d + 1)}, Function.Injective C → ∀ {V : Fin p.d → ThreeBox p.a0 p.a1 p.g},
    (∑ r, visBoxVal (V r)) = ThreeTotal p.a0 p.a1 p.g → ∀ a,
      ∑ r ∈ Finset.univ.erase a, y j (C r) (V r) + (if hj : j.1 + 1 < p.m then x ⟨j.1 + 1, hj⟩ (C a) (V a) else 0) ≤ k

theorem sum_erase_all {d : ℕ} (u : Fin d → ℕ) : ∑ a, ∑ r ∈ Finset.univ.erase a, u r + ∑ r, u r = d * ∑ r, u r := by
  have h1 : ∀ a : Fin d, (∑ r ∈ Finset.univ.erase a, u r) + u a = ∑ r, u r := fun a => Finset.sum_erase_add _ _ (Finset.mem_univ a)
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

namespace Table

variable {p : Par} {s : Bool} {k : ℕ} (T : Table p s k)

/-- The first interface. -/
abbrev x0 : Fin (p.d + 1) → ThreeBox p.a0 p.a1 p.g → ℕ := T.x ⟨0, p.one_le⟩
/-- The second interface. -/
abbrev y0 : Fin (p.d + 1) → ThreeBox p.a0 p.a1 p.g → ℕ := T.y ⟨0, p.one_le⟩

/-- **The sums over one full list**: `X_0 = k` and `k ≤ Y_0 < k + h`. -/
theorem full_sums (hk : k < p.h ^ (2 * p.m)) {C : Fin p.d → Fin (p.d + 1)} (hC : Function.Injective C) {V : Fin p.d → ThreeBox p.a0 p.a1 p.g}
    (hV : (∑ r, visBoxVal (V r)) = ThreeTotal p.a0 p.a1 p.g) : ∑ r, T.x0 (C r) (V r) = k ∧ ∑ r, T.y0 (C r) (V r) < k + p.h := by
  have hd := p.three_le
  have hdh : p.d = p.h + 1 := by change p.d = p.d - 1 + 1; omega
  have hm := p.one_le
  let X : ℕ → ℕ := fun j => if hj : j < p.m then ∑ r, T.x ⟨j, hj⟩ (C r) (V r) else 0
  let Y : ℕ → ℕ := fun j => if hj : j < p.m then ∑ r, T.y ⟨j, hj⟩ (C r) (V r) else 0
  have h1 : ∀ j < p.m, (p.h + 1) * k ≤ p.h * X j + Y j := fun j hj => by
    have h2 := Finset.sum_le_sum (s := Finset.univ) fun (a : Fin p.d) _ => T.source ⟨j, hj⟩ hC (visAdmissible_of_full hV s) a
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_add_distrib] at h2
    have h3 := sum_erase_all fun r => T.x ⟨j, hj⟩ (C r) (V r)
    have h4 : X j = ∑ r, T.x ⟨j, hj⟩ (C r) (V r) := dite_eq_left hj
    have h5 : Y j = ∑ r, T.y ⟨j, hj⟩ (C r) (V r) := dite_eq_left hj
    rw [← h4] at h3
    rw [← h5] at h2
    rw [← hdh]
    have h6 : p.d * X j = p.h * X j + X j := by rw [hdh]; ring
    omega
  have h2 : ∀ j < p.m, p.h * Y j + X (j + 1) ≤ (p.h + 1) * k := fun j hj => by
    have h2 := Finset.sum_le_sum (s := Finset.univ) fun (a : Fin p.d) _ => T.target ⟨j, hj⟩ hC hV a
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_add_distrib] at h2
    have h3 := sum_erase_all fun r => T.y ⟨j, hj⟩ (C r) (V r)
    have h4 : Y j = ∑ r, T.y ⟨j, hj⟩ (C r) (V r) := dite_eq_left hj
    have h5 : X (j + 1) = ∑ a, if hj : j + 1 < p.m then T.x ⟨j + 1, hj⟩ (C a) (V a) else 0 := by
      by_cases hj' : j + 1 < p.m
      · rw [show X (j + 1) = _ from dite_eq_left hj']
        exact Finset.sum_congr rfl fun a _ => by rw [dite_eq_left hj']
      · rw [show X (j + 1) = _ from dite_eq_right hj']
        exact (Finset.sum_eq_zero fun a _ => by rw [dite_eq_right hj']).symm
    rw [← h4] at h3
    rw [← h5] at h2
    rw [← hdh]
    have h6 : p.d * Y j = p.h * Y j + Y j := by rw [hdh]; ring
    omega
  have h3 : X 0 ≤ k := by
    rw [show X 0 = _ from dite_eq_left hm]
    exact T.start hC (visAdmissible_of_full hV (!s))
  obtain ⟨h4, -, h5⟩ := level_estimates (h := p.h) (by change 1 ≤ p.d - 1; omega) hm hk X Y h3 (dite_eq_right (lt_irrefl _)) h1 h2
  rw [show X 0 = _ from dite_eq_left hm] at h4
  rw [show Y 0 = _ from dite_eq_left hm] at h5
  exact ⟨h4, h5⟩

/-- At `A_0` every entry satisfies `x_0 ≤ y_0`. -/
theorem x0_le_y0 (hk : k < p.h ^ (2 * p.m)) (c : Fin (p.d + 1)) (v : ThreeBox p.a0 p.a1 p.g) : T.x0 c v ≤ T.y0 c v := by
  have hd := p.three_le
  -- a full list that begins with the entry
  obtain ⟨rest, h1, h2, -⟩ := exists_other_colors c c
  have hC := placeFirst_injective (by omega : 1 ≤ p.d) h1 h2
  have h3 := sum_pairFullVec p.three_le v
  have h4 := T.source ⟨0, p.one_le⟩ hC (visAdmissible_of_full h3 s) ⟨0, by omega⟩
  have h5 := (T.full_sums hk hC h3).1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin p.d))] at h5
  have h6 : placeFirst (by omega : 1 ≤ p.d) c rest ⟨0, by omega⟩ = c := by simp [placeFirst]
  have h7 : pairFullVec (d := p.d) v ⟨0, by omega⟩ = v := by simp [pairFullVec]
  rw [h6, h7] at h4 h5
  change k ≤ _ + T.y0 c v at h4
  change _ + T.x0 c v = k at h5
  change k ≤ ∑ r ∈ _, T.x0 _ _ + T.y0 c v at h4
  omega

/-- **The individual stars.** The numbers `x_0` have a sum of at least `k` on every list that is admissible on side `s`. -/
theorem x0_source (hk : k < p.h ^ (2 * p.m)) {C : Fin p.d → Fin (p.d + 1)} (hC : Function.Injective C) {V : Fin p.d → ThreeBox p.a0 p.a1 p.g}
    (hV : VisAdmissible p.a0 p.a1 p.g s (fun r => visBoxVal (V r))) : k ≤ ∑ r, T.x0 (C r) (V r) := by
  have hd := p.three_le
  by_contra hlt
  -- the difference is at least one for every entry of the list
  have h1 : ∀ a, T.x0 (C a) (V a) + 1 ≤ T.y0 (C a) (V a) := fun a => by
    have h2 := T.source ⟨0, p.one_le⟩ hC hV a
    have h3 := Finset.sum_erase_add Finset.univ (fun r => T.x0 (C r) (V r)) (Finset.mem_univ a)
    change k ≤ ∑ r ∈ _, T.x0 _ _ + T.y0 _ _ at h2
    omega
  -- add the deficit to the first entry
  let i0 : Fin p.d := ⟨0, by omega⟩
  have h2 : ∀ b, ∑ r, visBoxVal (V r) b ≤ ThreeTotal p.a0 p.a1 p.g b := fun b => by
    rcases b with r | r | r
    · cases s
      · exact (hV.2.1 r).le
      · exact hV.2.1 r
    · cases s
      · exact hV.2.2 r
      · exact (hV.2.2 r).le
    · exact (hV.1 r).le
  have h3 : ∀ b, visBoxVal (V i0) b + (ThreeTotal p.a0 p.a1 p.g b - ∑ r, visBoxVal (V r) b) ≤ ThreeTotal p.a0 p.a1 p.g b := fun b => by
    have h4 := Finset.single_le_sum (f := fun r => visBoxVal (V r) b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
    have h5 := h2 b
    omega
  let v : ThreeBox p.a0 p.a1 p.g := mkVisBox (fun b => visBoxVal (V i0) b + (ThreeTotal p.a0 p.a1 p.g b - ∑ r, visBoxVal (V r) b)) h3
  let V' : Fin p.d → ThreeBox p.a0 p.a1 p.g := Function.update V i0 v
  have h4 : (∑ r, visBoxVal (V' r)) = ThreeTotal p.a0 p.a1 p.g := by
    funext b
    rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h5 : ∑ r ∈ Finset.univ.erase i0, visBoxVal (V' r) b = ∑ r ∈ Finset.univ.erase i0, visBoxVal (V r) b :=
      Finset.sum_congr rfl fun r hr => by rw [show V' r = V r from Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _]
    have h6 := Finset.add_sum_erase Finset.univ (fun r => visBoxVal (V r) b) (Finset.mem_univ i0)
    rw [h5, show V' i0 = v from Function.update_self _ _ _]
    change visBoxVal (V i0) b + (ThreeTotal p.a0 p.a1 p.g b - ∑ r, visBoxVal (V r) b) + _ = _
    have h7 := h2 b
    omega
  -- the full list has a surplus of at least `h`
  obtain ⟨h5, h6⟩ := T.full_sums hk hC h4
  have h7 : ∑ r, T.x0 (C r) (V' r) + p.h ≤ ∑ r, T.y0 (C r) (V' r) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ← Finset.add_sum_erase Finset.univ (fun r => T.y0 (C r) (V' r)) (Finset.mem_univ i0)]
    have h8 := T.x0_le_y0 hk (C i0) (V' i0)
    have h9 : ∑ r ∈ Finset.univ.erase i0, (T.x0 (C r) (V' r) + 1) ≤ ∑ r ∈ Finset.univ.erase i0, T.y0 (C r) (V' r) :=
      Finset.sum_le_sum fun r hr => by rw [show V' r = V r from Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _]; exact h1 r
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h9
    change _ + (p.d - 1) ≤ _
    omega
  omega

include T in
/-- **The finite test** (Section 3.2). A table exists below `h ^ (2 m)` only for `k` in `T_s`. -/
theorem mem {D : Bool → AddSubmonoid ℕ} (hD : p.Fits D) (hk : k < p.h ^ (2 * p.m)) : k ∈ D s := by
  classical
  have hd := p.three_le
  let w := ThreeTotal p.a0 p.a1 p.g
  -- remove the color
  let g : Fin (p.d + 1) → (ThreeIdx p.d p.d p.d → ℕ) → ZMod 1 → ℕ := fun c v _ => if hv : v ≤ w then T.x0 c (mkVisBox v hv) else 0
  have hle : ∀ {V : Fin p.d → ThreeIdx p.d p.d p.d → ℕ}, (∀ b, ∑ r, V r b ≤ w b) → ∀ r, V r ≤ w := fun {V} h r b =>
    (Finset.single_le_sum (f := fun u => V u b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)).trans (h b)
  have h1 : ∀ (C : Fin p.d → Fin (p.d + 1)) (V : Fin p.d → ThreeIdx p.d p.d p.d → ℕ), Function.Injective C → (∑ r, V r) = w →
      ∑ r, g (C r) (V r) 0 = k := fun C V hC hV => by
    have h2 := hle fun b => by have h3 := congrFun hV b; rw [Finset.sum_apply] at h3; exact h3.le
    have h3 : (∑ r, visBoxVal (mkVisBox (V r) (h2 r))) = w := by simpa using hV
    rw [← (T.full_sums hk hC h3).1]
    exact Finset.sum_congr rfl fun r _ => dite_eq_left (h2 r)
  have h2 := elim_color_and_cycle (q := 1) (k := k) p.three_le (Nat.coprime_one_right _) w g fun C V t π hC hV => h1 C V hC hV
  let c0 : Fin (p.d + 1) := ⟨0, by omega⟩
  let C0 : Fin p.d → Fin (p.d + 1) := Fin.castSucc
  have hC0 : Function.Injective C0 := Fin.castSucc_injective _
  refine lemma2 hD s (fun v => g c0 v 0) (fun V hV => ?_) fun V hV => ?_
  · have h3 := hle fun b => by have h3 := congrFun hV b; rw [Finset.sum_apply] at h3; exact h3.le
    rw [← h1 C0 V hC0 hV]
    exact Finset.sum_congr rfl fun r _ => h2 _ _ _ (h3 r) 0 0
  · have h3 := hle (V := V) fun b => by
      rcases b with r | r | r
      · cases s
        · exact (hV.2.1 r).le
        · exact hV.2.1 r
      · cases s
        · exact hV.2.2 r
        · exact (hV.2.2 r).le
      · exact (hV.1 r).le
    have h4 := T.x0_source hk hC0 (V := fun r => mkVisBox (V r) (h3 r)) (by simpa using hV)
    refine h4.trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
    rw [h2 c0 (C0 r) (V r) (h3 r) 0 0]
    exact (show g (C0 r) (V r) 0 = T.x0 (C0 r) (mkVisBox (V r) (h3 r)) from dite_eq_left (h3 r)).symm

end Table

/-! ### From a Borel load to a table -/

/-- **The integer edge games** (Paper 3, Lemma A.3). A Borel load on the unmarked trees with the `A`-levels on side `s`, with sums of at least `k` on side `s` and at
most `k` on the other side, gives a table. -/
theorem exists_table {p : Par} (s : Bool) {k : ℕ} (ℓ : (p.kind (!s)).T → Fin (p.d + 1) → ℕ) (hvalid : (p.spec (!s)).toColorGraph.ValidLoad ℓ)
    (hborel : ∀ v, @MeasurableSet _ (borel (p.kind (!s)).T) (ℓ ⁻¹' {v})) (hlo : ∀ x, levelSide (!s) (Par.level x) = s → k ≤ ∑ c, ℓ x c)
    (hhi : ∀ x, levelSide (!s) (Par.level x) = !s → ∑ c, ℓ x c ≤ k) : Nonempty (Table p s k) := by
  classical
  -- trim nothing: a load above `k` on one edge is impossible, because the sums on the other side are at most `k`
  have hle : ∀ x c, ℓ x c ≤ k := fun x c => by
    by_cases hx : levelSide (!s) (Par.level x) = !s
    · exact (Finset.single_le_sum (f := fun c => ℓ x c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans (hhi x hx)
    · by_cases hc : x ∈ (p.spec (!s)).toColorGraph.active c
      · rw [← hvalid.symm x c hc]
        have h1 : levelSide (!s) (Par.level ((p.spec (!s)).fullTurn c x)) = !s := by
          have h2 : levelSide (!s) (Par.level ((p.spec (!s)).fullTurn c x)) = !levelSide (!s) (Par.level x) := (p.spec (!s)).toColorGraph.changes c x hc
          rw [h2]
          cases h3 : levelSide (!s) (Par.level x) <;> cases s <;> simp_all
        exact (Finset.single_le_sum (f := fun c => ℓ _ c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans (hhi _ h1)
      · rw [hvalid.off x c hc]; exact Nat.zero_le _
  let bspec := partialBlockSpec p.d p.three_le p.m p.one_le p.a0 p.a1 p.g (!s)
  let cspec := bspec.cyclicTreeSpec 0
  let : MeasurableSpace (FullTree cspec) := borel (FullTree cspec)
  have : BorelSpace (FullTree cspec) := ⟨rfl⟩
  let : MeasurableSpace (p.kind (!s)).T := borel _
  have : BorelSpace (p.kind (!s)).T := ⟨rfl⟩
  let ℓ0 : FullTree cspec → Fin (p.d + 1) → ℕ := fun x => ℓ (bspec.forgetZMod1 x)
  have h1 : cspec.toColorGraph.ValidLoad ℓ0 :=
    ⟨fun x c h => hvalid.off (bspec.forgetZMod1 x) c h, fun x c h => by
      change ℓ (bspec.forgetZMod1 (cspec.fullTurn c x)) c = ℓ (bspec.forgetZMod1 x) c
      rw [bspec.forgetZMod1_turn c x]
      exact hvalid.symm (bspec.forgetZMod1 x) c h⟩
  have h2 : IsBorelMap ℓ0 := fun v => (show MeasurableSet (ℓ ⁻¹' {v}) from hborel v).preimage bspec.continuous_forgetZMod1.measurable
  obtain ⟨val, -, hval_lo, hval_hi⟩ := lemmaA3_edge_games cspec s k (fun _ => k) (fun _ => k) ℓ0 h1 h2 (fun x c => hle _ c) (fun x hx => hlo _ hx) (fun x hx => hhi _ hx)
  obtain ⟨xval, yval, h3, h4, h5⟩ := lemma6_level_bounds p.three_le p.one_le s val hval_lo hval_hi
  have h6 : ∀ (π : Equiv.Perm (Fin p.d)) (r : Fin p.d), (0 : ZMod (2 * 0 + 1)) + ((π r).1 : ZMod (2 * 0 + 1)) = 0 := fun π r =>
    @Subsingleton.elim (ZMod (2 * 0 + 1)) (inferInstanceAs (Subsingleton (ZMod 1))) _ _
  refine ⟨⟨fun j c v => xval j c v 0, fun j c v => yval j c v 0, fun {C} hC {V} hV => ?_, fun j {C} hC {V} hV a => ?_, fun j {C} hC {V} hV a => ?_⟩⟩
  · have h7 := h3 hC hV 0 (Equiv.refl _)
    simpa only [h6] using h7
  · have h7 := h4 j hC hV a 0 (Equiv.refl _)
    simpa only [h6] using h7
  · have h7 := h5 j hC hV a 0 (Equiv.refl _)
    simpa only [h6] using h7

/-- **Section 3.2.** A Borel load on the unmarked trees whose sums are at least `k < h ^ (2 m)` on the side of the `A`-levels and at most `k` on the other side exists
only for `k` in `T_s`. -/
theorem source_test {p : Par} {T : Bool → AddSubmonoid ℕ} (hT : p.Fits T) (s : Bool) {k : ℕ} (hk : k < p.h ^ (2 * p.m))
    (ℓ : (p.kind (!s)).T → Fin (p.d + 1) → ℕ) (hvalid : (p.spec (!s)).toColorGraph.ValidLoad ℓ)
    (hborel : ∀ v, @MeasurableSet _ (borel (p.kind (!s)).T) (ℓ ⁻¹' {v})) (hlo : ∀ x, levelSide (!s) (Par.level x) = s → k ≤ ∑ c, ℓ x c)
    (hhi : ∀ x, levelSide (!s) (Par.level x) = !s → ∑ c, ℓ x c ≤ k) : k ∈ T s := by
  obtain ⟨t⟩ := exists_table s ℓ hvalid hborel hlo hhi
  exact t.mem hT hk

end Paper11
