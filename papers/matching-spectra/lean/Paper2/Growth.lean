import Paper2.Obstruction

/-!
# Paper 2, §6.1. The old-edge obstruction from the integer table

The input is a table of natural numbers satisfying the star inequalities. The step
from a Borel matching to this table is the distinct assertion in Appendix A.
-/

namespace Paper2

open Finset

variable {β : Type*} {w : β → ℕ} {d k m : ℕ}

/-- The depth can be fixed before the count is known. -/
theorem exists_depth {S : AddSubmonoid ℕ} (hd : 3 ≤ d) (hfin : (S : Set ℕ)ᶜ.Finite) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, k ∉ S → k < (d - 1) ^ (2 * m) := by
  obtain ⟨c, hc⟩ := hfin.bddAbove
  refine ⟨c + 1, by omega, fun k hk => ?_⟩
  have hkc : k ≤ c := hc (show k ∈ (S : Set ℕ)ᶜ from hk)
  have hpow : 2 * (c + 1) < 2 ^ (2 * (c + 1)) := Nat.lt_two_pow_self
  exact lt_of_lt_of_le (by omega : k < 2 ^ (2 * (c + 1))) (Nat.pow_le_pow_left (by omega) _)

/-- The two inequalities at a level multiply the deficit by at least `h²`. The
subtractions in the iterated assertion only occur at level zero, where `X 0 ≤ k`. -/
theorem deficit_growth {h : ℕ} (X Y : ℕ → ℕ)
    (hx : X 0 ≤ k) (ha : ∀ j < m, (h + 1) * k ≤ h * X j + Y j)
    (ht : ∀ j < m, h * Y j + X (j + 1) ≤ (h + 1) * k) :
    h ^ (2 * m) * (k - X 0) + X m ≤ k := by
  have step : ∀ j < m, h ^ 2 * k + X (j + 1) ≤ h ^ 2 * X j + k := by
    intro j hj
    linarith only [Nat.mul_le_mul_left h (ha j hj), ht j hj]
  suffices ∀ j ≤ m, h ^ (2 * j) * (k - X 0) + X j ≤ k from this m le_rfl
  intro j
  induction j with
  | zero => simp [Nat.sub_add_cancel hx]
  | succ j ih =>
    intro hj
    have hmul := Nat.mul_le_mul_left (h ^ 2) (ih (by omega))
    rw [Nat.mul_succ, pow_add]
    linarith only [hmul, step j hj]

/-- Summing over choices of the forward slot counts each backward entry exactly `d-1` times. -/
theorem sum_backward (hd : 1 ≤ d) (f : Fin d → ℕ) :
    (∑ i : Fin d, ∑ j ∈ univ.erase i, f j) = (d - 1) * ∑ j, f j := by
  apply Nat.add_right_cancel (m := ∑ j, f j)
  rw [← sum_add_distrib, sum_congr rfl (fun i hi => sum_erase_add _ f hi),
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.sub_mul, one_mul]
  exact (Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hd)).symm

/-- Extend a prescribed entry at any slot by putting the complement at one other slot. -/
theorem exists_full_row (hd : 2 ≤ d) (a : Fin d) {v : β → ℕ} (hv : v ≤ w) :
    ∃ F : Fin d → β → ℕ, F a = v ∧ ∑ i, F i = w := by
  obtain ⟨b, hb⟩ : ∃ b : Fin d, a ≠ b := by
    by_cases h : a.val = 0
    · exact ⟨⟨1, by omega⟩, fun he => by have := congrArg Fin.val he; simp [h] at this⟩
    · exact ⟨⟨0, by omega⟩, fun he => h (congrArg Fin.val he)⟩
  refine ⟨fun i => (if i = a then v else 0) + (if i = b then w - v else 0), ?_, ?_⟩
  · simp [hb]
  · simp [sum_add_distrib, add_tsub_cancel_of_le hv]

/-- A prescribed color can occupy any slot. The other slots have distinct colors. -/
theorem exists_star_colors {n : ℕ} (hn : n ≤ d + 1) (a : Fin n) (c : Fin (d + 1)) :
    ∃ C : Fin n → Fin (d + 1), Function.Injective C ∧ C a = c := by
  let e : Fin n → Fin (d + 1) := Fin.castLE hn
  have he : Function.Injective e := fun _ _ h => Fin.ext (congrArg (@Fin.val (d + 1)) h)
  exact ⟨(Equiv.swap (e a) c) ∘ e, (Equiv.swap _ _).injective.comp he, Equiv.swap_apply_left _ _⟩

/-- Full stars extend every incidence in its prescribed position. -/
theorem full_extension (hd : 2 ≤ d) (a : Fin d) (c : Fin (d + 1)) {v : β → ℕ} (hv : v ≤ w) :
    ∃ (C : Fin d → Fin (d + 1)) (F : Fin d → β → ℕ),
      Function.Injective C ∧ C a = c ∧ F a = v ∧ ∑ i, F i = w := by
  obtain ⟨C, hC, hc⟩ := exists_star_colors (by omega) a c
  obtain ⟨F, hF, hf⟩ := exists_full_row hd a hv
  exact ⟨C, F, hC, hc, hF, hf⟩

/-- Compare one color with the unused last color, holding the other `d-1` colors fixed. -/
theorem color_independent (hd : 2 ≤ d) {f : Fin (d + 1) → (β → ℕ) → ℕ}
    (h : ∀ (C : Fin d → Fin (d + 1)) (F : Fin d → β → ℕ),
      Function.Injective C → ∑ i, F i = w → ∑ i, f (C i) (F i) = k)
    (c : Fin (d + 1)) {v : β → ℕ} (hv : v ≤ w) :
    f c v = f (Fin.last d) v := by
  by_cases hc : c = Fin.last d
  · rw [hc]
  have hc' : c.val ≠ d := fun he => hc (Fin.ext he)
  let a : Fin d := ⟨c.val, by omega⟩
  have ha : a.castSucc = c := rfl
  obtain ⟨F, hF, hf⟩ := exists_full_row hd a hv
  let e := Equiv.swap c (Fin.last d)
  have h1 := h Fin.castSucc F (Fin.castSucc_injective d) hf
  have h2 := h (e ∘ Fin.castSucc) F (e.injective.comp (Fin.castSucc_injective d)) hf
  have hcommon :
      (∑ i ∈ univ.erase a, f (e i.castSucc) (F i)) = ∑ i ∈ univ.erase a, f i.castSucc (F i) := by
    refine sum_congr rfl fun i hi => ?_
    have hic : i.castSucc ≠ c := fun he =>
      (mem_erase.mp hi).1 (Fin.castSucc_injective d (he.trans ha.symm))
    rw [show e i.castSucc = i.castSucc from Equiv.swap_apply_of_ne_of_ne hic
      (Fin.castSucc_ne_last i)]
  rw [← sum_erase_add _ _ (mem_univ a), ha, hF] at h1
  rw [← sum_erase_add _ _ (mem_univ a)] at h2
  simp only [Function.comp_apply, hcommon, ha, hF] at h2
  rw [show e c = Fin.last d from Equiv.swap_apply_left _ _] at h2
  exact Nat.add_left_cancel (h1.trans h2.symm)

/-- A table entry depends only on the adjacent levels, the color and the vector.
`x j` is for the pair `T j, A j` and `y j` is for `A j, T (j+1)`. The extra zero
row `x m` represents the absent forward slot at the terminal.

Only the terminal stars obtained by deleting one entry of a full star are needed.
Their remaining vectors sum to at most `w` because all entries are nonnegative. -/
structure StarTable (d m k : ℕ) (w : β → ℕ) where
  x : ℕ → Fin (d + 1) → (β → ℕ) → ℕ
  y : ℕ → Fin (d + 1) → (β → ℕ) → ℕ
  last : x m = 0
  first : ∀ (C : Fin d → Fin (d + 1)) (F : Fin d → β → ℕ),
    Function.Injective C → ∑ i, F i = w → ∑ i, x 0 (C i) (F i) ≤ k
  source : ∀ (C : Fin d → Fin (d + 1)) (F : Fin d → β → ℕ),
    Function.Injective C → ∑ i, F i = w → ∀ j < m, ∀ a,
      k ≤ (∑ i ∈ univ.erase a, x j (C i) (F i)) + y j (C a) (F a)
  target : ∀ (C : Fin d → Fin (d + 1)) (F : Fin d → β → ℕ),
    Function.Injective C → ∑ i, F i = w → ∀ j < m, ∀ a,
      (∑ i ∈ univ.erase a, y j (C i) (F i)) + x (j + 1) (C a) (F a) ≤ k

/-- The terminal star produced by deleting the forward slot has the prescribed deficit. -/
theorem terminal_deficit {F : Fin d → β → ℕ} (hF : ∑ i, F i = w) (a : Fin d) :
    (∑ i ∈ univ.erase a, F i) ≤ w ∧ w - (∑ i ∈ univ.erase a, F i) = F a := by
  have h : (∑ i ∈ univ.erase a, F i) + F a = w := (sum_erase_add _ _ (mem_univ a)).trans hF
  rw [← h]
  exact ⟨le_self_add, add_tsub_cancel_left _ _⟩

/-- Every full row saturates its initial target inequality if the count is below the
growth bound. -/
theorem StarTable.saturates (t : StarTable d m k w) (hd : 3 ≤ d)
    (hk : k < (d - 1) ^ (2 * m)) (C : Fin d → Fin (d + 1)) (F : Fin d → β → ℕ)
    (hC : Function.Injective C) (hF : ∑ i, F i = w) :
    ∑ i, t.x 0 (C i) (F i) = k := by
  let X : ℕ → ℕ := fun j => ∑ i, t.x j (C i) (F i)
  let Y : ℕ → ℕ := fun j => ∑ i, t.y j (C i) (F i)
  have hx : X 0 ≤ k := t.first C F hC hF
  have ha : ∀ j < m, (d - 1 + 1) * k ≤ (d - 1) * X j + Y j := by
    intro j hj
    have hh := sum_le_sum (s := univ) (fun a _ => t.source C F hC hF j hj a)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib,
      sum_backward (by omega)] at hh
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
    exact hh
  have ht : ∀ j < m, (d - 1) * Y j + X (j + 1) ≤ (d - 1 + 1) * k := by
    intro j hj
    have hh := sum_le_sum (s := univ) (fun a _ => t.target C F hC hF j hj a)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib,
      sum_backward (by omega)] at hh
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
    exact hh
  have h := deficit_growth X Y hx ha ht
  have hlast : X m = 0 := by simp [X, t.last]
  rw [hlast, add_zero] at h
  change X 0 = k
  by_contra hne
  exact hk.not_ge ((Nat.le_mul_of_pos_right _ (by omega : 0 < k - X 0)).trans h)

/-- Saturation removes the dependence on color. This gives (1) for the enlarged box. -/
theorem StarTable.equations (t : StarTable d m k w) (hd : 3 ≤ d)
    (hk : k < (d - 1) ^ (2 * m)) : RowEquations d w (t.x 0 (Fin.last d)) k := by
  intro F hF
  have hs := t.saturates hd hk
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (hs Fin.castSucc F (Fin.castSucc_injective _) hF)
  exact (color_independent (by omega : 2 ≤ d) hs i.castSucc (entry_le_total hF i)).symm

/-- **The finite table obstruction of §6.1.** As soon as the depth works for every
missing count of `S`, any table obeying the star bounds forces `k ∈ S`. -/
theorem table_obstruction [Fintype β] {S : AddSubmonoid ℕ} (hd : 3 ≤ d)
    (hdS : d ∈ S) (hw : ∀ b, w b ∈ S) (hm : ∀ n : ℕ, n ∉ S → n < (d - 1) ^ (2 * m))
    (t : StarTable d m k w) : k ∈ S := by
  by_contra hk
  exact hk (finite_test hd hdS hw (t.equations hd (hm k hk)))

/-- Choose a single depth for the given pair. It works for every table and count, with
the generator lists concatenated in the order `(n, g)` from §6.1. -/
theorem exists_obstruction_depth [Fintype β] {M S : AddSubmonoid ℕ} (hd : 3 ≤ d)
    (hdM : d ∈ M) (hMS : M ≤ S) (hfin : (S : Set ℕ)ᶜ.Finite) {g : β → ℕ}
    (hg : ∀ i, g i ∈ M) :
    ∃ (n : Fin (d - 1) → ℕ) (m : ℕ), 1 ≤ m ∧ (∀ i, 0 < n i ∧ n i % d = i.val + 1) ∧
      AddSubmonoid.closure (insert d (Set.range n)) = S ∧
      ∀ k, StarTable d m k (Sum.elim n g) → k ∈ S := by
  obtain ⟨n, hn, he⟩ := numerical_generators (by omega) (hMS hdM) hfin
  obtain ⟨m, hm, hdepth⟩ := exists_depth hd hfin
  refine ⟨n, m, hm, fun i => ⟨(hn i).1, (hn i).2.2.1⟩, he, fun _ t =>
    table_obstruction hd (hMS hdM) ?_ hdepth t⟩
  rintro (i | b)
  · exact (hn i).2.1
  · exact hMS (hg b)

/-- The finite obstruction is sharp. A row solution can be used at every pair of levels.
At the terminal deleting the omitted position can only decrease the sum. -/
theorem RowEquations.table {f : (β → ℕ) → ℕ} (h : RowEquations d w f k) (hm : 1 ≤ m) :
    Nonempty (StarTable d m k w) := by
  let x (j : ℕ) (_ : Fin (d + 1)) (v : β → ℕ) := if j = m then 0 else f v
  refine ⟨x, fun _ _ => f, ?_, ?_, ?_, ?_⟩
  · funext c v
    simp [x]
  · intro C F _ hF
    simpa [x, show 0 ≠ m by omega] using (h F hF).le
  · intro C F _ hF j hj a
    have he := (sum_erase_add univ (fun i => f (F i)) (mem_univ a)).trans (h F hF)
    simpa [x, hj.ne] using he.ge
  · intro C F _ hF j _ a
    have he := (sum_erase_add univ (fun i => f (F i)) (mem_univ a)).trans (h F hF)
    refine le_trans (Nat.add_le_add_left ?_ _) he.le
    dsimp [x]
    split <;> omega

/-- The possible integer table counts at this one depth are precisely `S`. This
equivalence concerns tables only and makes no assumption of a Borel selection theorem. -/
theorem exact_table_counts [Fintype β] {M S : AddSubmonoid ℕ} (hd : 3 ≤ d)
    (hdM : d ∈ M) (hMS : M ≤ S) (hfin : (S : Set ℕ)ᶜ.Finite) {g : β → ℕ}
    (hg : ∀ i, g i ∈ M) :
    ∃ (n : Fin (d - 1) → ℕ) (m : ℕ), 1 ≤ m ∧ (∀ i, 0 < n i ∧ n i % d = i.val + 1) ∧
      AddSubmonoid.closure (insert d (Set.range n)) = S ∧
      ∀ k, Nonempty (StarTable d m k (Sum.elim n g)) ↔ k ∈ S := by
  obtain ⟨n, m, hm, hn, he, hno⟩ := exists_obstruction_depth hd hdM hMS hfin hg
  refine ⟨n, m, hm, hn, he, fun k => ⟨fun ⟨t⟩ => hno k t, fun hk => ?_⟩⟩
  have hle : S ≤ AddSubmonoid.closure (insert d (Set.range (Sum.elim n g))) := by
    rw [← he]
    apply AddSubmonoid.closure_mono
    rintro z (rfl | ⟨i, rfl⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨Sum.inl i, rfl⟩
  obtain ⟨f, hf⟩ := (rowEquations_iff hd).2 (hle hk)
  exact hf.table hm

namespace StarTable

/-- Every legal terminal star occurs among the constraints. Use one unused color in
the omitted slot `a` and replace its vector by the deficit. The vector at that slot
in the original list plays no role. -/
theorem terminal (t : StarTable d m k w) (hm : 1 ≤ m)
    (C : Fin d → Fin (d + 1)) (F : Fin d → β → ℕ) (hC : Function.Injective C)
    (a : Fin d) (hF : ∑ i ∈ univ.erase a, F i ≤ w) :
    ∑ i ∈ univ.erase a, t.y (m - 1) (C i) (F i) ≤ k := by
  let H := Function.update F a (w - ∑ i ∈ univ.erase a, F i)
  have he : ∀ i ∈ univ.erase a, H i = F i := fun i hi =>
    Function.update_of_ne (mem_erase.mp hi).1 _ _
  have hh : ∑ i, H i = w := by
    rw [← sum_erase_add _ _ (mem_univ a), sum_congr rfl he]
    simp [H, add_tsub_cancel_of_le hF]
  have h := t.target C H hC hh (m - 1) (by omega) a
  rw [Nat.sub_add_cancel hm, t.last] at h
  rw [← sum_congr (s₁ := univ.erase a) rfl
    (fun i hi => congrArg (t.y (m - 1) (C i)) (he i hi))]
  simpa using h

/-- On every legal mark the target constraints already bound the table by `k`. -/
theorem bounds (t : StarTable d m k w) (hd : 3 ≤ d) {j : ℕ} (hj : j < m)
    (c : Fin (d + 1)) {v : β → ℕ} (hv : v ≤ w) : t.x j c v ≤ k ∧ t.y j c v ≤ k := by
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  obtain ⟨C, F, hC, hc, hf, hF⟩ := full_extension (d := d) (by omega) a c hv
  rw [← hc, ← hf]
  constructor
  · cases j with
    | zero =>
      exact (single_le_sum (f := fun i => t.x 0 (C i) (F i)) (fun _ _ => Nat.zero_le _)
        (mem_univ a)).trans (t.first _ _ hC hF)
    | succ j =>
      exact (Nat.le_add_left _ _).trans (t.target C F hC hF j (by omega) a)
  · have hab : a ∈ univ.erase b := mem_erase.mpr ⟨by simp [a, b], mem_univ _⟩
    exact (single_le_sum (f := fun i => t.y j (C i) (F i)) (fun _ _ => Nat.zero_le _) hab).trans
      ((Nat.le_add_right _ _).trans (t.target C F hC hF _ hj b))

end StarTable

/-- **The paired finite obstructions of §§3 and 6.1.** For each admissible pair there
are fixed positive generators and one positive depth. Simultaneously for every count,
the row equations detect `M` and the star inequalities detect `S`. This conclusion is
about the finite tests, prior to constructing a graph that realizes both of them. -/
theorem paired_finite_tests {M S : AddSubmonoid ℕ} (hd : 3 ≤ d)
    (hdM : d ∈ M) (hMS : M ≤ S) (hfin : (S : Set ℕ)ᶜ.Finite) :
    ∃ (t : ℕ) (g : Fin t → ℕ) (n : Fin (d - 1) → ℕ) (m : ℕ),
      0 < t ∧ 0 < m ∧ (∀ i, 0 < g i) ∧ (∀ i, 0 < n i ∧ n i % d = i.val + 1) ∧
      AddSubmonoid.closure (insert d (Set.range g)) = M ∧
      AddSubmonoid.closure (insert d (Set.range n)) = S ∧
      ∀ k, ((∃ f, RowEquations d g f k) ↔ k ∈ M) ∧
        (Nonempty (StarTable d m k (Sum.elim n g)) ↔ k ∈ S) := by
  obtain ⟨t, g, ht, hg, hgen⟩ := positive_generators (by omega) hdM
  obtain ⟨n, m, hm, hn, he, htable⟩ := exact_table_counts hd hdM hMS hfin (fun i => (hg i).2)
  exact ⟨t, g, n, m, ht, hm, fun i => (hg i).1, hn, hgen, he, fun k =>
    ⟨(rowEquations_iff hd).trans (by rw [hgen]), htable k⟩⟩

end Paper2
