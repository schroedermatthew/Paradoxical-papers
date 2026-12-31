import Paper11.DBases
import Paper11.LemmaSix
import Paper11.MarkedTrees
import Paper11.Relative

/-!
# Paper 11: the routes on `S` and the test of the marks (Section 8.5)

On a cycle `C_n` the demand enters at position `0` in `S¹`, goes along the shift, and leaves at position `n` in `S⁰`. On the line `γ_0` it enters at position `0` and is
passed on forever, and on the line `γ_1` it arrives from the left and leaves at position `0`. The identity between the two copies carries `k` minus the demand on
the route. A block of `d` consecutive marks contains exactly one mark of a given residue modulo `d`.
-/

namespace Paper11

open Set Function Filter Topology Paper3

namespace D

/-- The points at which the identity gives way to the demand. -/
def StayOn : D → Prop
  | cyc n j => j.val ≤ n + 2
  | line false k => 0 ≤ k
  | line true k => k ≤ 0
  | inf => False

/-- The points at which the demand goes along the shift. -/
def GoOn : D → Prop
  | cyc n j => j.val < n + 2
  | line false k => 0 ≤ k
  | line true k => k < 0
  | inf => False

theorem half_val (n : ℕ) : ((n + 2 : ℕ) : ZMod (2 * (n + 2))).val = n + 2 := ZMod.val_natCast_of_lt (by omega)

theorem eq_half_iff {n : ℕ} {j : ZMod (2 * (n + 2))} : j = ((n + 2 : ℕ) : ZMod (2 * (n + 2))) ↔ j.val = n + 2 := by
  have : NeZero (2 * (n + 2)) := ⟨by omega⟩
  exact ⟨fun h => by rw [h, half_val], fun h => ZMod.val_injective _ (by rw [h, half_val])⟩

theorem cyc_mem_A_one {n : ℕ} {j : ZMod (2 * (n + 2))} : cyc n j ∈ A 1 ↔ j.val = n + 2 := by
  rw [mem_A_one, ← eq_half_iff]
  constructor
  · rintro (h | ⟨m, h⟩)
    · cases h
    · cases h; rfl
  · rintro rfl
    exact Or.inr ⟨n, rfl⟩

theorem cyc_mem_A_zero {n : ℕ} {j : ZMod (2 * (n + 2))} : cyc n j ∈ A 0 ↔ j = 0 := by
  rw [mem_A_zero]
  constructor
  · rintro (h | ⟨m, h⟩)
    · cases h
    · cases h; rfl
  · rintro rfl
    exact Or.inr ⟨n, rfl⟩

theorem line_mem_A {e e' : Bool} {k : ℤ} : line e k ∈ A (if e' then 1 else 0) ↔ e = e' ∧ k = 0 := by
  cases e'
  · rw [show (if false = true then (1 : Fin 3) else 0) = 0 from rfl, mem_A_zero]
    constructor
    · rintro (h | ⟨m, h⟩)
      · cases h; exact ⟨rfl, rfl⟩
      · cases h
    · rintro ⟨rfl, rfl⟩; exact Or.inl rfl
  · rw [show (if true = true then (1 : Fin 3) else 0) = 1 from rfl, mem_A_one]
    constructor
    · rintro (h | ⟨m, h⟩)
      · cases h; exact ⟨rfl, rfl⟩
      · cases h
    · rintro ⟨rfl, rfl⟩; exact Or.inl rfl

theorem inf_mem_A {e : Bool} : inf ∉ A (if e then 1 else 0) := fun h => by
  cases e
  · rcases mem_A_zero.1 h with h | ⟨n, h⟩ <;> cases h
  · rcases mem_A_one.1 h with h | ⟨n, h⟩ <;> cases h

/-- **The routes at `S⁰`**: the demand leaves along the shift or at a point of `A₁`. -/
theorem stay_zero (u : D) : (StayOn u ↔ GoOn u ∨ u ∈ A 1) ∧ ¬ (GoOn u ∧ u ∈ A 1) := by
  rcases u with ⟨n, j⟩ | ⟨_ | _, k⟩ | _
  · rw [cyc_mem_A_one]
    change (j.val ≤ n + 2 ↔ j.val < n + 2 ∨ j.val = n + 2) ∧ ¬ (j.val < n + 2 ∧ j.val = n + 2)
    omega
  · rw [show (1 : Fin 3) = if true then 1 else 0 from rfl, line_mem_A]
    change (0 ≤ k ↔ 0 ≤ k ∨ false = true ∧ k = 0) ∧ ¬ (0 ≤ k ∧ false = true ∧ k = 0)
    simp
  · rw [show (1 : Fin 3) = if true then 1 else 0 from rfl, line_mem_A]
    change (k ≤ 0 ↔ k < 0 ∨ true = true ∧ k = 0) ∧ ¬ (k < 0 ∧ true = true ∧ k = 0)
    simp only [true_and]
    omega
  · rw [show (1 : Fin 3) = if true then 1 else 0 from rfl]
    exact ⟨⟨fun h => h.elim, fun h => h.elim id fun h => (inf_mem_A h).elim⟩, fun h => h.1⟩

/-- **The routes at `S¹`**: the demand arrives along the shift or at a point of `A₀`. -/
theorem stay_one (u : D) : (StayOn u ↔ GoOn (adv (-1) u) ∨ u ∈ A 0) ∧ ¬ (GoOn (adv (-1) u) ∧ u ∈ A 0) := by
  rcases u with ⟨n, j⟩ | ⟨_ | _, k⟩ | _
  · have : NeZero (2 * (n + 2)) := ⟨by omega⟩
    have h1 : Fact (1 < 2 * (n + 2)) := ⟨by omega⟩
    rw [cyc_mem_A_zero]
    change (j.val ≤ n + 2 ↔ (j + ((-1 : ℤ) : ZMod (2 * (n + 2)))).val < n + 2 ∨ j = 0) ∧ ¬ ((j + ((-1 : ℤ) : ZMod (2 * (n + 2)))).val < n + 2 ∧ j = 0)
    rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg]
    by_cases hj : j = 0
    · subst hj
      have h2 : ((0 : ZMod (2 * (n + 2))) - 1).val = 2 * (n + 2) - 1 := by
        rw [zero_sub, ZMod.neg_val, ite_eq_right one_ne_zero, ZMod.val_one]
      rw [h2, ZMod.val_zero]
      exact ⟨⟨fun _ => Or.inr rfl, fun _ => Nat.zero_le _⟩, fun h => by omega⟩
    · have h2 : (j - 1).val = j.val - 1 := by
        rw [ZMod.val_sub, ZMod.val_one]
        rw [ZMod.val_one]
        exact Nat.one_le_iff_ne_zero.2 fun h => hj ((ZMod.val_eq_zero j).1 h)
      have h3 : j.val ≠ 0 := fun h => hj ((ZMod.val_eq_zero j).1 h)
      rw [h2]
      simp only [hj, or_false, and_false, not_false_eq_true, and_true]
      omega
  · rw [show (0 : Fin 3) = if false then 1 else 0 from rfl, line_mem_A]
    change (0 ≤ k ↔ 0 ≤ k + -1 ∨ false = false ∧ k = 0) ∧ ¬ (0 ≤ k + -1 ∧ false = false ∧ k = 0)
    simp only [true_and]
    omega
  · rw [show (0 : Fin 3) = if false then 1 else 0 from rfl, line_mem_A]
    change (k ≤ 0 ↔ k + -1 < 0 ∨ true = false ∧ k = 0) ∧ ¬ (k + -1 < 0 ∧ true = false ∧ k = 0)
    simp only [Bool.true_eq_false, false_and, or_false, and_false, not_false_eq_true, and_true]
    omega
  · rw [show (0 : Fin 3) = if false then 1 else 0 from rfl]
    exact ⟨⟨fun h => h.elim, fun h => h.elim id fun h => (inf_mem_A h).elim⟩, fun h => h.1⟩

/-! ### The three parts of `D` -/

/-- The part of a point: `0` on the cycles, `1` on the lines, `2` at the last point. -/
def part : D → Fin 3
  | cyc _ _ => 0
  | line _ _ => 1
  | inf => 2

theorem part_adv (k : ℤ) (u : D) : part (adv k u) = part u := by cases u <;> rfl

/-- Each point is isolated in its part. -/
theorem isolated (u : D) : ∃ O, IsOpen O ∧ u ∈ O ∧ ∀ v ∈ O, part v = part u → v = u := by
  rcases u with ⟨n, j⟩ | ⟨e, k⟩ | _
  · exact ⟨{cyc n j}, isOpen_cyc n j, rfl, fun v hv _ => hv⟩
  · refine ⟨tail e k 0, isOpen_tail e k 0, Or.inl rfl, fun v hv h => ?_⟩
    rcases hv with hv | ⟨n, -, hv⟩
    · exact hv
    · rw [hv] at h; exact absurd h (by simp [near, part])
  · exact ⟨univ, isOpen_univ, mem_univ _, fun v _ h => by rcases v with _ | _ | _ <;> simp_all [part]⟩

/-- Each point is a closed set, and the parts are countable, so they are countable unions of closed sets. -/
instance : Countable D := by
  have h : Surjective (fun x : (Σ n : ℕ, ZMod (2 * (n + 2))) ⊕ ((Bool × ℤ) ⊕ Unit) => match x with
    | .inl x => cyc x.1 x.2
    | .inr (.inl x) => line x.1 x.2
    | .inr (.inr _) => inf) := by
    rintro (⟨n, j⟩ | ⟨e, k⟩ | _)
    · exact ⟨.inl ⟨n, j⟩, rfl⟩
    · exact ⟨.inr (.inl (e, k)), rfl⟩
    · exact ⟨.inr (.inr ()), rfl⟩
  exact h.countable

theorem fsigma_part (a : Fin 3) : IsFSigma {u | part u = a} := by
  rw [← biUnion_of_singleton {u | part u = a}, biUnion_eq_iUnion]
  exact IsFSigma.iUnion fun u => IsFSigma.of_isClosed isClosed_singleton

end D

/-- A map on `S` is locally constant on a part if it is so over each point of `D`. -/
theorem SSpace.relLC {𝓕 : Type} {B : Base 𝓕} {Q α : Type*} [TopologicalSpace Q] (a : Fin 3) {f : SSpace B Q → α}
    (hf : ∀ v, D.part v = a → IsLocallyConstant fun z : Q × B.P => f ((v, z.1), z.2)) : RelLC {u | D.part u.1.1 = a} f := by
  rintro ⟨⟨v, y⟩, x⟩ hv
  obtain ⟨O, hO, hvO, h1⟩ := D.isolated v
  have h2 := (IsLocallyConstant.iff_eventually_eq _).1 (hf v hv) (y, x)
  have h3 : ∀ᶠ u : SSpace B Q in 𝓝 ((v, y), x), f ((v, u.1.2), u.2) = f ((v, y), x) :=
    (((continuous_snd.comp continuous_fst).prodMk continuous_snd).tendsto ((v, y), x)).eventually h2
  have h4 : ∀ᶠ u : SSpace B Q in 𝓝 ((v, y), x), u.1.1 ∈ O := (continuous_fst.comp continuous_fst).continuousAt.eventually (hO.mem_nhds hvO)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h3, h4] with u h5 h6 h7
  have h8 : u.1.1 = v := h1 _ h6 ((show D.part u.1.1 = a from h7).trans hv.symm)
  rw [← h5, ← h8]

/-! ### Marks with a given residue -/

open Classical in
/-- The number `k` if the mark is an integer with residue `r` modulo `d`, and `0` otherwise. -/
noncomputable def resid (d : ℕ) (r : ZMod d) (k : ℕ) (m : Mk) : ℕ := if ∃ n : ℤ, m = n ∧ (n : ZMod d) = r then k else 0

theorem resid_infty (d : ℕ) (r : ZMod d) (k : ℕ) : resid d r k OnePoint.infty = 0 := ite_eq_right fun ⟨n, h, _⟩ => OnePoint.infty_ne_coe n h

theorem resid_coe (d : ℕ) (r : ZMod d) (k : ℕ) (n : ℤ) [Decidable ((n : ZMod d) = r)] : resid d r k n = if (n : ZMod d) = r then k else 0 := by
  classical
  refine if_congr ⟨fun ⟨n', h, h'⟩ => ?_, fun h => ⟨n, rfl, h⟩⟩ rfl rfl
  rwa [show n = n' by exact_mod_cast h]

theorem resid_le (d : ℕ) (r : ZMod d) (k : ℕ) (m : Mk) : resid d r k m ≤ k := by
  rw [resid]; split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-- The test is locally constant near an integer. -/
theorem resid_eventually (d : ℕ) (r : ZMod d) (k : ℕ) (n : ℤ) : ∀ᶠ m : Mk in 𝓝 (n : Mk), resid d r k m = resid d r k n := by
  filter_upwards [(Mk.isOpen_singleton n).mem_nhds rfl] with m hm
  rw [show m = n from hm]

/-- **A block contains exactly one mark of each residue.** -/
theorem sum_resid {α : Type*} {d : ℕ} [NeZero d] (r : ZMod d) (k : ℕ) {A : Finset α} (hA : A.card = d) {f : α → Mk} (hf : ∀ s ∈ A, f s ≠ OnePoint.infty)
    (h : ∀ s ∈ A, ∀ s' ∈ A, s ≠ s' → Near (d - 1) (f s) (f s')) : ∑ s ∈ A, resid d r k (f s) = k := by
  classical
  have h1 : ∀ s : α, ∃ n : ℤ, s ∈ A → f s = n := fun s => by
    by_cases hs : s ∈ A
    · obtain ⟨n, hn⟩ := OnePoint.ne_infty_iff_exists.1 (hf s hs)
      exact ⟨n, fun _ => hn.symm⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose g hg using h1
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have hinj : Set.InjOn (fun s => ((g s : ℤ) : ZMod d)) A := fun s hs s' hs' he => by
    by_contra hne
    rcases h s hs s' hs' hne with ⟨h2, -⟩ | ⟨m, n, h2, h3, hmn, hle⟩
    · exact hf s hs h2
    · have h4 : g s = m := by have := (hg s hs).symm.trans h2; exact_mod_cast this
      have h5 : g s' = n := by have := (hg s' hs').symm.trans h3; exact_mod_cast this
      have h6 : (d : ℤ) ∣ n - m := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, ← h4, ← h5]
        exact he
      have h7 := Int.eq_zero_of_abs_lt_dvd h6 (by rw [abs_sub_comm]; omega)
      omega
  have himg : A.image (fun s => ((g s : ℤ) : ZMod d)) = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, Finset.card_image_of_injOn hinj, hA, ZMod.card]
  obtain ⟨s₀, hs₀, h0⟩ := Finset.mem_image.1 (himg ▸ Finset.mem_univ r)
  rw [Finset.sum_eq_single s₀]
  · rw [hg s₀ hs₀, resid_coe]; exact ite_eq_left h0
  · intro s hs hne
    rw [hg s hs, resid_coe]
    exact ite_eq_right fun h2 => hne (hinj hs hs₀ (h2.trans h0.symm))
  · exact fun h2 => (h2 hs₀).elim

namespace Kind

variable {d : ℕ} {K : Kind d}

/-- **The sum of the tests at a vertex with finite marks**, over the edges and the missing mark. -/
theorem sum_resid_mark [NeZero d] (r : ZMod d) (k : ℕ) {q : K.H} (hq : q ∉ zset) :
    ∑ c, resid d r k (mark q RWord.nil (some c)) + resid d r k (mark q RWord.nil none) = k := by
  have h1 : ∀ s ∈ slots (forget q) RWord.nil, mark q RWord.nil s ≠ OnePoint.infty := fun s hs h => hq (mem_zset_of hs h)
  have h2 := sum_resid r k (card_slots (pres_nil (forget q))) h1 fun s hs s' hs' hne => q.2.near RWord.nil s hs s' hs' hne
  have h3 : ∑ s : Option K.Col, resid d r k (mark q RWord.nil s) = k := by
    refine Eq.trans (Eq.symm ?_) h2
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
    rw [show mark q RWord.nil s = OnePoint.infty from q.2.off RWord.nil s hs, resid_infty]
  rw [Fintype.sum_option] at h3
  rw [add_comm]; exact h3

/-- The test of a mark at the root is locally constant at the vertices with finite marks. -/
theorem resid_mark_relLC (r : ZMod d) (k : ℕ) (s : Option K.Col) : RelLC (zset (K := K))ᶜ fun q => resid d r k (mark q RWord.nil s) := fun q hq => by
  refine nhdsWithin_le_nhds ?_
  by_cases hs : s ∈ slots (forget q) RWord.nil
  · obtain ⟨n, hn⟩ := OnePoint.ne_infty_iff_exists.1 fun h => hq (mem_zset_of hs h)
    have h1 := resid_eventually d r k n
    rw [hn] at h1
    exact (continuous_mark RWord.nil s).continuousAt.eventually h1
  · have h1 := ((isClopen_mem_slots RWord.nil s).preimage (continuous_forget (K := K))).1.isOpen_compl.mem_nhds hs
    filter_upwards [h1] with q' hq'
    rw [show mark q' RWord.nil s = OnePoint.infty from q'.2.off RWord.nil s hq', show mark q RWord.nil s = OnePoint.infty from q.2.off RWord.nil s hs]

end Kind

end Paper11
