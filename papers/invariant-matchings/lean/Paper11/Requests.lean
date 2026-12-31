import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.FieldSimp
import Paper11.Cube

/-!
# Paper 11: a filling pair on the binary sequences with a bound on the digits (Section 9.3, proof of Lemma 14)

We list all requests for a part of a clopen set with a given mass and a given charge. The words of length `n` are split one after another. Alternate stages halve all masses, and
the other stages serve one request each. The charges of the words of length `n + 1` belong to the subgroup number `n`.
-/

namespace Paper11

open Set Function Topology Word

theorem exists_level {α : Type*} {f : Cube → α} (hf : IsLocallyConstant f) : ∃ n, ∀ ω ω', pre n ω = pre n ω' → f ω = f ω' := by
  obtain ⟨m, P, b, hP, -, -, hU, hb, -⟩ := hf.exists_levels
  choose N hN using fun i => exists_resolves (hP i)
  refine ⟨Finset.univ.sup N, fun ω ω' h => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hU ▸ mem_univ ω)
  rw [hb i ω hi, hb i ω' (((hN i).mono (Finset.le_sup (Finset.mem_univ i)) ω ω' h).1 hi)]

section Construction

variable {K : Subfield ℝ} {Γ : Type*} [AddCommGroup Γ]

/-- A request: a union of cylinders, a mass and a charge. -/
abbrev Request (K : Subfield ℝ) (Γ : Type*) := (Σ m, Finset (Word m)) × K × Γ

/-- The set of a request. -/
def Request.set (q : Request K Γ) : Set Cube := {ω | pre q.1.1 ω ∈ q.1.2}

theorem Request.resolves (q : Request K Γ) : Resolves q.1.1 q.set := fun ω ω' h => by
  change pre q.1.1 ω ∈ q.1.2 ↔ pre q.1.1 ω' ∈ q.1.2
  rw [h]

/-- Every clopen set is the set of a request. -/
theorem exists_request {U : Set Cube} (hU : IsClopen U) (r : K) (v : Γ) : ∃ q : Request K Γ, q.set = U ∧ q.2 = (r, v) := by
  classical
  obtain ⟨n, hn⟩ := exists_resolves hU
  refine ⟨(⟨n, Finset.univ.filter fun w => cyl w ⊆ U⟩, r, v), ?_, rfl⟩
  ext ω
  change pre n ω ∈ Finset.univ.filter _ ↔ _
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2 rfl, fun h => ⟨Finset.mem_univ _, fun ω' h' => (hn ω ω' (Eq.symm h')).1 h⟩⟩

theorem exists_listing [Countable K] [Countable Γ] : ∃ e : ℕ → Request K Γ, ∀ q N, ∃ n, N ≤ n ∧ e n = q := by
  have h1 : Nonempty (Request K Γ × ℕ) := ⟨((⟨0, ∅⟩, 0, 0), 0)⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat (Request K Γ × ℕ)
  refine ⟨fun n => (g n).1, fun q N => ?_⟩
  choose f hf using fun j => hg (q, j)
  have hinj : Injective f := fun i j h => by
    have h2 := (hf i).symm.trans ((congrArg g h).trans (hf j))
    exact congrArg Prod.snd h2
  obtain ⟨j, hj⟩ := (infinite_range_of_injective hinj).exists_gt N
  obtain ⟨⟨i, rfl⟩, h⟩ := hj
  exact ⟨f i, h.le, congrArg Prod.fst (hf i)⟩

variable (D : ℕ → AddSubgroup Γ) (c : Bool → Γ) (e : ℕ → Request K Γ)

open Classical in
/-- The mass of the set of a request in the state of length `n`. -/
noncomputable def massIn {n : ℕ} (a : Word n → K × Γ) (q : Request K Γ) : K := ∑ w, if cyl w ⊆ q.set then (a w).1 else 0

/-- A request is eligible at length `n`. -/
def Eligible {n : ℕ} (a : Word n → K × Γ) (q : Request K Γ) : Prop := q.1.1 ≤ n ∧ 0 < q.2.1 ∧ q.2.1 < massIn a q ∧ q.2.2 ∈ D n

open Classical in
/-- A word in the set of a request. -/
noncomputable def someWord {n : ℕ} (q : Request K Γ) : Option (Word n) := if h : ∃ w : Word n, cyl w ⊆ q.set then some h.choose else none

open Classical in
/-- The value of the first child of a word. Stage `0` fixes the two halves. Then alternate stages halve the masses, and the others serve one request each. -/
noncomputable def firstChild : ∀ n, (Word n → K × Γ) → Word n → K × Γ
  | 0, _, _ => (1 / 2, c true)
  | n + 1, a, w =>
    if n % 2 = 1 ∧ Eligible D a (e (n / 2)) ∧ cyl w ⊆ (e (n / 2)).set then
      ((a w).1 * ((e (n / 2)).2.1 / massIn a (e (n / 2))), if some w = someWord (e (n / 2)) then (e (n / 2)).2.2 else 0)
    else ((a w).1 / 2, 0)

variable {D c e} in
theorem firstChild_no {n : ℕ} {a : Word (n + 1) → K × Γ} {w : Word (n + 1)} (h : ¬ (n % 2 = 1 ∧ Eligible D a (e (n / 2)) ∧ cyl w ⊆ (e (n / 2)).set)) :
    firstChild D c e (n + 1) a w = ((a w).1 / 2, 0) := ite_eq_right h

variable {D c e} in
open Classical in
theorem firstChild_yes {n : ℕ} {a : Word (n + 1) → K × Γ} {w : Word (n + 1)} (h : n % 2 = 1 ∧ Eligible D a (e (n / 2)) ∧ cyl w ⊆ (e (n / 2)).set) :
    firstChild D c e (n + 1) a w =
      ((a w).1 * ((e (n / 2)).2.1 / massIn a (e (n / 2))), if some w = someWord (e (n / 2)) then (e (n / 2)).2.2 else 0) := ite_eq_left h

/-- The values of the words. The second child gets the difference. -/
noncomputable def value : ∀ n, Word n → K × Γ
  | 0, _ => (1, c true + c false)
  | n + 1, q => if q.2 then firstChild D c e n (value n) q.1 else value n q.1 - firstChild D c e n (value n) q.1

theorem compatible_value : Compatible (value D c e) := fun n w => by
  change _ = firstChild D c e n (value D c e n) w + (value D c e n w - firstChild D c e n (value D c e n) w)
  exact (add_sub_cancel _ _).symm

variable {D c e}

/-- The first child has a positive smaller mass. -/
theorem firstChild_pos {n : ℕ} (hv : ∀ w, 0 < (value D c e n w).1) (w : Word n) :
    0 < (firstChild D c e n (value D c e n) w).1 ∧ (firstChild D c e n (value D c e n) w).1 < (value D c e n w).1 := by
  cases n with
  | zero =>
    change (0 : K) < 1 / 2 ∧ (1 / 2 : K) < 1
    exact ⟨by positivity, one_half_lt_one⟩
  | succ n =>
    by_cases h : n % 2 = 1 ∧ Eligible D (value D c e (n + 1)) (e (n / 2)) ∧ cyl w ⊆ (e (n / 2)).set
    · rw [firstChild_yes h]
      obtain ⟨-, ⟨-, h1, h2, -⟩, -⟩ := h
      have h3 := h1.trans h2
      exact ⟨mul_pos (hv w) (div_pos h1 h3), mul_lt_of_lt_one_right (hv w) ((div_lt_one h3).2 h2)⟩
    · rw [firstChild_no h]
      exact ⟨half_pos (hv w), half_lt_self (hv w)⟩

theorem value_pos : ∀ (n : ℕ) (w : Word n), 0 < (value D c e n w).1
  | 0, _ => zero_lt_one
  | n + 1, (w, true) => (firstChild_pos (value_pos n) w).1
  | n + 1, (w, false) => sub_pos.2 (firstChild_pos (value_pos n) w).2

/-- **The bound on the digits.** The charges of the words of length `n` belong to the subgroup number `n - 1`. -/
theorem value_mem (hD : Monotone D) (hc : ∀ b, c b ∈ D 0) : ∀ (n : ℕ) (w : Word n), (value D c e n w).2 ∈ D (n - 1)
  | 0, _ => (D 0).add_mem (hc true) (hc false)
  | n + 1, (w, b) => by
    have h1 : (value D c e n w).2 ∈ D n := hD (Nat.sub_le n 1) (value_mem hD hc n w)
    have h2 : (firstChild D c e n (value D c e n) w).2 ∈ D n := by
      cases n with
      | zero => exact hc true
      | succ n =>
        by_cases h : n % 2 = 1 ∧ Eligible D (value D c e (n + 1)) (e (n / 2)) ∧ cyl w ⊆ (e (n / 2)).set
        · classical
          rw [firstChild_yes h]
          by_cases h' : some w = someWord (e (n / 2))
          · rw [ite_eq_left h']; exact h.2.1.2.2.2
          · rw [ite_eq_right h']; exact (D _).zero_mem
        · rw [firstChild_no h]; exact (D _).zero_mem
    cases b
    · exact (D n).sub_mem h1 h2
    · exact h2

/-- **The filling pair on the binary sequences.** The masses lie in a countable field, the two halves have mass `1 / 2` and the prescribed charges, and the charge of a cylinder of
length `n + 1` belongs to the subgroup number `n`. -/
theorem exists_cube_charge [Countable K] [Countable Γ] (hD : Monotone D) (hDtop : ∀ v, ∃ n, v ∈ D n) (hc : ∀ b, c b ∈ D 0) :
    ∃ κ : Charge Cube (K × Γ), FillsOn κ univ ∧ (∀ b, κ {ω | ω 0 = b} = (1 / 2, c b)) ∧ ∀ n (w : Word (n + 1)), (κ (cyl w)).2 ∈ D n := by
  classical
  obtain ⟨e, he⟩ := exists_listing (K := K) (Γ := Γ)
  let κ := cubeCharge (compatible_value D c e)
  have hcyl : ∀ n (w : Word n), κ (cyl w) = value D c e n w := fun n w => cubeCharge_cyl _ w
  have hpos : ∀ U, IsClopen U → U.Nonempty → 0 < (κ U).1 := fun U hU hne => by
    obtain ⟨n, hn⟩ := exists_resolves hU
    obtain ⟨ω, hω⟩ := hne
    have h1 : κ U = levelSum (value D c e) n U := cubeCharge_eq _ hn
    rw [h1, levelSum, Prod.fst_sum]
    refine Finset.sum_pos' (fun w _ => ?_) ⟨pre n ω, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact (value_pos n w).le
      · exact le_rfl
    · have h2 : cyl (pre n ω) ⊆ U := fun ω' h' => (hn ω' ω h').2 hω
      rw [ite_eq_left h2]; exact value_pos n _
  refine ⟨κ, ⟨fun U _ hU hne => hpos U hU hne, fun U _ hU r hr0 hr v => ?_⟩, fun b => ?_, fun n w => ?_⟩
  · obtain ⟨q, hq, hq2⟩ := exists_request hU r v
    obtain ⟨n₀, hn₀⟩ := hDtop v
    obtain ⟨j, hj, hej⟩ := he q (max q.1.1 n₀)
    -- the stage that serves the request
    let n := 2 * j + 1
    have hn2 : n / 2 = j := by omega
    have hn1 : n % 2 = 1 := by omega
    let a := value D c e (n + 1)
    have hres : Resolves (n + 1) U := by rw [← hq]; exact q.resolves.mono (by have := (le_max_left _ _).trans hj; omega)
    have hsum : κ U = levelSum (value D c e) (n + 1) U := cubeCharge_eq _ hres
    have hmass : massIn a q = (κ U).1 := by
      rw [hsum, levelSum, Prod.fst_sum, massIn, hq]
      exact Finset.sum_congr rfl fun w _ => by split_ifs <;> rfl
    have hel : Eligible D a (e (n / 2)) := by
      rw [hn2, hej]
      refine ⟨by have := (le_max_left _ _).trans hj; omega, ?_, ?_, ?_⟩
      · rw [hq2]; exact hr0
      · rw [hq2, hmass]; exact hr
      · rw [hq2]; exact hD (by have := (le_max_right _ _).trans hj; omega) hn₀
    have hU0 : 0 < (κ U).1 := hr0.trans hr
    obtain ⟨ω, hω⟩ : U.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, κ.empty] at hU0; exact lt_irrefl _ hU0
    have hex : ∃ w : Word (n + 1), cyl w ⊆ (e (n / 2)).set := ⟨pre (n + 1) ω, by rw [hn2, hej, hq]; exact fun ω' h' => (hres ω' ω h').2 hω⟩
    have hset : (e (n / 2)).set = U := by rw [hn2, hej, hq]
    have hw0 : cyl hex.choose ⊆ U := hex.choose_spec.trans hset.subset
    have hsome : someWord (e (n / 2)) = some hex.choose := dite_eq_left hex
    -- the union of the first children
    have hV : IsClopen {ω : Cube | ω (n + 1) = true} := (isClopen_discrete {true}).preimage (continuous_apply (n + 1))
    refine ⟨U ∩ {ω | ω (n + 1) = true}, inter_subset_left, hU.inter hV, ?_⟩
    have hres' : Resolves (n + 2) (U ∩ {ω | ω (n + 1) = true}) := fun ω ω' h => by
      have h1 := (hres.mono (Nat.le_succ _)) ω ω' h
      have h2 := digits_of_pre _ h (n + 1) (Nat.lt_succ_self _)
      exact and_congr h1 (by change ω (n + 1) = true ↔ ω' (n + 1) = true; rw [h2])
    have h1 : κ (U ∩ {ω | ω (n + 1) = true}) = levelSum (value D c e) (n + 2) (U ∩ {ω | ω (n + 1) = true}) := cubeCharge_eq _ hres'
    have h2 : ∀ w : Word (n + 1), cyl (n := n + 2) (w, true) ⊆ U ∩ {ω | ω (n + 1) = true} ↔ cyl w ⊆ U := fun w => by
      rw [subset_inter_iff, cyl_child hres true]
      exact and_iff_left fun ω hω => congrArg Prod.snd (show (pre (n + 1) ω, ω (n + 1)) = (w, true) from hω)
    have h3 : ∀ w : Word (n + 1), ¬ cyl (n := n + 2) (w, false) ⊆ U ∩ {ω | ω (n + 1) = true} := fun w h => by
      obtain ⟨ω, hω⟩ := exists_pre (n := n + 2) (w, false)
      have h4 : ω (n + 1) = false := congrArg Prod.snd (show (pre (n + 1) ω, ω (n + 1)) = (w, false) from hω)
      have h5 : ω (n + 1) = true := (h hω).2
      rw [h4] at h5; cases h5
    have h4 : ∀ w : Word (n + 1), cyl w ⊆ U → value D c e (n + 2) (w, true) = ((a w).1 * (r / (κ U).1), if w = hex.choose then v else 0) := fun w hw => by
      have h5 : value D c e (n + 2) (w, true) = firstChild D c e (n + 1) a w := rfl
      have h6 : cyl w ⊆ (e (n / 2)).set := by rw [hn2, hej, hq]; exact hw
      have h7 : (e (n / 2)).2 = (r, v) := by rw [hn2, hej, hq2]
      have h8 : massIn a (e (n / 2)) = (κ U).1 := by rw [hn2, hej, hmass]
      rw [h5, firstChild_yes ⟨hn1, hel, h6⟩, h8, h7, hsome]
      simp only [Option.some.injEq]
    rw [h1, levelSum, sum_succ]
    have h5 : ∀ w : Word (n + 1), ((if cyl (n := n + 2) (w, true) ⊆ U ∩ {ω | ω (n + 1) = true} then value D c e (n + 2) (w, true) else 0) +
        if cyl (n := n + 2) (w, false) ⊆ U ∩ {ω | ω (n + 1) = true} then value D c e (n + 2) (w, false) else 0) =
        ((if cyl w ⊆ U then (a w).1 else 0) * (r / (κ U).1), if w = hex.choose then v else 0) := fun w => by
      rw [ite_eq_right (h3 w), add_zero]
      by_cases hw : cyl w ⊆ U
      · rw [ite_eq_left ((h2 w).2 hw), h4 w hw, ite_eq_left hw]
      · rw [ite_eq_right fun h => hw ((h2 w).1 h), ite_eq_right hw, zero_mul, ite_eq_right fun h => hw (by rw [h]; exact hw0)]; rfl
    refine (Finset.sum_congr rfl fun w _ => h5 w).trans (Prod.ext ?_ ?_)
    · rw [Prod.fst_sum, ← Finset.sum_mul]
      have h6 : ∑ w, (if cyl w ⊆ U then (a w).1 else 0) = (κ U).1 := by rw [← hmass, massIn, hq]
      rw [h6, mul_div_cancel₀ _ hU0.ne']
    · rw [Prod.snd_sum, Finset.sum_ite_eq' Finset.univ hex.choose, ite_eq_left (Finset.mem_univ _)]
  · have h1 : {ω : Cube | ω 0 = b} = cyl (n := 1) ((), b) := by
      ext ω
      exact ⟨fun h => Prod.ext rfl h, fun h => congrArg Prod.snd h⟩
    rw [h1]
    refine (hcyl 1 ((), b)).trans ?_
    cases b
    · change ((1 : K), c true + c false) - (1 / 2, c true) = _
      refine Prod.ext ?_ ?_
      · change (1 : K) - 1 / 2 = 1 / 2; ring
      · change c true + c false - c true = c false; abel
    · rfl
  · rw [hcyl]; exact value_mem hD hc (n + 1) w

end Construction

end Paper11
