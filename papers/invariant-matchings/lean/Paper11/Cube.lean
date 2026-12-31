import Mathlib.Data.Fintype.BigOperators
import Paper11.Fill

/-!
# Paper 11: charges on the space of binary sequences (Section 9.3)

A word of length `n` is a list of the first `n` digits. A compatible system of values on the words gives a charge on the space of all binary sequences: the value of a clopen
set is the sum over the words of a length that resolves the set.
-/

namespace Paper11

open Set Function Topology

/-- The space of binary sequences. -/
abbrev Cube := ℕ → Bool

/-- The words of length `n`. -/
def Word : ℕ → Type
  | 0 => Unit
  | n + 1 => Word n × Bool

namespace Word

instance instFintype : ∀ n, Fintype (Word n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => have := instFintype n; inferInstanceAs (Fintype (Word n × Bool))

instance instDecidableEq : ∀ n, DecidableEq (Word n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => have := instDecidableEq n; inferInstanceAs (DecidableEq (Word n × Bool))

/-- The first `n` digits. -/
def pre : ∀ n, Cube → Word n
  | 0, _ => ()
  | n + 1, ω => (pre n ω, ω n)

theorem sum_succ {A : Type*} [AddCommMonoid A] {n : ℕ} (g : Word (n + 1) → A) : ∑ w, g w = ∑ w : Word n, (g (w, true) + g (w, false)) := by
  refine (Fintype.sum_prod_type (f := fun q : Word n × Bool => g q)).trans (Finset.sum_congr rfl fun w _ => ?_)
  rw [Fintype.sum_bool]

theorem pre_congr : ∀ (n : ℕ) {ω ω' : Cube}, (∀ i < n, ω i = ω' i) → pre n ω = pre n ω'
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => Prod.ext (pre_congr n fun i hi => h i (hi.trans (Nat.lt_succ_self n))) (h n (Nat.lt_succ_self n))

theorem digits_of_pre : ∀ (n : ℕ) {ω ω' : Cube}, pre n ω = pre n ω' → ∀ i < n, ω i = ω' i
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, ω, ω', h, i, hi => by
    have h1 : pre n ω = pre n ω' := congrArg Prod.fst h
    have h2 : ω n = ω' n := congrArg Prod.snd h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | rfl
    · exact digits_of_pre n h1 i h3
    · exact h2

theorem pre_eq_iff {n : ℕ} {ω ω' : Cube} : pre n ω = pre n ω' ↔ ∀ i < n, ω i = ω' i := ⟨digits_of_pre n, pre_congr n⟩

/-- Every word is the beginning of a sequence. -/
theorem exists_pre : ∀ {n : ℕ} (w : Word n), ∃ ω, pre n ω = w
  | 0, _ => ⟨fun _ => false, rfl⟩
  | n + 1, (w, b) => by
    obtain ⟨ω, hω⟩ := exists_pre w
    refine ⟨update ω n b, Prod.ext ?_ (show update ω n b n = b from update_self n b ω)⟩
    change pre n (update ω n b) = w
    rw [← hω]
    exact pre_congr n fun i hi => update_of_ne hi.ne _ _

/-- The digits of a shorter word. -/
def cut : ∀ {n : ℕ}, Word (n + 1) → Word n := Prod.fst

/-- The cylinder of a word. -/
def cyl {n : ℕ} (w : Word n) : Set Cube := pre n ⁻¹' {w}

theorem isLocallyConstant_pre : ∀ n, IsLocallyConstant (pre n)
  | 0 => IsLocallyConstant.const ()
  | n + 1 => (isLocallyConstant_pre n).prodMk ((IsLocallyConstant.iff_continuous _).2 (continuous_apply n))

theorem isClopen_cyl {n : ℕ} (w : Word n) : IsClopen (cyl w) := (isLocallyConstant_pre n).isClopen_fiber w

theorem cyl_nonempty {n : ℕ} (w : Word n) : (cyl w).Nonempty := exists_pre w

theorem cyl_disjoint {n : ℕ} : Pairwise (Disjoint on fun w : Word n => cyl w) := fun _ _ h => disjoint_left.2 fun _ hω hω' => h ((Eq.symm hω).trans hω')

theorem mem_cyl_pre (n : ℕ) (ω : Cube) : ω ∈ cyl (pre n ω) := rfl

/-- The length `n` resolves the set. -/
def Resolves (n : ℕ) (U : Set Cube) : Prop := ∀ ω ω', pre n ω = pre n ω' → (ω ∈ U ↔ ω' ∈ U)

theorem Resolves.mono {n m : ℕ} {U : Set Cube} (h : Resolves n U) (hnm : n ≤ m) : Resolves m U := fun _ _ hω =>
  h _ _ (pre_congr n fun i hi => digits_of_pre m hω i (hi.trans_le hnm))

/-- Every clopen set is resolved by some length. -/
theorem exists_resolves {U : Set Cube} (hU : IsClopen U) : ∃ n, Resolves n U := by
  have h1 : ∀ ω : Cube, ∃ n, ∀ ω', pre n ω = pre n ω' → (ω ∈ U ↔ ω' ∈ U) := fun ω => by
    have h2 : {ω' | ω ∈ U ↔ ω' ∈ U} ∈ 𝓝 ω := by
      by_cases hω : ω ∈ U
      · filter_upwards [hU.2.mem_nhds hω] with ω' h; exact ⟨fun _ => h, fun _ => hω⟩
      · filter_upwards [hU.1.isOpen_compl.mem_nhds hω] with ω' h; exact ⟨fun h' => absurd h' hω, fun h' => absurd h' h⟩
    rw [nhds_pi, Filter.mem_pi] at h2
    obtain ⟨I, hI, t, ht, hsub⟩ := h2
    obtain ⟨n, hn⟩ := hI.bddAbove
    refine ⟨n + 1, fun ω' h => hsub fun i hi => ?_⟩
    rw [← digits_of_pre (n + 1) h i (Nat.lt_succ_of_le (hn hi))]
    exact mem_of_mem_nhds (ht i)
  choose N hN using h1
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun ω : Cube => cyl (pre (N ω) ω)) (fun ω => (isClopen_cyl _).2) fun ω _ => mem_iUnion.2 ⟨ω, rfl⟩
  refine ⟨s.sup N, fun ω ω' h => ?_⟩
  obtain ⟨ω₀, hs₀, hω⟩ : ∃ ω₀ ∈ s, ω ∈ cyl (pre (N ω₀) ω₀) := by simpa using hs (mem_univ ω)
  have h3 : pre (N ω₀) ω = pre (N ω₀) ω₀ := hω
  have h4 : pre (N ω₀) ω' = pre (N ω₀) ω₀ := by
    rw [← h3]; exact (pre_congr _ fun i hi => digits_of_pre _ h i (hi.trans_le (Finset.le_sup hs₀))).symm
  exact (hN ω₀ ω h3.symm).symm.trans (hN ω₀ ω' h4.symm)

/-- A set that a length resolves is the union of the cylinders in it. -/
theorem Resolves.eq_iUnion {n : ℕ} {U : Set Cube} (h : Resolves n U) : U = ⋃ w : {w : Word n // cyl w ⊆ U}, cyl w.1 := by
  ext ω
  rw [mem_iUnion]
  constructor
  · intro hω
    exact ⟨⟨pre n ω, fun ω' h' => (h ω' ω h').2 hω⟩, rfl⟩
  · rintro ⟨w, hw⟩; exact w.2 hw

end Word

/-! ### The charge of a compatible system -/

section System

open Word

variable {A : Type*} [AddCommGroup A] (a : ∀ n, Word n → A)

/-- The value of a word is the sum of the values of its two children. -/
def Compatible : Prop := ∀ n (w : Word n), a n w = a (n + 1) (w, true) + a (n + 1) (w, false)

open Classical in
/-- The sum over the words of length `n` in the set. -/
noncomputable def levelSum (n : ℕ) (U : Set Cube) : A := ∑ w : Word n, if cyl w ⊆ U then a n w else 0

theorem cyl_child {n : ℕ} {w : Word n} {U : Set Cube} (hU : Resolves n U) (b : Bool) : cyl (n := n + 1) (w, b) ⊆ U ↔ cyl w ⊆ U := by
  constructor
  · intro h ω hω
    obtain ⟨ω', hω'⟩ := exists_pre (n := n + 1) (w, b)
    have h1 : pre n ω' = w := congrArg Prod.fst hω'
    exact (hU ω ω' ((show pre n ω = w from hω).trans h1.symm)).2 (h hω')
  · intro h ω hω
    exact h (show pre n ω = w from congrArg Prod.fst (show (pre n ω, ω n) = (w, b) from hω))

variable {a}

theorem levelSum_succ (ha : Compatible a) {n : ℕ} {U : Set Cube} (hU : Resolves n U) : levelSum a (n + 1) U = levelSum a n U := by
  classical
  rw [levelSum, sum_succ, levelSum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : cyl w ⊆ U
  · rw [ite_eq_left ((cyl_child hU true).2 h), ite_eq_left ((cyl_child hU false).2 h), ite_eq_left h, ha n w]
  · rw [ite_eq_right fun h' => h ((cyl_child hU true).1 h'), ite_eq_right fun h' => h ((cyl_child hU false).1 h'), ite_eq_right h, add_zero]

theorem levelSum_eq (ha : Compatible a) {n m : ℕ} {U : Set Cube} (hU : Resolves n U) (hnm : n ≤ m) : levelSum a m U = levelSum a n U := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [levelSum_succ ha (hU.mono hm), ih]

open Classical in
/-- **The charge of a compatible system.** -/
noncomputable def cubeCharge (ha : Compatible a) : Charge Cube A where
  toFun U := if h : ∃ n, Resolves n U then levelSum a h.choose U else 0
  union' U V hU hV hd := by
    have h1 := exists_resolves hU
    have h2 := exists_resolves hV
    have h3 := exists_resolves (hU.union hV)
    rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]
    let N := max h3.choose (max h1.choose h2.choose)
    rw [← levelSum_eq ha h1.choose_spec (show _ ≤ N from (le_max_left _ _).trans (le_max_right _ _)),
      ← levelSum_eq ha h2.choose_spec (show _ ≤ N from (le_max_right _ _).trans (le_max_right _ _)), ← levelSum_eq ha h3.choose_spec (show _ ≤ N from le_max_left _ _)]
    have r1 := h1.choose_spec.mono (show _ ≤ N from (le_max_left _ _).trans (le_max_right _ _))
    have r2 := h2.choose_spec.mono (show _ ≤ N from (le_max_right _ _).trans (le_max_right _ _))
    rw [levelSum, levelSum, levelSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    obtain ⟨ω, hω⟩ := cyl_nonempty w
    have h4 : ∀ {W : Set Cube}, Resolves N W → (cyl w ⊆ W ↔ ω ∈ W) := fun hW => ⟨fun h => h hω, fun h ω' hω' => (hW ω' ω ((show pre N ω' = w from hω').trans (Eq.symm hω))).2 h⟩
    have r3 : Resolves N (U ∪ V) := h3.choose_spec.mono (le_max_left _ _)
    simp only [h4 r1, h4 r2, h4 r3, mem_union]
    by_cases h5 : ω ∈ U
    · have h6 : ω ∉ V := fun h => disjoint_left.1 hd h5 h
      simp [h5, h6]
    · by_cases h6 : ω ∈ V <;> simp [h5, h6]

theorem cubeCharge_eq (ha : Compatible a) {n : ℕ} {U : Set Cube} (hU : Resolves n U) : cubeCharge ha U = levelSum a n U := by
  have h1 : ∃ n, Resolves n U := ⟨n, hU⟩
  have h2 : cubeCharge ha U = levelSum a h1.choose U := dite_eq_left h1
  rw [h2]
  rcases le_total n h1.choose with h | h
  · exact levelSum_eq ha hU h
  · exact (levelSum_eq ha h1.choose_spec h).symm

theorem resolves_cyl {n : ℕ} (w : Word n) : Resolves n (cyl w) := fun ω ω' h => by
  change pre n ω = w ↔ pre n ω' = w
  rw [h]

/-- The value of a cylinder. -/
theorem cubeCharge_cyl (ha : Compatible a) {n : ℕ} (w : Word n) : cubeCharge ha (cyl w) = a n w := by
  classical
  rw [cubeCharge_eq ha (resolves_cyl w), levelSum, Finset.sum_eq_single w]
  · exact ite_eq_left Subset.rfl
  · intro w' _ hw
    refine ite_eq_right fun h => hw ?_
    obtain ⟨ω, hω⟩ := cyl_nonempty w'
    exact (Eq.symm hω).trans (h hω)
  · exact fun h => (h (Finset.mem_univ w)).elim

end System

end Paper11
