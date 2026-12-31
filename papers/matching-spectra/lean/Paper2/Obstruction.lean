import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Data.Pi.Interval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Paper2.Graph

/-!
# Paper 2, §3. The finite obstruction

A vector in the box is a function `z : β → ℕ` satisfying `z ≤ g`. A test row is an ordered
list of length `d` with sum `g`. Every entry of a test row lies in the box, so values of a
function outside the box are immaterial.
-/

namespace Paper2

open Finset

variable {β : Type*} {g : β → ℕ} {d k : ℕ}

/-- The equations in (1), written one row at a time. -/
def RowEquations (d : ℕ) (g : β → ℕ) (f : (β → ℕ) → ℕ) (k : ℕ) : Prop :=
  ∀ F : Fin d → β → ℕ, ∑ i, F i = g → ∑ i, f (F i) = k

theorem entry_le_total {F : Fin d → β → ℕ} (h : ∑ i, F i = g) (i : Fin d) : F i ≤ g := by
  subst g
  exact single_le_sum (f := F) (fun _ _ _ => Nat.zero_le _) (mem_univ i)

namespace RowEquations

variable {f : (β → ℕ) → ℕ}

/-- Compare two triples, padding both with zeros. -/
theorem add (h : RowEquations d g f k) (hd : 3 ≤ d) {u v : β → ℕ} (huv : u + v ≤ g) :
    f u + f v = f (u + v) + f 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  let w := g - (u + v)
  have hw : u + v + w = g := add_tsub_cancel_of_le huv
  let F (a b : β → ℕ) : Fin (n + 3) → β → ℕ :=
    Fin.cons a (Fin.cons b (Fin.cons w (fun _ : Fin n => 0)))
  have h₁ := h (F u v) (by simp [F, Fin.sum_univ_succ, ← add_assoc, hw])
  have h₂ := h (F (u + v) 0) (by simp [F, Fin.sum_univ_succ, hw])
  simp only [F, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at h₁ h₂
  omega

variable [Fintype β] [DecidableEq β]

/-- The slope in direction `i` is signed, even though the loads are natural numbers. -/
def slope (f : (β → ℕ) → ℕ) (i : β) : ℤ :=
  (f (Pi.single i 1) : ℤ) - f 0

/-- The affine formula on the entire box, by removing one unit at a time. -/
theorem affine (h : RowEquations d g f k) (hd : 3 ≤ d) (z : β → ℕ) (hz : z ≤ g) :
    (f z : ℤ) = f 0 + ∑ i, slope f i * z i := by
  suffices ∀ n : ℕ, ∀ x : β → ℕ, x ≤ g → (∑ i, x i) ≤ n →
      (f x : ℤ) = f 0 + ∑ i, slope f i * x i from this _ z hz le_rfl
  intro n
  induction n with
  | zero =>
    intro x _ hx
    have hzero : x = 0 := funext fun i => Nat.eq_zero_of_le_zero
      ((single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hx)
    simp [hzero]
  | succ n ih =>
    intro x hx hn
    by_cases hzero : x = 0
    · simp [hzero]
    obtain ⟨b, hb⟩ : ∃ b, x b ≠ 0 := Function.ne_iff.mp hzero
    let u : β → ℕ := Pi.single b 1
    have hu : u ≤ x := by
      intro i
      by_cases hi : i = b
      · subst i
        simpa [u] using Nat.one_le_iff_ne_zero.mpr hb
      · simp [u, Pi.single_eq_of_ne hi]
    let y := x - u
    have hy : y + u = x := tsub_add_cancel_of_le hu
    have hsum : (∑ i, y i) + 1 = ∑ i, x i := by
      conv => rhs; rw [← hy]
      simp [Pi.add_apply, sum_add_distrib, u, Pi.single_apply]
    have hy' := ih y ((tsub_le_self : x - u ≤ x).trans hx) (by omega)
    have ha := h.add hd (show y + u ≤ g by rw [hy]; exact hx)
    rw [hy] at ha
    have hs : (∑ i, slope f i * (x i : ℤ)) = (∑ i, slope f i * (y i : ℤ)) + slope f b := by
      conv => lhs; rw [← hy]
      simp [Pi.add_apply, mul_add, sum_add_distrib, u, Pi.single_apply, mul_ite]
    rw [hs]
    have hu' : slope f b = (f u : ℤ) - f 0 := rfl
    omega

/-- Evaluate one row containing the total vector and `d - 1` zero entries. -/
theorem total (h : RowEquations d g f k) (hd : 3 ≤ d) :
    (k : ℤ) = d * (f 0 : ℤ) + ∑ i, slope f i * g i := by
  have hg := h.affine hd g le_rfl
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hrow := h (Fin.cons g (fun _ : Fin n => 0)) (by simp [Fin.sum_univ_succ])
  simp [Fin.sum_univ_succ] at hrow
  rw [← hrow]
  push_cast
  linarith

/-- Evaluate the corner selected by the negative slopes. Its load supplies the nonnegative
coefficient of `d`. All other coefficients are nonnegative after the same substitution. -/
theorem coefficients (h : RowEquations d g f k) (hd : 3 ≤ d) :
    ∃ (a : ℕ) (p : β → ℕ), k = d * a + ∑ i, p i * g i := by
  let z : β → ℕ := fun i => if slope f i < 0 then g i else 0
  have hz : z ≤ g := by intro i; dsimp [z]; split <;> omega
  let p : β → ℕ := fun i => if slope f i < 0 then
    (d - 1) * (-slope f i).toNat else (slope f i).toNat
  have hp : ∀ i, (d : ℤ) * (slope f i * z i) + p i * (g i : ℤ) = slope f i * g i := by
    intro i
    dsimp [z, p]
    split
    · rename_i hneg
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
        Int.toNat_of_nonneg (by omega : 0 ≤ -slope f i)]
      ring
    · rename_i hpos
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ slope f i)]
      simp
  refine ⟨f z, p, ?_⟩
  have he : (k : ℤ) = d * (f z : ℤ) + ∑ i, p i * (g i : ℤ) := by
    rw [h.affine hd z hz, mul_add, mul_sum, add_assoc, ← sum_add_distrib,
      sum_congr rfl (fun i _ => hp i)]
    exact h.total hd
  exact_mod_cast he

end RowEquations

/-- **The finite test of §3.** Every nonnegative integral solution forces the count into any
additive monoid containing the degree and all the coordinates of the total vector. -/
theorem finite_test [Fintype β] {M : AddSubmonoid ℕ} (hd : 3 ≤ d)
    (hdM : d ∈ M) (hg : ∀ i, g i ∈ M) {f : (β → ℕ) → ℕ}
    (hf : RowEquations d g f k) : k ∈ M := by
  classical
  obtain ⟨a, p, rfl⟩ := hf.coefficients hd
  refine M.add_mem ?_ (M.sum_mem fun i _ => ?_)
  · simpa [smul_eq_mul, mul_comm] using M.nsmul_mem hdM a
  · simpa [smul_eq_mul] using M.nsmul_mem (hg i) (p i)

/-- The test is exact. Constant loads and coordinate projections realize all generators. -/
theorem rowEquations_iff [Fintype β] (hd : 3 ≤ d) :
    (∃ f, RowEquations d g f k) ↔ k ∈ AddSubmonoid.closure (insert d (Set.range g)) := by
  constructor
  · rintro ⟨f, hf⟩
    exact finite_test hd (AddSubmonoid.subset_closure (Set.mem_insert _ _))
      (fun i => AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) hf
  · intro hk
    induction hk using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      · exact ⟨fun _ => 1, fun _ _ => by simp⟩
      · refine ⟨fun z => z i, fun F hF => ?_⟩
        exact (Finset.sum_apply i univ F).symm.trans (congrFun hF i)
    | zero => exact ⟨fun _ => 0, fun _ _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf⟩ := hx
      obtain ⟨p, hp⟩ := hy
      exact ⟨fun z => f z + p z, fun F hF => by rw [sum_add_distrib, hf F hF, hp F hF]⟩

section Generators

variable {M : AddSubmonoid ℕ}

/-- One representative at or below each member in the same nonzero residue suffices. -/
theorem generates_of_residues (hM : d ∈ M) (hg : ∀ i, g i ∈ M)
    (hrep : ∀ n ∈ M, n % d ≠ 0 → ∃ i, g i % d = n % d ∧ g i ≤ n) :
    AddSubmonoid.closure (insert d (Set.range g)) = M := by
  let N := AddSubmonoid.closure (insert d (Set.range g))
  have hdN : d ∈ N := AddSubmonoid.subset_closure (Set.mem_insert _ _)
  have hmul : ∀ a : ℕ, d * a ∈ N := fun a => by
    simpa [smul_eq_mul, mul_comm] using N.nsmul_mem hdN a
  refine le_antisymm (AddSubmonoid.closure_le.mpr ?_) ?_
  · rintro n (rfl | ⟨i, rfl⟩)
    · exact hM
    · exact hg i
  · intro n hn
    change n ∈ N
    by_cases h : n % d = 0
    · have h1 := Nat.mod_add_div n d
      rw [h, zero_add] at h1
      exact h1 ▸ hmul (n / d)
    obtain ⟨i, hi, hle⟩ := hrep n hn h
    have hiN : g i ∈ N := AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have he : g i + d * (n / d - g i / d) = n := by
      have h1 := Nat.mod_add_div (g i) d
      have h2 := Nat.mod_add_div n d
      rw [Nat.mul_sub]
      omega
    exact he ▸ N.add_mem hiN (hmul _)

/-- The least member of a represented nonzero residue is positive. -/
theorem least_residue {r : ℕ} (hr : 0 < r) (h : ∃ n ∈ M, n % d = r) :
    ∃ n, 0 < n ∧ n ∈ M ∧ n % d = r ∧ ∀ x ∈ M, x % d = r → n ≤ x := by
  classical
  obtain ⟨hn, he⟩ := Nat.find_spec h
  refine ⟨Nat.find h, ?_, hn, he, fun x hx hx' => Nat.find_min' h ⟨hx, hx'⟩⟩
  exact lt_of_lt_of_le (he.symm ▸ hr) (Nat.mod_le _ _)

/-- **§3, choice of positive generators.** Use a least member of each represented nonzero
residue, or repeat `d` once if there are no such residues. -/
theorem positive_generators (hd : 0 < d) (hM : d ∈ M) :
    ∃ (t : ℕ) (g : Fin t → ℕ), 0 < t ∧ (∀ i, 0 < g i ∧ g i ∈ M) ∧
      AddSubmonoid.closure (insert d (Set.range g)) = M := by
  classical
  let R := {r : Fin d // 0 < r.val ∧ ∃ n ∈ M, n % d = r.val}
  rcases isEmpty_or_nonempty R with hR | hR
  · refine ⟨1, fun _ => d, Nat.zero_lt_one, fun _ => ⟨hd, hM⟩,
      generates_of_residues hM (fun _ => hM) ?_⟩
    intro n hn h
    exact (hR.false ⟨⟨n % d, Nat.mod_lt n hd⟩, Nat.pos_of_ne_zero h, n, hn, rfl⟩).elim
  have h : ∀ r : R, ∃ n, 0 < n ∧ n ∈ M ∧ n % d = r.val.val ∧
      ∀ x ∈ M, x % d = r.val.val → n ≤ x := fun r => least_residue r.property.1 r.property.2
  choose a ha using h
  let e := Fintype.equivFin R
  refine ⟨Fintype.card R, fun i => a (e.symm i), Fintype.card_pos,
    fun i => ⟨(ha _).1, (ha _).2.1⟩, generates_of_residues hM (fun i => (ha _).2.1) ?_⟩
  intro n hn hmod
  let r : R := ⟨⟨n % d, Nat.mod_lt n hd⟩, Nat.pos_of_ne_zero hmod, n, hn, rfl⟩
  refine ⟨e r, ?_⟩
  rw [e.symm_apply_apply]
  exact ⟨(ha r).2.2.1, (ha r).2.2.2 n hn rfl⟩

/-- **§6.1, the numerical case.** All nonzero residues are represented, with generators
`n i` indexed by their residue `i+1`. -/
theorem numerical_generators (hd : 0 < d) (hM : d ∈ M) (hfin : (M : Set ℕ)ᶜ.Finite) :
    ∃ n : Fin (d - 1) → ℕ,
      (∀ i, 0 < n i ∧ n i ∈ M ∧ n i % d = i.val + 1 ∧
        ∀ x ∈ M, x % d = i.val + 1 → n i ≤ x) ∧
      AddSubmonoid.closure (insert d (Set.range n)) = M := by
  obtain ⟨c, hc⟩ := hfin.bddAbove
  have h : ∀ i : Fin (d - 1), ∃ n, 0 < n ∧ n ∈ M ∧ n % d = i.val + 1 ∧
      ∀ x ∈ M, x % d = i.val + 1 → n ≤ x := by
    intro i
    refine least_residue (Nat.succ_pos _) ⟨i.val + 1 + d * (c + 1), ?_, ?_⟩
    · by_contra hnot
      have hh := hc (show i.val + 1 + d * (c + 1) ∈ (M : Set ℕ)ᶜ from hnot)
      have hl := Nat.le_mul_of_pos_left (c + 1) hd
      omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  choose n hn using h
  refine ⟨n, hn, generates_of_residues hM (fun i => (hn i).2.1) ?_⟩
  intro x hx hne
  have hlt := Nat.mod_lt x hd
  let i : Fin (d - 1) := ⟨x % d - 1, by omega⟩
  have hi : x % d = i.val + 1 := by dsimp [i]; omega
  exact ⟨i, (hn i).2.2.1.trans hi.symm, (hn i).2.2.2 x hx hi⟩

end Generators

section Charge

open scoped Classical

variable {V I : Type*} [TopologicalSpace V]

/-- A rational coordinate of the charge on clopens. Only clopen arguments are used.
The split identity is finite additivity for the two pieces of `U` cut out by `A`. -/
def ClopenCharge (μ : Set V → ℚ) : Prop :=
  ∀ U A : Set V, IsClopen U → IsClopen A → μ (U ∩ A) + μ (U \ A) = μ U

/-- Integrate a finite weighted cover with constant total load. The pieces can overlap,
and neither positivity nor countable additivity of the charge is required. -/
theorem ClopenCharge.integrate {μ : Set V → ℚ} (hμ : ClopenCharge μ)
    (A : I → Set V) (hA : ∀ i, IsClopen (A i)) (b : I → ℚ)
    (s : Finset I) (U : Set V) (hU : IsClopen U) (r : ℚ)
    (hr : ∀ x ∈ U, (∑ i ∈ s, if x ∈ A i then b i else 0) = r) :
    ∑ i ∈ s, b i * μ (U ∩ A i) = r * μ U := by
  induction s using Finset.induction_on generalizing U r with
  | empty =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · have h := hμ ∅ ∅ isClopen_empty isClopen_empty
      simp at h
      simp [h]
    · have h := hr x hx
      rw [sum_empty] at h
      simp [← h]
  | @insert a s ha ih =>
    have h₁ := ih (U ∩ A a) (hU.inter (hA a)) (r - b a) (by
      intro x hx
      have h := hr x hx.1
      rw [sum_insert ha, ite_eq_left hx.2] at h
      linarith)
    have h₂ := ih (U \ A a) (hU.diff (hA a)) r (by
      intro x hx
      have h := hr x hx.1
      rwa [sum_insert ha, ite_eq_right hx.2, zero_add] at h)
    have hsplit : (∑ i ∈ s, b i * μ (U ∩ A i)) =
        (∑ i ∈ s, b i * μ (U ∩ A a ∩ A i)) + ∑ i ∈ s, b i * μ ((U \ A a) ∩ A i) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have he : (U \ A a) ∩ A i = (U ∩ A i) \ A a := by ext; simp; tauto
      rw [← mul_add, he, Set.inter_right_comm U (A a) (A i),
        hμ (U ∩ A i) (A a) (hU.inter (hA i)) (hA a)]
    rw [sum_insert ha, hsplit, h₁, h₂, ← hμ U (A a) hU (hA a)]
    ring

namespace Graph

variable {G : Graph V I} {w : V → I → ℕ}

/-- The level set for an active color on a specified side. The levels through `k`
suffice since a nonnegative load cannot exceed its incident sum. -/
def loadPiece (G : Graph V I) (w : V → I → ℕ) (U : Set V) (p : I × Fin (k + 1)) : Set V :=
  {x | x ∈ U ∧ x ∈ G.active p.1 ∧ w x p.1 = p.2.val}

theorem loadPiece_clopen (hl : IsLocallyConstant w) {U : Set V} (hU : IsClopen U)
    (p : I × Fin (k + 1)) : IsClopen (G.loadPiece w U p) :=
  hU.inter ((G.clopen p.1).inter ((hl.comp fun y => y p.1).isClopen_fiber p.2.val))

variable [Fintype I]

theorem Perfect.bound (h : G.Perfect w k) (x : V) (i : I) : w x i ≤ k :=
  (single_le_sum (f := w x) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (h.total x)

/-- Each edge level on the left maps onto the corresponding level on the right. -/
theorem Perfect.image_loadPiece (h : G.Perfect w k) (p : I × Fin (k + 1)) :
    G.turn p.1 '' G.loadPiece w G.left p = G.loadPiece w G.leftᶜ p := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, ha, hb⟩, rfl⟩
    exact ⟨fun he => ((G.changes _ _ ha).mp he) hy,
      G.stays _ _ ha, (h.symm _ _ ha).trans hb⟩
  · rintro ⟨hx, ha, hb⟩
    exact ⟨_, ⟨(G.changes _ _ ha).mpr hx, G.stays _ _ ha, (h.symm _ _ ha).trans hb⟩,
      G.invol _ _⟩

/-- The weighted sum on either side is the matching count times the charge of that side. -/
theorem Perfect.integrate (h : G.Perfect w k) (hl : IsLocallyConstant w)
    {μ : Set V → ℚ} (hμ : ClopenCharge μ) {U : Set V} (hU : IsClopen U) :
    ∑ p : I × Fin (k + 1), (p.2.val : ℚ) * μ (G.loadPiece w U p) = k * μ U := by
  have htotal : ∀ x ∈ U, (∑ p : I × Fin (k + 1),
      if x ∈ G.loadPiece w U p then (p.2.val : ℚ) else 0) = k := by
    intro x hx
    rw [Fintype.sum_prod_type]
    have he : (∑ i, (w x i : ℚ)) = k := by exact_mod_cast h.total x
    refine Eq.trans (sum_congr rfl fun i _ => ?_) he
    by_cases ha : x ∈ G.active i
    · let a : Fin (k + 1) := ⟨w x i, Nat.lt_succ_of_le (h.bound x i)⟩
      rw [sum_eq_single a]
      · simp [loadPiece, a, hx, ha]
      · intro b _ hne
        exact ite_eq_right fun hb => hne (Fin.ext hb.2.2.symm)
      · simp
    · simp [loadPiece, ha, h.off x i ha]
  refine Eq.trans (sum_congr rfl fun p _ => ?_)
    (hμ.integrate _ (loadPiece_clopen hl hU) (fun p => p.2.val) univ U hU k htotal)
  rw [Set.inter_eq_right.mpr (show G.loadPiece w U p ⊆ U from fun _ hx => hx.1)]

/-- Equation (2) on a whole color, after adding its disjoint exceptional pieces.
Each occurrence of `z` in `F` contributes once, giving exactly its multiplicity `b_z(F)`.
The distinguished color and point for `z` are fixed before choosing the coordinate `F`. -/
def ChargeLaw (G : Graph V I) (d : ℕ) (g : β → ℕ) (c : (β → ℕ) → I)
    (x : (β → ℕ) → V) : Prop :=
  (∀ z ≤ g, x z ∈ G.left ∩ G.active (c z)) ∧
  ∀ F : Fin d → β → ℕ, ∑ j, F j = g → ∃ μ : Set V → ℚ, ClopenCharge μ ∧
    μ G.left - μ G.leftᶜ = 1 ∧
    ∀ i A, IsClopen A → A ⊆ G.active i ∩ G.left →
      μ A - μ (G.turn i '' A) =
        ∑ j, if c (F j) = i ∧ x (F j) ∈ A then (1 : ℚ) else 0

/-- Integrating the two incident sums and subtracting gives one common solution of (1).
It is the actual load at the distinguished edge for each vector. -/
theorem ChargeLaw.equations {x : (β → ℕ) → V} {c : (β → ℕ) → I}
    (h : G.ChargeLaw d g c x) (hw : G.Perfect w k) (hl : IsLocallyConstant w) :
    RowEquations d g (fun z => w (x z) (c z)) k := by
  intro F hF
  obtain ⟨μ, hμ, htotal, hcolor⟩ := h.2 F hF
  let A : I × Fin (k + 1) → Set V := G.loadPiece w G.left
  let B : I × Fin (k + 1) → Set V := G.loadPiece w G.leftᶜ
  let b (p : I × Fin (k + 1)) := (p.2.val : ℚ)
  have hdiff : ∀ p, μ (A p) - μ (B p) =
      ∑ j, if c (F j) = p.1 ∧ x (F j) ∈ A p then (1 : ℚ) else 0 := by
    intro p
    rw [show B p = G.turn p.1 '' A p from (hw.image_loadPiece p).symm]
    exact hcolor _ _ (loadPiece_clopen hl G.left_clopen p) fun _ hx => ⟨hx.2.1, hx.1⟩
  have heval : ∀ z ≤ g, (∑ p, b p * (if c z = p.1 ∧ x z ∈ A p then (1 : ℚ) else 0)) =
      (w (x z) (c z) : ℚ) := by
    intro z hz
    obtain ⟨hx, ha⟩ := h.1 z hz
    let a : I × Fin (k + 1) := (c z, ⟨_, Nat.lt_succ_of_le (hw.bound (x z) (c z))⟩)
    rw [sum_eq_single a]
    · simp [a, b, A, loadPiece, hx, ha]
    · intro p _ hne
      have hn : ¬(c z = p.1 ∧ x z ∈ A p) := by
        rintro ⟨hc, _, _, he⟩
        apply hne
        exact Prod.ext hc.symm (Fin.ext (he.symm.trans (congrArg (w (x z)) hc.symm)))
      rw [ite_eq_right hn, mul_zero]
    · simp
  have hq : (∑ j, (w (x (F j)) (c (F j)) : ℚ)) = k := by
    calc
      _ = ∑ j, ∑ p, b p * (if c (F j) = p.1 ∧ x (F j) ∈ A p then (1 : ℚ) else 0) :=
        sum_congr rfl fun j _ => (heval _ (entry_le_total hF j)).symm
      _ = ∑ p, b p * (μ (A p) - μ (B p)) := by
        rw [sum_comm]
        exact sum_congr rfl fun p _ => by rw [hdiff p, mul_sum]
      _ = k * μ G.left - k * μ G.leftᶜ := by
        simp only [mul_sub, sum_sub_distrib, b, A, B, hw.integrate hl hμ G.left_clopen,
          hw.integrate hl hμ G.left_clopen.compl]
      _ = k := by rw [← mul_sub, htotal, mul_one]
  exact_mod_cast hq

end Graph

/-- **§3, the clopen obstruction.** Given the charge differences of the construction,
every clopen perfect matching count belongs to `M`. -/
theorem charge_obstruction [Fintype β] [Fintype I] {G : Graph V I} {M : AddSubmonoid ℕ}
    (hd : 3 ≤ d) (hdM : d ∈ M) (hg : ∀ i, g i ∈ M)
    {x : (β → ℕ) → V} {c : (β → ℕ) → I} (h : G.ChargeLaw d g c x) :
    G.clopenSpectrum ≤ M := by
  rintro k ⟨w, hw, hl⟩
  exact finite_test hd hdM hg (h.equations hw hl)

/-- **§§8.1 and 9.** Locally constant vector marks with incident sum `g` realize
each generator on the graph by a coordinate projection. -/
theorem generators_le_clopenSpectrum [Fintype I] {G : Graph V I} (hreg : G.Regular d)
    {v : V → I → β → ℕ} (hv : G.Valid v) (hl : IsLocallyConstant v)
    (ht : ∀ a, ∑ i, v a i = g) :
    AddSubmonoid.closure (insert d (Set.range g)) ≤ G.clopenSpectrum := by
  apply AddSubmonoid.closure_le.mpr
  rintro n (rfl | ⟨b, rfl⟩)
  · exact G.degree_mem hreg
  · refine ⟨fun a i => v a i b, ⟨⟨?_, ?_⟩, ?_⟩, hl.comp (fun u i => u i b)⟩
    · exact fun a i ha => congrFun (hv.off a i ha) b
    · exact fun a i ha => congrFun (hv.symm a i ha) b
    · exact fun a => (Finset.sum_apply b univ (v a)).symm.trans (congrFun (ht a) b)

/-- **§8.1, using a completed vector labeling.** On any regular graph with the charge
law, locally constant vector marks with incident sum `g` give the reverse inclusion.
The construction of such a labeled forest is a separate requirement. -/
theorem clopenSpectrum_of_marks [Fintype β] [Fintype I] {G : Graph V I}
    (hd : 3 ≤ d) (hreg : G.Regular d)
    {x : (β → ℕ) → V} {c : (β → ℕ) → I} (h : G.ChargeLaw d g c x)
    {v : V → I → β → ℕ} (hv : G.Valid v) (hl : IsLocallyConstant v)
    (ht : ∀ a, ∑ i, v a i = g) :
    G.clopenSpectrum = AddSubmonoid.closure (insert d (Set.range g)) :=
  le_antisymm
    (charge_obstruction hd (AddSubmonoid.subset_closure (Set.mem_insert _ _))
      (fun i => AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) h)
    (generators_le_clopenSpectrum hreg hv hl ht)

end Charge

section Multiplicity

open scoped Classical

/-- Coordinate `F` of the vector `b z` in §3. -/
noncomputable def occurrences (F : Fin d → β → ℕ) (z : β → ℕ) : ℚ :=
  ∑ j, if F j = z then 1 else 0

variable [Fintype β] [DecidableEq β]

/-- Grouping the row sum by vector gives exactly the left hand side of (1). -/
theorem sum_occurrences {F : Fin d → β → ℕ} (hF : ∑ j, F j = g)
    (f : (β → ℕ) → ℚ) :
    ∑ z ∈ Iic g, occurrences F z * f z = ∑ j, f (F j) := by
  simp only [occurrences, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_Iic.mpr (entry_le_total hF j))]

/-- The charges of all the terminal deficit classes add up to `d` in each coordinate. -/
theorem total_occurrences {F : Fin d → β → ℕ} (hF : ∑ j, F j = g) :
    ∑ z ∈ Iic g, occurrences F z = d := by
  simpa using sum_occurrences hF (fun _ => 1)

/-- Equation (1) over the rationals and the natural-number row sums are equivalent. -/
theorem rowEquations_iff_occurrences {f : (β → ℕ) → ℕ} :
    RowEquations d g f k ↔
      ∀ F : Fin d → β → ℕ, ∑ j, F j = g → ∑ z ∈ Iic g, occurrences F z * f z = k := by
  constructor
  · intro h F hF
    rw [sum_occurrences hF]
    exact_mod_cast h F hF
  · intro h F hF
    have he := h F hF
    rw [sum_occurrences hF] at he
    exact_mod_cast he

end Multiplicity

section ExceptionalMaps

open scoped Classical

variable {V I : Type*} [TopologicalSpace V] {G : Graph V I}

/-- Derive the color law from the exceptional maps in (2). Each exceptional domain
`P z` is clopen. Within a color the domains are disjoint. A set away from these
pieces moves without charge difference. The formula is needed on each clopen
subset of an exceptional piece, including sets missing its distinguished point. -/
theorem Graph.ChargeLaw.of_exceptions [Fintype β]
    (c : (β → ℕ) → I) (x : (β → ℕ) → V) (P : (β → ℕ) → Set V)
    (hP : ∀ z ≤ g, IsClopen (P z) ∧ x z ∈ P z ∧ P z ⊆ G.left ∩ G.active (c z))
    (hdisj : ∀ z ≤ g, ∀ u ≤ g, c z = c u → z ≠ u → Disjoint (P z) (P u))
    (hcoord : ∀ F : Fin d → β → ℕ, ∑ j, F j = g → ∃ μ : Set V → ℚ,
      ClopenCharge μ ∧ μ G.left - μ G.leftᶜ = 1 ∧
      (∀ z ≤ g, ∀ U, IsClopen U → U ⊆ P z →
        μ U - μ (G.turn (c z) '' U) = if x z ∈ U then occurrences F z else 0) ∧
      ∀ i U, IsClopen U → U ⊆ G.active i ∩ G.left →
        (∀ z ≤ g, c z = i → Disjoint U (P z)) → μ U = μ (G.turn i '' U)) :
    G.ChargeLaw d g c x := by
  classical
  refine ⟨fun z hz => (hP z hz).2.2 (hP z hz).2.1, fun F hF => ?_⟩
  obtain ⟨μ, hμ, htotal, hex, hord⟩ := hcoord F hF
  refine ⟨μ, hμ, htotal, fun i => ?_⟩
  let D := (Iic g).filter fun z => c z = i
  have hD : ∀ z, z ∈ D ↔ z ≤ g ∧ c z = i := fun z => by simp [D]
  have key : ∀ s : Finset (β → ℕ), s ⊆ D → ∀ U, IsClopen U → U ⊆ G.active i ∩ G.left →
      (∀ z ∈ D, z ∉ s → Disjoint U (P z)) →
      μ U - μ (G.turn i '' U) =
        ∑ j, if c (F j) = i ∧ x (F j) ∈ U then (1 : ℚ) else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ U hU hu h
      rw [hord i U hU hu (fun z hz hc => h z ((hD _).2 ⟨hz, hc⟩) (notMem_empty _)), sub_self]
      symm
      refine sum_eq_zero fun j _ => ite_eq_right (fun he => ?_)
      have hj := entry_le_total hF j
      exact Set.disjoint_left.mp (h _ ((hD _).2 ⟨hj, he.1⟩) (notMem_empty _))
        he.2 (hP _ hj).2.1
    | @insert z s _ ih =>
      intro hs U hU hu h
      obtain ⟨hz, hc⟩ := (hD z).mp (hs (mem_insert_self _ _))
      obtain ⟨hp, hx, _⟩ := hP z hz
      have h₁ := hex z hz (U ∩ P z) (hU.inter hp) Set.inter_subset_right
      rw [hc, Set.mem_inter_iff, and_iff_left hx] at h₁
      have h₂ := ih (fun _ hy => hs (mem_insert_of_mem hy)) (U \ P z) (hU.diff hp)
        (Set.sdiff_subset.trans hu) (by
          intro u hu' hus
          by_cases he : u = z
          · subst u
            exact Set.disjoint_left.mpr fun _ hy hyp => hy.2 hyp
          · exact (h u hu' (fun hmem => (mem_insert.mp hmem).elim he hus)).mono_left Set.sdiff_subset)
      have him : ∀ A : Set V, IsClopen A → IsClopen (G.turn i '' A) :=
        fun _ hA => ⟨(G.turn i).isClosedMap _ hA.1, (G.turn i).isOpenMap _ hA.2⟩
      have h₃ := hμ (G.turn i '' U) (G.turn i '' P z) (him U hU) (him _ hp)
      rw [← Set.image_inter (G.turn i).injective, ← Set.image_sdiff (G.turn i).injective] at h₃
      rw [← hμ U (P z) hU hp, ← h₃, add_sub_add_comm, h₁, h₂]
      have heq : (if x z ∈ U then occurrences F z else 0) =
          ∑ j, if F j = z ∧ x z ∈ U then (1 : ℚ) else 0 := by
        by_cases hxU : x z ∈ U
        · rw [ite_eq_left hxU]
          unfold occurrences
          refine sum_congr rfl fun j _ => ?_
          by_cases hj : F j = z <;> simp [hj, hxU]
        · simp [hxU]
      rw [heq, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases hjz : F j = z
      · simp [hjz, hc, hx]
      by_cases hjc : c (F j) = i
      · have hj := entry_le_total hF j
        have hn : x (F j) ∉ P z := fun hm =>
          Set.disjoint_left.mp (hdisj _ hj z hz (hjc.trans hc.symm) hjz) (hP _ hj).2.1 hm
        simp [hjz, hjc, hn]
      · simp [hjz, hjc]
  exact fun U hU hu => key D Subset.rfl U hU hu fun _ hz h => (h hz).elim

end ExceptionalMaps

section Examples

/-- With one coordinate the test reduces to a linear combination of two generators. -/
theorem one_coordinate {b : ℕ} (hd : 3 ≤ d) :
    (∃ f, RowEquations d (fun _ : Unit => b) f k) ↔ ∃ a p : ℕ, k = d * a + p * b := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨a, p, he⟩ := hf.coefficients hd
    exact ⟨a, p (), by simpa using he⟩
  · rintro ⟨a, p, rfl⟩
    refine ⟨fun z => a + p * z (), fun F hF => ?_⟩
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum,
      ← Finset.sum_apply () univ F, hF]

/-- In the last example of §3 the equations exclude 2 and all odd counts. -/
theorem four_six_example :
    (∃ f, RowEquations 4 (fun _ : Unit => 6) f k) ↔ k = 0 ∨ (4 ≤ k ∧ k % 2 = 0) := by
  rw [one_coordinate (by decide)]
  constructor
  · rintro ⟨a, p, he⟩
    omega
  · rintro (rfl | ⟨hk, he⟩)
    · exact ⟨0, 0, rfl⟩
    · by_cases h : k % 4 = 0
      · exact ⟨k / 4, 0, by omega⟩
      · exact ⟨(k - 6) / 4, 1, by omega⟩

/-- The least positive nonzero-residue counts for the clopen test of Figure 1. -/
theorem three_seven_example :
    (∃ f, RowEquations 3 (fun _ : Unit => 7) f k) ↔
      k % 3 = 0 ∨ (k % 3 = 1 ∧ 7 ≤ k) ∨ (k % 3 = 2 ∧ 14 ≤ k) := by
  rw [one_coordinate (by decide)]
  constructor
  · rintro ⟨a, p, he⟩
    by_cases h : p ≤ 1
    · interval_cases p <;> omega
    · omega
  · rintro (h | h | h)
    · exact ⟨k / 3, 0, by omega⟩
    · exact ⟨(k - 7) / 3, 1, by omega⟩
    · exact ⟨(k - 14) / 3, 2, by omega⟩

end Examples

end Paper2
