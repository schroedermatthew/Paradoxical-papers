import LampQueries.Fair

/-! # §5. A strict minimum has probability at most the reciprocal population -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LampQueries.Fair

variable {I : Type} [Fintype I] {d : ℕ} {addr : I × Fin d → W}

def tied (addr : I × Fin d → W) : Set X :=
  {x | ∃ i j, i ≠ j ∧ key addr x i = key addr x j}

theorem tie_bound (inj : Function.Injective addr) :
    ν.real (tied addr) ≤ (Fintype.card I : ℝ)^2 / 2^d := by
  let E := fun p : I × I => {x | p.1 ≠ p.2 ∧ key addr x p.1 = key addr x p.2}
  have sub : tied addr ⊆ ⋃ p, E p := by
    rintro x ⟨i,j,h⟩
    exact Set.mem_iUnion.mpr ⟨(i,j),h⟩
  refine ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le E)).trans ?_
  apply le_trans (b := ∑ _ : I × I, 1/(2:ℝ)^d)
  · refine sum_le_sum fun p _ => ?_
    by_cases h : p.1 = p.2
    · simp [E,h]
    refine (measureReal_mono ?_).trans (equal_key inj h)
    exact fun _ e => e.2
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,sq,mul_one_div]

def wins (addr : I × Fin d → W) (i : I) :=
  {x | ∀ j, i ≠ j → key addr x i < key addr x j}

def best (d : ℕ) (i : I) (y : I × Fin d → Bool) :=
  ∀ j, i ≠ j → value (fun k => y (i,k)) < value (fun k => y (j,k))

theorem symmetric (inj : Function.Injective addr) (i j : I) :
    ν.real (wins addr i) = ν.real (wins addr j) := by
  let e := Equiv.swap i j
  let w := fun z : I × Fin d => (e z.1,z.2)
  have embed : Function.Injective (addr ∘ w) := by
    apply inj.comp
    exact fun _ _ h => Prod.ext (e.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have a : wins addr i = {x | best d i (fun k => x (addr k))} := rfl
  have b : wins addr j = {x | best d i (fun k => x ((addr ∘ w) k))} := by
    ext x
    change (∀ l, j ≠ l → key addr x j < key addr x l) ↔
      ∀ l, i ≠ l → key addr x (e i) < key addr x (e l)
    rw [show j = e i from (Equiv.swap_apply_left _ _).symm]
    constructor
    · exact fun h l ne => h _ (e.injective.ne ne)
    intro h l ne
    obtain ⟨k,rfl⟩ := e.surjective l
    exact h _ (fun p => ne (congrArg e p))
  rw [a,b,pullback inj,pullback embed]

theorem win_bound (inj : Function.Injective addr) (i : I) :
    ν.real (wins addr i) ≤ 1/(Fintype.card I:ℝ) := by
  have m (j : I) : MeasurableSet (wins addr j) :=
    (projection inj).measurable (Set.toFinite {x | best d j x}).measurableSet
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint (wins addr) := by
    intro j _ k _ ne
    exact Set.disjoint_left.mpr fun _ h g => (h k ne).not_ge (g j ne.symm).le
  have h := measureReal_biUnion_finset (μ := ν) dis (fun j _ => m j)
  have c : 0 < (Fintype.card I : ℝ) := by
    have : Nonempty I := ⟨i⟩
    positivity
  rw [le_div_iff₀ c,mul_comm]
  apply le_trans _ (h.symm.trans_le measureReal_le_one)
  exact le_of_eq (by rw [sum_congr rfl (fun j _ => symmetric inj j i),sum_const,
    card_univ,nsmul_eq_mul])

end LampQueries.Fair
