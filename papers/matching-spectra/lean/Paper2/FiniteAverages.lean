import Mathlib.Algebra.Order.BigOperators.Expect
import Paper2.Obstruction

/-! # Rational frequencies on a product of finite groups

Every clopen is determined by a finite prefix. We count the fraction
of prefixes in the clopen by extending them by the identity. To compare
two sufficient prefix lengths we average the indicator on products of
the two extensions, summing in both orders.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace Paper2.Frequencies

variable (D : ℕ → Type)

private def Reads (n : ℕ) (U : Set (∀ j, D j)) : Prop :=
  ∀ x y, (∀ j < n, x j = y j) → (x ∈ U ↔ y ∈ U)

private theorem finite_prefix [∀ j, Fintype (D j)]
    [∀ j, TopologicalSpace (D j)] [∀ j, DiscreteTopology (D j)]
    {U : Set (∀ j, D j)} (hU : IsClopen U) :
    ∃ n, Reads D n U := by
  let X := ∀ j, D j
  let A (n : ℕ) : Set (X × X) :=
    {p | p.1 ∈ U ∧ p.2 ∉ U ∧ ∀ j < n, p.1 j = p.2 j}
  have closed (n : ℕ) : IsClosed (A n) := by
    have h : IsClosed {p : X × X | ∀ j < n, p.1 j = p.2 j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply j).comp continuous_fst)
          ((continuous_apply j).comp continuous_snd)
    exact (hU.1.preimage continuous_fst).inter ((hU.compl.1.preimage continuous_snd).inter h)
  obtain ⟨n,hn⟩ : ∃ n, ¬ (A n).Nonempty := by
    by_contra! h
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
      (fun _ _ he => ⟨he.1,he.2.1,fun j hj => he.2.2 j (by omega)⟩) h
      (closed 0).isCompact closed
    replace hp := Set.mem_iInter.mp hp
    have e : p.1 = p.2 := funext fun j => (hp (j+1)).2.2 j (by omega)
    exact (hp 0).2.1 (e ▸ (hp 0).1)
  exact ⟨n,fun x y h => ⟨fun hx => byContradiction fun hy => hn ⟨(x,y),hx,hy,h⟩,
    fun hy => byContradiction fun hx => hn ⟨(y,x),hy,hx,fun j hj => (h j hj).symm⟩⟩⟩

variable [∀ j, Group (D j)] [∀ j, Fintype (D j)]

private abbrev Prefix (n : ℕ) := (i : Fin n) → D i.val

private def project (n : ℕ) : (∀ j, D j) →* Prefix D n where
  toFun x i := x i.val
  map_one' := rfl
  map_mul' _ _ := rfl

private def pad (n : ℕ) (u : Prefix D n) (j : ℕ) : D j :=
  if h : j < n then u ⟨j,h⟩ else 1

private def average (n : ℕ) (U : Set (∀ j, D j)) : ℚ :=
  𝔼 u : Prefix D n, if pad D n u ∈ U then (1 : ℚ) else 0

private theorem left_average {n : ℕ} {U : Set (∀ j, D j)} (h : Reads D n U)
    (a : ∀ j, D j) :
    (𝔼 u : Prefix D n, if a * pad D n u ∈ U then (1 : ℚ) else 0) = average D n U := by
  refine Fintype.expect_equiv (Equiv.mulLeft (project D n a)) _ _ (fun u => ?_)
  apply if_congr (h _ _ ?_) rfl rfl
  intro j hj
  simp [pad,hj,project]

private theorem right_average {n : ℕ} {U : Set (∀ j, D j)} (h : Reads D n U)
    (a : ∀ j, D j) :
    (𝔼 u : Prefix D n, if pad D n u * a ∈ U then (1 : ℚ) else 0) = average D n U := by
  refine Fintype.expect_equiv (Equiv.mulRight (project D n a)) _ _ (fun u => ?_)
  apply if_congr (h _ _ ?_) rfl rfl
  intro j hj
  simp [pad,hj,project]

private theorem compatible {n m : ℕ} {U : Set (∀ j, D j)}
    (hn : Reads D n U) (hm : Reads D m U) : average D n U = average D m U := by
  calc
    average D n U = 𝔼 v : Prefix D m, 𝔼 u : Prefix D n,
        if pad D m v * pad D n u ∈ U then (1 : ℚ) else 0 := by
          simp_rw [left_average D hn, Fintype.expect_const]
    _ = 𝔼 u : Prefix D n, 𝔼 v : Prefix D m,
        if pad D m v * pad D n u ∈ U then (1 : ℚ) else 0 := Finset.expect_comm _ _ _
    _ = average D m U := by simp_rw [right_average D hm, Fintype.expect_const]

variable [∀ j, TopologicalSpace (D j)] [∀ j, DiscreteTopology (D j)]

/-- A normalized nonnegative rational charge, invariant under all left translations. -/
theorem uniform :
    ∃ μ : Set ((j : ℕ) → D j) → ℚ, ClopenCharge μ ∧ μ Set.univ = 1 ∧ μ ∅ = 0 ∧
      (∀ U, 0 ≤ μ U) ∧ ∀ (a : ∀ j, D j) U, IsClopen U → μ ((fun x => a * x) ⁻¹' U) = μ U := by
  have len (U : Set (∀ j, D j)) : ∃ n, IsClopen U → Reads D n U := by
    by_cases h : IsClopen U
    · obtain ⟨n,hn⟩ := finite_prefix D h
      exact ⟨n,fun _ => hn⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose n hn using len
  let μ (U : Set (∀ j, D j)) := average D (n U) U
  have eval {U : Set (∀ j, D j)} (hU : IsClopen U) {m : ℕ} (h : Reads D m U) :
      μ U = average D m U := compatible D (hn U hU) h
  refine ⟨μ,?_,?_,?_,?_,?_⟩
  · intro U A hU hA
    let m := n U + n A
    have u : Reads D m U := fun x y h => hn U hU x y (fun j hj => h j (by unfold m; omega))
    have a : Reads D m A := fun x y h => hn A hA x y (fun j hj => h j (by unfold m; omega))
    have i : Reads D m (U ∩ A) := fun x y h => and_congr (u x y h) (a x y h)
    have d : Reads D m (U \ A) := fun x y h => and_congr (u x y h) (not_congr (a x y h))
    rw [eval (hU.inter hA) i,eval (hU.diff hA) d,eval hU u]
    unfold average
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl (fun w _ => ?_)
    by_cases hw : pad D m w ∈ U <;> by_cases ha : pad D m w ∈ A <;> simp [hw,ha]
  · simp [μ,average]
  · simp [μ,average]
  · intro U
    apply Finset.expect_nonneg
    intro w _
    split <;> norm_num
  · intro a U hU
    have c : Continuous (fun x : ∀ j, D j => a * x) := continuous_pi fun j =>
      (continuous_of_discreteTopology (f := fun y : D j => a j * y)).comp (continuous_apply j)
    have r : Reads D (n U) ((fun x => a * x) ⁻¹' U) := by
      intro x y h
      exact hn U hU (a*x) (a*y) (fun j hj => congrArg (a j * ·) (h j hj))
    rw [eval (hU.preimage c) r]
    exact left_average D (hn U hU) a

end Paper2.Frequencies
