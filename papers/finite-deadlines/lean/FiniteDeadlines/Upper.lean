import FiniteDeadlines.Category

/-! §3.2. The simultaneous upper bound in Theorem B, with orbit-invariant
schedules and a separate right Reiter sequence for each entry. -/
noncomputable section
open Set Filter Topology MulAction
open scoped Classical
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]

def Lower (B : Balls G) (X : Type*) [MulAction G X] [TopologicalSpace X]
    [MeasurableSpace X] := ∀ {Y : Set X}, ¬ IsMeagre Y → ∀ {d}, AsdimB B Y d → AsdimGroup B d

def optimal (B : Balls G) :=
  if h : ∃ d, AsdimGroup B d then 1/((Nat.find h : ℝ)+1) else 0

variable [Countable G] [StandardBorelSpace X] [ContinuousConstSMul G X]
    {B : Balls G}

/-- The countable family of strict threshold tests removes every point
above the next possible reciprocal dimension. -/
theorem residual_next (lower : Lower B X) {μ : ℕ → Sample G} (r : Reiter μ)
    {P : ℕ → Setoid X} (adm : ∀ n, Admissible G (P n))
    {d} (miss : ¬ AsdimGroup B d) (q : Bool) :
    ∀ᶠ x in residual X, entry q μ P x ≤ 1/((d:ℝ)+2) := by
  let β (k : ℕ) := 1/((d:ℝ)+2) + 1/((k:ℝ)+1)
  let Y (k N : ℕ) := {x | ∀ n ≥ N, β k ≤ (μ n).M (P n) x}
  have null (k N) : IsMeagre (Y k N) := by
    by_contra big
    apply miss
    apply lower big
    have borel : MeasurableSet (Y k N) :=
      (Measurable.forall fun n : ℕ => measurable_const.imp
        (measurable_const.le' ((μ n).measurable_scores _ (adm n).test).1)).setOf
    exact lemma1 B r adm borel d
      (show 1/((d:ℝ)+2) < β k by unfold β; exact lt_add_of_pos_right _ (by positivity))
      N fun _ h => h
  have all : ∀ᶠ x in residual X, ∀ k N, x ∉ Y k N :=
    eventually_countable_forall.mpr fun k => eventually_countable_forall.mpr (null k)
  filter_upwards [all] with x hx
  by_contra! hi
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hi)
  have e : β k < entry q μ P x := by unfold β; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (entry_tail e)
  exact hx k N fun n hn => (hN n hn).le

theorem residual_upper (lower : Lower B X) {μ : ℕ → Sample G} (r : Reiter μ)
    {P : ℕ → Setoid X} (adm : ∀ n, Admissible G (P n)) (q : Bool) :
    ∀ᶠ x in residual X, entry q μ P x ≤ optimal B := by
  unfold optimal
  split
  · rename_i ex
    cases e : Nat.find ex with
    | zero => exact Eventually.of_forall fun x => by simpa using (entry_range q μ P x).2
    | succ d =>
      have miss := Nat.find_min ex (show d < Nat.find ex by omega)
      simpa [Nat.cast_succ,add_assoc,one_add_one_eq_two] using residual_next lower r adm miss q
  rename_i bad
  have all : ∀ᶠ x in residual X, ∀ d : ℕ, entry q μ P x ≤ 1/((d:ℝ)+2) :=
    eventually_countable_forall.mpr fun d => residual_next lower r adm (fun h => bad ⟨d,h⟩) q
  filter_upwards [all] with x hx
  by_contra! hi
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hi
  exact (hx k).not_gt ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hk)

variable [BaireSpace X] [Nonempty X]

def Upper (B : Balls G) (X : Type*) [MulAction G X] [TopologicalSpace X]
    [MeasurableSpace X] :=
  ∀ (μ : ℕ → ℕ → Sample G), (∀ j, Reiter (μ j)) →
  ∀ (P : ℕ → ℕ → Setoid X), (∀ j i, Admissible G (P j i)) →
  ∀ (t : ℕ → ℕ → X → ℕ), (∀ j n, Measurable (t j n)) →
    (∀ j n (g : G) x, t j n (g • x) = t j n x) →
    ∃ S : Set X, MeasurableSet S ∧ S ∈ residual X ∧ StableSet G S ∧
      ∀ x ∈ S, ∀ j q, entry q (μ j) (fun n => P j (t j n x)) x ≤ optimal B

theorem theoremB_upper (lower : Lower B X) (trans : TransitiveOpens G X) : Upper B X := by
  intro μ r P adm t mt inv
  choose u hu using fun j n => constant_residual trans (mt j n) (inv j n)
  have eq : ∀ᶠ x in residual X, ∀ j n, t j n x = u j n :=
    eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr (hu j)
  have up : ∀ᶠ x in residual X, ∀ j q, entry q (μ j) (fun n => P j (u j n)) x ≤ optimal B :=
    eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun q =>
      residual_upper lower (r j) (P := fun n => P j (u j n)) (fun n => adm j _) q
  apply invariant_core G
  filter_upwards [eq,up] with x hx he
  intro j q
  simp_rw [hx]
  exact he j q

theorem theoremB_upper_minimal [CompactSpace X] [T2Space X] (B : Balls G)
    (minimal : MinimalOrbits G X) (free : Free G X) : Upper B X :=
  theoremB_upper (fun {_} big {_} dim => lemma3_minimal minimal free dim.1 big dim.asdim) minimal.transitive

theorem theoremB_upper_shift [Infinite G] (B : Balls G) : Upper B (Binary.part G) :=
  theoremB_upper (fun {_} big {_} dim => Binary.lemma3_shift dim.1 big dim.asdim) Binary.transitive

end FiniteDeadlines
