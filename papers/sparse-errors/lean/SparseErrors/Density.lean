import SparseErrors.Stages
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field

/-! Section 4.1. Finite enlargements of left Følner sets and the uniform
    density conclusion for errors in the increasing union. -/

namespace SparseErrors
open scoped Classical Pointwise symmDiff
open Filter Topology

variable {G X : Type*} [Group G] [MulAction G X]

/-- The symmetric difference of a left translate with the sample. -/
noncomputable def boundary (g : G) (B : Finset G) : Finset G :=
  (B.image fun b => g * b) ∆ B

/-- The left Følner condition in Section 1, including nonempty samples. -/
structure LeftFolner (B : ℕ → Finset G) : Prop where
  nonempty : ∀ j, (B j).Nonempty
  tends : ∀ g, Tendsto (fun j => ((boundary g (B j)).card : ℝ) / (B j).card) atTop (𝓝 0)

/-- The gain in the sample is bounded by the sum of the boundary sizes. -/
theorem enlarged_card (L B : Finset G) :
    (L * B).card ≤ B.card + ∑ g ∈ L, (boundary g B).card := by
  have hs : L * B ⊆ B ∪ L.biUnion (fun g => boundary g B) := by
    intro u hu
    obtain ⟨g, hg, b, hb, rfl⟩ := Finset.mem_mul.mp hu
    by_cases hp : g * b ∈ B
    · exact Finset.mem_union_left _ hp
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨g, hg, Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_image.mpr ⟨b, hb, rfl⟩, hp⟩)⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))

variable {B : ℕ → Finset G}

/-- Section 4.1, |LB|/|B| tends to one for fixed L containing the identity. -/
theorem LeftFolner.enlarged (hf : LeftFolner B) (L : Finset G) (hone : 1 ∈ L) :
    Tendsto (fun j => ((L * B j).card : ℝ) / (B j).card) atTop (𝓝 1) := by
  have hsum := tendsto_finsetSum (f := fun g j => ((boundary g (B j)).card : ℝ) / (B j).card)
    (a := fun _ => (0 : ℝ)) L (fun g _ => hf.tends g)
  have hu := (tendsto_const_nhds (x := (1 : ℝ))).add hsum
  simp only [Finset.sum_const_zero, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · intro j
    have hb : (0 : ℝ) < (B j).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hf.nonempty j))
    rw [le_div_iff₀ hb, one_mul, Nat.cast_le]
    apply Finset.card_le_card
    exact fun g hg => Finset.mem_mul.mpr ⟨1, hone, g, hg, one_mul _⟩
  · intro j
    have hb : (0 : ℝ) < (B j).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hf.nonempty j))
    have h := Nat.cast_le (α := ℝ) |>.mpr (enlarged_card L (B j))
    rw [Nat.cast_add, Nat.cast_sum] at h
    have hd := (div_le_div_iff_of_pos_right hb).mpr h
    rwa [add_div, div_self hb.ne', Finset.sum_div] at hd

/-- The supremum in (3), with the sample indexed by elements of the group. -/
noncomputable def density (C : Set X) (D : Finset G) : ℝ :=
  sSup (Set.range fun x : X => (visits C D (fun g => g • x) : ℝ) / D.card)

theorem density_nonneg (C : Set X) (D : Finset G) : 0 ≤ density C D := by
  apply Real.sSup_nonneg
  rintro _ ⟨x, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The finite sample bound in the proof of Theorem B(a). -/
theorem density_le {L D : Finset G} {C A U : Set X} {h : ℕ} {m : X → X → ℝ}
    (t : IsTransfer L C A h m) (hs : U ⊆ C) (hd : D.Nonempty) :
    density U D ≤ ((L * D).card : ℝ) / D.card / h := by
  have hh : (0 : ℝ) < h := Nat.cast_pos.mpr t.positive
  have hb : (0 : ℝ) < D.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hd)
  refine Real.sSup_le ?_ (div_nonneg (div_nonneg (Nat.cast_nonneg _) hb.le) hh.le)
  rintro _ ⟨x, rfl⟩
  have hv : visits U D (fun g => g • x) ≤ visits C D (fun g => g • x) := by
    apply Finset.card_le_card
    intro g hg
    obtain ⟨hg, hu⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨hg, hs hu⟩
  have hc := (Nat.mul_le_mul_left h hv).trans
    ((lemma3 t D x).trans (Finset.card_filter_le _ _))
  rw [le_div_iff₀ hh, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hb, mul_comm,
    ← Nat.cast_mul, Nat.cast_le]
  exact hc

/-- A fixed transfer gives an eventual bound for every threshold above 1/h. -/
theorem eventually_density_lt {L : Finset G} {C A U : Set X} {h : ℕ} {m : X → X → ℝ}
    (t : IsTransfer L C A h m) (hs : U ⊆ C) (hone : 1 ∈ L)
    (hf : LeftFolner B) {ε : ℝ} (he : 1 / (h : ℝ) < ε) :
    ∀ᶠ j in atTop, density U (B j) < ε := by
  have ht := ((hf.enlarged L hone).div_const (h : ℝ)).eventually_lt tendsto_const_nhds he
  exact ht.mono fun j hj => (density_le t hs (hf.nonempty j)).trans_lt hj

/-- Theorem B(a) from (4) for A₀ = X. Each n uses one finite Lₙ independent
    of the sample point and j. The limit concerns the same union for all T. -/
theorem theoremB_a (R : ℕ → X → X → Prop) (T L : ℕ → Finset G)
    (inc : Monotone T) (exh : ∀ g, ∃ n, g ∈ T n) (hone : ∀ n, 0 < n → 1 ∈ L n)
    (stages : ∀ n, 0 < n → ∃ m, IsTransfer (L n) (errors (R n) (T n)) Set.univ n m)
    (S : Finset G) (B : ℕ → Finset G) (hf : LeftFolner B) :
    Tendsto (fun j => density (errors (unionRel R) S) (B j)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le (density_nonneg _ _), ?_⟩
  intro ε he
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨n, hs, hn⟩ := ((eventually_covers T inc exh S).and (eventually_ge_atTop k)).exists
  have hε := hk.trans_le (Nat.cast_le.mpr hn)
  have hn' := (one_div_pos.mpr he).trans hε
  have hp := Nat.cast_pos.mp hn'
  obtain ⟨m, hm⟩ := stages n hp
  exact eventually_density_lt hm (errors_mono (fun _ _ hxy => ⟨n, hxy⟩) hs) (hone n hp) hf
    ((one_div_lt hn' he).mpr hε)

end SparseErrors
