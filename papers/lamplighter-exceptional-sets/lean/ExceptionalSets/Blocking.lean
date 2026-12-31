import ExceptionalSets.Paths

/-! # §2. Accepted paths and the blocking contradiction -/

open Set Filter Topology
noncomputable section
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p}

/-- Only coverage of the two neighbors on a comeager domain is needed. -/
structure Stages (T : Pair p) where
  H : ℕ → Setoid ℤ_[p]
  inc : ∀ {i j}, i ≤ j → ∀ x y, (H i).r x y → (H j).r x y
  finite : ∀ n x, {y | (H n).r x y}.Finite
  good : ∀ n, BaireMeasurableSet {x | ∀ b, (H n).r x (T b x)}
  cover : ∀ᶠ x in residual ℤ_[p], ∃ n, ∀ b, (H n).r x (T b x)

namespace Stages
variable (H : Stages T)
def W (n : ℕ) := {x | ∀ b, (H.H n).r x (T b x)}

def F := exceptional H.W

theorem increasing : Monotone H.W :=
  fun _ _ e _ h b => H.inc e _ _ (h b)

/-- The reverse step needs the bound at its endpoint. -/
theorem follows (w : Path T) (m : ℕ) (x : ℤ_[p])
    (good : ∀ i, i ≤ w.len → w.atTime i x ∈ H.W m) :
    (H.H m).r x (w.atTime w.len x) := by
  suffices ∀ i, i ≤ w.len → (H.H m).r x (w.atTime i x) from this _ le_rfl
  intro i hi
  induction i with
  | zero => rw [w.start]
  | succ i ih =>
    refine (H.H m).trans (ih (by omega)) ?_
    obtain ⟨b,e|e⟩ := w.step i hi
    · rw [e]; exact good i (by omega) b
    · apply (H.H m).symm
      rw [e]
      exact good (i+1) hi b

theorem blocks : Blocks T H.F := by
  intro s _ w δ ret x
  by_contra miss
  have avoid (y) (hy : y ∈ w.trace s x) : y ∉ H.F := fun e => miss ⟨y,e,hy⟩
  obtain ⟨m,ev⟩ := uniform H.increasing (w.compact s x) avoid
  let f (a : ℕ × ℕ) := (Homeomorph.addRight (a.1 • δ)).trans (w.atTime a.2)
  obtain ⟨y,hy,free⟩ := avoid_all (ball_open s x) ⟨x,rfl⟩ ev f
  have good (n i : ℕ) (hi : i ≤ w.len) : w.atTime i (y + n • δ) ∈ H.W m := by
    apply free (n,i)
    apply w.in_trace _ hi
    change PadicInt.toZModPow s (y + n • δ) = _
    rw [map_add,map_nsmul,ret.2.1,smul_zero,add_zero]
    exact hy
  have all (n : ℕ) : (H.H m).r y (y + n • δ) := by
    induction n with
    | zero => simp only [zero_smul,add_zero]; exact (H.H m).refl _
    | succ n ih =>
      have link := H.follows w m _ (good n)
      rw [ret.2.2] at link
      rw [succ_nsmul,← add_assoc]
      exact (H.H m).trans ih link
  have inj : Function.Injective (fun n : ℕ => y + n • δ) := by
    intro i j h
    have e : (i : ℤ_[p]) * δ = (j : ℤ_[p]) * δ := by
      simpa only [nsmul_eq_mul] using add_left_cancel h
    exact Nat.cast_injective (R := ℤ_[p]) (mul_right_cancel₀ ret.1 e)
  exact (Set.infinite_range_of_injective inj)
    ((H.finite m y).subset (by rintro _ ⟨n,rfl⟩; exact all n))

/-- Lemma 2 for the original pair and, more generally, any pair with these stages. -/
theorem lemma2 : IsClosed H.F ∧ IsNowhereDense H.F ∧ Blocks T H.F :=
  ⟨(category H.good H.cover).1,(category H.good H.cover).2,H.blocks⟩
end Stages
end ExceptionalSets
