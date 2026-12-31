import Paper11.Kronecker
import Paper3.IntervalAlgebra

/-!
# Paper 11: finitely many translates of a rectangle cover the torus (proof of Lemma 3)

The orbits of the rotation of the torus are dense, so by compactness finitely many translates of the interior of a rectangle cover the torus. The
same translates of the half-open rectangle cover `[0, 1)²`.
-/

namespace Paper11

open Set Paper3.MinimalCenter

/-- A point of `[0, 1)` whose class lies in the image of an open interval inside `[0, 1)`. -/
theorem fract_mem_of_coe_mem {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (h : (x : UnitAddCircle) ∈ (fun y : ℝ => (y : UnitAddCircle)) '' Ioo a b) :
    Int.fract x ∈ Ico a b := by
  obtain ⟨u, hu, he⟩ := h
  have he' : ((x - u : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, sub_eq_zero]; exact he.symm
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 he'
  have h1 : Int.fract x = u := by
    refine Int.fract_eq_iff.2 ⟨ha.trans hu.1.le, lt_of_lt_of_le hu.2 hb, n, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hn
    exact hn.symm
  rw [h1]
  exact ⟨hu.1.le, hu.2⟩

theorem exists_rot_cover {α₁ α₂ : ℝ} (h : ∀ k₁ k₂ n : ℤ, (k₁ : ℝ) * α₁ + k₂ * α₂ = n → k₁ = 0 ∧ k₂ = 0) {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1) :
    ∃ s : Finset ℤ, ∀ x y : ℝ, ∃ m ∈ s, rot (m * α₁) x ∈ Ico a b ∧ rot (m * α₂) y ∈ Ico c d := by
  let α : Fin 2 → ℝ := ![α₁, α₂]
  let β : UnitAddTorus (Fin 2) := fun i => (α i : UnitAddCircle)
  have h1 : Dense (range fun n : ℤ => n • β) := dense_orbit (a := α) fun k hk n hn => by
    rw [Fin.sum_univ_two] at hn
    obtain ⟨h2, h3⟩ := h (k 0) (k 1) n hn
    refine hk (funext fun i => ?_)
    fin_cases i
    · exact h2
    · exact h3
  have hopen : ∀ u v : ℝ, IsOpen ((fun y : ℝ => (y : UnitAddCircle)) '' Ioo u v) := fun u v => QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  let O : Set (UnitAddTorus (Fin 2)) := {z | z 0 ∈ (fun y : ℝ => (y : UnitAddCircle)) '' Ioo a b ∧ z 1 ∈ (fun y : ℝ => (y : UnitAddCircle)) '' Ioo c d}
  have hev : ∀ i : Fin 2, Continuous fun z : UnitAddTorus (Fin 2) => z i := fun i => continuous_apply i
  have hO : IsOpen O := ((hopen a b).preimage (hev 0)).inter ((hopen c d).preimage (hev 1))
  have hOne : O.Nonempty := by
    refine ⟨![(((a + b) / 2 : ℝ) : UnitAddCircle), (((c + d) / 2 : ℝ) : UnitAddCircle)], ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩,
      ⟨(c + d) / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
  -- every point is moved into the open rectangle by some iterate
  have h2 : ∀ z, ∃ m : ℤ, m • β + z ∈ O := fun z => by
    obtain ⟨z₀, hz₀⟩ := hOne
    obtain ⟨-, h3, ⟨m, rfl⟩⟩ := h1.inter_open_nonempty ((fun y => y + z) ⁻¹' O) (hO.preimage (continuous_id.add continuous_const)) ⟨z₀ - z, by simpa using hz₀⟩
    exact ⟨m, h3⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun m : ℤ => (fun z => m • β + z) ⁻¹' O) (fun m => hO.preimage (continuous_const.add continuous_id))
    fun z _ => mem_iUnion.2 (h2 z)
  refine ⟨s, fun x y => ?_⟩
  obtain ⟨m, hm, h3, h4⟩ := mem_iUnion₂.1 (hs (mem_univ (![(x : UnitAddCircle), (y : UnitAddCircle)] : UnitAddTorus (Fin 2))))
  have h5 : ∀ (t : ℝ) (γ : ℝ), m • (γ : UnitAddCircle) + (t : UnitAddCircle) = ((t + m * γ : ℝ) : UnitAddCircle) := fun t γ => by
    rw [AddCircle.coe_add, add_comm, ← zsmul_eq_mul, AddCircle.coe_zsmul]
  refine ⟨m, hm, fract_mem_of_coe_mem ha hb ?_, fract_mem_of_coe_mem hc hd ?_⟩
  · rw [← h5]; exact h3
  · rw [← h5]; exact h4

end Paper11
