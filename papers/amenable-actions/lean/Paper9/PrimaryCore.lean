import Paper9.PrimaryDefs

/-! Section 5.3. Extract a divisible subgroup of finite index in the
abelian center. Stabilization of the factorial powers suffices. -/

open Set Filter
namespace Paper9

def HasRoots (A : Type) [Group A] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x : A, ∃ y : A, y^n = x

variable {A : Type} [CommGroup A]

theorem divisible_core (h : ConditionI A) : ∃ D : Subgroup A, D.FiniteIndex ∧ HasRoots D := by
  let L := fun n : ℕ => (powMonoidHom (α := A) n.factorial).range
  have dec : Antitone L := by
    intro i j hij x hx
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨c,e⟩ := Nat.factorial_dvd_factorial hij
    exact ⟨a^c,by simp only [powMonoidHom_apply,e,← pow_mul,mul_comm c]⟩
  obtain ⟨N,hN⟩ := (h.stationary L dec).exists
  let D := L N
  have div (n : ℕ) (hn : 0 < n) (x : D) : ∃ y : D, y^n = x := by
    let m := N.factorial * n
    have hle : D ≤ L m := hN.le.trans (iInf_le L m)
    obtain ⟨a,he⟩ := hle x.property
    obtain ⟨c,hc⟩ := Nat.dvd_factorial (Nat.mul_pos (Nat.factorial_pos N) hn) le_rfl
    have hx : ((a^c)^N.factorial)^n = (x:A) := by
      change a^m.factorial = (x:A) at he
      rw [hc,mul_comm m,pow_mul] at he
      simpa only [m,pow_mul] using he
    exact ⟨⟨(a^c)^N.factorial,⟨a^c,rfl⟩⟩,Subtype.ext hx⟩
  refine ⟨D,?_,div⟩
  have hq := h.of_surjective _ (QuotientGroup.mk'_surjective D)
  have hu : (univ : Set (A ⧸ D)).Finite := by
    apply (hq.finite_pow (Nat.factorial_pos N)).subset
    intro q _
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective D q
    change (QuotientGroup.mk' D a)^N.factorial = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩
  let : Finite (A ⧸ D) := finite_univ_iff.mp hu
  exact Subgroup.finiteIndex_of_finite_quotient

end Paper9
