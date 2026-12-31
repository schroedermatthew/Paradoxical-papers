import FiniteDeadlines.Lengths
import FiniteDeadlines.Exhaustions

/-! §1 and Example 5. Radius tests, capture on one orbit, and the two applications. -/
noncomputable section
open Filter MulAction
open scoped Classical
namespace FiniteDeadlines

variable {G X : Type*} [Group G] [MulAction G X]

def Balls.rho (B : Balls G) (x y : X) : ℕ∞ :=
  if h : ∃ r, B.close r x y then ↑(Nat.find h) else ⊤

theorem Balls.rho_le (B : Balls G) (x y : X) (n : ℕ) :
    B.rho x y ≤ n ↔ B.close n x y := by
  unfold rho
  split
  next h =>
    rw [Nat.cast_le]
    exact ⟨fun k => widen k (Nat.find_spec h), fun k => Nat.find_min' h k⟩
  next h =>
    exact ⟨fun k => False.elim ((not_le_of_gt (WithTop.coe_lt_top n)) k),
      fun k => False.elim (h ⟨n,k⟩)⟩

theorem Balls.rho_zero (B : Balls G) (h : B.K 0 = {1}) (x y : X) :
    B.rho x y = 0 ↔ x = y := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero (R := ℕ∞), B.rho_le]
  simp [close, h]

theorem Balls.rho_symm (B : Balls G) (x y : X) :
    B.rho x y = B.rho y x := by
  suffices aux : ∀ a b : X, B.rho a b ≤ B.rho b a from le_antisymm (aux x y) (aux y x)
  intro a b
  by_cases h : ∃ n, B.close n b a
  · have k := (B.rho_le _ _ _).mpr (rev (Nat.find_spec h))
    simpa only [rho,dite_eq_left h] using k
  simp [rho,h]

theorem Balls.rho_tri (B : Balls G) (x y z : X) :
    B.rho x z ≤ B.rho x y + B.rho y z := by
  by_cases h : ∃ n, B.close n x y
  · by_cases k : ∃ n, B.close n y z
    · have l := (B.rho_le x z _).mpr (tri (Nat.find_spec h) (Nat.find_spec k))
      simpa only [rho,dite_eq_left h,dite_eq_left k,Nat.cast_add] using l
    simp [rho,k]
  simp [rho,h]

theorem Balls.rho_test [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstSMul G X] (B : Balls G) (n : ℕ) :
    Measurable fun p : X × X => B.rho p.1 p.2 ≤ n := by
  have eq (p : X × X) : B.rho p.1 p.2 ≤ n ↔ ∃ g : ↥(B.K n), g.val • p.1 = p.2 := by
    rw [rho_le]
    exact ⟨fun ⟨g,h,e⟩ => ⟨⟨g,h⟩,e⟩,fun ⟨g,e⟩ => ⟨g,g.prop,e⟩⟩
  simp_rw [eq]
  exact Measurable.exists fun g => (measurable_fst.const_smul g.val).eq measurable_snd

/-- One cell captures the samples based at the first n+1 points. -/
theorem single_orbit [Countable X] [MeasurableSpace X] [StandardBorelSpace X]
    (o : X) (one : ∀ x y : X, orbitRel G X x y) (T : ℕ → Finset G) :
    ∃ P : ℕ → Setoid X, (∀ n, Admissible G (P n)) ∧
      (∀ n x y, P n x y → P (n+1) x y) ∧
      ∀ x : X, ∀ᶠ n in atTop, ∀ g ∈ T n, P n o (g • x) := by
  let _ : Nonempty X := ⟨o⟩
  obtain ⟨a,onto⟩ := exists_surjective_nat X
  let F (n : ℕ) := insert o ((Finset.range (n+1)).biUnion fun j =>
    (Finset.range (j+1)).biUnion fun i => (T j).image fun g => g • a i)
  let R (n : ℕ) : Setoid X := Setoid.ker (fun x => if x ∈ F n then o else x)
  have mem (n) : o ∈ F n := Finset.mem_insert_self ..
  have internal (n) (x y : X) (h : R n x y) : x = y ∨ x ∈ F n ∧ y ∈ F n := by
    change (if x ∈ F n then o else x) = (if y ∈ F n then o else y) at h
    split_ifs at h with hx hy hy
    · exact .inr ⟨hx,hy⟩
    · exact False.elim (hy (h ▸ mem n))
    · exact False.elim (hx (h.symm ▸ mem n))
    exact .inl h
  have large (n) {x y : X} (hx : x ∈ F n) (hy : y ∈ F n) : R n x y := by
    change (if x ∈ F n then o else x) = (if y ∈ F n then o else y)
    simp [hx,hy]
  refine ⟨R,fun n => ⟨measurable_of_countable _,fun {_ _} _ => one _ _,?_⟩,?_,?_⟩
  · refine ⟨(F n).card+1,fun x => ?_⟩
    have sub : cell (R n) x ⊆ (↑(insert x (F n) : Finset X) : Set X) := by
      intro y hy
      rcases internal n x y hy with rfl|h
      · exact Finset.mem_insert_self ..
      exact Finset.mem_insert_of_mem h.2
    apply le_trans (Set.encard_mono sub)
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Finset.card_insert_le x (F n)
  · intro n x y h
    have inc : F n ⊆ F (n+1) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|k
      · exact mem _
      obtain ⟨j,hj,hz⟩ := Finset.mem_biUnion.mp k
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)),hz⟩)
    rcases internal _ _ _ h with rfl|p
    · exact (R _).refl _
    exact large _ (inc p.1) (inc p.2)
  intro x
  obtain ⟨i,rfl⟩ := onto x
  filter_upwards [eventually_ge_atTop i] with n hn
  intro g hg
  exact large n (mem n) (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self _),Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),Finset.mem_image.mpr ⟨g,hg,rfl⟩⟩⟩))

namespace Lattice
open Binary

theorem example5_full (A : Balls Direct) (B : Balls W) :
    (ZeroShift A ∧ ZeroShift B) ∧ Hyperfinite Direct (part Direct) ∧
    Hyperfinite W (part W) ∧ AdmissibleExhaustion Direct ∧ AdmissibleExhaustion W :=
  ⟨example5 A B,direct_hyperfinite,lamp_hyperfinite,direct_exhaustion,lamp_exhaustion⟩

end Lattice
end FiniteDeadlines
