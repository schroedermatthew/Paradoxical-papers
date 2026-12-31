import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Nat.Factorial.Basic
import Paper8.Labels

/-! §4.2, equation (8). Minimality transports one nontrivial factorial
power to each point by conjugation. Pairwise separation of the resulting
finite orbit segments gives the compact cover used for counting. -/

open Set
namespace Paper8
variable {G Q X : Type} [Group G] [Group Q] [MulAction G X]

/-- A repeated point before time L would force the factorial power
to fix x, even if some smaller powers already fix other points. -/
theorem injective_powers {L : ℕ} {x : X} {h : G} (hx : h^L.factorial • x ≠ x) :
    Function.Injective (fun i : Fin L => h^i.val • x) := by
  have ne (i j : ℕ) (hi : i < j) (hj : j < L) : h^i • x ≠ h^j • x := by
    intro e
    have hfix : h^(j-i) • x = x := by
      apply smul_left_cancel (h^i)
      rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hi.le, e]
    obtain ⟨k,hk⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hi) ((Nat.sub_le j i).trans hj.le)
    apply hx
    rw [hk, pow_mul]
    exact (MulAction.stabilizer G x).pow_mem hfix k
  intro i j e
  rcases lt_trichotomy i.val j.val with hlt|he|hgt
  · exact (ne _ _ hlt j.isLt e).elim
  · exact Fin.ext he
  · exact (ne _ _ hgt i.isLt e.symm).elim

variable [MetricSpace X] [ContinuousConstSMul G X]

private theorem open_powers {L : ℕ} {x : X} {h : G} (hx : h^L.factorial • x ≠ x) :
    ∃ U : Set X, x ∈ U ∧ IsOpen U ∧
      ∀ i k : Fin L, ∀ y ∈ U, ∀ z ∈ U, h^i.val • y = h^k.val • z → i = k := by
  let f (i : Fin L) := h^i.val • x
  obtain ⟨W,hw,dis⟩ := (finite_range f).t2_separation
  let U := ⋂ i : Fin L, (fun y : X => h^i.val • y) ⁻¹' W (f i)
  refine ⟨U, mem_iInter.mpr (fun i => (hw (f i)).1),
    isOpen_iInter_of_finite (fun i => (hw _).2.preimage (continuous_const_smul _)), ?_⟩
  intro i k y hy z hz e
  apply injective_powers hx
  by_contra hn
  have hd := dis (mem_range_self i) (mem_range_self k) hn
  have h₁ : h^i.val • y ∈ W (f i) := mem_iInter.mp hy i
  have h₂ : h^k.val • z ∈ W (f k) := mem_iInter.mp hz k
  rw [e] at h₁
  exact Set.disjoint_left.mp hd h₁ h₂

private theorem move_each (π : G →* Q) (hmin : MulAction.IsMinimal G X)
    {L : ℕ} {h : G} {y : X} (hh : π h = 1) (hy : h^L.factorial • y ≠ y) (x : X) :
    ∃ a : G, π a = 1 ∧ a^L.factorial • x ≠ x := by
  let V := {z : X | h^L.factorial • z ≠ z}
  have hv : IsOpen V := isOpen_ne_fun (continuous_const_smul _) continuous_id
  obtain ⟨g,hg⟩ := (minimal_iff_hits G X).mp hmin x V hv ⟨y,hy⟩
  refine ⟨g⁻¹*h*(g⁻¹)⁻¹, by simp [hh], ?_⟩
  intro e
  rw [conj_pow, inv_inv, mul_smul, mul_smul] at e
  apply hg
  simpa only [smul_inv_smul] using congrArg (fun z => g • z) e

/-- Either every kernel element has trivial factorial power on all of X,
or (8) holds on neighborhoods of finitely many compact pieces covering X. -/
theorem power_dichotomy [CompactSpace X] (π : G →* Q) (hmin : MulAction.IsMinimal G X)
    (L : ℕ) :
    (∀ h : G, π h = 1 → ∀ x : X, h^L.factorial • x = x) ∨
    ∃ (J : Type) (_ : Fintype J) (P U : J → Set X) (h : J → G),
      (∀ x : X, ∃ j, x ∈ P j) ∧ (∀ j, IsCompact (P j)) ∧
      (∀ j, IsOpen (U j)) ∧ (∀ j, P j ⊆ U j) ∧ (∀ j, π (h j) = 1) ∧
      ∀ j, ∀ i k : Fin L, ∀ x ∈ U j, ∀ y ∈ U j,
        (h j)^i.val • x = (h j)^k.val • y → i = k := by
  by_cases hall : ∀ h : G, π h = 1 → ∀ x : X, h^L.factorial • x = x
  · exact Or.inl hall
  push Not at hall
  obtain ⟨a,ha,y,hy⟩ := hall
  choose h hker hmove using move_each π hmin ha hy
  choose U hmem ho sep using fun x => open_powers (hmove x)
  choose P hp hclosed hsub using fun x =>
    exists_mem_nhds_isClosed_subset ((ho x).mem_nhds (hmem x))
  have cov : Set.univ ⊆ ⋃ x, interior (P x) :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hp x)⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (P x))
    (fun _ => isOpen_interior) cov
  refine Or.inr ⟨F, inferInstance, fun j => P j.val, fun j => U j.val, fun j => h j.val,
    ?_, fun _ => (hclosed _).isCompact, fun _ => ho _, fun _ => hsub _,
    fun _ => hker _, fun _ => sep _⟩
  intro x
  obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
  exact ⟨⟨z,hz⟩,interior_subset hx⟩

end Paper8
