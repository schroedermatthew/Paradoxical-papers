import Mathlib.Tactic.Group
import Paper9.ProductsDefs

/-! §5.4, equation (9). Products are ordered, so passing from x to ux
conjugates the final factor by u. -/

open scoped Pointwise
namespace Paper9.ProductData
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    (D : ProductData G X) {n k l : ℕ} {x y : X} {a u s : G}

theorem A_le (hn : n ≤ k) (x : X) : D.A n k x ⊆ (D.H k : Set G) := by
  induction k, hn using Nat.le_induction with
  | base => rw [D.A_self]
  | succ k hk ih =>
    rw [D.A_step hk]
    intro g hg
    obtain ⟨v,hv,t,ht,rfl⟩ := Set.mem_mul.mp hg
    exact (D.H _).mul_mem (D.mono (Nat.le_succ k) (ih hv)) (D.S_le _ _ ht)

theorem A_inc (hn : n ≤ k) (x : X) : D.A n k x ⊆ D.A n (k+1) x := by
  rw [D.A_step hn]
  intro g hg
  exact Set.mem_mul.mpr ⟨g,hg,1,(D.S _ _).one_mem,mul_one _⟩

theorem A_mono (hn : n ≤ k) (h : k ≤ l) (x : X) : D.A n k x ⊆ D.A n l x := by
  induction l, h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ l hl ih => exact ih.trans (D.A_inc (hn.trans hl) x)

theorem H_le_A (hn : n ≤ k) (x : X) : (D.H n : Set G) ⊆ D.A n k x := by
  simpa only [D.A_self] using D.A_mono (n := n) le_rfl hn x

theorem A_congr (hn : n ≤ k) (h : D.P k x y) : D.A n k x = D.A n k y := by
  induction k, hn using Nat.le_induction with
  | base => rw [D.A_self,D.A_self]
  | succ k hk ih =>
    rw [D.A_step hk, D.A_step hk, D.S_congr h, ih (D.refineP (Nat.le_succ k) h)]

theorem S_conj (hu : u ∈ D.H k) (hs : s ∈ D.S k x) :
    u * s * u⁻¹ ∈ D.S k (u • x) := by
  refine ⟨(D.H k).mul_mem ((D.H k).mul_mem hu hs.1) ((D.H k).inv_mem hu), ?_⟩
  rw [mul_smul, inv_smul_smul, mul_smul]
  exact D.invariant k u hu hs.2

/-- Absorb another element of the final subgroup, including at k=n. -/
theorem A_mul_S (hn : n ≤ k) (ha : a ∈ D.A n k x) (hs : s ∈ D.S k x) :
    a*s ∈ D.A n k x := by
  rcases hn.eq_or_lt with rfl|h
  · rw [D.A_self] at ha ⊢
    exact (D.H _).mul_mem ha hs.1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [D.A_step (Nat.le_of_lt_succ h)] at ha ⊢
  obtain ⟨v,hv,t,ht,rfl⟩ := Set.mem_mul.mp ha
  exact Set.mem_mul.mpr ⟨v,hv,t*s,(D.S _ _).mul_mem ht hs,(mul_assoc _ _ _).symm⟩

theorem A_mul_S_iff (hn : n ≤ k) (hs : s ∈ D.S k x) :
    a*s ∈ D.A n k x ↔ a ∈ D.A n k x := by
  refine ⟨fun h => ?_, fun h => D.A_mul_S hn h hs⟩
  simpa only [mul_inv_cancel_right] using D.A_mul_S hn h ((D.S _ _).inv_mem hs)

/-- Equation (9) in membership form. -/
theorem consistent (hn : n ≤ k) (ha : a ∈ D.A n k x) (g : G) :
    g ∈ D.A n k (a • x) ↔ g*a ∈ D.A n k x := by
  induction k, hn using Nat.le_induction generalizing a g with
  | base =>
    rw [D.A_self] at ha
    rw [D.A_self, D.A_self]
    refine ⟨fun h => (D.H _).mul_mem h ha, fun h => ?_⟩
    change g ∈ D.H n
    simpa only [mul_inv_cancel_right] using (D.H _).mul_mem h ((D.H _).inv_mem ha)
  | succ k hk ih =>
    rw [D.A_step hk] at ha
    obtain ⟨v,hv,t,ht,rfl⟩ := Set.mem_mul.mp ha
    have hV : v ∈ D.H (k+1) := D.mono (Nat.le_succ k) (D.A_le hk x hv)
    have hT : t ∈ D.S (k+1) x := ht
    have he : D.P (k+1) (v • x) ((v*t) • x) := by
      rw [mul_smul]
      exact D.invariant _ _ hV hT.2
    have hn : n ≤ k+1 := Nat.le_succ_of_le hk
    rw [← D.A_congr hn he, ← mul_assoc, D.A_mul_S_iff hn hT, D.A_step hk, D.A_step hk]
    constructor
    · intro hg
      obtain ⟨b,hb,c,hc,rfl⟩ := Set.mem_mul.mp hg
      have hC : v⁻¹ * c * v ∈ D.S (k+1) x := by
        simpa only [inv_inv, inv_smul_smul] using
          D.S_conj ((D.H _).inv_mem hV) (show c ∈ D.S _ (v • x) from hc)
      exact Set.mem_mul.mpr ⟨b*v,(ih hv b).mp hb,_,hC,by group⟩
    · intro hg
      obtain ⟨b,hb,c,hc,hbc⟩ := Set.mem_mul.mp hg
      have hB : b*v⁻¹ ∈ D.A n k (v • x) := by
        rw [ih hv, inv_mul_cancel_right]
        exact hb
      refine Set.mem_mul.mpr ⟨_,hB,_,D.S_conj hV hc,?_⟩
      rw [show b*v⁻¹*(v*c*v⁻¹) = b*c*v⁻¹ by group, hbc, mul_inv_cancel_right]

/-- Equation (9) as equality of right translates. -/
theorem consistency (hn : n ≤ k) (ha : a ∈ D.A n k x) :
    D.A n k (a • x) * ({a} : Set G) = D.A n k x := by
  ext g
  constructor
  · intro h
    obtain ⟨b,hb,c,hc,rfl⟩ := Set.mem_mul.mp h
    obtain rfl : c = a := hc
    exact (D.consistent hn ha b).mp hb
  · intro h
    refine Set.mem_mul.mpr ⟨g*a⁻¹,(D.consistent hn ha _).mpr ?_,a,rfl,inv_mul_cancel_right _ _⟩
    rwa [inv_mul_cancel_right]

end Paper9.ProductData
