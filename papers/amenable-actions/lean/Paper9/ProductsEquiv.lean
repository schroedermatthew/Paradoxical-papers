import Paper9.ProductsConsistency

/-! §5.4. Consistency implies equivalence. The increase of the initial
subgroups gives nesting in n, and their union gives the orbit relation. -/

open scoped Pointwise
namespace Paper9.ProductData

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    (D : ProductData G X) {n k : ℕ} {x y z : X} {g : G}

theorem R_of_H (hg : g ∈ D.H n) (x : X) : D.R n x (g • x) :=
  ⟨n, le_rfl, g, D.H_le_A le_rfl x hg, rfl⟩

theorem R_refl (n : ℕ) (x : X) : D.R n x x := by
  simpa only [one_smul] using D.R_of_H ((D.H n).one_mem) x

theorem R_symm (h : D.R n x y) : D.R n y x := by
  obtain ⟨j,hj,a,ha,rfl⟩ := h
  refine ⟨j,hj,a⁻¹,(D.consistent hj ha _).mpr ?_,inv_smul_smul _ _⟩
  rw [inv_mul_cancel]
  exact D.H_le_A hj x (D.H n).one_mem

theorem R_trans (h : D.R n x y) (h' : D.R n y z) : D.R n x z := by
  obtain ⟨j,hj,a,ha,rfl⟩ := h
  obtain ⟨l,hl,b,hb,rfl⟩ := h'
  have hj' := D.A_mono hj (le_max_left j l) x ha
  have hl' := D.A_mono hl (le_max_right j l) (a • x) hb
  have hn : n ≤ max j l := hj.trans (le_max_left _ _)
  exact ⟨_,hn,b*a,(D.consistent hn hj' b).mp hl', mul_smul _ _ _⟩

theorem R_equiv (n : ℕ) : Equivalence (D.R n) :=
  ⟨D.R_refl n, fun h => D.R_symm h, fun h h' => D.R_trans h h'⟩

theorem R_orbit (h : D.R n x y) : ∃ g : G, g • x = y := by
  obtain ⟨_,_,g,_,hg⟩ := h
  exact ⟨g,hg⟩

theorem A_next (hn : n+1 ≤ k) (x : X) : D.A n k x ⊆ D.A (n+1) k x := by
  induction k, hn using Nat.le_induction with
  | base =>
    rw [D.A_self]
    exact D.A_le (Nat.le_succ n) x
  | succ k hk ih =>
    rw [D.A_step (Nat.le_of_succ_le hk), D.A_step hk]
    intro a ha
    obtain ⟨u,hu,s,hs,rfl⟩ := Set.mem_mul.mp ha
    exact Set.mem_mul.mpr ⟨u,ih hu,s,hs,rfl⟩

theorem R_next (h : D.R n x y) : D.R (n+1) x y := by
  obtain ⟨j,hj,g,hg,e⟩ := h
  have hn := Nat.succ_le_succ hj
  exact ⟨j+1,hn,g,D.A_next hn x (D.A_inc hj x hg),e⟩

theorem R_union (x y : X) : (∃ n, D.R n x y) ↔ ∃ g : G, g • x = y := by
  constructor
  · rintro ⟨_,h⟩
    exact D.R_orbit h
  · rintro ⟨g,rfl⟩
    obtain ⟨n,hg⟩ := D.exh g
    exact ⟨n,D.R_of_H hg x⟩

end Paper9.ProductData
