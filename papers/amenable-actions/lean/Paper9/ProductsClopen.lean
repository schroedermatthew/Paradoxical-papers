import Paper9.ProductsEquiv

/-! §5.4, equation (10). A test against g in H k can be decided at
level k. This criterion precedes and does not need pointwise fixation. -/

namespace Paper9.ProductData
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    (D : ProductData G X) {n k l : ℕ} {x : X} {a g : G}

/-- Drop the last factors one at a time while tracking only the atom.
At the final stage the residual displacement lies in S k x. -/
theorem truncate (hn : n ≤ k) (hg : g ∈ D.H k) (hl : k ≤ l)
    (ha : a ∈ D.A n l x) (h : D.P l (a • x) (g • x)) :
    g ∈ D.A n k x := by
  induction l, hl using Nat.le_induction generalizing a with
  | base =>
    have hi := (D.H k).inv_mem (D.A_le hn x ha)
    have hp := D.invariant k _ hi h
    rw [inv_smul_smul, ← mul_smul] at hp
    have hs : a⁻¹ * g ∈ D.S k x := ⟨(D.H k).mul_mem hi hg,hp⟩
    simpa only [mul_inv_cancel_left] using D.A_mul_S hn ha hs
  | succ l hl ih =>
    have hnl := hn.trans hl
    rw [D.A_step hnl] at ha
    obtain ⟨u,hu,s,hs,rfl⟩ := Set.mem_mul.mp ha
    have hU : u ∈ D.H (l+1) := D.mono (Nat.le_succ l) (D.A_le hnl x hu)
    have hS : D.P (l+1) x (s • x) := (D.mem_S.mp hs).2
    rw [mul_smul] at h
    apply ih hu
    exact D.refineP (Nat.le_succ l) ((D.equiv _).trans (D.invariant _ _ hU hS) h)

/-- Equation (10). Equality of endpoints is enough even when the action
has stabilizers. -/
theorem R_test (hn : n ≤ k) (hg : g ∈ D.H k) (x : X) :
    D.R n x (g • x) ↔ g ∈ D.A n k x := by
  refine ⟨?_,fun h => ⟨k,hn,g,h,rfl⟩⟩
  rintro ⟨l,hl,a,ha,he⟩
  have ha' := D.A_mono hl (le_max_left l k) x ha
  apply D.truncate hn hg (le_max_right l k) ha'
  rw [he]
  exact (D.equiv _).refl _

/-- Each translated graph test is a union of partition elements, as is
its complement. -/
theorem R_clopen (n : ℕ) (g : G) : IsClopen {x | D.R n x (g • x)} := by
  obtain ⟨j,hg⟩ := D.exh g
  let k := max j n
  have hg' : g ∈ D.H k := D.mono (le_max_left j n) hg
  have hn : n ≤ k := le_max_right _ _
  have h {x y : X} (e : D.P k x y) : D.R n x (g • x) ↔ D.R n y (g • y) := by
    rw [D.R_test hn hg', D.R_test hn hg', D.A_congr hn e]
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    exact ⟨_, fun _ he hy => hx ((h he).mpr hy), D.opened k x, (D.equiv k).refl x⟩
  · apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    exact ⟨_, fun _ he => (h he).mp hx, D.opened k x, (D.equiv k).refl x⟩

end Paper9.ProductData
