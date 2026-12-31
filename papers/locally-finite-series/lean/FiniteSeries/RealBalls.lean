import FiniteSeries.Dimension

/-! # §1. The same cell bound for real radii -/

noncomputable section
namespace FiniteSeries.Balls
open Set
open scoped Classical
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

def realBall (D : Balls G) (r : ℝ) (x : X) :=
  {y | ∃ n : ℕ, (n : ℝ) ≤ r ∧ D.Near n x y}

theorem overlap_real (D : Balls G) {m : ℕ} (e : D.Overlap X m) (r : ℝ) :
    ∃ R : Part X, ∃ s, D.Bounded R s ∧ ∀ x : X,
      let cells := Quotient.mk R.toSetoid '' D.realBall r x
      cells.Finite ∧ cells.ncard ≤ m := by
  obtain ⟨n,p⟩ := exists_nat_gt r
  obtain ⟨R,s,b,q⟩ := e n
  refine ⟨R,s,b,fun x => ?_⟩
  have u : Quotient.mk R.toSetoid '' D.realBall r x ⊆ ↑(D.cells R n x) := by
    rintro _ ⟨y,⟨i,l,h⟩,rfl⟩
    obtain ⟨g,hg,rfl⟩ := h.mono (show i ≤ n by exact_mod_cast (l.trans p.le))
    exact Finset.mem_image_of_mem _ hg
  exact ⟨(D.cells R n x).finite_toSet.subset u,
    (Set.ncard_le_ncard u).trans (by simpa using q x)⟩

#print axioms overlap_real

end FiniteSeries.Balls
