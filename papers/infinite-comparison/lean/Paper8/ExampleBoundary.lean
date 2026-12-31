import Paper8.ExampleStabilizer

/-! §10.1. Identify the minimal subsystem with the usual space of
infinite reduced words. Every directed walk is a ray: otherwise the
return set to a two-cycle cylinder is finite, violating minimality. -/

noncomputable section
open Paper8.Plane Finset
open scoped Classical
namespace Paper8.Ends

theorem no_reverse (x : Space) (l : Letter) (h : dir x 1 = l) :
    dir x (step l) ≠ flip l := by
  intro bad
  let O := {y : Space | dir y 1 = l ∧ dir y (step l) = flip l}
  have ho : IsOpen O :=
    ((local_dir 1).isOpen_fiber l).inter ((local_dir _).isOpen_fiber _)
  obtain ⟨F,hF⟩ := exists_return_cover ((minimal_iff_hits _ _).mp minimal) ho ⟨x,h,bad⟩
  let A := ({1,step l} : Finset Q)
  have small (y : Space) (hy : y ∈ O) (n : ℕ) : walk y n ∈ A := by
    induction n with
    | zero => simp [walk,A]
    | succ n ih =>
      rcases mem_insert.mp ih with e|e
      · simp [walk,e,hy.1,A]
      · simp [walk,mem_singleton.mp e,hy.2,reverse,A]
  let B := (F ×ˢ (A ×ˢ A)).image fun t => t.1⁻¹ * t.2.1 * t.2.2⁻¹
  have all (g : Q) : g ∈ B := by
    obtain ⟨d,hd,hit⟩ := hF (g • x)
    rw [← mul_smul] at hit
    obtain ⟨i,j,e⟩ := paths_meet (d*g) x
    refine mem_image.mpr ⟨(d,walk ((d*g) • x) j,walk x i),
      mem_product.mpr ⟨hd,mem_product.mpr ⟨small _ hit _,small _ ⟨h,bad⟩ _⟩⟩,?_⟩
    simp [← e,mul_assoc]
  exact (Set.infinite_range_of_injective shear_injective)
    (B.finite_toSet.subset (fun _ ⟨n,hn⟩ => hn ▸ all _))

def read (x : Space) (n : ℕ) : Letter := dir x (walk x n)

theorem tail (x : Space) (l : Letter) (h : dir x 1 = l) (n : ℕ) :
    read x (n+1) = read ((step l)⁻¹ • x) n := by
  unfold read
  rw [shift h,translate,inv_inv]

theorem cons (x : Space) (l : Letter) (h : dir x 1 ≠ flip l) :
    dir (step l • x) 1 = l := by
  have he := edge x (step l)⁻¹ l
  rw [inv_mul_cancel] at he
  rw [translate,mul_one]
  exact he.resolve_right h

theorem reduced (x : Space) (n : ℕ) : read x (n+1) ≠ flip (read x n) := by
  have h := no_reverse ((walk x n)⁻¹ • x) (read x n)
    (by rw [translate,inv_inv,mul_one]; rfl)
  rw [translate,inv_inv] at h
  exact h

theorem read_cont : Continuous (fun x n => read x n) := by
  apply continuous_pi
  intro n
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [(local_walk n).eventually_eq x,(local_dir (walk x n)).eventually_eq x] with y a b
  unfold read
  rw [a]
  exact b

end Paper8.Ends
