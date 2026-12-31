import Paper8.ExampleWalk

/-! §§10–11. Translating an infinite reduced word changes only a finite
initial segment of its walk, up to a shift of the time parameter. -/

noncomputable section
open Paper8.Plane
namespace Paper8.Ends

private def Aligned (a : Q) : Prop :=
  ∀ x : Space, ∃ i j : ℕ, ∀ n : ℕ, a * walk x (n+i) = walk (a • x) (n+j)

private theorem generator_aligned (l : Letter) : Aligned (step l) := by
  intro x
  have h := edge x (step l)⁻¹ l
  rw [inv_mul_cancel] at h
  rcases h with h|h
  · refine ⟨0,1,fun n => ?_⟩
    rw [shift (x := step l • x) (l := l) (by rw [translate,mul_one,h]),inv_smul_smul,Nat.add_zero]
  · refine ⟨1,0,fun n => ?_⟩
    rw [shift h,reverse,inv_inv,mul_inv_cancel_left,Nat.add_zero]

private theorem mul_aligned {a b : Q} (ha : Aligned a) (hb : Aligned b) :
    Aligned (a*b) := by
  intro x
  obtain ⟨r,s,h⟩ := hb x
  obtain ⟨u,v,k⟩ := ha (b • x)
  refine ⟨u+r,s+v,fun n => ?_⟩
  rw [mul_assoc,mul_smul,← Nat.add_assoc,h,Nat.add_right_comm,k,Nat.add_assoc]

private theorem aligned (a : Q) : Aligned a := by
  obtain ⟨w,rfl⟩ := freeEquiv.surjective a
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact fun x => ⟨0,0,by simp⟩
  | of i => exact generator_aligned (i,true)
  | inv_of i _ =>
    rw [map_inv]
    change Aligned (step (i,true))⁻¹
    rw [← reverse]
    exact generator_aligned _
  | mul a b ha hb => rw [map_mul]; exact mul_aligned ha hb

theorem paths_meet (a : Q) (x : Space) : ∃ i j, a * walk x i = walk (a • x) j := by
  obtain ⟨r,s,h⟩ := aligned a x
  exact ⟨_,_,h 0⟩

end Paper8.Ends
