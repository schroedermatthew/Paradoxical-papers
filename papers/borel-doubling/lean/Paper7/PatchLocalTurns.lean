import Paper7.PatchLocalSites

/-! # Paper 7, §11.1. The finite prescribed involutions and their support -/

noncomputable section
open Classical Function Set
open Paper7.Arrows (Rule)
open Paper7.TreeGame (X)
open Paper7.Arrays.Example (Γ T Alphabet step step_mul_self)
namespace Paper7.Patch
variable {n : ℕ}

namespace Local
variable (y : T n) (F : Finset (Γ n))

namespace Charts
variable {y F} (D : Charts y F)

def move (i : Alphabet n) (o : Option ↥(vertices y F)) : Γ n :=
  match o with
  | none => 1
  | some g =>
    if active y F g.val i then D.s (g.val * step n i) * (D.s g.val)⁻¹ else 1

def turn (i : Alphabet n) (p : X n) := D.move i (D.code p) • p

theorem turn_borel (i) : Measurable (D.turn i) :=
  Ordering.measurable_switch D.code_borel (fun o p => D.move i o • p)
    (fun o => (continuous_const_smul (D.move i o)).measurable)

theorem sends {g i x} (h : active y F g i) (hx : x ∈ D.U) :
    D.turn i (D.s g • x) = D.s (g * step n i) • x := by
  rw [turn,D.decode (origin y F h) hx]
  change (if active y F g i then D.s (g * step n i) * (D.s g)⁻¹ else (1 : Γ n)) • _ = _
  rw [ite_eq_left h,mul_smul,inv_smul_smul]

theorem moved {i p} (h : D.turn i p ≠ p) :
    ∃ g, active y F g i ∧ ∃ x ∈ D.U, p = D.s g • x := by
  rw [turn] at h
  cases e : D.code p with
  | none => rw [e,move,one_smul] at h; contradiction
  | some g =>
    by_cases ha : active y F g.val i
    · exact ⟨g.val,ha,_,(D.code_some g).mp e,(smul_inv_smul _ p).symm⟩
    · rw [e,move,ite_eq_right ha,one_smul] at h
      contradiction

theorem invol (i) : Involutive (D.turn i) := by
  intro p
  by_cases h : D.turn i p = p
  · rw [h,h]
  obtain ⟨g,hg,x,hx,rfl⟩ := D.moved h
  rw [D.sends hg hx,D.sends (rev y F hg) hx,back]

theorem zero (p) : D.turn 0 p = p := by
  by_contra h
  obtain ⟨g,hg,x,hx,rfl⟩ := D.moved h
  rw [D.sends hg hx,show step n 0 = 1 from rfl,mul_one] at h
  contradiction

def moves : Finset (Γ n) :=
  insert 1 (Finset.image₂ (fun g h => D.s h * (D.s g)⁻¹) (vertices y F) (vertices y F))

theorem allowed (i p) : Lists.Allowed D.moves p (D.turn i p) := by
  by_cases h : D.turn i p = p
  · exact ⟨1,Finset.mem_insert_self _ _,(one_smul _ p).trans h.symm⟩
  obtain ⟨g,hg,x,hx,rfl⟩ := D.moved h
  exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_image₂.mpr
    ⟨_,origin y F hg,_,forward y F hg,rfl⟩),by rw [D.sends hg hx,mul_smul,inv_smul_smul]⟩

end Charts
end Local
end Paper7.Patch
