import Paper7.GreedyAction
import Paper7.Compression

/-! # Paper 7, §11.1. The physical array bijection on the group itself -/

noncomputable section
open Set Function Classical
open Paper7.Arrays.Example (Γ T Alphabet step step_mul_self)
namespace Paper7.Patch
variable {n : ℕ}

def target (y : T n) (a : Γ n × Fin n) : Γ n × Fin (n+1) :=
  (a.1 * step n (y.val a.1 a.2).1,(y.val a.1 a.2).2)

theorem bijective (y : T n) : Bijective (target y) := by
  have rev (a : Γ n × Fin n) : (target y a).1 * step n (y.val a.1 a.2).1 = a.1 := by
    simp [target,mul_assoc,step_mul_self]
  constructor
  · intro a b e
    obtain ⟨_,_,unique⟩ := y.property (target y a).1 (target y a).2
    have q : ∀ z, target y z = target y a →
        ((fun p : Alphabet n × Fin n =>
          y.val ((target y a).1 * step n p.1) p.2 = (p.1,(target y a).2)))
            ((y.val z.1 z.2).1,z.2) := by
      intro z hz
      dsimp only
      rw [← hz,rev]
      rfl
    have h := (unique _ (q a rfl)).trans (unique _ (q b e.symm)).symm
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext ((rev a).symm.trans (by rw [h₁,e,rev])) h₂
  · rintro ⟨g,j⟩
    obtain ⟨⟨i,k⟩,hi,_⟩ := y.property g j
    change y.val (g * step n i) k = (i,j) at hi
    exact ⟨(g * step n i,k),by simp [target,hi,mul_assoc,step_mul_self]⟩

def physical (y : T n) := Equiv.ofBijective (target y) (bijective y)

theorem physical_apply (y : T n) (a : Γ n × Fin n) :
    physical y a = (a.1 * step n (y.val a.1 a.2).1,(y.val a.1 a.2).2) := rfl

end Paper7.Patch
