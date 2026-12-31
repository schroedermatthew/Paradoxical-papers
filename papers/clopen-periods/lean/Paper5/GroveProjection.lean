import Paper5.GroveMask
import Paper5.GroveCut
import Paper5.Descent

/-!
# Injectivity on the stopped compactification

A base function has zero positive-degree mixed differences. Every
formal coefficient of maximal degree therefore vanishes on tuples
of present edges belonging to distinct components. On the remaining
tuples the monomial reduces to lower degree by the two-edge identity.
The cutoff is equivariant, so this reduction works on differences.
-/
noncomputable section
namespace Paper5.Grove.Family
open Classical Finset TopologicalSpace
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (F : Family Γ X L)
local notation "W" => V Γ L
local notation "E" => Edge Γ L
local notation "Z" => F.Stopped

variable [ContinuousConstSMul Γ X] [CompactSpace X] [TotallySeparatedSpace X]

theorem drop_degree {n : ℕ} (a : C(X,ℤ)) (h : a.comp F.stopProj ∈ F.lower (n+1)) :
    a.comp F.stopProj ∈ F.lower n := by
  obtain ⟨D,A,hs,hd,hq⟩ := F.leading h
  have vanish (T : Finset E) (ht : T.card = n+1) (x : X) (ha : F.Apart T x) : A T x = 0 := by
    obtain ⟨δ,e⟩ := F.detector T x ha
    rw [←hd T ht x δ e]
    have p := e ∅ (by simp) a
    have ne : (∅ : Finset E) ≠ T := by intro q; rw [← q,card_empty] at ht; omega
    simpa only [mono,prod_empty,mul_one,ite_eq_right ne] using p
  let Q : F.Mask n :=
    { onSet := fun T => ⟨keep A T,keep_clopen D A hs T⟩
      stable := keep_move A
      full := fun T ht x ha => ⟨card_pos.mp (by omega),fun g =>
        vanish _ ((move_card g T).trans ht) _ (ha.carry g)⟩ }
  have eq (T : Finset E) : F.part Q T (A T) = 0 := by
    have he : charFn (Q.onSet T) * A T = 0 := by
      ext x
      rw [mul_apply,charFn_apply,zero_apply]
      split
      · rename_i hx
        change x ∈ keep A T at hx
        have t := hx.2 1
        have hm : move (1 : Γ) T = T := by simp [move]
        rw [hm,one_smul] at t
        rw [t,mul_zero]
      rw [zero_mul]
    change F.mono T (charFn (Q.onSet T) * A T) = _
    rw [he]
    ext z
    simp [F.mono_apply]
  simpa only [eq,sum_const_zero,sub_zero] using hq Q D (Subset.refl D)

theorem reflect (a : C(X,ℤ)) (h : a.comp F.stopProj ∈ differences Γ _) :
    a ∈ differences Γ X := by
  rw [← Forest.relations_top] at h
  obtain ⟨n,hn⟩ := Forest.finite_stage _ F.deg_mono F.exhaustive h
  have e : a.comp F.stopProj ∈ F.lower 0 := by
    induction n with
    | zero => exact hn
    | succ n ih => exact ih (F.drop_degree a hn)
  rw [lower,F.degree_zero] at e
  have onto : Function.Surjective F.stopProj := by
    intro x
    obtain ⟨b,hb,_⟩ := F.rooted x none
    exact ⟨⟨(x,b),hb⟩,rfl⟩
  exact Forest.reflect_base F.stopProj onto (fun _ _ => rfl) a e

end Paper5.Grove.Family
