import Paper5.ReductionShort
import Paper5.ColorRepair

/-! # Finite modifications of the holes and the flow, §14.2 -/

namespace Paper5.Reduction
open Classical Cayley Set

variable {G : Type} [Group G] {S : Finset G} {P Q : Set G}
  {C k : ℤ} {f g : G → G → ℤ}

theorem change_holes (symm : ∀ s ∈ S, s⁻¹ ∈ S) (h : Crosses S C P f)
    {D : Set G} (hd : D.Finite) (same : ∀ x ∉ D, x ∈ P ↔ x ∈ Q)
    (small : {e : G × G | g e.1 e.2 ≠ f e.1 e.2}.Finite) :
    Crosses S C Q g := by
  intro v U sub inf other fin
  have old : U \ D ⊆ outside S P v := by
    intro x hx
    exact ⟨(sub hx.1).1,fun t => (sub hx.1).2 ((same x hx.2).mp t)⟩
  have into : (outside S Q v \ U) \ D ⊆ outside S P v \ (U \ D) := by
    intro x hx
    exact ⟨⟨hx.1.1.1,fun t => hx.1.1.2 ((same x hx.2).mp t)⟩,fun t => hx.1.2 t.1⟩
  apply h v _ old (inf.sdiff hd) ((other.sdiff hd).mono into)
  have flip_inj : Function.Injective (flip (Γ := G)) :=
    Function.LeftInverse.injective (show Function.LeftInverse Cayley.flip Cayley.flip from Cayley.flip_flip)
  have fe := (hd.prod S.finite_toSet).preimage flip_inj.injOn
  apply ((fin.union small).union fe).subset
  rintro ⟨x,s⟩ ⟨hx,hs,hy,lt⟩
  by_cases bad : x*s ∈ D
  · exact .inr ⟨bad,symm s hs⟩
  by_cases eq : g x s = f x s
  · refine .inl (.inl ⟨hx.1,hs,⟨⟨hy.1.1,?_⟩,fun t => hy.2 ⟨t,bad⟩⟩,?_⟩)
    · exact fun t => hy.1.2 ((same _ bad).mpr t)
    · exact eq.trans_lt lt
  · exact .inl (.inr eq)


theorem balance_change (symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hf : Valid S C f) (hg : Valid S C g) (ok : ∀ x, divAt S f x = k)
    (fixed : ∀ x ∈ Q, divAt S g x = k) {T : Finset G}
    (same : ∀ x ∉ T, ∀ s ∈ S, g x s = f x s) :
    Balanced S k Q g T := by
  refine ⟨fun x hx => ⟨?_,fun q => hx (sub_eq_zero.mpr (fixed x q).symm)⟩,fun v => ?_⟩
  · by_contra t
    have e : divAt S g x = divAt S f x := Finset.sum_congr rfl (same x t)
    exact hx (sub_eq_zero.mpr (e.trans (ok x)).symm)
  let U := T.filter (Connected S v)
  have eq : ∑ x ∈ U, divAt S g x = ∑ x ∈ U, divAt S f x := by
    rw [sum_div symm hg,sum_div symm hf]
    apply Finset.sum_congr rfl
    rintro ⟨x,s⟩ h
    obtain ⟨⟨hx,hs⟩,out⟩ := (mem_arcs _ _ _ _ _).mp h
    have n : x*s ∉ T := fun t => out (Finset.mem_filter.mpr
      ⟨t,.trans _ _ _ (Finset.mem_filter.mp hx).2 (.rel _ _ ⟨s,hs,rfl⟩)⟩)
    have e := same _ n _ (symm s hs)
    rw [(hg x s hs).2,(hf x s hs).2] at e
    exact neg_inj.mp e
  change ∑ x ∈ U, (k - divAt S g x) = 0
  rw [Finset.sum_sub_distrib,eq]
  simp [ok]

end Paper5.Reduction
