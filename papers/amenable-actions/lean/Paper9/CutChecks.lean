import Paper9.CutProposition

/-! §3.1. The numerical 4-to-3 example, both boundary failures,
and an explicit obstruction to an overfull packing. -/
open Set TopologicalSpace
namespace Paper9.Cut

example : Width 3 = 7 ∧ 3 * Width 3 ≤ 2^5 ∧ 3^5 ≤ (60+1)*(3+1) := by decide
example : ¬ 3 * Width 3 ≤ 2^4 := by decide
example : ¬ 3^5 ≤ (59+1)*(3+1) := by decide

theorem four_three {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    (ht : ThreeTwo G X) {A B : Set X} (ha : IsClopen A) (hb : IsClopen B)
    (j : Fits G A B 4 3) : Fits G A B 1 1 := by
  obtain ⟨R,hr,c,U,_,d,w,t⟩ := parameters (n := 3) ha hb j 5 60 (by decide) (by decide)
  exact combine d hr w (shrink ht d c 5 t)

example {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [Subsingleton X] (x : X) : ¬ Fits G ({x} : Set X) univ 2 1 := by
  rintro ⟨p⟩
  have eq := (p.inj 0 1 x x rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _)).1
  exact (by decide : (0 : Fin 2) ≠ 1) eq

end Paper9.Cut
