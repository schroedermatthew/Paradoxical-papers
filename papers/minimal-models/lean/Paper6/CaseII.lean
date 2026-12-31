import Paper6.Selection

/-! # The finite-stage obstruction from the partial flows (§§10.2–10.4)
The roots and ranks of the forest are calculated here, before passing to
the end assignments and applying the common-path argument. -/
noncomputable section
namespace Paper6.Lift
open Paper5 Paper5.Grove Paper5.Exterior Paper6.Ray
variable {Γ X C : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] {K : C → ℕ} [∀ c, NeZero (K c)]
  {m h q : ℕ} {d : Basis Γ m}

def generators (d : Basis Γ m) (le : q+1 ≤ m+3) : FreeGroup (Fin (q+1)) →* Γ :=
  d.map.comp (FreeGroup.map (earlyIndex le))

theorem independent (d : Basis Γ m) (le : q+1 ≤ m+3) :
    Function.Injective (generators d le) :=
  d.inj.comp (FreeGroup.map_injective (early_injective le))

namespace Residual
variable [Fintype C] (R : Residual X d K h q)

theorem active (c : C) (x) (i : ZMod (K c)) :
    R.selection.hyp.family.active x ⟨1,⟨c,i⟩⟩ ↔ R.I c x = 1 := by
  rw [R.selection.hyp.active_iff]
  change R.I c ((1:Γ)⁻¹ • x) = 1 ↔ _
  simp

theorem selected (le : q+1 ≤ m+3) :
    Selected (generators d le) R.selection.hyp.family R.I h := by
  intro c x hx i
  obtain ⟨s,card,all⟩ := (R.spec x ⟨c,i⟩ hx).2.2.2
  refine ⟨s,card,fun j hj => ?_⟩
  change edge d (cycle K) R.choose x ⟨1,⟨c,i⟩⟩ _
  refine ⟨earlyIndex le j,?_,?_⟩
  · simpa using all j hj
  · have e : generators d le (FreeGroup.of j) = d.pos (earlyIndex le j) := by
      simp [generators,Basis.pos,Basis.step,FreeGroup.of]
    rw [e]
    change V.mk (1 * d.pos _) _ = _
    rw [one_mul]
    rfl

/-- A point of the space of ends supplies exactly the missing divergence. -/
theorem end_balance (z : R.selection.hyp.family.Whole) (l : Layers K) :
    let G := R.selection.hyp.family
    let v : V Γ (Layers K) := ⟨1,l⟩
    ∑ w ∈ G.nbr v, (G.bit (v,w) z.val - G.bit (w,v) z.val) =
      R.r l (G.stopProj z.val) := by
  intro G v
  rw [G.balance z.val v _ (Finset.Subset.refl _),ite_eq_right (z.property v),add_zero]
  exact DFunLike.congr_fun (R.rank_eq l) (G.stopProj z.val)

variable {W T : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
  [TotallyDisconnectedSpace W] [MulAction Γ W] [ContinuousConstSMul Γ W]
  [TopologicalSpace T] [MulAction Γ T] [ContinuousConstSMul Γ T]
  {B : SubMulAction Γ W} [CompactSpace B]

/-- (19) in Case II for the forest constructed from the partial row data.
The test map adding the bits to the partial assignments is a hypothesis. -/
theorem equation19_II (R : Residual B d K h q)
    (S : ℕ → SubMulAction Γ W)
    (cl : ∀ n, IsClosed (S n : Set W)) (dec : ∀ n, (S (n+1) : Set W) ⊆ S n)
    (lim : (B : Set W) = ⋂ n, (S n : Set W))
    (change : ∀ n, Base.FiniteChanges Γ (S n))
    (inf : period Γ B = 0) (free : ∀ (g : Γ) (x : B), g • x = x → g = 1)
    {J : Rows} (rows : ∀ c, ∃ k ∈ J, k.val = K c)
    (background : ∀ c, (∑ i, R.r ⟨c,i⟩) - ((K c : ℤ) * R.p c) • 1 ∈ differences Γ B)
    (fill : C(R.selection.hyp.family.Whole,T)) (eqv : ∀ (g : Γ) x, fill (g • x) = g • fill x)
    (z : ℤ) (hz : z • (1 : C(T,ℤ)) ∈ differences Γ T) : (rowGcd J : ℤ) ∣ z := by
  have le : q+1 ≤ m+3 := by have := R.room; omega
  refine forest_test (generators d le) S cl dec lim change inf free
    (by have := R.size; omega : q+1 = 2*h+5) (independent d le) rows
    R.selection.hyp.family R.I R.p R.active (R.selected le) ?_ fill eqv z hz
  intro c
  simp_rw [R.rank_eq]
  exact background c

end Residual
end Paper6.Lift
