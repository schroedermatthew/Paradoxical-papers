import Paper9.CutLength
import Paper9.CutThree

/-! §3.1. At each three-to-two step the retained motion is
one of the motions at the original point. Thus iteration preserves
the same symmetric word budget, including off the admitted sets. -/

open Paper8.Fiber.Selection TopologicalSpace Set
open scoped Classical
noncomputable section
namespace Paper9.Cut

variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X]
    [CompactSpace X] [ZeroDimensionalSpace X] [ContinuousConstSMul G X]
    {A B : Set X} {S : Set G} {L a b : ℕ}

theorem short_three_two (h : Paper8.TopologicallyAmenable G X) (ha : IsClopen A)
    (p : Short G S L A B (3*a) (2*b)) : Short G S L A B a b := by
  obtain ⟨r,budget⟩ := p
  let i : Fin a × Port ≃ Fin (3*a) := Fintype.equivOfCardEq (by simp [Port,Nat.mul_comm])
  let j : Fin (2*b) ≃ Fin b × Bool := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let q := r.relabel i.toEmbedding j.toEmbedding
  obtain ⟨t,ht,inj⟩ := one_port h ha q
  refine ⟨⟨fun k x => ((q.step (k,t k x) x).1,(q.step (k,t k x) x).2.1),?_,
    fun _ _ hx => q.into _ _ hx,inj⟩,fun k x => budget (i (k,t k x)) x⟩
  exact fun k => (branch (ht k) (f := fun w => q.step (k,w)) (fun _ => q.lc _)).comp
    (fun z => (z.1,z.2.1))

theorem short_shrink (h : Paper8.TopologicallyAmenable G X) (ha : IsClopen A)
    (_hb : IsClopen B) (k : ℕ) (p : Short G S L A B (3^k) (2^k)) : Short G S L A B 1 1 := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [pow_succ',pow_succ'] at p
    exact ih (short_three_two h ha p)

end Paper9.Cut
