import Paper2.Motion
import Paper2.FreeProbability
import Paper2.FiniteAverages

/-! §6.2. The jth permutation group distinguishes all nonempty reduced
words of length at most j at every point of the product. -/
noncomputable section
namespace Paper2.Rooted.FreeProbability
open Marks
attribute [local instance] ballFinite permTopology permDiscrete

theorem exists_motion (d : ℕ) : Nonempty (Motion d) := by
  let D (j : ℕ) := Equiv.Perm (Ball d j)
  let : ∀ j, Fintype (D j) := fun _ => Fintype.ofFinite _
  let a (i : Fin d) (j : ℕ) : D j := (step_invol i).toPerm
  let T (i : Fin d) := Homeomorph.mulLeft (a i)
  obtain ⟨μ,hμ,ht,he,hp,hi⟩ := Frequencies.uniform D
  refine ⟨{
    X := ∀ j, D j
    ρ := T
    invol := ?_
    Y := D
    cut := fun j x => x j
    lc := fun j => (IsLocallyConstant.iff_continuous _).mpr (continuous_apply j)
    onto := ?_
    gen := fun j i x => a i j * x
    factor := fun _ _ _ => rfl
    sep := ?_
    mass := μ
    split := hμ
    total := ht
    empty := he
    nonneg := hp
    inv := fun i => hi (a i)
  }⟩
  · intro i x
    change a i * (a i * x) = x
    have e : a i * a i = 1 := funext fun j => Equiv.ext fun _ => step_invol i _
    rw [← mul_assoc,e,one_mul]
  · intro j y
    exact ⟨Function.update (fun k => (1 : D k)) j y,Function.update_self _ _ _⟩
  · intro j w hn hl hc x
    let f (z : ∀ j, D j) := z j ((x j).symm (origin d j))
    have hx : f x = origin d j := Equiv.apply_symm_apply _ _
    have h := map_walk (f := f) (σ := fun i => T i) (τ := step) (fun _ _ => rfl) w x
    intro e
    have hf : f (walk (fun i => T i) w x) = f x := congrArg (fun u : D j =>
      u ((x j).symm (origin d j))) e
    rw [hf,hx] at h
    apply hn
    rw [← walk_origin w hc hl,← h]
    rfl

end Paper2.Rooted.FreeProbability
