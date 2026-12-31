import Paper5.PeriodTest
import Paper5.Swaps
import Paper5.ThresholdCone

/-!
# Proposition 2 with one fixed group and space

Refine the equality at the threshold into a matrix of clopen values.
The group generators move the entries of the matrix. Every word
preserves the value, so the counter gives exactly the obstruction.
-/

noncomputable section
open Classical
namespace Paper5.Model
open Paper2 TopologicalSpace

variable {V Q : Type} [TopologicalSpace V] [AddCommMonoid Q] {μ : Set V → Q}

omit [TopologicalSpace V] in
theorem sum_partition {D : Set V} {I : Type} [Fintype I] (P : I → Set V)
    (hd : Pairwise fun i j => Disjoint (P i) (P j)) (hu : ⋃ i, P i = D) (x : V) :
    ∑ i, stack (P i) 1 x = stack D 1 x := by
  subst D
  apply count_split P x _ (fun i h => Set.mem_iUnion.mpr ⟨i,h⟩)
  intro hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  exact ⟨i,hi,fun j hj => by_contra fun ne => Set.disjoint_left.mp (hd ne) hj hi⟩

omit [AddCommMonoid Q] in
/-- Let the letters act by the given value-preserving homeomorphisms. -/
theorem on_letters {I : Type} (e : I → V ≃ₜ V)
    (he : ∀ i, Preserves μ (e i)) :
    ∃ (_ : MulAction (FreeGroup I) V) (_ : ContinuousConstSMul (FreeGroup I) V),
      (∀ g : FreeGroup I, Preserves μ (motion g)) ∧
      ∀ i, (motion (FreeGroup.of i) : V ≃ₜ V) = e i := by
  let ρ := FreeGroup.lift e
  let _ : MulAction (FreeGroup I) V := MulAction.compHom V ρ
  let _ : ContinuousConstSMul (FreeGroup I) V := ⟨fun g => (ρ g).continuous⟩
  refine ⟨inferInstance,inferInstance,?_,?_⟩
  · intro g
    suffices Preserves μ (ρ g) from this
    induction g using FreeGroup.induction_on with
    | one => rw [map_one]; intro U _; exact congrArg μ (Set.image_id _)
    | of i => rw [show ρ (FreeGroup.of i) = e i from FreeGroup.lift_apply_of]; exact he _
    | inv_of i ih => rw [map_inv]; exact ih.inv
    | mul g h hg hh => rw [map_mul]; exact hh.comp hg
  · intro i
    ext x
    exact congrArg (fun f : V ≃ₜ V => f x) (show ρ (FreeGroup.of i) = e i from
      FreeGroup.lift_apply_of)

omit [AddCommMonoid Q] in
theorem generate {I : Type} [Fintype I] [Nonempty I] (e : I → V ≃ₜ V)
    (he : ∀ i, Preserves μ (e i)) :
    ∃ (_ : MulAction (FreeGroup ℕ) V) (_ : ContinuousConstSMul (FreeGroup ℕ) V),
      (∀ g : FreeGroup ℕ, Preserves μ (motion g)) ∧
      ∃ g : I → FreeGroup ℕ, ∀ i, (motion (g i) : V ≃ₜ V) = e i := by
  obtain ⟨p,hp⟩ := exists_surjective_nat I
  obtain ⟨act,cts,inv,hg⟩ := on_letters (e ∘ p) (fun i => he (p i))
  refine ⟨act,cts,inv,fun i => FreeGroup.of (Function.surjInv hp i),fun i => ?_⟩
  rw [hg, Function.comp_apply, Function.surjInv_eq hp i]

variable [CompactSpace V] [MetrizableSpace V] [ZeroDimensionalSpace V] {q k : ℕ}

theorem build_action (hq : 0 < q) (hk : 0 < k) (hr : Refines Q)
    (h : Pairing.Splitting μ) (v : Q) (ht : μ Set.univ = (3 : ℕ) • v)
    (hp : Pattern ((3 : ℕ) • v) q k) :
    ∃ (_ : MulAction (FreeGroup ℕ) V) (_ : ContinuousConstSMul (FreeGroup ℕ) V),
      (∀ g : FreeGroup ℕ, Preserves μ (motion g)) ∧ Equidecomp (FreeGroup ℕ) V q (q+k) := by
  let I := Fin q × Fin 3
  let J := Fin (q+k) × Fin 3
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (q+k) := ⟨by omega⟩
  have eq := (hp q (q+k) (by omega)).mpr ⟨le_rfl,by omega,by simp⟩
  obtain ⟨D,hd,dd,ud,vd⟩ := h.split_family isClopen_univ (fun _ : Fin 3 => v) (by simp [ht])
  obtain ⟨M,rows,cols⟩ := hr (fun _ : I => v) (fun _ : J => v) (by
    simpa [I,J,mul_smul] using eq)
  choose U hu du uu vu using fun i : I => h.split_family (hd i.2) (M i)
    ((rows i).trans (vd i.2).symm)
  choose W hw dw uw vw using fun j : J => h.split_family (hd j.2) (fun i => M i j)
    ((cols j).trans (vd j.2).symm)
  have match_one (a : I × J) :
      ∃ f : V ≃ₜ V, Preserves μ f ∧ f '' U a.1 a.2 = W a.2 a.1 := by
    obtain ⟨i,j⟩ := a
    have spare : ∀ x y : Fin 3, ∃ z, x ≠ z ∧ y ≠ z := by decide
    obtain ⟨z,hi,hj⟩ := spare i.2 j.2
    have si : U i j ⊆ D i.2 := (Set.subset_iUnion _ j).trans (uu i).subset
    have sj : W j i ⊆ D j.2 := (Set.subset_iUnion _ i).trans (uw j).subset
    apply via_spare h (hu i j) (hw j i) (hd z) ((dd hi).mono_left si)
      ((dd hj).mono_left sj) ((vu i j).trans (vw j i).symm)
    rw [vu,vd,← rows i]
    exact below_sum (M i) j
  choose e he hem using match_one
  obtain ⟨act,cts,inv,g,hg⟩ := generate e he
  refine ⟨act,cts,inv,equidecomp_iff.mpr ⟨I × J,inferInstance,fun a => U a.1 a.2,g,
    fun a => hu _ _,?_,?_⟩⟩
  · intro x
    rw [Fintype.sum_prod_type]
    simp_rw [fun i => sum_partition (U i) (du i) (uu i) x]
    unfold I
    rw [Fintype.sum_prod_type]
    simp_rw [sum_partition D dd ud x]
    simp [height]
  · intro x
    simp_rw [hg,hem]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [fun j => sum_partition (W j) (dw j) (uw j) x]
    unfold J
    rw [Fintype.sum_prod_type]
    simp_rw [sum_partition D dd ud x]
    simp [height]


/-- Proposition 2, also realizing the common group and Cantor space
in the paragraph following the proposition. -/
theorem proposition2 (hq : 0 < q) (hk : 0 < k) :
    ∃ (_ : MulAction (FreeGroup ℕ) (ℕ → Bool))
      (_ : ContinuousConstSMul (FreeGroup ℕ) (ℕ → Bool)),
      period (FreeGroup ℕ) (ℕ → Bool) = k ∧
      ∀ i j : ℕ, i ≠ j → (Equidecomp (FreeGroup ℕ) (ℕ → Bool) i j ↔
        q ≤ i ∧ q ≤ j ∧ (k : ℤ) ∣ (j : ℤ) - i) := by
  obtain ⟨Q,mon,ct,hr,hd,hc,v,hp⟩ :=
    realize_pattern (t := 3*q) (d := 3*k) (by omega) (by omega)
  have hn : (3 : ℕ) • v ≠ 0 := by
    intro eq
    have bad := (hp.scale 0 1 (by decide)).mp (by simp [eq])
    omega
  have : PerfectSpace (ℕ → Bool) := perfect_binary_streams
  obtain ⟨μ,h,ht⟩ := ValueStage.realize (ℕ → Bool) hr hd hc _ hn
  obtain ⟨act,cts,inv,step⟩ := build_action hq hk hr h v ht hp.scale
  have only_if (i j : ℕ) (ne : i ≠ j) (e : Equidecomp (FreeGroup ℕ) (ℕ → Bool) i j) :
      q ≤ i ∧ q ≤ j ∧ (k : ℤ) ∣ (j : ℤ) - i := by
    apply (hp.scale i j ne).mp
    rw [← ht]
    exact conserved h inv e
  refine ⟨act,cts,?_,fun i j ne => ⟨only_if i j ne,fun ⟨a,b,c⟩ => step.congruent a b c⟩⟩
  exact period_of_spectrum hk step fun i j _ _ ne e => (only_if i j ne e).2.2

end Paper5.Model
