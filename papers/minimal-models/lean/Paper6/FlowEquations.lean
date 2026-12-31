import Paper6.FlowGraph

/-! # §4.4. Reading an equation from a row

An equivariant assignment is specified by its continuous root values.
At v read these functions at v⁻¹ • x. This also fixes the inverse on
the incoming term for the arrows from §4.1.
-/

noncomputable section
namespace Paper6.Flow
open Classical Finset Paper5

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {n ℓ : ℕ} (A : Graph Γ X n ℓ)

namespace Graph

/-- Outgoing minus incoming arrow values, in one layer. Identity motions
can be left in both sums since their two contributions cancel. -/
def div (f : Fin n → C(X,ℤ)) (x : X) : ℤ :=
  (∑ i, f i x) - ∑ e ∈ A.incoming x, f e.1 (A.source e x)

/-- The clopen split by displacement. -/
def piece (f : Fin n → C(X,ℤ)) (e : A.Candidate) : C(X,ℤ) where
  toFun x := if A.step e.1 x = e.2.val then f e.1 x else 0
  continuous_toFun := ((A.lc e.1).comp₂ ((IsLocallyConstant.iff_continuous _).mpr (f e.1).continuous)
    (fun s t => if s = e.2.val then t else 0)).continuous

theorem piece_sum (f : Fin n → C(X,ℤ)) (x : X) :
    ∑ e : A.Candidate, A.piece f e x = ∑ i, f i x := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (⟨A.step i x,A.mem i x⟩ : A.T)]
  · simp [piece]
  · intro t _ ht
    have hn : A.step i x ≠ t.val := fun he => ht (Subtype.ext he.symm)
    simp [piece,hn]
  · simp

variable [ContinuousConstSMul Γ X]

/-- The arrow term of (11). -/
def arrowSum (f : Fin n → C(X,ℤ)) : C(X,ℤ) :=
  ∑ e : A.Candidate, (A.piece f e - pull e.2.val⁻¹ (A.piece f e))

theorem arrowSum_mem (f : Fin n → C(X,ℤ)) :
    A.arrowSum f ∈ differences Γ X :=
  AddSubgroup.sum_mem _ fun _ _ => sub_pull_mem _ _

theorem arrowSum_apply (f : Fin n → C(X,ℤ)) (x : X) :
    A.arrowSum f x = A.div f x := by
  simp only [arrowSum,sum_apply,sub_apply,pull_apply,sum_sub_distrib,A.piece_sum]
  unfold div incoming
  rw [sum_filter]
  rfl

end Graph

variable [ContinuousConstSMul Γ X]

omit [ContinuousConstSMul Γ X] in
/-- For a symmetric step set, reversing the step converts the incoming
positive part into the negative part. Involutions need no extra term. -/
theorem positive_parts (S : Finset Γ) (hs : ∀ s ∈ S, s⁻¹ ∈ S)
    (f : Γ → C(X,ℤ)) (skew : ∀ s ∈ S, ∀ x, f s⁻¹ (s⁻¹ • x) = -f s x) (x : X) :
    ∑ s ∈ S, (max (f s x) 0 - max (f s (s • x)) 0) = ∑ s ∈ S, f s x := by
  have hin : ∑ s ∈ S, max (f s (s • x)) 0 = ∑ s ∈ S, max (-f s x) 0 := by
    symm
    refine sum_nbij' Inv.inv Inv.inv hs hs (fun _ _ => inv_inv _) (fun _ _ => inv_inv _)
      fun s h => ?_
    rw [skew s h]
  rw [sum_sub_distrib,hin,← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by omega

/-- (11), Case I. A row of constant divergence k kills the constant k. -/
theorem equation11_I (S : Finset Γ) (hs : ∀ s ∈ S, s⁻¹ ∈ S)
    (f : Γ → C(X,ℤ)) (skew : ∀ s ∈ S, ∀ x, f s⁻¹ (s⁻¹ • x) = -f s x)
    (a : Fin n → C(X,ℤ)) {k : ℕ} (h : ∀ x, (∑ s ∈ S, f s x) + A.div a x = k) :
    (k : ℤ) • (1 : C(X,ℤ)) ∈ differences Γ X := by
  let F (s : Γ) : C(X,ℤ) := ⟨fun x => max (f s x) 0, (f s).continuous.max continuous_const⟩
  have e : (k : ℤ) • (1 : C(X,ℤ)) = (∑ s ∈ S, (F s - pull s (F s))) + A.arrowSum a := by
    ext x
    simp only [zsmul_eq_mul,mul_one,add_apply,sum_apply,sub_apply,pull_apply,
      A.arrowSum_apply,intCast_apply_eq_const]
    exact ((congrArg (· + A.div a x) (positive_parts S hs f skew x)).trans (h x)).symm
  rw [e]
  exact AddSubgroup.add_mem _ (AddSubgroup.sum_mem _ fun _ _ => sub_pull_mem _ _) (A.arrowSum_mem _)

variable {k m : ℕ} [NeZero k]

/-- The previous layer for an incoming lift of a fixed edge. -/
def prev (k : ℕ) [NeZero k] : Equiv.Perm (Fin k) := Equiv.addRight (-1)

/-- The fixed edges come from the previous layer. Extra arrows stay in
their layer. This definition imposes no condition on the divergence. -/
def layerDiv (s : Fin m → Γ) (f : Fin k → Fin m → C(X,ℤ))
    (a : Fin k → Fin n → C(X,ℤ)) (i : Fin k) (x : X) : ℤ :=
  (∑ j, (f i j x - f (prev k i) j (s j • x))) + A.div (a i) x

/-- (11), independent assertion for a single copy in Case II.
The sum of the root divergences is a sum of differences for arbitrary
continuous integer edge assignments. -/
theorem equation11_layers (s : Fin m → Γ) (f : Fin k → Fin m → C(X,ℤ))
    (a : Fin k → Fin n → C(X,ℤ)) :
    ∃ F ∈ differences Γ X, ∀ x, F x = ∑ i, layerDiv A s f a i x := by
  let F (j : Fin m) : C(X,ℤ) := ∑ i, f i j
  refine ⟨(∑ j, (F j - pull (s j) (F j))) + ∑ i, A.arrowSum (a i),?_,?_⟩
  · exact AddSubgroup.add_mem _ (AddSubgroup.sum_mem _ fun _ _ => sub_pull_mem _ _)
      (AddSubgroup.sum_mem _ fun _ _ => A.arrowSum_mem _)
  intro x
  simp only [layerDiv,add_apply,sum_apply,sub_apply,pull_apply,A.arrowSum_apply,sum_add_distrib]
  congr 1
  rw [sum_comm (f := fun i j => f i j x - f (prev k i) j (s j • x))]
  refine sum_congr rfl fun j _ => ?_
  simp only [F,sum_apply,sum_sub_distrib]
  rw [Equiv.sum_comp (prev k) (fun i => f i j (s j • x))]

theorem copy_equation (s : Fin m → Γ) (f : Fin k → Fin m → C(X,ℤ))
    (a : Fin k → Fin n → C(X,ℤ)) {p : ℤ} (h : ∀ i x, layerDiv A s f a i x = p) :
    ((k : ℤ) * p) • (1 : C(X,ℤ)) ∈ differences Γ X := by
  obtain ⟨F,hF,e⟩ := equation11_layers A s f a
  have he : F = ((k : ℤ) * p) • (1 : C(X,ℤ)) := by
    ext x
    simp [e,h]
  exact he ▸ hF

/-- (11), Case II. Subtract the sums of divergences of the q and q+1 copies. -/
theorem equation11_II (s : Fin m → Γ) (f g : Fin k → Fin m → C(X,ℤ))
    (a b : Fin k → Fin n → C(X,ℤ)) {q : ℤ}
    (h : ∀ i x, layerDiv A s f a i x = q) (h' : ∀ i x, layerDiv A s g b i x = q+1) :
    (k : ℤ) • (1 : C(X,ℤ)) ∈ differences Γ X := by
  have hm := (differences Γ X).sub_mem (copy_equation A s g b h') (copy_equation A s f a h)
  rwa [← sub_smul,show (k : ℤ) * (q+1) - k*q = k by ring] at hm

end Paper6.Flow
