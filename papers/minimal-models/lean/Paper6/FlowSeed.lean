import Paper6.FlowNetwork
import Paper6.FlowCrossing
import Paper5.UniformGraph

/-! # §§4.3, 9.3. Initial maps with room on every edge

Use Paper 5's common graph, with the step set enlarged by any further
fixed steps. The same period-d model is used in all its multiple rows.
-/

noncomputable section
namespace Paper6.Flow
open Classical Finset Paper5 Paper5.Reduction

/-- (10). A single strict capacity for the finitely many divisors of k.
M d is the upper bound supplied by the initial map from Paper 5. -/
theorem equation10 (k : ℕ) (hk : 0 < k) (M : ℕ → ℤ) :
    ∃ C : ℤ, k ≤ C ∧ ∀ d : ℕ, d ∣ k → (↑(k/d) : ℤ) * M d < C := by
  let a := fun d : ℕ => (↑(k/d) : ℤ) * M d
  obtain ⟨b,hb⟩ := (k.divisors.finite_toSet.image a).bddAbove
  refine ⟨max k (b+1),le_max_left _ _,fun d hd => ?_⟩
  have he : a d ≤ b := hb (Set.mem_image_of_mem a (Nat.mem_divisors.mpr ⟨hd,hk.ne'⟩))
  exact (Int.lt_add_one_of_le he).trans_le (le_max_right _ _)

namespace Graph
variable {Γ X Z : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [TopologicalSpace Z] [MulAction Γ Z] {n ℓ : ℕ} (A : Graph Γ X n ℓ) (S : Finset Γ)
  (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
  (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H)
  {S₀ : Finset Γ} {k d : ℕ} {M C : ℤ} (p : C(Z,FlowSpace S₀ (d : ℤ) M))

/-- Translation acts on the initial vertex of the fixed traversal or
of the underlying extra arrow. -/
def translate (g : Γ) : Traversal Γ S n → Traversal Γ S n
  | .inl (v,s) => .inl (g*v,s)
  | .inr (v,a) => .inr (g*v,a)

def seed (k : ℕ) (z : Z) : Traversal Γ S n → ℤ :=
  padded S (fun x s => (↑(k/d) : ℤ) * value p z x s)

omit [MulAction Γ Z] [MulAction Γ X] in
theorem seed_continuous (k : ℕ) :
    Continuous (fun w : X × Z => seed (n := n) S p k w.2) := by
  refine continuous_pi fun e => ?_
  rcases e with ⟨v,s⟩ | a
  · exact continuous_const.mul (((continuous_apply s.val).comp
      ((continuous_apply v).comp (continuous_value p))).comp continuous_snd)
  exact continuous_const

theorem seed_equivariant (i : Initial S₀ d M p) (k : ℕ) (g : Γ) (z : Z)
    (e : Traversal Γ S n) : seed S p k (g • z) (translate S g e) = seed S p k z e := by
  rcases e with ⟨v,s⟩ | a
  · simp only [seed,padded,translate,value,i.eqv]
    change _ * ((p z).val (g⁻¹ * (g*v)) s.val).val = _
    rw [inv_mul_cancel_left]
  rfl

/-- Stage zero, and all untouched rows k > n. Padding and scaling keep
skew symmetry, give divergence k, and leave every step free. -/
theorem seed_properties (i : Initial S₀ d M p) (sub : S₀ ⊆ S)
    (hk : 0 < k) (hd : d ∣ k) (hc : (k : ℤ) ≤ C) (room : (↑(k/d) : ℤ) * M < C)
    (x : X) (z : Z) (m : ℕ) :
    let G := A.network S hs H inc stay x
    let u := seed (n := n) S p k z
    G.valid C u ∧ (∀ e, |u e| < C) ∧ (∀ v, G.divergence u v = k) ∧
      G.short C ∅ u m (m+1) := by
  let G := A.network S hs H inc stay x
  let u := seed (n := n) S p k z
  have slack (e) : |u e| < C := by
    rcases e with ⟨v,s⟩ | a
    · change |(↑(k/d) : ℤ) * value p z v s.val| < C
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (i.slack z v s.val).le (Int.natCast_nonneg _)).trans_lt room
    change |(0 : ℤ)| < C
    simp only [abs_zero]
    omega
  refine ⟨fun e => ⟨(slack e).le,?_⟩,slack,?_,?_⟩
  · rcases e with ⟨v,s⟩ | a
    · change (↑(k/d) : ℤ) * value p z (v*s.val) s.val⁻¹ = -((↑(k/d) : ℤ) * value p z v s.val)
      unfold value
      by_cases h : s.val ∈ S₀
      · rw [(p z).property.2.1 v s.val h,mul_neg]
      have hn : s.val⁻¹ ∉ S₀ := fun he => h (by simpa using i.graph.symm _ he)
      simp [(p z).property.1 _ _ h,(p z).property.1 _ _ hn]
    · rcases a with ⟨v,j,b⟩
      simp [network,flip,seed,padded]
  · intro v
    unfold seed
    rw [A.padded_div S hs H inc stay,← mul_sum]
    have e : ∑ s ∈ S₀, value p z v s = ∑ s ∈ S, value p z v s :=
      sum_subset sub fun s _ hn => (p z).property.1 _ _ hn
    rw [← e, show ∑ s ∈ S₀, value p z v s = (d : ℤ) from (p z).property.2.2 v]
    exact_mod_cast Nat.div_mul_cancel hd
  intro v _ w _ h
  refine h.map ?_
  rintro _ _ ⟨e,rfl,rfl⟩
  exact ⟨Set.notMem_empty _,Set.notMem_empty _,e,rfl,rfl,(le_abs_self _).trans_lt (slack e)⟩

end Graph
end Paper6.Flow
