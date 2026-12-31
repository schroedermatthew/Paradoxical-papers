import FiniteSeries.Mixed

/-! # §6.2. Polynomial growth forces finite orbits of elements inside the locally finite layer -/

noncomputable section
namespace FiniteSeries.Rows
open Set
open scoped Classical Pointwise

private theorem square_le (n : ℕ) (h : 4 ≤ n) : n*n ≤ 2^n := by
  induction n,h using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ]
    nlinarith

theorem exp_bound (c d : ℕ) : ∃ n : ℕ, c*(n^2+1)^d < 2^n := by
  let k := c+3*d+4
  have h : 4 ≤ k := by unfold k;omega
  have l : c+(2*k+1)*d ≤ 2^k := by
    apply le_trans _ (square_le k h)
    unfold k
    nlinarith
  refine ⟨2^k,?_⟩
  have e : (2^k)^2+1 ≤ 2^(2*k+1) := by
    rw [pow_succ 2 (2*k),mul_comm 2 k,pow_mul]
    have p : 0 < (2^k)^2 := by positivity
    omega
  calc
    _ < 2^c*((2^k)^2+1)^d := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self
      (by positivity)
    _ ≤ 2^c*(2^(2*k+1))^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e d)
    _ ≤ 2^(2^k) := by rw [← pow_mul,← pow_add];exact Nat.pow_le_pow_right (by decide) l

variable {P : Type} [Group P]

theorem growth_step (W : Finset P) (H : Subgroup P) (mem : ∀ g ∈ W, g ∈ H)
    (x : P) (h : x ∉ H) : (W ∪ W.image (· * x)).card = W.card * 2 := by
  have d : Disjoint W (W.image (· * x)) := by
    apply Finset.disjoint_left.mpr
    intro z m n
    obtain ⟨y,u,rfl⟩ := Finset.mem_image.mp n
    exact h (by simpa using H.mul_mem (H.inv_mem (mem y u)) (mem _ m))
  rw [Finset.card_union_of_disjoint d,Finset.card_image_of_injective _
    (fun _ _ q => mul_right_cancel q),mul_two]

def early (f : ℕ → P) (n : ℕ) := Subgroup.closure (f '' Set.Iio n)

theorem poly_step (f : ℕ → P) (V : Finset P) (one : 1 ∈ V)
    (small : ∀ n, f n ∈ V^(2*n+1)) (poly : Growth.Poly V) :
    ∃ n, f n ∈ early f n := by
  by_contra! step
  have grow (n : ℕ) : ∃ W : Finset P, W.card = 2^n ∧ W ⊆ V^(n^2) ∧
      ∀ g ∈ W, g ∈ early f n := by
    induction n with
    | zero => exact ⟨{1},by simp,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨W,h,s,m⟩ := ih
      refine ⟨W ∪ W.image (· * f n),?_,?_,?_⟩
      · rw [growth_step W _ m _ (step n),h,pow_succ]
      · intro x hx
        rw [show (n+1)^2 = n^2+(2*n+1) by ring,pow_add]
        rcases Finset.mem_union.mp hx with a|a
        · exact Finset.mem_mul.mpr ⟨_,s a,_,Finset.one_mem_pow one,mul_one _⟩
        obtain ⟨y,b,rfl⟩ := Finset.mem_image.mp a
        exact Finset.mem_mul.mpr ⟨_,s b,_,small n,rfl⟩
      intro x hx
      have u : early f n ≤ early f (n+1) := Subgroup.closure_mono
        (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ _)))
      rcases Finset.mem_union.mp hx with a|a
      · exact u (m _ a)
      obtain ⟨y,b,rfl⟩ := Finset.mem_image.mp a
      exact (early f _).mul_mem (u (m _ b)) (Subgroup.subset_closure
        ⟨_,Set.mem_Iio.mpr (Nat.lt_succ_self _),rfl⟩)
  obtain ⟨c,d,q⟩ := poly
  obtain ⟨n,h⟩ := exp_bound c d
  obtain ⟨W,e,s,_⟩ := grow n
  exact h.not_ge (e ▸ (Finset.card_le_card s).trans (q _))

end FiniteSeries.Rows
