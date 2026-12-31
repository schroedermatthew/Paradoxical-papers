import Paper8.RankExampleKernel

/-! §10.3, second example. Commutation with positive powers of the
two basis translations forces the quotient matrix to be the identity.
The integer-coordinate argument uses primitivity of the first basis
vector in place of a determinant calculation. -/

open SemidirectProduct Paper8.Plane Finset
open scoped Classical
noncomputable section
namespace Paper8.Dyadic

def vec (v : V) : PlaneD := Multiplicative.ofAdd (lattice v)
def translation (v : V) : Second := inl (inl (vec v))

theorem vec_inj : Function.Injective vec := Multiplicative.ofAdd.injective.comp lattice_inj

theorem matrix_vec (q : Q) (v : V) : matrix q (vec v) = vec (q.val.toAdd v) :=
  congrArg Multiplicative.ofAdd (extend_lattice q v)

theorem vec_zero : vec 0 = 1 := congrArg Multiplicative.ofAdd (map_zero lattice)

theorem scale₂_nat (v : V) (n : ℕ) :
    scale₂ (z^n) (vec v) = vec ((2^n : ℕ) • v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' z,map_mul,MulAut.mul_apply,ih,scale₂_z,pow_succ' 2,mul_smul,two_smul,pow_two]
    exact congrArg Multiplicative.ofAdd (map_add lattice _ _).symm

theorem positive_fixed (n : ℕ) (q : Q)
    (h : scale₂ (z^n) (matrix q (vec e₁)) = vec e₁) : n = 0 := by
  rw [matrix_vec,scale₂_nat] at h
  have eq : ((2^n:ℕ) : ℤ) * (q.val.toAdd e₁).1 = 1 := by
    rw [← nsmul_eq_mul]
    exact congrArg Prod.fst (vec_inj h)
  cases n with
  | zero => rfl
  | succ n =>
    rw [pow_succ',Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at eq
    omega

theorem scale_fixed (a : Z) (q : Q)
    (h : scale₂ a (matrix q (vec e₁)) = vec e₁) : a = 1 := by
  have pos (b : Z) (r : Q) (hb : 0 ≤ b.toAdd)
      (he : scale₂ b (matrix r (vec e₁)) = vec e₁) : b = 1 := by
    have eq : b = z^b.toAdd.toNat := by
      apply Multiplicative.toAdd.injective
      change b.toAdd = b.toAdd.toNat • (1:ℤ)
      rw [nsmul_eq_mul,mul_one,Int.toNat_of_nonneg hb]
    rw [eq] at he
    rw [eq,positive_fixed _ _ he,pow_zero]
  rcases le_total (0:ℤ) a.toAdd with h'|h'
  · exact pos a q h' h
  apply inv_eq_one.mp
  refine pos a⁻¹ q⁻¹ (neg_nonneg.mpr h') ?_
  rw [← commute_matrix,map_inv,map_inv]
  conv_lhs => rw [← h]
  exact (congrArg (matrix q).symm ((scale₂ a).symm_apply_apply _)).trans
    ((matrix q).symm_apply_apply _)

theorem fixed (g : Second) (v : V) {k : ℕ} (hk : 0 < k)
    (h : g*(translation v)^k = (translation v)^k*g) :
    scale₂ g.left.right (matrix g.right (vec v)) = vec v := by
  unfold translation at h
  rw [← map_pow,← map_pow] at h
  have he := congrArg (fun x : Second => x.left.left) h
  change g.left.left * scale₂ g.left.right (matrix g.right ((vec v)^k)) =
    (vec v)^k * scale₂ 1 ((action 1) g.left).left at he
  rw [map_one,map_one] at he
  change g.left.left * scale₂ g.left.right (matrix g.right ((vec v)^k)) =
    (vec v)^k * g.left.left at he
  rw [map_pow,map_pow,mul_comm ((vec v)^k)] at he
  have hpow := mul_left_cancel he
  exact Multiplicative.toAdd.injective (cancel k hk (congrArg Multiplicative.toAdd hpow))

theorem detect (g : Second)
    (h₁ : ∃ k : ℕ, 0 < k ∧ g*(translation e₁)^k = (translation e₁)^k*g)
    (h₂ : ∃ k : ℕ, 0 < k ∧ g*(translation e₂)^k = (translation e₂)^k*g) : g.right = 1 := by
  obtain ⟨_,hp,he⟩ := h₁
  obtain ⟨_,hr,hf⟩ := h₂
  have a := fixed g e₁ hp he
  have b := fixed g e₂ hr hf
  have eq := scale_fixed _ _ a
  rw [eq,map_one,MulAut.one_apply,matrix_vec] at a b
  apply Subtype.ext
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  intro v
  change g.right.val.toAdd v = v
  have ev : v.1 • e₁ + v.2 • e₂ = v := by ext <;> simp [e₁,e₂]
  exact (congrArg g.right.val.toAdd ev.symm).trans (by
    rw [map_add,map_zsmul,map_zsmul,vec_inj a,vec_inj b,ev])

end Paper8.Dyadic
