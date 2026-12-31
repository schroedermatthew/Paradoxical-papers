import PadicSeparation.Individual

/-! §4.2. Repeated factors. The extra cost is bounded by an additive
linear combination of degree and logarithmic Mahler measure. -/
noncomputable section
open Polynomial Filter
namespace PadicSeparation
variable {p : ℕ} [hp : Fact p.Prime]

def overhead (p : ℕ) (τ : ℝ) (K : ℕ) :=
  (3*τ+1)*Real.logb p 2 + 2*τ*(K+1:ℝ)

def charge (p : ℕ) (a τ : ℝ) (K N : ℕ) (P : ℤ[X]) :=
  ((τ+a+1)*Real.logb p N + overhead p τ K)*P.natDegree +
    (4*τ+1)*Real.logb p (M P)

theorem charge_mul (p' : ℕ) (a τ : ℝ) (K N : ℕ) {F G : ℤ[X]} (hf : F ≠ 0) (hg : G ≠ 0) :
    charge p' a τ K N (F*G) = charge p' a τ K N F + charge p' a τ K N G := by
  unfold charge
  rw [M_mul,natDegree_mul hf hg,Nat.cast_add,Real.logb_mul
    (zero_lt_one.trans_le (M_ge hf)).ne' (zero_lt_one.trans_le (M_ge hg)).ne']
  ring

private theorem estimate {a τ n L T m b k : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ τ)
    (hn : 1 ≤ n) (hm : 0 ≤ m) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (le : T ≤ L) (small : T ≤ k + n + 2*m) :
    τ*(n+2)*(T+b) + n*((a+1)*T+b/2) ≤
      ((τ+a+1)*L + ((3*τ+1)*b + 2*τ*(k+1)))*n + (4*τ+1)*m := by
  have h1 := mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (τ+a+1)*n)
  have h2 := mul_le_mul_of_nonneg_left small ht
  have h3 := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ τ*(b+k))
  have h4 : 0 ≤ n*b := by positivity
  linarith only [h1,h2,h3,h4,hm]

theorem charge_factor {x : ℤ_[p]} {a τ : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ τ)
    {K N : ℕ} (hk : 2 ≤ K) (hn : K ≤ N) (u : ∀ T ≥ K, Individual a τ x T)
    {F : ℤ[X]} (ne : F ≠ 0) (caseF : Irreducible F ∨ F.natDegree = 0)
    (dn : F.natDegree ≤ N) (sm : M F ≤ bound a N) :
    F.aeval x ≠ 0 ∧ ((F.aeval x).valuation:ℝ) ≤ charge p a τ K N F := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have mn := Real.logb_nonneg pp (M_ge ne)
  by_cases d : F.natDegree = 0
  · obtain ⟨z,rfl⟩ : ∃ z, F = C z := ⟨_,eq_C_of_natDegree_eq_zero d⟩
    have nz := C_ne_zero.mp ne
    rw [aeval_C,algebraMap_int_eq]
    refine ⟨by simpa using nz, (constant_valuation z nz).trans ?_⟩
    rw [charge,d,Nat.cast_zero,mul_zero,zero_add]
    exact le_mul_of_one_le_left mn (by linarith)
  obtain ⟨T,kt,nd,tn,mT,small⟩ := reduced_scale (p := p) ha (M_ge ne) hk hn dn sm
  obtain ⟨nz,bd⟩ := u T kt F (caseF.resolve_right d) (by omega) nd mT
  have pos : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  exact ⟨nz,bd.trans (estimate ha ht (by exact_mod_cast (show 1 ≤ F.natDegree by omega))
    mn (Real.logb_nonneg pp (by norm_num)) (Nat.cast_nonneg K)
    (Real.logb_le_logb_of_le pp pos (Nat.cast_le.mpr tn)) small)⟩

theorem charge_total {x : ℤ_[p]} {a τ : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ τ)
    {K N : ℕ} (hk : 2 ≤ K) (hn : K ≤ N) (u : ∀ T ≥ K, Individual a τ x T)
    (F : ℤ[X]) (ne : F ≠ 0) (dn : F.natDegree ≤ N) (sm : M F ≤ bound a N) :
    F.aeval x ≠ 0 ∧ ((F.aeval x).valuation:ℝ) ≤ charge p a τ K N F := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit F hu =>
    obtain ⟨z,_,rfl⟩ := Polynomial.isUnit_iff.mp hu
    exact charge_factor ha ht hk hn u ne (Or.inr (natDegree_C _)) dn sm
  | mul F G nz irr ih =>
    rw [natDegree_mul irr.ne_zero nz] at dn
    obtain ⟨nf,vf⟩ := ih nz (by omega) ((M_factor ne (dvd_mul_left _ _)).trans sm)
    obtain ⟨ng,vg⟩ := charge_factor ha ht hk hn u irr.ne_zero (Or.inl irr)
      (by omega) ((M_factor ne (dvd_mul_right _ _)).trans sm)
    rw [map_mul,PadicInt.valuation_mul ng nf,Nat.cast_add,charge_mul _ _ _ _ _ irr.ne_zero nz]
    exact ⟨mul_ne_zero ng nf,add_le_add vg vf⟩

end PadicSeparation
