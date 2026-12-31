import Paper8.RankExampleLine

/-! §10.3. Extend each integral shear word to the dyadic plane. Equality
on the two integer basis vectors determines an additive map since a
power of two takes every dyadic pair into the integer lattice. -/

open Paper8.Plane
noncomputable section
namespace Paper8.Dyadic

def lattice : V →+ (D × D) where
  toFun v := (v.1 • u,v.2 • u)
  map_zero' := by simp
  map_add' a b := by simp [add_smul]

theorem lattice_inj : Function.Injective lattice := by
  intro x y h
  have aux (a b : ℤ) (he : a • u = b • u) : a = b := by
    have h' : a • (1:ℚ) = b • (1:ℚ) := congrArg Subtype.val he
    simpa [zsmul_eq_mul] using h'
  exact Prod.ext (aux _ _ (congrArg Prod.fst h)) (aux _ _ (congrArg Prod.snd h))

def extend (q : Q) : (D × D) →+ (D × D) where
  toFun x := ((q.val.toAdd e₁).1 • x.1 + (q.val.toAdd e₂).1 • x.2,
    (q.val.toAdd e₁).2 • x.1 + (q.val.toAdd e₂).2 • x.2)
  map_zero' := by simp
  map_add' a b := by simp [smul_add,add_add_add_comm]

theorem extend_lattice (q : Q) (v : V) :
    extend q (lattice v) = lattice (q.val.toAdd v) := by
  have eq : q.val.toAdd v =
      v.1 • (q.val.toAdd e₁) + v.2 • (q.val.toAdd e₂) := by
    rw [← map_zsmul,← map_zsmul,← map_add]
    congr 1
    ext <;> simp [e₁,e₂]
  rw [eq]
  ext <;> simp [extend,lattice,zsmul_eq_mul,add_smul,smul_smul,mul_comm]

theorem extend_mul (q r : Q) (x : D × D) :
    extend (q*r) x = extend q (extend r x) := by
  obtain ⟨n,a,b,ha,hb⟩ := clear_pair x.1 x.2
  have eq : (2^n:ℕ) • x = lattice (a,b) := Prod.ext ha hb
  apply cancel (2^n) (by positivity)
  rw [← map_nsmul,← map_nsmul,← map_nsmul,eq,extend_lattice,extend_lattice,extend_lattice]
  rfl

theorem extend_one (x : D × D) : extend 1 x = x := by
  obtain ⟨n,a,b,ha,hb⟩ := clear_pair x.1 x.2
  have eq : (2^n:ℕ) • x = lattice (a,b) := Prod.ext ha hb
  apply cancel (2^n) (by positivity)
  rw [← map_nsmul,eq,extend_lattice]
  rfl

def matrixAut (q : Q) : AddAut (D × D) where
  toFun := extend q
  invFun := extend q⁻¹
  map_add' := map_add _
  left_inv x := by rw [← extend_mul,inv_mul_cancel,extend_one]
  right_inv x := by rw [← extend_mul,mul_inv_cancel,extend_one]

def matrix : Q →* MulAut PlaneD :=
  MonoidHom.mk' (fun q => AddEquiv.toMultiplicative (matrixAut q)) fun q r =>
    MulEquiv.ext (fun x => congrArg Multiplicative.ofAdd (extend_mul q r x.toAdd))

end Paper8.Dyadic
