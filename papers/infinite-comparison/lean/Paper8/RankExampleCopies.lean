import Paper8.RankExampleFirst
import Paper8.RankExampleSecond
import Paper8.RankExampleRank

/-! §10.3. Both kernels contain the finitely generated dyadic
line semidirect product. Two of its generators already give at
least 2^k words in the ball of radius k. -/

open SemidirectProduct Paper8.Plane Finset
open scoped Classical
noncomputable section
namespace Paper8.Dyadic

theorem z_gen (a : Z) : z^a.toAdd = a := by
  apply Multiplicative.toAdd.injective
  change a.toAdd • (1:ℤ) = _
  simp

theorem axis_compatible (a : Z) (x : Line) :
    firstCoord (scale a x) = scale₂ a (firstCoord x) := by
  have mem : a ∈ Subgroup.closure {z} := by
    rw [← Subgroup.zpowers_eq_closure]
    exact ⟨_,z_gen a⟩
  induction mem using Subgroup.closure_induction_left with
  | one => rw [map_one,map_one]; rfl
  | mul_left b hb g _ ih =>
    rw [Set.mem_singleton_iff.mp hb,map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,
      scale_z,scale₂_z,map_pow,ih]
  | inv_mul_cancel b hb g _ ih =>
    rw [Set.mem_singleton_iff.mp hb]
    apply (scale₂ z).injective
    rw [scale₂_z,← map_pow,← scale_z,← MulAut.mul_apply,← map_mul,mul_inv_cancel_left,ih,
      ← MulAut.mul_apply,← map_mul,mul_inv_cancel_left]

def axis : BS →* N :=
  MonoidHom.mk' (fun g => ⟨firstCoord g.left,g.right⟩) fun x y => by
    refine SemidirectProduct.ext ?_ rfl
    change firstCoord (x.left * scale x.right y.left) =
      firstCoord x.left * scale₂ x.right (firstCoord y.left)
    rw [map_mul,axis_compatible]

theorem axis_injective : Function.Injective axis := by
  intro x y h
  exact SemidirectProduct.ext
    (congrArg (fun t : N => Multiplicative.ofAdd t.left.toAdd.1) h)
    (congrArg (fun t : N => t.right) h)

theorem copy_first : ∃ f : BS →* First, Function.Injective f ∧ f.range ≤ rightHom.ker := by
  refine ⟨inl.comp single,inl_injective.comp single_inj,?_⟩
  rintro _ ⟨x,rfl⟩
  rfl

theorem copy_second : ∃ f : BS →* Second, Function.Injective f ∧ f.range ≤ rightHom.ker := by
  refine ⟨inl.comp axis,inl_injective.comp axis_injective,?_⟩
  rintro _ ⟨x,rfl⟩
  rfl

theorem shift_line (x : Line) (n : ℕ) : scale (z^n) x = x^(2^n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' z,map_mul,MulAut.mul_apply,scale_z,ih,← pow_mul,pow_succ]

def letters : Finset BS := {inr z,lamp * inr z}

theorem two_generators : Subgroup.closure (letters : Set BS) = ⊤ := by
  let L := Subgroup.closure (letters : Set BS)
  have hz : (inr z : BS) ∈ L := Subgroup.subset_closure (mem_insert_self _ _)
  have hu : lamp ∈ L := by
    have h : lamp * (inr z : BS) ∈ L :=
      Subgroup.subset_closure (mem_insert_of_mem (mem_singleton_self _))
    simpa using L.mul_mem h (L.inv_mem hz)
  have right (a : Z) : (inr a : BS) ∈ L := by
    have h := L.zpow_mem hz a.toAdd
    rwa [← map_zpow,z_gen] at h
  have left (x : Line) : (inl x : BS) ∈ L := by
    obtain ⟨n,w,e⟩ := clear x.toAdd
    have he : scale (z^n) x = (Multiplicative.ofAdd u : Line)^w := by
      rw [shift_line]
      exact Multiplicative.toAdd.injective e
    have hin : (inl (scale (z^n) x) : BS) ∈ L := by
      rw [he,map_zpow]
      exact L.zpow_mem hu w
    have hc := L.mul_mem (L.mul_mem (right ((z^n)⁻¹)) hin) (right (z^n))
    rw [← inl_aut_inv,MulAut.inv_apply_self] at hc
    exact hc
  apply top_unique
  intro g _
  exact (inl_left_mul_inr_right g) ▸ L.mul_mem (left g.left) (right g.right)

theorem exponential_growth (k : ℕ) : 2^k ≤ (wordBall letters k).card := by
  have h := binary_words (inr z : BS) lamp le_rfl (pair _ (scale_z _))
    (fun h => lamp_ne (tf_BS _ h)) k
  have eq : (fun a b : BS => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq BS) := Subsingleton.elim _ _
  rw [eq] at h
  exact h

end Paper8.Dyadic
