import Paper8.RankExampleAction
import Paper8.RankExampleExclude

/-! §10.3. The two kernels are solvable and have no nonidentity
elements of finite order. Both have a doubling pair. -/

open SemidirectProduct Paper8.Plane
namespace Paper8.Dyadic
variable {A B C : Type} [Group A] [Group B] [Group C]

def TF (A : Type) [Group A] : Prop := ∀ a : A, IsOfFinOrder a → a = 1

theorem TF.injective {f : A →* B} (hf : Function.Injective f) (h : TF B) : TF A := by
  intro x hx
  apply hf
  rw [map_one]
  exact h _ (hf.isOfFinOrder_iff.mpr hx)

theorem TF.range (h : TF A) {f : A →* B} (hf : Function.Injective f) :
    ∀ x ∈ f.range, IsOfFinOrder x → x = 1 := by
  rintro _ ⟨a,rfl⟩ hx
  rw [h a (hf.isOfFinOrder_iff.mp hx),map_one]

theorem TF.semidirect (h : TF A) (h' : TF B) (α : B →* MulAut A) :
    TF (SemidirectProduct A B α) := by
  intro x hx
  apply h.range (f := inl) inl_injective _ _ hx
  rw [range_inl_eq_ker_rightHom,MonoidHom.mem_ker]
  apply h'
  obtain ⟨n,hn,he⟩ := hx.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,hn,by rw [← map_pow,he,map_one]⟩

theorem tf_z : TF Z := by
  intro x hx
  obtain ⟨n,hn,he⟩ := hx.exists_pow_eq_one
  have eq : (n:ℤ) * x.toAdd = 0 := by rw [← nsmul_eq_mul]; exact he
  exact Multiplicative.toAdd.injective ((mul_eq_zero.mp eq).resolve_left (by positivity))

theorem tf_line : TF Line := by
  intro x hx
  obtain ⟨n,hn,he⟩ := hx.exists_pow_eq_one
  exact Multiplicative.toAdd.injective (no_torsion _ n hn he)

theorem tf_plane : TF PlaneD := by
  intro x hx
  obtain ⟨n,hn,he⟩ := hx.exists_pow_eq_one
  exact Multiplicative.toAdd.injective (cancel n hn ((show n • x.toAdd = (0 : D × D) from he).trans (smul_zero n).symm))

theorem tf_N : TF N := tf_plane.semidirect tf_z _
theorem tf_BS : TF BS := tf_line.semidirect tf_z _

theorem sol_N : Group.IsSolvable N :=
  Group.isSolvable_of_ker_le_range inl rightHom range_inl_eq_ker_rightHom.ge

theorem sol_BS : Group.IsSolvable BS :=
  Group.isSolvable_of_ker_le_range inl rightHom range_inl_eq_ker_rightHom.ge

theorem sol_pi (I : Type) (A : Type) [Group A] [Group.IsSolvable A] :
    Group.IsSolvable (I → A) := by
  obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := A)
  refine ⟨n,eq_bot_iff.mpr ?_⟩
  intro f hf
  apply Subgroup.mem_bot.mpr
  funext i
  let p : (I → A) →* A := Pi.evalMonoidHom (fun _ : I => A) i
  have le := Subgroup.map_derivedSeries_le_derivedSeries p n
  rw [hn] at le
  exact Subgroup.mem_bot.mp (le (Subgroup.mem_map.mpr ⟨f,hf,rfl⟩))

theorem sol_lamps : Group.IsSolvable (lamps BS Q) := by
  let : Group.IsSolvable BS := sol_BS
  let : Group.IsSolvable (Q → BS) := sol_pi Q BS
  infer_instance

theorem tf_lamps : TF (lamps BS Q) := by
  intro x hx
  obtain ⟨n,hn,he⟩ := hx.exists_pow_eq_one
  apply Subtype.ext
  funext i
  exact tf_BS _ (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,hn,congrArg (fun t : lamps BS Q => t.val i) he⟩)

theorem sol_range (f : A →* B) (h : Group.IsSolvable A) : Group.IsSolvable f.range :=
  Group.isSolvable_of_surjective f.rangeRestrict_surjective

theorem pair {α : Z →* MulAut A} (x : A) (he : α z x = x^2) :
    (inr z : SemidirectProduct A Z α) * inl x = (inl x)^2 * inr z := by
  rw [← map_pow,← he,inl_aut,map_inv,mul_assoc,inv_mul_cancel,mul_one]

end Paper8.Dyadic
