import Mathlib.Data.Finsupp.Encodable
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Group

/-! # Restricted wreath products

`Wr F J` is the group `F ≀ J = F^(J) ⋊ J`, where `F^(J)` consists of the functions `J → F` with
finite support and `J` shifts the index. The proofs of Propositions 4 and 5 use the facts below. -/

noncomputable section
namespace PolycyclicQuotients.Lamps
open scoped Classical
variable (F J : Type) [Group F] [Group J]

/-- Translation of the functions `J → F` with finite support. -/
def slide (j : J) : (J →₀ Additive F) ≃+ (J →₀ Additive F) where
  toFun f := f.equivMapDomain (Equiv.mulLeft j)
  invFun f := f.equivMapDomain (Equiv.mulLeft j⁻¹)
  left_inv f := Finsupp.ext fun k => by simp
  right_inv f := Finsupp.ext fun k => by simp
  map_add' f g := Finsupp.ext fun k => by simp

/-- `J` acts by these translations. -/
def turn : J →* MulAut (Multiplicative (J →₀ Additive F)) where
  toFun j := (slide F J j).toMultiplicative
  map_one' := by
    refine MulEquiv.ext fun f => ?_
    refine congrArg Multiplicative.ofAdd (Finsupp.ext fun k => ?_)
    change f.toAdd (1⁻¹*k) = f.toAdd k
    rw [inv_one,one_mul]
  map_mul' i j := by
    refine MulEquiv.ext fun f => ?_
    refine congrArg Multiplicative.ofAdd (Finsupp.ext fun k => ?_)
    change f.toAdd ((i*j)⁻¹*k) = f.toAdd (j⁻¹*(i⁻¹*k))
    rw [mul_inv_rev,mul_assoc]

/-- The wreath product `F ≀ J`. -/
abbrev Wr := Multiplicative (J →₀ Additive F) ⋊[turn F J] J

instance [Countable F] [Countable J] : Countable (Wr F J) := by
  have : Countable (Additive F) := inferInstanceAs (Countable F)
  have : Countable (Multiplicative (J →₀ Additive F)) :=
    inferInstanceAs (Countable (J →₀ Additive F))
  exact SemidirectProduct.equivProd.injective.countable

variable {F J}

/-- The projection to `J`. Its kernel is `F^(J)`. -/
abbrev right : Wr F J →* J := SemidirectProduct.rightHom

theorem onto : Function.Surjective (right (F := F) (J := J)) :=
  SemidirectProduct.rightHom_surjective

theorem of_ker {u : Wr F J} (h : u ∈ (right (F := F) (J := J)).ker) :
    SemidirectProduct.inl u.left = u :=
  SemidirectProduct.ext rfl (show u.right = 1 from h).symm

/-- The value of an element at the coordinate `j`. -/
def coord (u : Wr F J) (j : J) : F := (u.left.toAdd j).toMul

theorem ker_ext {u v : Wr F J} (hu : u ∈ (right (F := F) (J := J)).ker)
    (hv : v ∈ (right (F := F) (J := J)).ker) (h : ∀ j, coord u j = coord v j) : u = v := by
  rw [← of_ker hu,← of_ker hv]
  exact congrArg _ (Finsupp.ext h : u.left.toAdd = v.left.toAdd)

theorem coord_one (j : J) : coord (1 : Wr F J) j = 1 := rfl

theorem coord_mul {u : Wr F J} (hu : u ∈ (right (F := F) (J := J)).ker) (v : Wr F J) (j : J) :
    coord (u*v) j = coord u j * coord v j := by
  have hu : u.right = 1 := hu
  change (u.left.toAdd j).toMul * (v.left.toAdd (u.right⁻¹*j)).toMul = _
  rw [hu,inv_one,one_mul]
  rfl

theorem coord_pow {u : Wr F J} (hu : u ∈ (right (F := F) (J := J)).ker) (n : ℕ) (j : J) :
    coord (u^n) j = coord u j^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,coord_one]
  | succ n ih => rw [pow_succ',pow_succ',coord_mul hu,ih]

theorem coord_inv {u : Wr F J} (hu : u ∈ (right (F := F) (J := J)).ker) (j : J) :
    coord u⁻¹ j = (coord u j)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one,← coord_mul (inv_mem hu),inv_mul_cancel,coord_one]

/-- The element `x` at the coordinate `j`. -/
def lamp (j : J) (x : F) : Wr F J :=
  SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single j (Additive.ofMul x)))

theorem lamp_ker (j : J) (x : F) : lamp j x ∈ (right (F := F) (J := J)).ker := rfl

theorem coord_lamp (i j : J) (x : F) : coord (lamp j x) i = if j = i then x else 1 := by
  change (Finsupp.single j (Additive.ofMul x) i).toMul = _
  by_cases h : j = i
  · rw [h,Finsupp.single_eq_same,ite_eq_left rfl]
    rfl
  · rw [ite_eq_right h,show Finsupp.single j (Additive.ofMul x) i = 0 by
      simp [Ne.symm h]]
    rfl

theorem lamp_mul (j : J) (x y : F) : (lamp j (x*y) : Wr F J) = lamp j x * lamp j y := by
  refine ker_ext (lamp_ker _ _) (mul_mem (lamp_ker _ _) (lamp_ker _ _)) fun i => ?_
  rw [coord_mul (lamp_ker _ _),coord_lamp,coord_lamp,coord_lamp]
  split
  · rfl
  · exact (one_mul 1).symm

/-- Conjugation by `(a, g)` moves the coordinate `j` to `g j`. -/
theorem coord_conj (u : Wr F J) (j : J) (x : F) (i : J) :
    coord (u * lamp j x * u⁻¹) i =
      if u.right*j = i then coord u i * x * (coord u i)⁻¹ else 1 := by
  have e : u * lamp j x * u⁻¹ = SemidirectProduct.inl u.left * lamp (u.right*j) x *
      (SemidirectProduct.inl u.left)⁻¹ := by
    have q : (SemidirectProduct.inr u.right : Wr F J) * lamp j x *
        (SemidirectProduct.inr u.right)⁻¹ = lamp (u.right*j) x := by
      rw [lamp,← map_inv,← SemidirectProduct.inl_aut]
      refine congrArg _ (congrArg Multiplicative.ofAdd ?_)
      exact Finsupp.equivMapDomain_single _ _ _
    rw [← q]
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right u]
    group
  have a : (SemidirectProduct.inl u.left : Wr F J) ∈ (right (F := F) (J := J)).ker := rfl
  rw [e,coord_mul (mul_mem a (lamp_ker _ _)),coord_mul a,coord_inv a,coord_lamp]
  change coord u i * _ * _ = _
  split
  · rfl
  · rw [mul_one]
    exact mul_inv_cancel _

/-! ### Commuting lamps and torsion -/

theorem ker_comm (comm : ∀ a b : F, a*b = b*a) {u v : Wr F J}
    (hu : u ∈ (right (F := F) (J := J)).ker) (hv : v ∈ (right (F := F) (J := J)).ker) :
    u*v = v*u :=
  ker_ext (mul_mem hu hv) (mul_mem hv hu) fun j => by
    rw [coord_mul hu,coord_mul hv,comm]

/-- The wreath product of torsion-free groups is torsion-free. -/
theorem torsion_free (hF : ∀ (x : F) (m : ℕ), 0 < m → x^m = 1 → x = 1)
    (hJ : ∀ (j : J) (m : ℕ), 0 < m → j^m = 1 → j = 1) (u : Wr F J) (m : ℕ) (hm : 0 < m)
    (h : u^m = 1) : u = 1 := by
  have hu : u ∈ (right (F := F) (J := J)).ker :=
    hJ (right u) m hm (by rw [← map_pow,h,map_one])
  refine ker_ext hu (one_mem _) fun j => ?_
  exact hF _ m hm (by rw [← coord_pow hu,h,coord_one])

/-! ### Embeddings -/

/-- An injective homomorphism `J → K` gives an injective homomorphism `F ≀ J → F ≀ K`. -/
theorem embed {K : Type} [Group K] (ι : J →* K) (inj : Function.Injective ι) :
    ∃ f : Wr F J →* Wr F K, Function.Injective f := by
  let e : J ↪ K := ⟨ι,inj⟩
  let f₁ : Multiplicative (J →₀ Additive F) →* Multiplicative (K →₀ Additive F) :=
    (Finsupp.embDomain.addMonoidHom e).toMultiplicative
  have h (j : J) : f₁.comp (turn F J j).toMonoidHom = (turn F K (ι j)).toMonoidHom.comp f₁ := by
    refine MonoidHom.ext fun a => congrArg Multiplicative.ofAdd ?_
    change Finsupp.embDomain e (a.toAdd.equivMapDomain (Equiv.mulLeft j)) =
      (Finsupp.embDomain e a.toAdd).equivMapDomain (Equiv.mulLeft (ι j))
    refine Finsupp.ext fun k => ?_
    change Finsupp.embDomain e _ k = Finsupp.embDomain e a.toAdd ((ι j)⁻¹*k)
    by_cases h : k ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      rw [Finsupp.embDomain_apply_self,show (ι j)⁻¹ * e i = e (j⁻¹*i) from
        (by change _ * ι i = ι _; rw [map_mul,map_inv]),Finsupp.embDomain_apply_self]
      rfl
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ h,Finsupp.embDomain_of_notMem_range]
      rintro ⟨i,q⟩
      exact h ⟨j*i,by change ι _ = k; rw [map_mul,show ι i = _ from q,mul_inv_cancel_left]⟩
  refine ⟨SemidirectProduct.map f₁ ι h,fun u v q => ?_⟩
  have l := congrArg SemidirectProduct.left q
  have r := congrArg SemidirectProduct.right q
  exact SemidirectProduct.ext (Finsupp.embDomain_injective e l) (inj r)

/-! ### Generators -/

/-- `F ≀ J` is finitely generated if `F` and `J` are. -/
theorem fg [Group.FG F] [Group.FG J] : Group.FG (Wr F J) := by
  obtain ⟨S,hS,fS⟩ := Group.fg_iff.mp ‹Group.FG F›
  obtain ⟨T,hT,fT⟩ := Group.fg_iff.mp ‹Group.FG J›
  refine Group.fg_iff.mpr ⟨lamp 1 '' S ∪ SemidirectProduct.inr '' T,?_,
    (fS.image _).union (fT.image _)⟩
  let H := Subgroup.closure (lamp 1 '' S ∪ SemidirectProduct.inr '' T : Set (Wr F J))
  have a (j : J) : (SemidirectProduct.inr j : Wr F J) ∈ H := by
    have hj : j ∈ Subgroup.closure T := hT ▸ Subgroup.mem_top j
    refine (Subgroup.closure_le (K := H.comap SemidirectProduct.inr)).mpr ?_ hj
    exact fun t ht => Subgroup.subset_closure (Or.inr ⟨t,ht,rfl⟩)
  have b (x : F) : (lamp 1 x : Wr F J) ∈ H := by
    let l : F →* Wr F J := MonoidHom.mk' (lamp 1) (lamp_mul 1)
    have hx : x ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top x
    refine (Subgroup.closure_le (K := H.comap l)).mpr ?_ hx
    exact fun s hs => Subgroup.subset_closure (Or.inl ⟨s,hs,rfl⟩)
  have c (j : J) (x : F) : (lamp j x : Wr F J) ∈ H := by
    have q : lamp j x = (SemidirectProduct.inr j : Wr F J) * lamp 1 x *
        (SemidirectProduct.inr j)⁻¹ := by
      refine ker_ext (lamp_ker _ _) (MonoidHom.normal_ker _ |>.conj_mem _ (lamp_ker _ _) _)
        fun i => ?_
      rw [coord_conj,coord_lamp]
      change _ = if j*1 = i then 1*x*1⁻¹ else 1
      rw [mul_one,one_mul,inv_one,mul_one]
    rw [q]
    exact H.mul_mem (H.mul_mem (a j) (b x)) (H.inv_mem (a j))
  have d (f : J →₀ Additive F) :
      (SemidirectProduct.inl (Multiplicative.ofAdd f) : Wr F J) ∈ H := by
    induction f using Finsupp.induction with
    | zero => exact H.one_mem
    | single_add j x f _ _ ih =>
      rw [ofAdd_add,map_mul]
      exact H.mul_mem (c j x.toMul) ih
  refine (Subgroup.eq_top_iff' H).mpr fun u => ?_
  rw [← SemidirectProduct.inl_left_mul_inr_right u]
  exact H.mul_mem (d u.left.toAdd) (a u.right)

/-- The lamps do not form a finitely generated group if `J` is infinite. -/
theorem ker_not_fg [Infinite J] [Nontrivial F] (E : Finset (Wr F J)) :
    Subgroup.closure (↑E : Set (Wr F J)) ≠ (right (F := F) (J := J)).ker := by
  intro eq
  let S : Finset J := E.biUnion fun u => u.left.toAdd.support
  obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset S
  obtain ⟨x,hx⟩ := exists_ne (1 : F)
  have all : ∀ u ∈ Subgroup.closure (↑E : Set (Wr F J)), coord u j = 1 := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem u hu =>
      by_contra no
      exact hj (Finset.mem_biUnion.mpr ⟨u,hu,Finsupp.mem_support_iff.mpr no⟩)
    | one => rfl
    | mul u v hu _ iu iv => rw [coord_mul (eq ▸ hu),iu,iv,one_mul]
    | inv u hu iu => rw [coord_inv (eq ▸ hu),iu,inv_one]
  have := all (lamp j x) (eq ▸ lamp_ker j x)
  rw [coord_lamp,ite_eq_left rfl] at this
  exact hx this

/-! ### Conjugacy classes and solvable normal subgroups -/

/-- A conjugate of a finite configuration of lamps by lamps has the same support. -/
theorem classes [Finite F] (u : Wr F J) (hu : u ∈ (right (F := F) (J := J)).ker) :
    {b | ∃ a ∈ (right (F := F) (J := J)).ker, a*u*a⁻¹ = b}.Finite := by
  have fin : Finite {f : J →₀ Additive F // f.support ⊆ u.left.toAdd.support} := by
    have : Finite (Additive F) := inferInstanceAs (Finite F)
    refine Finite.of_injective
      (fun f (j : u.left.toAdd.support) => f.val j.val) fun f g h => Subtype.ext (Finsupp.ext ?_)
    intro j
    by_cases hj : j ∈ u.left.toAdd.support
    · exact congrFun h ⟨j,hj⟩
    · rw [Finsupp.notMem_support_iff.mp fun k => hj (f.property k),
        Finsupp.notMem_support_iff.mp fun k => hj (g.property k)]
  refine (Set.finite_range fun f : {f : J →₀ Additive F // f.support ⊆ u.left.toAdd.support} =>
    (SemidirectProduct.inl (Multiplicative.ofAdd f.val) : Wr F J)).subset ?_
  rintro _ ⟨a,ha,rfl⟩
  have ha : a.right = 1 := ha
  have hu : u.right = 1 := hu
  have e : a*u*a⁻¹ = SemidirectProduct.inl (a.left*u.left*a.left⁻¹) := by
    refine SemidirectProduct.ext ?_ ?_ <;> simp [ha,hu]
  refine ⟨⟨(a.left*u.left*a.left⁻¹).toAdd,fun j hj => ?_⟩,e.symm⟩
  by_contra no
  refine Finsupp.mem_support_iff.mp hj ?_
  have z : u.left.toAdd j = 0 := Finsupp.notMem_support_iff.mp no
  change a.left.toAdd j + u.left.toAdd j + -a.left.toAdd j = 0
  rw [z,add_zero,add_neg_cancel]

/-- If `F` has no solvable normal subgroup except the trivial one, then neither has `F ≀ J`. -/
theorem solvable_normal [Nontrivial F]
    (simple : ∀ B : Subgroup F, B.Normal → Group.IsSolvable B → B = ⊥) (M : Subgroup (Wr F J))
    [M.Normal] (h : Group.IsSolvable M) : M = ⊥ := by
  -- the part of `M` in the lamps
  have low (u : Wr F J) (hu : u ∈ M) (hk : u ∈ (right (F := F) (J := J)).ker) : u = 1 := by
    refine ker_ext hk (one_mem _) fun j => ?_
    let K := M ⊓ (right (F := F) (J := J)).ker
    let f : K →* F := MonoidHom.mk' (fun u => coord u.val j) fun u v =>
      coord_mul u.property.2 v.val j
    have nm : f.range.Normal := ⟨by
      rintro _ ⟨u,rfl⟩ x
      have q := lamp_ker (F := F) j x
      refine ⟨⟨lamp j x * u.val * (lamp j x)⁻¹,‹M.Normal›.conj_mem _ u.property.1 _,
        MonoidHom.normal_ker _ |>.conj_mem _ u.property.2 _⟩,?_⟩
      change coord (lamp j x * u.val * (lamp j x)⁻¹) j = x * coord u.val j * x⁻¹
      rw [coord_mul (mul_mem q u.property.2),coord_mul q,coord_inv q,coord_lamp,ite_eq_left rfl]⟩
    have s : Group.IsSolvable K := Group.isSolvable_of_isSolvable_injective
      (f := Subgroup.inclusion (inf_le_left : K ≤ M)) (Subgroup.inclusion_injective _)
    have t : Group.IsSolvable f.range := Group.isSolvable_of_surjective f.rangeRestrict_surjective
    have r := simple _ nm t
    exact Subgroup.mem_bot.mp (r ▸ ⟨⟨u,hu,hk⟩,rfl⟩ : f ⟨u,hu,hk⟩ ∈ (⊥ : Subgroup F))
  refine (Subgroup.eq_bot_iff_forall M).mpr fun u hu => low u hu ?_
  -- `M` commutes with the lamps
  obtain ⟨x,hx⟩ := exists_ne (1 : F)
  by_contra no
  have q := lamp_ker (F := F) (1 : J) x
  have c : u * lamp 1 x * u⁻¹ * (lamp 1 x)⁻¹ = 1 := by
    refine low _ ?_ (mul_mem (MonoidHom.normal_ker _ |>.conj_mem _ q _) (inv_mem q))
    have := ‹M.Normal›.conj_mem _ (inv_mem hu) (lamp 1 x)
    have := M.mul_mem hu this
    simpa only [mul_assoc] using this
  have d := congrArg (fun w => coord w (1 : J)) (mul_inv_eq_one.mp c)
  change coord _ _ = coord _ _ at d
  rw [coord_conj,coord_lamp,ite_eq_left rfl,mul_one,ite_eq_right (show ¬ u.right = 1 from no)] at d
  exact hx d.symm

end PolycyclicQuotients.Lamps
