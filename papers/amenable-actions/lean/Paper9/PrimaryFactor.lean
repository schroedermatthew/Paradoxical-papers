import Paper9.PrimaryTower

/-! Given a proper divisible subgroup K in a divisible torsion group,
lift a prime-order element of the quotient to an element of the same
order outside K. All successive roots form a new disjoint Prüfer factor. -/

open Set
namespace Paper9.Tower

variable {A : Type} [CommGroup A]

theorem lift_prime (tor : ∀ x : A, IsOfFinOrder x) (K : Subgroup A)
    (proper : K ≠ ⊤) (roots : ∀ p : ℕ, p.Prime → ∀ x : K, ∃ y : K, y^p = x) :
    ∃ p : ℕ, p.Prime ∧ ∃ x : A, x ∉ K ∧ orderOf x = p := by
  obtain ⟨a,ha⟩ : ∃ a, a ∉ K := by
    by_contra! he
    exact proper (top_unique fun x _ => he x)
  let f := QuotientGroup.mk' K
  have hn : f a ≠ 1 := fun e => ha ((QuotientGroup.eq_one_iff a).mp e)
  have hp : 0 < orderOf (f a) := by
    obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (tor a)
    exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by rw [← map_pow,he,map_one]⟩)
  obtain ⟨p,prime,dvd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hn)
  let z := a^(orderOf (f a)/p)
  have he : orderOf (f z) = p := by
    unfold z
    rw [map_pow]
    exact orderOf_pow_orderOf_div hp.ne' dvd
  have he' : z^p ∈ K := by
    apply (QuotientGroup.eq_one_iff _).mp
    change f (z^p) = 1
    rw [map_pow,← he,pow_orderOf_eq_one]
  obtain ⟨y,hy⟩ := roots p prime ⟨_,he'⟩
  have hc : (y:A)^p = z^p := congrArg Subtype.val hy
  have outside : z/(y:A) ∉ K := by
    intro h
    have hz : z ∈ K := by simpa using K.mul_mem h y.property
    have eq : f z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
    exact prime.ne_one (he.symm.trans (orderOf_eq_one_iff.mpr eq))
  let : Fact p.Prime := ⟨prime⟩
  exact ⟨p,prime,_,outside,orderOf_eq_prime (by rw [div_pow,hc,div_self'])
    (fun e => outside (e.symm ▸ K.one_mem))⟩

lemma order_root {p : ℕ} (prime : p.Prime) {n : ℕ} {y : A}
    (h : orderOf (y^p) = p^(n+1)) : orderOf y = p^(n+1+1) := by
  have hd : p ∣ orderOf y := by
    apply dvd_trans _ (orderOf_pow_dvd (x := y) p)
    rw [h]
    exact dvd_pow_self _ (Nat.succ_ne_zero n)
  rw [orderOf_pow_of_dvd prime.ne_zero hd] at h
  rw [pow_succ,← h,Nat.div_mul_cancel hd]

theorem new_factor (tor : ∀ x : A, IsOfFinOrder x) (div : HasRoots A) (K : Subgroup A)
    (proper : K ≠ ⊤) (roots : ∀ p : ℕ, p.Prime → ∀ x : K, ∃ y : K, y^p = x) :
    ∃ P : Subgroup A, IsPruefer P ∧ Disjoint P K ∧ ⊥ < P := by
  obtain ⟨p,hp,x,hx,ho⟩ := lift_prime tor K proper roots
  choose r hr using div p hp.pos
  let u (n : ℕ) := r^[n] x
  have root (n : ℕ) : (u (n+1))^p = u n := by
    unfold u
    rw [Function.iterate_succ_apply',hr]
  have ord (n : ℕ) : orderOf (u n) = p^(n+1) := by
    induction n with
    | zero => simpa [u] using ho
    | succ n ih => exact order_root hp (by rw [root,ih])
  let P := ⨆ n, Subgroup.zpowers (u n)
  have mem (y : A) : y ∈ P ↔ ∃ n, y ∈ Subgroup.zpowers (u n) :=
    Subgroup.mem_iSup_of_directed (cyclic_mono root).directed_le
  have hu (n : ℕ) : u n ∈ P := (mem _).mpr ⟨n,Subgroup.mem_zpowers _⟩
  let v (n : ℕ) : P := ⟨u n,hu n⟩
  refine ⟨P,⟨p,hp,v,fun n => (Subgroup.orderOf_mk _ _).trans (ord n),
    fun n => Subtype.ext (root n),?_⟩,Subgroup.disjoint_def.mpr ?_,?_⟩
  · intro y
    obtain ⟨n,hn⟩ := (mem y).mp y.property
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp hn
    exact ⟨n,Subgroup.mem_zpowers_iff.mpr ⟨j,Subtype.ext hj⟩⟩
  · intro y hy hK
    by_contra hne
    obtain ⟨n,hn⟩ := (mem _).mp hy
    have hb : y ∉ (⊥ : Subgroup A) := hne
    exact hx (recover hp ord root (k := 0) (by simp) hb hK hn)
  · exact lt_of_le_of_ne bot_le fun e => hx ((show P ≤ K from e ▸ bot_le) (hu 0))

end Paper9.Tower
