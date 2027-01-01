import PolycyclicQuotients.Polycyclic
import PolycyclicQuotients.Words
import Mathlib.GroupTheory.SemidirectProduct

/-! # A locally polycyclic group without abelian normal subgroups

For a unit `c` of `O` the multiplication of every word `w` by `c ^ |w|` is an automorphism of `E`,
and it gives an automorphism of `U`. The group `V` is the semidirect product of `U` with the
infinite cyclic group that acts by these automorphisms for the powers of `ε = 1 + √2`. -/

noncomputable section
namespace PolycyclicQuotients.Words
open scoped Classical commutatorElement

/-! ### Scaling -/

theorem exists_scale (c : O) (x : E) : ∃ y : E, ∀ w, co y w = c^w.length * co x w := by
  obtain ⟨a,rfl⟩ := con.mk'_surjective x
  let f : List ℕ →₀ O := Finsupp.onFinset (a.coeff.support.image FreeMonoid.toList)
    (fun w => c^w.length * rd a w) fun w h => by
      refine Finset.mem_image.mpr ⟨FreeMonoid.ofList w,Finsupp.mem_support_iff.mpr ?_,rfl⟩
      exact right_ne_zero_of_mul h
  obtain ⟨y,hy⟩ := exists_co f
  refine ⟨y,fun w => ?_⟩
  by_cases h : Adm w
  · rw [hy w h,show con.mk' a = (a : E) from rfl,co_mk a h]
    rfl
  · rw [co_not _ h,co_not _ h,mul_zero]

/-- Multiplication of every word `w` by `c ^ |w|`. -/
def scale (c : O) : E →* E where
  toFun x := (exists_scale c x).choose
  map_one' := ext fun w h => by
    rw [(exists_scale c 1).choose_spec,co_one h]
    by_cases e : [] = w
    · simp [← e]
    · simp [e]
  map_mul' x y := ext fun w h => by
    rw [(exists_scale c (x*y)).choose_spec,co_mul _ _ h,co_mul _ _ h,Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(exists_scale c x).choose_spec,(exists_scale c y).choose_spec]
    conv_lhs => rw [← mem_splits.mp hp,List.length_append,pow_add]
    ring

theorem co_scale (c : O) (x : E) (w : List ℕ) : co (scale c x) w = c^w.length * co x w :=
  (exists_scale c x).choose_spec w

/-- The same map on `U`. -/
def stretch₀ (c : O) (u : U) : U := ⟨Units.map (scale c) u,MonoidHom.mem_ker.mpr (Units.ext (by
  change co (scale c ((u : Eˣ) : E)) [] = 1
  rw [co_scale,show co ((u : Eˣ) : E) [] = 1 from cf_nil u]
  simp))⟩

theorem cf_stretch₀ (c : O) (u : U) (w : List ℕ) : cf (stretch₀ c u) w = c^w.length * cf u w :=
  co_scale c _ w

/-- For a unit `c` it is an automorphism. -/
def stretch : Oˣ →* MulAut U where
  toFun c := {
    toFun := stretch₀ c
    invFun := stretch₀ (c⁻¹ : Oˣ)
    left_inv := fun u => cf_ext fun w _ => by
      rw [cf_stretch₀,cf_stretch₀,← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul]
    right_inv := fun u => cf_ext fun w _ => by
      rw [cf_stretch₀,cf_stretch₀,← mul_assoc,← mul_pow,Units.mul_inv,one_pow,one_mul]
    map_mul' := fun u v => Subtype.ext (map_mul (Units.map (scale c)) (u : Eˣ) (v : Eˣ)) }
  map_one' := MulEquiv.ext fun u => cf_ext fun w _ => by
    change cf (stretch₀ _ u) w = cf u w
    rw [cf_stretch₀]
    simp
  map_mul' c d := MulEquiv.ext fun u => cf_ext fun w _ => by
    change cf (stretch₀ _ u) w = cf (stretch₀ c (stretch₀ d u)) w
    rw [cf_stretch₀,cf_stretch₀,cf_stretch₀,Units.val_mul,mul_pow,mul_assoc]

theorem cf_stretch (c : Oˣ) (u : U) (w : List ℕ) :
    cf (stretch c u) w = (c : O)^w.length * cf u w := cf_stretch₀ c u w

/-! ### The unit `1 + √2` -/

/-- The unit `ε = 1 + √2`. Its inverse is `√2 - 1`. -/
def ε : Oˣ where
  val := ⟨1,1⟩
  inv := ⟨-1,1⟩
  val_inv := by decide
  inv_val := by decide

/-- The coefficients of a positive power of `ε` are positive. -/
theorem pow_pos (k : ℕ) : 0 < ((ε^(k+1) : Oˣ) : O).re ∧ 0 < ((ε^(k+1) : Oˣ) : O).im := by
  induction k with
  | zero => rw [pow_one]; exact ⟨by decide,by decide⟩
  | succ k ih =>
    rw [pow_succ,Units.val_mul,Zsqrtd.re_mul,Zsqrtd.im_mul]
    change 0 < _*1 + (2 : ℤ)*_*1 ∧ 0 < _*1 + _*1
    obtain ⟨a,b⟩ := ih
    constructor <;> linarith

theorem pow_ne (k : ℕ) (hk : 0 < k) : ((ε^k : Oˣ) : O) ≠ 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hk
  intro h
  have := (pow_pos k).2
  rw [show k+1 = 0+k+1 by omega,h] at this
  exact absurd this (by decide)

theorem zpow_ne (z : ℤ) (hz : z ≠ 0) : ε^z ≠ 1 := by
  have pos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  intro h
  refine pow_ne _ pos ?_
  have : ε^z.natAbs = 1 := by
    rcases Int.natAbs_eq z with e|e
    · rw [e,zpow_natCast] at h
      exact h
    · rw [e,zpow_neg,zpow_natCast,inv_eq_one] at h
      exact h
  rw [this]
  rfl

/-! ### The group -/

/-- The infinite cyclic group. -/
abbrev Z := Multiplicative ℤ

instance : Countable Z := inferInstanceAs (Countable ℤ)

/-- The group `V`. -/
abbrev V := U ⋊[stretch.comp (zpowersHom Oˣ ε)] Z

instance : Countable V := SemidirectProduct.equivProd.injective.countable

/-- The projection to `ℤ`. Its kernel is `U`. -/
abbrev turnHom : V →* Z := SemidirectProduct.rightHom

theorem conj_inl (v : V) (u : U) :
    v * SemidirectProduct.inl u * v⁻¹ =
      SemidirectProduct.inl (v.left * stretch (ε^v.right.toAdd) u * v.left⁻¹) := by
  refine SemidirectProduct.ext ?_ ?_
  · simp [zpowersHom_apply]
  · simp

theorem of_ker {v : V} (h : turnHom v = 1) : SemidirectProduct.inl v.left = v :=
  SemidirectProduct.ext rfl (show v.right = 1 from h).symm

/-- **`V` is torsion-free.** -/
theorem torsion_free_V {v : V} {m : ℕ} (hm : 0 < m) (h : v^m = 1) : v = 1 := by
  have r : turnHom v = 1 := by
    have h : m • (turnHom v).toAdd = 0 := by
      change (turnHom v)^m = 1
      rw [← map_pow,h,map_one]
    exact (smul_eq_zero.mp h).resolve_left (by omega)
  rw [← of_ker r,← map_pow,← map_one SemidirectProduct.inl] at h
  rw [← of_ker r,torsion_free hm (SemidirectProduct.inl_injective h),map_one]

/-! ### Locally polycyclic -/

/-- Scaling keeps the letters. -/
theorem stretch_low (c : Oˣ) {n k : ℕ} {u : U} (h : u ∈ D n k) : stretch c u ∈ D n k :=
  ⟨fun w ne => h.1 w fun z => ne (by rw [cf_stretch,z,mul_zero]),
    fun w ne l => by rw [cf_stretch,h.2 w ne l,mul_zero]⟩

/-- The elements with letters among the first `n`. -/
def W (n : ℕ) : Subgroup V where
  carrier := {v | v.left ∈ D n 1}
  one_mem' := (D n 1).one_mem
  mul_mem' ha hb := (D n 1).mul_mem ha (stretch_low _ hb)
  inv_mem' ha := stretch_low _ ((D n 1).inv_mem ha)

/-- The elements of `D n k` without words of length `k` form `D n (k+1)`. So these groups are
polycyclic. -/
theorem D_polycyclic (n k : ℕ) : Polycyclic (D n (k+1)) := by
  have step (k : ℕ) (h : Polycyclic (D n (k+2))) : Polycyclic (D n (k+1)) := by
    let ι := (Fin (k+1) → Fin n) × Bool
    let wd (v : Fin (k+1) → Fin n) : List ℕ := List.ofFn fun i => (v i).val
    have len (v) : (wd v).length = k+1 := List.length_ofFn
    have ne (v) : wd v ≠ [] := fun e => by
      have := len v
      rw [e] at this
      exact absurd this (by simp)
    let g (c : O) (b : Bool) : ℤ := bif b then c.re else c.im
    have g_add (c d : O) (b : Bool) : g (c+d) b = g c b + g d b := by cases b <;> rfl
    let f : D n (k+1) →* Multiplicative (ι → ℤ) := MonoidHom.mk'
      (fun u => Multiplicative.ofAdd fun i => g (cf u.val (wd i.1)) i.2) fun u v =>
        congrArg Multiplicative.ofAdd (funext fun i => by
          change g (cf (u.val*v.val) (wd i.1)) i.2 =
            g (cf u.val (wd i.1)) i.2 + g (cf v.val (wd i.1)) i.2
          by_cases ad : Adm (wd i.1)
          · rw [add_low u.property.2 v.property.2 (ne i.1) (by rw [len]; omega) ad,g_add]
          · rw [cf_not _ ad,cf_not _ ad,cf_not _ ad,← g_add,add_zero])
    refine (Polycyclic.functions ι).of_hom f (h.comap ((D n (k+1)).subtype.comp f.ker.subtype
      |>.codRestrict (D n (k+2)) fun u => ?_) fun a b e => ?_)
    · refine ⟨u.val.property.1,fun w nw l => ?_⟩
      by_cases s : w.length < k+1
      · exact u.val.property.2 w nw s
      by_contra no
      have lt := u.val.property.1 w no
      let v : Fin (k+1) → Fin n := fun i =>
        ⟨w[i.val]'(by have := i.isLt; change w.length < k+2 at l; omega),lt _ (List.getElem_mem _)⟩
      have e : wd v = w := List.ext_getElem (by rw [len]; change w.length < k+2 at l; omega)
        fun i _ _ => List.getElem_ofFn _
      have z : f u.val = 1 := u.property
      have z (b : Bool) : g (cf u.val.val w) b = 0 := by
        have := congrFun
          (show (fun i : ι => g (cf u.val.val (wd i.1)) i.2) = fun _ => 0 from z) (v,b)
        rwa [e] at this
      exact no (Zsqrtd.ext (z true) (z false))
    · have e : a.val.val = b.val.val := congrArg (fun u : D n (k+2) => u.val) e
      exact Subtype.ext (Subtype.ext e)
  have down (i : ℕ) : i < 2^n → Polycyclic (D n (2^n-i)) := by
    induction i with
    | zero =>
      intro _
      rw [Nat.sub_zero,D_bot]
      exact .trivial _
    | succ i ih =>
      intro hi
      have := ih (by omega)
      rw [show 2^n-i = (2^n-(i+1)-1)+2 by omega] at this
      have := step _ this
      rwa [show 2^n-(i+1)-1+1 = 2^n-(i+1) by omega] at this
  by_cases h : k+1 ≤ 2^n
  · have := down (2^n-(k+1)) (by omega)
    rwa [show 2^n-(2^n-(k+1)) = k+1 by omega] at this
  · have le : D n (k+1) ≤ D n (2^n) := fun u hu => ⟨hu.1,fun w ne l => hu.2 w ne (by omega)⟩
    rw [D_bot] at le
    rw [le_bot_iff.mp le]
    exact .trivial _

theorem W_polycyclic (n : ℕ) : Polycyclic (W n) := by
  let f : W n →* Z := turnHom.comp (W n).subtype
  have inl (v : f.ker) : SemidirectProduct.inl v.val.val.left = v.val.val := of_ker v.property
  have one (v : f.ker) : v.val.val.right = 1 := v.property
  let g : f.ker →* D n 1 := MonoidHom.mk' (fun v => ⟨v.val.val.left,v.val.property⟩) fun a b =>
    Subtype.ext (by
      change (a.val.val*b.val.val).left = a.val.val.left*b.val.val.left
      rw [SemidirectProduct.mul_left,one a,map_one,MulAut.one_apply])
  refine (Polycyclic.of_cyclic Z).of_hom f ((D_polycyclic n 0).comap g fun a b e => ?_)
  refine Subtype.ext (Subtype.ext ?_)
  rw [← inl a,← inl b]
  exact congrArg _ (congrArg Subtype.val e)

/-- **`V` is locally polycyclic.** -/
theorem local_V (H : Subgroup V) (fg : Group.FG H) : Polycyclic H := by
  obtain ⟨S,hS⟩ := Subgroup.isMulFG_iff.mp fg
  choose n hn using fun u : U => letters ((u : Eˣ) : E)
  let N := S.sup fun v => n v.left
  have le : H ≤ W N := by
    rw [← hS,Subgroup.closure_le]
    intro v hv
    refine ⟨fun w h a ha => (hn v.left w h a ha).trans_le
      (Finset.le_sup (f := fun v : V => n v.left) hv),fun w ne h => ?_⟩
    exact (ne (List.length_eq_zero_iff.mp (by omega))).elim
  exact (W_polycyclic N).comap (Subgroup.inclusion le) (Subgroup.inclusion_injective le)

/-! ### Not locally virtually nilpotent -/

/-- The coefficients at the first letter are added in products. -/
theorem cf_first (u v : U) : cf (u*v) [0] = cf u [0] + cf v [0] := by
  have no (u : U) : ∀ w, w ≠ [] → w.length < 1 → cf u w = 0 := fun w ne l =>
    (ne (List.length_eq_zero_iff.mp (by omega))).elim
  exact add_low (no u) (no v) (by simp) (by simp) word_letter

theorem cf_first_inv (u : U) : cf u⁻¹ [0] = -cf u [0] := by
  have := cf_first u u⁻¹
  rw [mul_inv_cancel,cf_one word_letter,ite_eq_right (by simp)] at this
  linear_combination -this

theorem cf_first_pow (k : ℕ) : cf (t 0^k) [0] = k := by
  induction k with
  | zero => rw [pow_zero,cf_one word_letter,ite_eq_right (by simp),Nat.cast_zero]
  | succ k ih =>
    rw [pow_succ,cf_first,ih,cf,t_val,co_add,co_one word_letter,co_word _ word_letter]
    simp

/-- The generator of `ℤ` in `V`. -/
def turn : V := SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- The subgroup `W 1` is not virtually nilpotent. In a nilpotent subgroup of finite index take
repeated commutators of a power of `1 + x` with a power of `turn`. -/
theorem W_not_nilpotent : ¬ Group.IsVirtuallyNilpotent (W 1) := by
  rintro ⟨K,nil,fin⟩
  have t_mem : (SemidirectProduct.inl (t 0) : V) ∈ W 1 := by
    refine ⟨fun w h a ha => ?_,fun w ne l => (ne (List.length_eq_zero_iff.mp (by omega))).elim⟩
    change cf (t 0) w ≠ 0 at h
    have ad : Adm w := by_contra fun l => h (cf_not _ l)
    rw [cf,t_val,co_add,co_one ad,co_word _ ad] at h
    by_cases e : [] = w
    · simp [← e] at ha
    · by_cases e' : [0] = w
      · simp [← e'] at ha
        omega
      · simp [e,e'] at h
  have r_mem : turn ∈ W 1 := (D 1 1).one_mem
  obtain ⟨m,hm,-,mK⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fin.index_ne_zero
    (⟨_,t_mem⟩ : W 1)
  obtain ⟨k,hk,-,kK⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fin.index_ne_zero
    (⟨_,r_mem⟩ : W 1)
  let s : W 1 := ⟨_,r_mem⟩^k
  let a : W 1 := ⟨_,t_mem⟩^m
  -- the repeated commutators
  let c (j : ℕ) : W 1 := Nat.rec a (fun _ b => s*b*s⁻¹*b⁻¹) j
  have low (j : ℕ) : c j ∈ K.lowerCentralSeries j := by
    induction j with
    | zero => exact mK
    | succ j ih =>
      have := Subgroup.commutator_mem_commutator ih (show s ∈ K from kK)
      have := (⁅K.lowerCentralSeries j,K⁆).inv_mem this
      rwa [commutatorElement_inv] at this
  have value (j : ℕ) : ∃ u : U, (c j).val = SemidirectProduct.inl u ∧
      cf u [0] = (((ε^k : Oˣ) : O) - 1)^j*m := by
    induction j with
    | zero =>
      refine ⟨t 0^m,?_,?_⟩
      · change (SemidirectProduct.inl (t 0) : V)^m = _
        rw [map_pow]
      · rw [cf_first_pow,pow_zero,one_mul]
    | succ j ih =>
      obtain ⟨u,e,h⟩ := ih
      have es : (s.val : V) = turn^k := rfl
      have right : ((turn^k : V).right).toAdd = k := by
        have : ((turn^k : V).right) = (Multiplicative.ofAdd 1 : Z)^k := map_pow turnHom turn k
        rw [this,← ofAdd_nsmul]
        simp
      have left : ((turn^k : V).left) = 1 := by
        have : (turn^k : V) = SemidirectProduct.inr ((Multiplicative.ofAdd 1 : Z)^k) :=
          (map_pow SemidirectProduct.inr _ k).symm
        rw [this]
        rfl
      refine ⟨stretch (ε^k) u*u⁻¹,?_,?_⟩
      · change (s.val*(c j).val*(s.val)⁻¹*((c j).val)⁻¹ : V) = _
        rw [e,es,conj_inl,left,right,one_mul,inv_one,mul_one,map_mul,map_inv,zpow_natCast]
      · rw [cf_first,cf_first_inv,cf_stretch,h]
        simp only [List.length_cons,List.length_nil]
        ring
  obtain ⟨n,hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries K).mp nil
  have z : c n = 1 := Subgroup.mem_bot.mp (hn ▸ low n)
  obtain ⟨u,e,h⟩ := value n
  rw [z] at e
  have : u = 1 := SemidirectProduct.inl_injective (e.symm.trans (map_one _).symm)
  rw [this,cf_one word_letter,ite_eq_right (by simp)] at h
  rcases mul_eq_zero.mp h.symm with q|q
  · exact pow_ne_zero n (sub_ne_zero.mpr (pow_ne k hk)) q
  · exact absurd (Nat.cast_eq_zero.mp q) hm.ne'

/-! ### No abelian normal subgroup -/

/-- **Lemma 3.** An abelian normal subgroup of a subgroup of finite index is trivial. -/
theorem abelian_normal (V' : Subgroup V) [V'.FiniteIndex] (B : Subgroup V') [B.Normal]
    (comm : ∀ a ∈ B, ∀ b ∈ B, a*b = b*a) : B = ⊥ := by
  rw [← (Subgroup.map_injective V'.subtype_injective).eq_iff,Subgroup.map_bot]
  let B' := B.map V'.subtype
  have comm' : ∀ a ∈ B', ∀ b ∈ B', a*b = b*a := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact congrArg V'.subtype (comm a ha b hb)
  have norm {v b : V} (hv : v ∈ V') (hb : b ∈ B') : v*b*v⁻¹ ∈ B' := by
    obtain ⟨b,hb,rfl⟩ := hb
    exact ⟨_,Subgroup.Normal.conj_mem b hb ⟨v,hv⟩,rfl⟩
  have power (n : ℕ) : ∃ k, 0 < k ∧ (SemidirectProduct.inl (t n^k) : V) ∈ V' := by
    obtain ⟨k,hk,-,h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H := V')) (SemidirectProduct.inl (t n) : V)
    exact ⟨k,hk,by rwa [map_pow]⟩
  -- the part in `U`
  have low : B'.comap SemidirectProduct.inl = ⊥ := by
    refine trivial_of_norm _ (fun a ha b hb => ?_) fun n => ?_
    · have := comm' _ ha _ hb
      rw [← map_mul,← map_mul] at this
      exact SemidirectProduct.inl_injective this
    · obtain ⟨k,hk,h⟩ := power n
      refine ⟨k,hk,fun b hb => ?_⟩
      have := norm (V'.inv_mem h) hb
      rw [← map_inv,← map_mul,← map_inv,← map_mul,inv_inv] at this
      exact this
  refine (Subgroup.eq_bot_iff_forall _).mpr fun b hb => ?_
  -- the image in `ℤ`
  obtain ⟨k,hk,h⟩ := power 0
  have c : b*SemidirectProduct.inl (t 0^k)*b⁻¹ = SemidirectProduct.inl (t 0^k) := by
    rw [conj_inl]
    refine congrArg _ (mul_inv_eq_one.mp (Subgroup.mem_bot.mp (low ▸ ?_)))
    change SemidirectProduct.inl _ ∈ B'
    rw [map_mul,← conj_inl,map_inv]
    have := B'.mul_mem hb (norm h (B'.inv_mem hb))
    simpa only [mul_assoc] using this
  rw [conj_inl] at c
  have c := congrArg (fun u => cf u [0]) (SemidirectProduct.inl_injective c)
  simp only [cf_first,cf_first_inv,cf_stretch,cf_first_pow,List.length_cons,List.length_nil] at c
  have e : ((ε^b.right.toAdd : Oˣ) : O) = 1 := by
    have : (((ε^b.right.toAdd : Oˣ) : O)-1)*k = 0 := by linear_combination c
    rcases mul_eq_zero.mp this with q|q
    · exact sub_eq_zero.mp q
    · exact absurd (Nat.cast_eq_zero.mp q) hk.ne'
  have z : b.right.toAdd = 0 := by
    by_contra ne
    exact zpow_ne _ ne (Units.ext e)
  have r : SemidirectProduct.inl b.left = b := of_ker (show b.right = 1 from z)
  have : b.left ∈ B'.comap SemidirectProduct.inl := by
    change SemidirectProduct.inl b.left ∈ B'
    rwa [r]
  rw [low,Subgroup.mem_bot] at this
  rw [← r,this,map_one]

/-- A solvable normal subgroup of a subgroup of finite index is trivial. -/
theorem solvable_normal (V' : Subgroup V) [V'.FiniteIndex] (B : Subgroup V') [B.Normal]
    (h : Group.IsSolvable B) : B = ⊥ := by
  obtain ⟨n,C,ab⟩ := Factors.solvable h
  have down (i : ℕ) : i ≤ n → C.S (n-i) = ⊥ := by
    induction i with
    | zero => exact fun _ => C.bot
    | succ i ih =>
      intro hi
      have e := ih (by omega)
      refine abelian_normal V' _ fun a ha b hb => ?_
      have := ab (n-(i+1)) a ha b hb
      rw [show n-(i+1)+1 = n-i by omega,e] at this
      exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp this)
  have := down n le_rfl
  rwa [Nat.sub_self,C.top] at this

/-- A subgroup of finite index is not trivial. -/
theorem finite_index_ne (V' : Subgroup V) [V'.FiniteIndex] : ∃ v : V', v ≠ 1 := by
  obtain ⟨k,hk,-,h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := V')) (SemidirectProduct.inl (t 0) : V)
  refine ⟨⟨_,h⟩,fun e => t_ne 0 ?_⟩
  exact SemidirectProduct.inl_injective
    ((torsion_free_V hk (congrArg Subtype.val e)).trans (map_one SemidirectProduct.inl).symm)

/-- No subgroup of finite index is solvable. -/
theorem not_solvable (V' : Subgroup V) [V'.FiniteIndex] : ¬ Group.IsSolvable V' := by
  intro h
  have : Group.IsSolvable (⊤ : Subgroup V') := inferInstance
  have e := solvable_normal V' ⊤ this
  obtain ⟨v,hv⟩ := finite_index_ne V'
  exact hv (Subgroup.mem_bot.mp (e ▸ Subgroup.mem_top v))

/-- Let `φ` map a group onto a subgroup of finite index in `V`. Then the group has no ascending
chain of normal subgroups, transfinite or not, in which every term is contained in the join of the
earlier ones or has an abelian or periodic factor over an earlier one. -/
theorem no_chain {V' : Subgroup V} [V'.FiniteIndex] {G : Type*} [Group G] (φ : G →* V')
    (surj : Function.Surjective φ) {I : Type*} [LinearOrder I] [WellFoundedLT I]
    (H : I → Subgroup G) (nm : ∀ i, (H i).Normal)
    (step : ∀ j, (H j ≤ ⨆ i, ⨆ _ : i < j, H i) ∨
      ∃ i < j, (∀ a ∈ H j, ∀ b ∈ H j, ⁅a,b⁆ ∈ H i) ∨ ∀ a ∈ H j, ∃ m, 0 < m ∧ a^m ∈ H i)
    (top : ⨆ i, H i = ⊤) : False := by
  have all (j : I) : H j ≤ φ.ker := by
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      rcases step j with s|⟨i,hi,s⟩
      · exact s.trans (iSup_le fun i => iSup_le fun hi => ih i hi)
      · have := nm j
        have : ((H j).map φ).Normal := Subgroup.Normal.map (nm j) φ surj
        rcases s with s|s
        · rw [← Subgroup.map_eq_bot_iff]
          refine abelian_normal V' _ ?_
          rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
          have k := MonoidHom.mem_ker.mp (ih i hi (s a ha b hb))
          rw [map_commutatorElement] at k
          exact commutatorElement_eq_one_iff_mul_comm.mp k
        · intro a ha
          obtain ⟨m,hm,k⟩ := s a ha
          have k := MonoidHom.mem_ker.mp (ih i hi k)
          rw [map_pow] at k
          exact MonoidHom.mem_ker.mpr (Subtype.ext (torsion_free_V hm (congrArg Subtype.val k)))
  obtain ⟨v,hv⟩ := finite_index_ne V'
  obtain ⟨g,hg⟩ := surj v
  have : g ∈ φ.ker := (top ▸ iSup_le all : (⊤ : Subgroup G) ≤ φ.ker) (Subgroup.mem_top g)
  exact hv (hg ▸ MonoidHom.mem_ker.mp this)

end PolycyclicQuotients.Words
