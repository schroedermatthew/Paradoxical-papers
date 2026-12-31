import Mathlib.Data.Finsupp.Encodable
import Mathlib.GroupTheory.SemidirectProduct
import Paper9.Classification

/-! The examples following Lemma 11, including the distinction between
a direct product and the semidirect product with inversion. -/

namespace Paper9
open Set

theorem pruefer_times_finite {p : ℕ} (hp : p.Prime) (F : Type) [Group F] [Finite F] :
    Binary (Pruefer p × F) := by
  have h := isPruefer hp
  let : Countable (Pruefer p) := h.countable
  let f := MonoidHom.snd (Pruefer p) F
  let e : Pruefer p →* f.ker :=
    (MonoidHom.inl _ _).codRestrict f.ker (fun _ => rfl)
  have he : Function.Bijective e := by
    constructor
    · exact fun x y he => congrArg (fun a : f.ker => a.val.1) he
    · rintro ⟨⟨x,y⟩,hy⟩
      change y = 1 at hy
      exact ⟨x,Subtype.ext (Prod.ext rfl hy.symm)⟩
  apply binary_iff_central.mpr
  refine ⟨f.ker,?_,Subgroup.finiteIndex_ker f,h.product.transport (MulEquiv.ofBijective e he)⟩
  rintro ⟨x,y⟩ hy
  change y = 1 at hy
  subst y
  rw [Subgroup.mem_center_iff]
  rintro ⟨a,b⟩
  exact Prod.ext (mul_comm a x) ((mul_one b).trans (one_mul b).symm)

theorem obstruction {G I : Type} [Group G] [Infinite I] (f : I → G)
    (hi : Function.Injective f) (he : ∀ i, f i * f i = 1) : ¬ ConditionI G := by
  intro h
  apply (infinite_range_of_injective hi)
  apply (h.finite_pow (show 0 < 2 by decide)).subset
  rintro _ ⟨i,rfl⟩
  exact (pow_two _).trans (he i)

abbrev Lamps := Multiplicative (ℕ →₀ ZMod 2)

theorem lamps_fail : ¬ ConditionI Lamps ∧ ¬ Binary Lamps := by
  let : Countable Lamps := Multiplicative.ofAdd.surjective.countable
  have neg : ¬ ConditionI Lamps := by
    apply obstruction (fun i : ℕ => Multiplicative.ofAdd (Finsupp.single i (1 : ZMod 2)))
      (Multiplicative.ofAdd.injective.comp (Finsupp.single_left_injective one_ne_zero))
    intro i
    change Finsupp.single i (1 : ZMod 2) + Finsupp.single i 1 = 0
    rw [← Finsupp.single_add, show (1 : ZMod 2) + 1 = 0 by decide,Finsupp.single_zero]
  exact ⟨neg,fun h => neg h.localTest.necessary.2⟩

abbrev C2 := Multiplicative (ZMod 2)

def inversion (A : Type) [CommGroup A] : MulAut A :=
  { toFun := Inv.inv, invFun := Inv.inv, left_inv := inv_inv, right_inv := inv_inv
    map_mul' := fun a b => by simp [mul_comm] }

def invertAction (A : Type) [CommGroup A] : C2 →* MulAut A where
  toFun b := if b = 1 then 1 else inversion A
  map_one' := ite_eq_left rfl
  map_mul' b c := by
    by_cases hb : b = 1
    · simp [hb]
    by_cases hc : c = 1
    · simp [hc]
    have hbc : b * c = 1 := (by decide : ∀ a d : C2, a ≠ 1 → d ≠ 1 → a*d = 1) b c hb hc
    rw [ite_eq_left hbc,ite_eq_right hb,ite_eq_right hc]
    ext x
    change x = (x⁻¹)⁻¹
    rw [inv_inv]

abbrev Inverted (A : Type) [CommGroup A] := SemidirectProduct A C2 (invertAction A)

theorem inversion_fails (A : Type) [CommGroup A] [Infinite A] :
    ¬ ConditionI (Inverted A) := by
  let t : C2 := Multiplicative.ofAdd (1 : ZMod 2)
  let f : A → Inverted A := fun x => ⟨x,t⟩
  apply obstruction f (fun x y he => congrArg SemidirectProduct.left he)
  intro x
  apply SemidirectProduct.ext
  · change x * (invertAction A t) x = 1
    have ht : t ≠ 1 := by decide
    simp [invertAction,ht,inversion]
  · change t*t = 1
    decide

theorem inverted_pruefer_fails :
    ¬ ConditionI (Inverted (Pruefer 2)) ∧ ¬ Binary (Inverted (Pruefer 2)) := by
  let : Infinite (Pruefer 2) := (isPruefer Nat.prime_two).infinite
  let : Countable (Pruefer 2) := (isPruefer Nat.prime_two).countable
  let : Countable (Inverted (Pruefer 2)) :=
    (SemidirectProduct.equivProd (φ := invertAction (Pruefer 2))).symm.surjective.countable
  exact ⟨inversion_fails _,fun h => inversion_fails _ h.localTest.necessary.2⟩

end Paper9
