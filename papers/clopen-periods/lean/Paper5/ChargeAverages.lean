import Paper5.ChargeProduct

/-! # Computing the box sum by successive averages (§4.1)

The computation below is separate from the construction of the product
charge. Its value agrees with the defining grid sum on every clopen set.
-/

noncomputable section

namespace Paper5
open scoped Classical
open Function Topology

variable {T : Type*} {X : T → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, CompactSpace (X i)] {Γ Δ R : Type*} [CommRing R] [Group Γ] [Group Δ]
  [∀ i, MulAction Δ (X i)] [∀ i, ContinuousConstSMul Δ (X i)]

namespace ProductCharge

variable (μ : ∀ i, Charge Δ (X i) R)

theorem average_const (i : T) (r : R) :
    average μ i (LocallyConstant.const _ r) = LocallyConstant.const _ r := by
  ext x
  exact (μ i).integral_const r

theorem average_average (i j : T) (f : Test X R) :
    average μ i (average μ j f) = average μ j (average μ i f) := by
  by_cases hij : i = j
  · subst j; rfl
  ext x
  let p : LocallyConstant (X i × X j) R :=
    f.comap ⟨fun z => update (update x i z.1) j z.2,
      (continuous_const.update i continuous_fst).update j continuous_snd⟩
  refine ((μ i).interchange (μ j) p).trans ?_
  rw [average_apply]
  apply congrArg (μ j).integral
  ext y
  change (μ i).integral _ = average μ i f (update x j y)
  rw [average_apply]
  apply congrArg (μ i).integral
  ext z
  exact congrArg f (update_comm hij z y x)

def integrate : List T → Test X R →+ Test X R
  | [] => AddMonoidHom.id _
  | i :: s => (integrate s).comp (average μ i)

@[simp] theorem integrate_nil (f : Test X R) : integrate μ [] f = f := rfl
@[simp] theorem integrate_cons (i : T) (s : List T) (f : Test X R) :
    integrate μ (i :: s) f = integrate μ s (average μ i f) := rfl

theorem integrate_const (s : List T) (r : R) :
    integrate μ s (LocallyConstant.const _ r) = LocallyConstant.const _ r := by
  induction s with
  | nil => rfl
  | cons _ _ ih => rw [integrate_cons, average_const, ih]

theorem integrate_average (s : List T) (i : T) (f : Test X R) :
    integrate μ s (average μ i f) = average μ i (integrate μ s f) := by
  induction s generalizing f with
  | nil => rfl
  | cons j s ih => rw [integrate_cons, average_average, ih, integrate_cons]

theorem integrate_comm (s t : List T) (f : Test X R) :
    integrate μ s (integrate μ t f) = integrate μ t (integrate μ s f) := by
  induction t generalizing f with
  | nil => rfl
  | cons j t ih => rw [integrate_cons, ih, integrate_average, integrate_cons]

variable [∀ i, Nonempty (X i)]

theorem exists_value (f : Test X R) :
    ∃ r : R, ∃ t : List T, integrate μ t f = LocallyConstant.const _ r := by
  obtain ⟨s, hs⟩ := finite_support f
  induction s using Finset.induction_on generalizing f with
  | empty =>
    let x : ∀ i, X i := fun i => Classical.arbitrary _
    refine ⟨f x, [], ?_⟩
    ext y
    exact hs y x (by simp)
  | @insert i s hi ih =>
    have h : ∀ x y, (∀ j ∈ s, x j = y j) → average μ i f x = average μ i f y := by
      intro x y hxy
      rw [average_apply, average_apply]
      apply congrArg (μ i).integral
      ext z
      apply hs
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp
      · have hne : j ≠ i := by rintro rfl; contradiction
        simp [hne, hxy j hj]
    obtain ⟨r, t, ht⟩ := ih _ h
    exact ⟨r, i :: t, ht⟩

def value (f : Test X R) := (exists_value μ f).choose

theorem eq_value {f : Test X R} {r : R} (s : List T)
    (h : integrate μ s f = LocallyConstant.const _ r) : value μ f = r := by
  obtain ⟨t, ht⟩ := (exists_value μ f).choose_spec
  have he := integrate_comm μ s t f
  rw [ht, h, integrate_const, integrate_const] at he
  exact LocallyConstant.congr_fun he (fun i => Classical.arbitrary _)

def productIntegral : Test X R →+ R where
  toFun := value μ
  map_zero' := eq_value μ [] rfl
  map_add' f g := by
    obtain ⟨s, hs⟩ := (exists_value μ f).choose_spec
    obtain ⟨t, ht⟩ := (exists_value μ g).choose_spec
    apply eq_value μ (s ++ t)
    have happ (p : Test X R) : integrate μ (s ++ t) p = integrate μ t (integrate μ s p) := by
      clear hs
      induction s generalizing p with
      | nil => rfl
      | cons _ _ ih => exact ih _
    rw [happ, map_add, map_add, hs, integrate_const, integrate_comm, ht, integrate_const]
    rfl


theorem covariant {σ : T → T} {u : (∀ i, X i) → (∀ i, X i)}
    (h : ∀ i (f p : Test X R), (∀ x, p x = f (u x)) →
      ∀ x, average μ (σ i) p x = average μ i f (u x))
    (f p : Test X R) (hp : ∀ x, p x = f (u x)) :
    productIntegral μ p = productIntegral μ f := by
  have hi (s : List T) : ∀ x, integrate μ (s.map σ) p x = integrate μ s f (u x) := by
    induction s generalizing p f with
    | nil => exact hp
    | cons i s ih => exact ih _ _ (h i _ _ hp)
  obtain ⟨s, hs⟩ := (exists_value μ f).choose_spec
  apply eq_value μ (s.map σ)
  ext x
  rw [hi, hs]
  rfl

def assemble [MulAction Γ (∀ i, X i)] [ContinuousConstSMul Γ (∀ i, X i)]
    (h : ∀ g : Γ, ∃ σ : T → T, ∀ i (f p : Test X R), (∀ x, p x = f (g • x)) →
      ∀ x, average μ (σ i) p x = average μ i f (g • x)) :
    Charge Γ (∀ i, X i) R where
  val := (productIntegral μ).comp {
    toFun := testOf
    map_zero' := by ext x; exact Int.cast_zero
    map_add' := fun f p => by ext x; exact Int.cast_add (f x) (p x) }
  unit := by
    apply eq_value μ []
    ext x
    exact Int.cast_one
  inv g f := by
    obtain ⟨σ, hσ⟩ := h g
    exact covariant μ (u := (g • ·)) hσ (testOf f) (testOf (pull g f)) (fun _ => rfl)


open TopologicalSpace ClopenCharge
theorem value_average (i : T) (f : Test X R) : value μ f = value μ (average μ i f) := by
  obtain ⟨s, hs⟩ := (exists_value μ (average μ i f)).choose_spec
  exact eq_value μ (i :: s) hs

/-- Evaluate all sides of a box by finite induction. -/
theorem box_formula (s : Finset T) (U : ∀ i, Clopens (X i)) (c : R) :
    value μ (c • testOf (charFn (Box.mk s U).region)) =
      c * ∏ i ∈ s, (μ i).toClopen.val (U i) := by
  induction s using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.prod_empty, mul_one]
    apply eq_value μ []
    ext x
    change c * (charFn (Box.mk ∅ U).region x : R) = c
    simp [charFn_apply, Box.mem]
  | @insert i s hi ih =>
    rw [value_average μ i, average_box μ s U hi, ih, Finset.prod_insert hi, mul_assoc]

def extend : C((∀ i, X i), ℤ) →+ R :=
  (productIntegral μ).comp {
    toFun := testOf
    map_zero' := by ext x; exact Int.cast_zero
    map_add' := fun f p => by ext x; exact Int.cast_add (f x) (p x) }

theorem extend_box (B : Box X) : extend μ (charFn B.region) = B.weight μ := by
  obtain ⟨s, U⟩ := B
  have h := box_formula μ s U 1
  rw [one_smul, one_mul] at h
  exact h

/-- Any disjoint box decomposition gives this same clopen value. -/
theorem grid_value {W : Clopens (∀ i, X i)} {ι : Type*} [Fintype ι] {B : ι → Box X}
    (p : Partitions W B) : extend μ (charFn W) = ∑ a, (B a).weight μ := by
  rw [p.sum_char,map_sum]
  exact Finset.sum_congr rfl fun a _ => extend_box μ (B a)

theorem extend_eq_grid (W : Clopens (∀ i, X i)) :
    extend μ (charFn W) = gridValue μ W := by
  obtain ⟨_,_,_,p⟩ := partition_exists W
  rw [grid_value μ p,grid_sum μ p]

end ProductCharge
end Paper5
