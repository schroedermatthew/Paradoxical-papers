import Paper8.LayerFour
import Paper8.LayerAbelian
import Paper8.TowerLifts

/-! # §§3, 6 and 7. Printed domains and the two sufficient conditions in §6.1. -/

open Finset TensorProduct
open scoped Classical Pointwise IsMulCommutative
noncomputable section
namespace Paper8.Edition
variable {G Q : Type} [Group G] [Group Q]

theorem finite_layers (π : G →* Q) (A : Subgroup G) [hn : A.Normal] [IsMulCommutative A]
    [FiniteDimensional ℚ (ℚ ⊗[ℤ] Additive A)]
    (h : ∀ m : ℕ, 0 < m → {x : G | x ∈ A ∧ x ^ m = 1}.Finite) :
    DirectionCondition π A := by
  intro S _
  refine ⟨?_,FiniteOperatorSpan.of_finite_rank A S⟩
  intro x hx tx
  apply (h (orderOf x) tx.orderOf_pos).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨hn.conj_mem x hx g.val, by
    rw [conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]⟩

theorem central (π : G →* Q) (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (h : ∀ x ∈ A, ∀ y ∈ π.ker, x * y = y * x) : DirectionCondition π A := by
  intro S hs
  have sub : Subgroup.closure (S : Set G) ≤ π.ker :=
    (Subgroup.closure_le _).mpr fun _ e => hs _ e
  have c (g : Subgroup.closure (S : Set G)) (x : G) (hx : x ∈ A) :
      g.val * x * g.val⁻¹ = x := by
    rw [← h x hx _ (sub g.property),mul_inv_cancel_right]
  constructor
  · intro x hx _
    apply (Set.finite_singleton x).subset
    rintro _ ⟨g,rfl⟩
    exact c g x hx
  · have op (g : Subgroup.closure (S : Set G)) : Abelian.operator A g.val = LinearMap.id := by
      have e : Abelian.act A g.val = Abelian.act A 1 := by
        apply AddEquiv.ext
        intro x
        apply Abelian.val_inj
        rw [Abelian.act_val,Abelian.act_val,c g (Abelian.val A x) x.toMul.property,one_mul,inv_one,mul_one]
      rw [← Abelian.operator_one A]
      unfold Abelian.operator
      rw [e]
    unfold FiniteOperatorSpan Abelian.space
    rw [funext op, Set.range_const]
    infer_instance

/-- Injective lifts keep precisely the number of distinct quotient records. -/
theorem lift_moves {R X : Type} [Group R] [MulAction G X]
    (ρ : G →* R) (hρ : Function.Surjective ρ) (B : Finset R) :
    ∃ T : Finset G, T.image ρ = B ∧ T.card = B.card ∧
      ∀ x : X, (Layer.readings ρ T Set.univ x).card = B.card := by
  choose t ht using hρ
  let T := B.image t
  have hT : T.image ρ = B := by simp [T,image_image,Function.comp_def,ht]
  have eq : T.card = B.card := le_antisymm card_image_le
    (by conv_lhs => rw [← hT]
        exact card_image_le)
  refine ⟨T,hT,eq,fun x => le_antisymm ?_ ?_⟩
  · have incl : Layer.readings ρ T Set.univ x ⊆ T.image (fun g => (ρ g,g • x)) :=
      fun _ hr => mem_image.mpr (Layer.mem_readings.mp hr).1
    exact (card_le_card incl).trans (card_image_le.trans eq.le)
  refine le_trans ?_ (card_image_le (f := Prod.fst) (s := Layer.readings ρ T Set.univ x))
  apply card_le_card
  intro r hr
  exact mem_image.mpr ⟨_,Layer.mem_readings.mpr ⟨⟨_,mem_image_of_mem t hr,rfl⟩,trivial⟩,ht r⟩

variable {X : Type} [MetricSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

theorem lemma4 [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X] [Infinite Q] (π : G →* Q) (hs : Function.Surjective π)
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (ker : A ≤ π.ker) (cond : DirectionCondition π A)
    (horb : ∀ x : X, (MulAction.orbit A x).Infinite)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    (ht : ∃ p, 0 < p ∧ Towers Q p)
    (_no : NoInvariantProbability G X)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V :=
  Paper8.lemma4 π hs A ker cond horb hm ha ht hv hne

theorem proposition6 [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X] (π : G →* Q) (hs : Function.Surjective π)
    (H : Subgroup Q) [Infinite H] {p : ℕ} (hp : 0 < p) (tw : Towers H p)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    [FiniteDimensional ℚ (ℚ ⊗[ℤ] Additive A)] (ker : A ≤ π.ker)
    (tor : TorsionOrbits A) (large : ∀ x : X, (MulAction.orbit A x).Infinite)
    (_no : NoInvariantProbability G X)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V :=
  Paper8.proposition6 π hs H hp tw hm ha A ker tor large hv hne

theorem lemma5 {A ι : Type} [AddCommGroup A] [Fintype ι] [Nonempty ι]
    [FiniteDimensional ℚ (ℚ ⊗[ℤ] A)]
    (α : ι → AddAut A) (ht : Abelian.FiniteTorsionOrbits α) :
    ∃ J : ℕ, 0 < J ∧ ∀ Z : Finset A, ∃ B : Finset A, B.Nonempty ∧ -B = B ∧
      ∀ i, (Z - B + B.image (α i)).card ≤ J * B.card :=
  Paper8.lemma5 α ht

section
theorem proposition2a [Infinite Q] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (π : G →* Q) (hπ : Function.Surjective π) {p : ℕ}
    (hp : 0 < p) (t : Towers Q p) (a : TopologicallyAmenable G X)
    (_no : NoInvariantProbability G X) {O V : Set X} (_ho : IsOpen O)
    (_hne : O.Nonempty) (_hv : IsOpen V) (v : Fin p → G)
    (hv : ∀ i x, x ∈ O → v i • x ∈ V)
    (hd : ∀ i j x y, x ∈ O → y ∈ O → v i • x = v j • y → i = j)
    (E : Finset Q)
    {J : Type} [Fintype J] (P : J → Set X) (_compact : ∀ j, IsCompact (P j))
    (hc : ∀ x, ∃ j, x ∈ P j)
    (_minimal : MulAction.IsMinimal G X)
    (all : ∀ j (u : G), HasLabeledCover π E ((fun x : X => u • x) '' P j) O) :
    Compares G V :=
  Paper8.proposition2a π hπ hp t a v hv hd E P hc all

theorem proposition2b [Infinite Q] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (π : G →* Q) (hπ : Function.Surjective π) {p : ℕ}
    (hp : 0 < p) (t : Towers Q p) (a : TopologicallyAmenable G X)
    (_no : NoInvariantProbability G X) {O V : Set X} (_ho : IsOpen O)
    (_hne : O.Nonempty) (_hv : IsOpen V) (v : Fin p → G)
    (hv : ∀ i x, x ∈ O → v i • x ∈ V)
    (hd : ∀ i j x y, x ∈ O → y ∈ O → v i • x = v j • y → i = j)
    (E : Finset Q)
    (hmin : ∀ (x : X) (W : Set X), IsOpen W → W.Nonempty → ∃ g : G, g • x ∈ W)
    (P : Set X) (_compact : IsCompact P) (hint : (interior P).Nonempty)
    (lift : ∀ h : Fin p → G, ∃ (r : Q) (u : Fin p → G), ∀ i,
      π (u i) = π (h i) * r ∧ HasLabeledCover π E ((fun x : X => u i • x) '' P) O) :
    Compares G V :=
  Paper8.proposition2b π hπ hp t a v hv hd E hmin P hint lift

end
end Paper8.Edition
