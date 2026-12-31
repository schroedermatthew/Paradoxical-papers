import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Paper5.CoindCharge
import Paper1.Cantor

/-!
# A free Cantor action with a charge (Lemma 4)

Each nonidentity element is moved on a finite space for its own cyclic
subgroup. Coinduction and a product give a single free action.
-/

noncomputable section

namespace Paper5
open TopologicalSpace Subgroup

universe u
variable {Γ : Type u} [Group Γ] {R : Type*} [CommRing R]

def finiteCharge {V : Type*} [TopologicalSpace V] [Fintype V] [MulAction Γ V]
    [ContinuousConstSMul Γ V] (w : V → R) (hs : ∑ v, w v = 1)
    (hw : ∀ (g : Γ) (v : V), w (g • v) = w v) : Charge Γ V R where
  val := {
    toFun := fun f => ∑ v, f v • w v
    map_zero' := by simp
    map_add' := by intro f h; simp [add_smul, Finset.sum_add_distrib] }
  unit := by simpa using hs
  inv g f := by
    apply Fintype.sum_equiv (MulAction.toPerm g)
    intro v
    change f (g • v) • w v = f (g • v) • w (g • v)
    rw [hw]

/-- A finite alphabet on which a chosen generator moves every point. -/
structure Moving {G : Type*} [Group G] (g : G) (R : Type*) [CommRing R] where
  V : Type
  [finite : Finite V]
  [two : Nontrivial V]
  [topology : TopologicalSpace V]
  [discrete : DiscreteTopology V]
  [action : MulAction G V]
  [continuous : ContinuousConstSMul G V]
  moves : ∀ v : V, g • v ≠ v
  charge : Charge G V R

attribute [instance] Moving.finite Moving.two Moving.topology Moving.discrete Moving.action
  Moving.continuous

namespace Moving

/-- Left multiplication on the group itself, renumbered in a finite type
to keep the alphabet in the lowest universe. Each point has weight 1/|Γ|. -/
def regularModel (g : Γ) (hg : g ≠ 1) [Finite Γ] (hu : IsUnit (Nat.card Γ : R)) :
    Moving g R := by
  classical
  let := Fintype.ofFinite Γ
  let V := Fin (Fintype.card Γ)
  let e : V ≃ Γ := (Fintype.equivFin Γ).symm
  let : MulAction Γ V := e.mulAction Γ
  let : Nontrivial V := ⟨e.symm g, e.symm 1, e.symm.injective.ne hg⟩
  have hmv (v : V) : g • v ≠ v := by
    intro h
    change e.symm (g * e v) = v at h
    have hh := e.symm_apply_eq.mp h
    exact hg (mul_right_cancel (hh.trans (one_mul (e v)).symm))
  let r := Classical.choose hu.exists_right_inv
  have hr : (Nat.card Γ : R) * r = 1 := Classical.choose_spec hu.exists_right_inv
  have hs : ∑ _ : V, r = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr e, nsmul_eq_mul]
    simpa [Nat.card_eq_fintype_card] using hr
  let _ : ContinuousConstSMul Γ V := ⟨fun _ => continuous_of_discreteTopology⟩
  exact ⟨V, hmv, finiteCharge (Γ := Γ) (fun _ => r) hs (fun _ _ => rfl)⟩

theorem regular (g : Γ) (hg : g ≠ 1) [Finite Γ] (hu : IsUnit (Nat.card Γ : R)) :
    Nonempty (Moving g R) := ⟨regularModel g hg hu⟩

abbrev Five := ZMod 2 ⊕ ZMod 3

def rotate (k : ℤ) : Five → Five
  | .inl x => .inl ((k : ZMod 2) + x)
  | .inr x => .inr ((k : ZMod 3) + x)

def weight : Five → R
  | .inl _ => -1
  | .inr _ => 1

/-- Lemma 4's disjoint two-cycle and three-cycle with signed weights. -/
def fiveModel (g : Γ) [Infinite Γ] (hg : zpowers g = ⊤) : Moving g R := by
  let n : Γ → ℤ := fun a => ((intEquivOfZPowersEqTop g hg).symm a).toAdd
  have hn : n g = 1 := by simp [n]
  have h1 : n 1 = 0 := by simp [n]
  have hm (a b : Γ) : n (a * b) = n a + n b := by simp [n]
  let : MulAction Γ Five := {
    smul a := rotate (n a)
    one_smul := by
      intro x
      change rotate (n 1) x = x
      cases x <;> simp [rotate, h1]
    mul_smul := by
      intro a b x
      change rotate (n (a * b)) x = rotate (n a) (rotate (n b) x)
      cases x <;> simp [rotate, hm, add_assoc] }
  have hmv : ∀ v : Five, g • v ≠ v := by
    intro v
    change rotate (n g) v ≠ v
    cases v <;> simp [hn, rotate]
  have hs : ∑ v : Five, (weight v : R) = 1 := by
    rw [Fintype.sum_sum_type]
    simp [weight, ZMod.card]
    ring
  have hw : ∀ (a : Γ) v, (weight (a • v) : R) = weight v := by
    rintro a (_ | _) <;> rfl
  let _ : TopologicalSpace Five := ⊥
  let _ : DiscreteTopology Five := ⟨rfl⟩
  let _ : ContinuousConstSMul Γ Five := ⟨fun _ => continuous_of_discreteTopology⟩
  exact ⟨Five, hmv, finiteCharge weight hs hw⟩

theorem five (g : Γ) [Infinite Γ] (hg : zpowers g = ⊤) : Nonempty (Moving g R) :=
  ⟨fiveModel g hg⟩

def generator (g : Γ) : zpowers g := ⟨g, mem_zpowers g⟩

/-- The literal five-point action of the infinite cyclic subgroup. -/
def infiniteModel (g : Γ) (h : ¬IsOfFinOrder g) : Moving (generator g) R := by
  let := infinite_zpowers.mpr h
  apply fiveModel
  apply top_unique
  intro a _
  obtain ⟨n, hn⟩ := a.property
  exact ⟨n, Subtype.ext hn⟩

/-- Keep the specified alphabet and action in both cases of Lemma 4. -/
def model (g : Γ) (hg : g ≠ 1)
    (hu : IsOfFinOrder g → IsUnit (orderOf g : R)) : Moving (generator g) R := by
  classical
  by_cases h : IsOfFinOrder g
  · let := h.finite_zpowers
    apply regularModel _ (fun he => hg (congrArg Subtype.val he))
    rw [Nat.card_zpowers]
    exact hu h
  · exact infiniteModel g h

theorem exists_moving (g : Γ) (hg : g ≠ 1)
    (hu : IsOfFinOrder g → IsUnit (orderOf g : R)) : Nonempty (Moving (generator g) R) :=
  ⟨model g hg hu⟩

end Moving

def OrdersInvertible (Γ : Type*) [Group Γ] (R : Type*) [CommRing R] : Prop :=
  ∀ g : Γ, IsOfFinOrder g → IsUnit (orderOf g : R)

def HasFreeCharge (Γ : Type u) [Group Γ] (R : Type*) [CommRing R] : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X) (_ : Paper1.IsCantor X)
    (_ : MulAction Γ X) (_ : ContinuousConstSMul Γ X),
    (∀ (g : Γ) (x : X), g • x = x → g = 1) ∧ Nonempty (Charge Γ X R)


theorem cantor_product {ι : Type*} [Countable ι] [Infinite ι]
    (V : ι → Type*) [∀ i, Nontrivial (V i)] [∀ i, TopologicalSpace (V i)]
    [∀ i, CompactSpace (V i)] [∀ i, MetrizableSpace (V i)]
    [∀ i, TotallyDisconnectedSpace (V i)] : Paper1.IsCantor (∀ i, V i) where
  nonempty := inferInstance
  compact := inferInstance
  metrizable := inferInstance
  zeroDimensional := inferInstance
  not_isOpen_singleton x hx := by
    classical
    obtain ⟨I, U, hU, hs⟩ := isOpen_pi_iff.mp hx x rfl
    obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset I
    obtain ⟨v, hv⟩ := exists_ne (x i)
    have h : Function.update x i v = x := by
      apply Set.mem_singleton_iff.mp
      refine hs fun j hj => ?_
      rw [Function.update_of_ne (by rintro rfl; exact hi hj)]
      exact (hU j hj).2
    exact hv (by simpa using congrFun h i)

/-- Lemma 4. -/
theorem lemma4 [Countable Γ] [Infinite Γ] (hu : OrdersInvertible Γ R) :
    HasFreeCharge Γ R := by
  let I := {g : Γ // g ≠ 1}
  let _ : Infinite I :=
    Set.infinite_coe_iff.mpr (Set.finite_singleton (1 : Γ)).infinite_compl
  let M := fun i : I => Moving.model i.val i.property (hu i.val)
  let Z := fun i : I => Coind (zpowers i.val) (M i).V
  have hc : Paper1.IsCantor (∀ i, Z i) := cantor_product Z
  let hμ (i : I) : Charge Γ (Z i) R := Coind.chargeValue (M i).charge
  refine ⟨∀ i, Z i, inferInstance, hc, inferInstance, inferInstance, ?_,
    ⟨Charge.productValue hμ⟩⟩
  intro g x hx
  by_contra hg
  let i : I := ⟨g, hg⟩
  have h : g • x i = x i := congrFun hx i
  exact (M i).moves (Coind.eval (x i))
    ((Coind.eval_smul (Moving.generator g) (x i)).symm.trans (congrArg Coind.eval h))

theorem rational_free_charge (Γ : Type u) [Group Γ] [Countable Γ] [Infinite Γ] :
    HasFreeCharge Γ ℚ := by
  apply lemma4
  intro g hg
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (orderOf_pos_iff.mpr hg).ne')

end Paper5

