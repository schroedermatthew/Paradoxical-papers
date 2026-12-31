import Paper9.BitExampleGroup
import Paper9.DimFinish

/-! §11, Question 2. In the binary lamplighter group the shifts of
a lamp interval add just two strips of bounded width. This gives
the first packing estimate in the proof of Theorem 22. -/
open Set Paper8
open scoped Pointwise Classical
noncomputable section
namespace Paper9.LampInterval
open Bits Dim
abbrev L := W Z
abbrev K := Multiplicative (ZMod 2)
abbrev pr : L →* Z := SemidirectProduct.rightHom
abbrev N := pr.ker

def inside (r : ℕ) (u : L) : Prop :=
  ∀ i : Z, r < i.toAdd.natAbs → u.left.val i = 1

lemma radius (S : Finset L) : ∃ r : ℕ, ∀ u ∈ S, inside r u := by
  have fin : (⋃ u ∈ (↑S : Set L), Function.mulSupport u.left.val).Finite :=
    S.finite_toSet.biUnion (fun u _ => u.left.property)
  obtain ⟨r,h⟩ := (fin.image fun i => i.toAdd.natAbs).bddAbove
  refine ⟨r,fun u hu i hi => ?_⟩
  by_contra he
  exact hi.not_ge (h (mem_image_of_mem _
    (mem_iUnion₂.mpr ⟨u,hu,(show i ∈ Function.mulSupport u.left.val from he)⟩)))

abbrev strip (r : ℕ) := Set.Icc (-(r : ℤ)) (r : ℤ)
instance (r : ℕ) : Fintype (strip r) := (Set.finite_Icc _ _).fintype

def window (r : ℕ) := {u : L | u.right = 1 ∧ inside r u}

lemma finite_window (r : ℕ) : (window r).Finite := by
  let a (u : ↥(window r)) (i : strip r) := u.val.left.val (Multiplicative.ofAdd i.val)
  have inj : Function.Injective a := by
    intro u v e
    apply Subtype.ext
    apply SemidirectProduct.ext _ (u.property.1.trans v.property.1.symm)
    apply Subtype.ext
    funext i
    by_cases h : r < i.toAdd.natAbs
    · exact (u.property.2 i h).trans (v.property.2 i h).symm
    exact congrFun e ⟨i.toAdd,by change -(r : ℤ) ≤ i.toAdd ∧ i.toAdd ≤ (r : ℤ); omega⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective a inj)

def box (r : ℕ) := (finite_window r).toFinset

lemma mem_box (r : ℕ) (u : L) : u ∈ box r ↔ u.right = 1 ∧ inside r u :=
  (finite_window r).mem_toFinset

lemma prod_at (x y : L) (i : Z) :
    (x*y).left.val i = x.left.val i * y.left.val (x.right⁻¹*i) := rfl

lemma inv_at (x : L) (i : Z) : (x⁻¹).left.val i = (x.left.val (x.right*i))⁻¹ := by
  change (x.left.val ((x.right⁻¹)⁻¹*i))⁻¹ = _
  rw [inv_inv]

lemma inv_box {r : ℕ} {x : L} (h : x ∈ box r) : x⁻¹ ∈ box r := by
  obtain ⟨e,l⟩ := (mem_box _ _).mp h
  refine (mem_box _ _).mpr ⟨by simp [e],fun i hi => ?_⟩
  rw [inv_at,e,one_mul,l i hi, inv_one]

lemma cancel {u v : L} {r : ℕ} (e : u.right = v.right)
    (h : ∀ i : Z, r < i.toAdd.natAbs → u.left.val i = v.left.val i) :
    u*v⁻¹ ∈ box r := by
  refine (mem_box _ _).mpr ⟨by simp [e],fun i hi => ?_⟩
  rw [prod_at,inv_at,e,mul_inv_cancel_left,h i hi,mul_inv_cancel]

end Paper9.LampInterval
