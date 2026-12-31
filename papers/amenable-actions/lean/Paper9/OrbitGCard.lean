import Paper9.OrbitGPull
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Proposition 31. The integer form of the estimates from
(21) to (23) avoids any rounding. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.OrbitG
variable {G X : Type} [Group G] [MulAction G X]

def bad (S : Set X) (g : G) := {z | z ∈ S ∧ g • z ∉ S}

def Uniform (R : X → X → Prop) (I : Finset G) (n : ℕ) := ∀ x, ∀ g ∈ I,
  n * (bad {y | R x y} g).ncard ≤ {y | R x y}.ncard

def rate (n j : ℕ) := n * (j*j+j+1) + j

theorem rate_pos {n j : ℕ} (h : 0 < n) : 0 < rate n j :=
  Nat.add_pos_left (Nat.mul_pos h (Nat.succ_pos _)) _

theorem numbers {j n w a b m z : ℕ} (hn : 0 < n) (h : m = rate n j)
    (hw : m * w ≤ j * a) (hb : a ≤ b + w)
    (hz : ∃ t, m * t ≤ a ∧ z ≤ j * w + t + w) :
    n * z ≤ b := by
  obtain ⟨t,ht,hz⟩ := hz
  have hm : 0 < m := h.symm ▸ rate_pos hn
  apply Nat.le_of_mul_le_mul_left _ hm
  apply Nat.le_of_add_le_add_right (b := m*w)
  calc
    m * (n*z) + m*w ≤ m * (n*(j*w+t+w)) + m*w :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hz)) _
    _ = n * (j*(m*w)+m*t+m*w)+m*w := by ring
    _ ≤ n * (j*(j*a)+a+j*a)+j*a :=
      Nat.add_le_add (Nat.mul_le_mul_left n (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left j hw) ht) hw)) hw
    _ = m*a := by rw [h,rate]; ring
    _ ≤ m * (b+w) := Nat.mul_le_mul_left m hb
    _ = m*b + m*w := Nat.mul_add _ _ _

theorem compare {S V : Set X} {I J : Finset G} {n : ℕ} (hn : 0 < n)
    (fs : S.Finite) (fv : V.Finite)
    (left : ∀ y ∈ S, y ∉ V → ∃ j ∈ J, j • y ∉ S)
    (right : ∀ y ∈ V, y ∉ S → ∃ j ∈ J, ∃ z ∈ S, j • z = y)
    (small : ∀ g ∈ (↑I : Set G) ∪ (↑J : Set G),
      rate n J.card * (bad S g).ncard ≤ S.ncard) (g) (hg : g ∈ I) :
    n * (bad V g).ncard ≤ V.ncard := by
  let W := ⋃ j ∈ J, bad S j
  let m := rate n J.card
  have fw : W.Finite := fs.subset fun y h => by
    obtain ⟨_,_,hy⟩ := mem_iUnion₂.mp h; exact hy.1
  have hw : m * W.ncard ≤ J.card * S.ncard := by
    calc
      _ ≤ m * ∑ j ∈ J, (bad S j).ncard :=
        Nat.mul_le_mul_left m (J.set_ncard_biUnion_le (bad S))
      _ = ∑ j ∈ J, m * (bad S j).ncard := Finset.mul_sum _ _ _
      _ ≤ ∑ _j ∈ J, S.ncard := Finset.sum_le_sum (fun j h => small j (.inr h))
      _ = _ := by simp
  have miss (z) (hz : z ∈ S) (hn : z ∉ V) : z ∈ W := by
    obtain ⟨j,hj,h⟩ := left z hz hn
    exact mem_iUnion₂.mpr ⟨j,hj,hz,h⟩
  have hb : S.ncard ≤ V.ncard + W.ncard := by
    have sub : S ⊆ V ∪ W := fun z h => or_iff_not_imp_left.mpr (miss z h)
    exact (ncard_le_ncard sub (fv.union fw)).trans (ncard_union_le _ _)
  refine numbers hn rfl hw hb ⟨_,small g (.inl hg),?_⟩
  let Z := image2 (fun j : G => fun z : X => j • z) (J : Set G) W
  let f : X → X := fun x => g • x
  have fZ : Z.Finite := J.finite_toSet.image2 _ fw
  have fB : (bad S g).Finite := fs.subset fun _ h => h.1
  have inj : Function.Injective f := MulAction.injective g
  have sub : bad V g ⊆ Z ∪ bad S g ∪ f ⁻¹' W := by
    rintro y ⟨hy,ht⟩
    by_cases yS : y ∈ S
    · by_cases gy : g • y ∈ S
      · exact .inr (miss _ gy ht)
      exact .inl (.inr ⟨yS,gy⟩)
    obtain ⟨j,hj,z,hz,e⟩ := right _ hy yS
    exact .inl (.inl ⟨j,hj,z,mem_iUnion₂.mpr ⟨j,hj,hz,by rwa [e]⟩,e⟩)
  have eq : (f ⁻¹' W).ncard = W.ncard :=
    ncard_preimage_of_injective_subset_range inj fun y _ =>
      ⟨g⁻¹ • y,smul_inv_smul _ _⟩
  have le : Z.ncard ≤ J.card * W.ncard := by
    simpa only [ncard_coe_finset] using
      (ncard_image2_le (f := fun j : G => fun z : X => j • z) J.finite_toSet fw)
  exact (ncard_le_ncard sub ((fZ.union fB).union (fw.preimage inj.injOn))).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add
      ((ncard_union_le _ _).trans (Nat.add_le_add_right le _)) eq.le))

end Paper9.OrbitG
