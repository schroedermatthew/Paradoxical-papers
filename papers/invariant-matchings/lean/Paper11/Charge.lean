import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Topology.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Abel

/-!
# Paper 11: charges and their integrals (Section 4)

A charge is a finitely additive function on the clopen sets of a space with values in an abelian group. It is given as a function on all sets,
and only its values on clopen sets matter.

The integral of a locally constant function is the finite sum over its level sets. The function and the charge may take their values in
different groups that are paired by a biadditive map `β`.
-/

namespace Paper11

open Set Function

/-- A charge: a finitely additive function on the clopen sets. Its values on other sets have no meaning. -/
structure Charge (X : Type*) [TopologicalSpace X] (A : Type*) [AddCommGroup A] where
  toFun : Set X → A
  union' : ∀ U V, IsClopen U → IsClopen V → Disjoint U V → toFun (U ∪ V) = toFun U + toFun V

namespace Charge

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

instance : CoeFun (Charge X A) fun _ => Set X → A := ⟨toFun⟩

variable (κ κ' : Charge X A) {U V : Set X}

theorem union (hU : IsClopen U) (hV : IsClopen V) (h : Disjoint U V) : κ (U ∪ V) = κ U + κ V := κ.union' U V hU hV h

theorem empty : κ ∅ = 0 := by
  have h := κ.union isClopen_empty isClopen_empty (disjoint_empty ∅)
  rw [union_self] at h
  exact left_eq_add.1 h

theorem inter_add_diff (hU : IsClopen U) (hV : IsClopen V) : κ (U ∩ V) + κ (U \ V) = κ U := by
  rw [← κ.union (hU.inter hV) (hU.diff hV) (disjoint_sdiff_right.mono_left inter_subset_right), inter_union_sdiff]

theorem diff (hU : IsClopen U) (hV : IsClopen V) (h : V ⊆ U) : κ (U \ V) = κ U - κ V := by
  rw [← κ.inter_add_diff hU hV, inter_eq_right.2 h]; abel

theorem compl (hU : IsClopen U) : κ Uᶜ = κ univ - κ U := by
  rw [compl_eq_univ_sdiff, κ.diff isClopen_univ hU (subset_univ U)]

theorem biUnion (s : Finset ι) (P : ι → Set X) (hP : ∀ i ∈ s, IsClopen (P i)) (hd : (s : Set ι).PairwiseDisjoint P) :
    κ (⋃ i ∈ s, P i) = ∑ i ∈ s, κ (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [κ.empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, κ.union (hP a (Finset.mem_insert_self a s)), ih fun i hi => hP i (Finset.mem_insert_of_mem hi)]
    · exact hd.subset (Finset.coe_subset.2 (Finset.subset_insert a s))
    · exact isClopen_biUnion_finset fun i hi => hP i (Finset.mem_insert_of_mem hi)
    · exact disjoint_iUnion₂_right.2 fun i hi => hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) fun h => ha (h ▸ hi)

theorem iUnion [Fintype ι] (P : ι → Set X) (hP : ∀ i, IsClopen (P i)) (hd : Pairwise (Disjoint on P)) : κ (⋃ i, P i) = ∑ i, κ (P i) := by
  rw [← κ.biUnion Finset.univ P (fun i _ => hP i) fun i _ j _ h => hd h]
  simp

/-- The value of a clopen set is the sum over a finite clopen partition. -/
theorem sum_inter [Fintype ι] (P : ι → Set X) (hP : ∀ i, IsClopen (P i)) (hd : Pairwise (Disjoint on P)) (hU : IsClopen U)
    (hc : U ⊆ ⋃ i, P i) : κ U = ∑ i, κ (U ∩ P i) := by
  rw [← κ.iUnion (fun i => U ∩ P i) (fun i => hU.inter (hP i)) fun i j h => (hd h).mono inter_subset_right inter_subset_right, ← inter_iUnion,
    inter_eq_left.2 hc]

instance : Zero (Charge X A) := ⟨⟨fun _ => 0, fun _ _ _ _ _ => (add_zero 0).symm⟩⟩
instance : Add (Charge X A) := ⟨fun κ κ' => ⟨fun U => κ U + κ' U, fun U V hU hV h => by rw [κ.union hU hV h, κ'.union hU hV h]; abel⟩⟩
instance : Neg (Charge X A) := ⟨fun κ => ⟨fun U => -κ U, fun U V hU hV h => by rw [κ.union hU hV h]; abel⟩⟩
instance : Sub (Charge X A) := ⟨fun κ κ' => ⟨fun U => κ U - κ' U, fun U V hU hV h => by rw [κ.union hU hV h, κ'.union hU hV h]; abel⟩⟩

@[simp] theorem zero_apply : (0 : Charge X A) U = 0 := rfl
@[simp] theorem add_apply : (κ + κ') U = κ U + κ' U := rfl
@[simp] theorem neg_apply : (-κ) U = -κ U := rfl
@[simp] theorem sub_apply : (κ - κ') U = κ U - κ' U := rfl

/-- The image of a charge under a homomorphism of the values. -/
def map (φ : A →+ B) (κ : Charge X A) : Charge X B := ⟨fun U => φ (κ U), fun U V hU hV h => by rw [κ.union hU hV h, map_add]⟩

@[simp] theorem map_apply (φ : A →+ B) : κ.map φ U = φ (κ U) := rfl

/-- Two charges together. -/
def pair (κ : Charge X A) (ν : Charge X B) : Charge X (A × B) :=
  ⟨fun U => (κ U, ν U), fun U V hU hV h => by rw [κ.union hU hV h, ν.union hU hV h]; rfl⟩

@[simp] theorem pair_apply (ν : Charge X B) : κ.pair ν U = (κ U, ν U) := rfl

open Classical in
/-- The point mass `a` at `x`. -/
noncomputable def dirac (x : X) (a : A) : Charge X A :=
  ⟨fun U => if x ∈ U then a else 0, fun U V _ _ h => by
    by_cases hU : x ∈ U
    · have hV : x ∉ V := disjoint_left.1 h hU
      simp [hU, hV]
    · by_cases hV : x ∈ V <;> simp [hU, hV]⟩

theorem dirac_of_mem {x : X} (h : x ∈ U) (a : A) : dirac x a U = a := ite_eq_left h
theorem dirac_of_notMem {x : X} (h : x ∉ U) (a : A) : dirac x a U = 0 := ite_eq_right h

/-- The image of a charge under a continuous map. -/
def push {f : X → Y} (hf : Continuous f) (κ : Charge X A) : Charge Y A :=
  ⟨fun U => κ (f ⁻¹' U), fun U V hU hV h => by rw [preimage_union, κ.union (hU.preimage hf) (hV.preimage hf) (h.preimage f)]⟩

@[simp] theorem push_apply {f : X → Y} (hf : Continuous f) (U : Set Y) : κ.push hf U = κ (f ⁻¹' U) := rfl

/-- The restriction of a charge along an injective map that takes clopen sets to clopen sets. -/
def pull {f : X → Y} (hf : Injective f) (hc : ∀ U, IsClopen U → IsClopen (f '' U)) (κ : Charge Y A) : Charge X A :=
  ⟨fun U => κ (f '' U), fun U V hU hV h => by rw [image_union, κ.union (hc U hU) (hc V hV) ((disjoint_image_iff hf).2 h)]⟩

@[simp] theorem pull_apply {f : X → Y} (hf : Injective f) (hc : ∀ U, IsClopen U → IsClopen (f '' U)) (κ : Charge Y A) :
    κ.pull hf hc U = κ (f '' U) := rfl

/-- The integral of a locally constant function: the sum over its level sets. -/
noncomputable def int (β : A →+ B →+ C) (κ : Charge X A) (f : X → B) : C := ∑ᶠ b, β (κ (f ⁻¹' {b})) b

/-- The integral can be computed from any finite clopen partition on whose cells the function is constant. -/
theorem int_eq_sum [Fintype ι] (β : A →+ B →+ C) (f : X → B) (P : ι → Set X) (hP : ∀ i, IsClopen (P i)) (hd : Pairwise (Disjoint on P))
    (hc : ⋃ i, P i = univ) (b : ι → B) (hf : ∀ i, ∀ x ∈ P i, f x = b i) : κ.int β f = ∑ i, β (κ (P i)) (b i) := by
  classical
  have h1 : ∀ c, f ⁻¹' {c} = ⋃ i ∈ Finset.univ.filter fun i => b i = c, P i := fun c => by
    ext x
    simp only [mem_preimage, mem_singleton_iff, Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, exists_prop]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hc ▸ mem_univ x : x ∈ ⋃ i, P i)
      exact ⟨i, by rw [← hf i x hi, hx], hi⟩
    · rintro ⟨i, rfl, hi⟩
      exact hf i x hi
  have h2 : ∀ c, β (κ (f ⁻¹' {c})) c = ∑ i ∈ Finset.univ.filter (fun i => b i = c), β (κ (P i)) (b i) := fun c => by
    rw [h1, κ.biUnion _ _ (fun i _ => hP i) fun i _ j _ h => hd h, map_sum, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  have h3 : support (fun c => β (κ (f ⁻¹' {c})) c) ⊆ Finset.univ.image b := fun c hc => by
    by_contra h
    refine hc ?_
    change β (κ (f ⁻¹' {c})) c = 0
    rw [h2, Finset.sum_eq_zero]
    exact fun i hi => absurd (by rw [Finset.coe_image]; exact ⟨i, by simp, (Finset.mem_filter.1 hi).2⟩) h
  rw [int, finsum_eq_sum_of_support_subset _ h3, Finset.sum_congr rfl fun c _ => h2 c]
  exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem b (Finset.mem_univ i)) _

/-- A finite clopen partition into the level sets of a locally constant function. -/
theorem _root_.IsLocallyConstant.exists_levels [CompactSpace X] {β : Type*} {f : X → β} (hf : IsLocallyConstant f) :
    ∃ (n : ℕ) (P : Fin n → Set X) (b : Fin n → β), (∀ i, IsClopen (P i)) ∧ (∀ i, (P i).Nonempty) ∧ Pairwise (Disjoint on P) ∧
      ⋃ i, P i = univ ∧ (∀ i, ∀ x ∈ P i, f x = b i) ∧ ∀ i, P i = f ⁻¹' {b i} := by
  have h1 := hf.range_finite
  let e := h1.toFinset.equivFin.symm
  refine ⟨_, fun i => f ⁻¹' {(e i).1}, fun i => (e i).1, fun i => hf.isClopen_fiber _, fun i => ?_, fun i j h => ?_, ?_, fun i x hx => hx, fun i => rfl⟩
  · obtain ⟨x, hx⟩ := (h1.mem_toFinset.1 (e i).2)
    exact ⟨x, hx⟩
  · refine disjoint_left.2 fun x hx hx' => h (e.injective (Subtype.ext ?_))
    exact (mem_singleton_iff.1 hx).symm.trans hx'
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨e.symm ⟨f x, h1.mem_toFinset.2 ⟨x, rfl⟩⟩, ?_⟩
    simp

theorem int_add [CompactSpace X] (β : A →+ B →+ C) {f g : X → B} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    κ.int β (f + g) = κ.int β f + κ.int β g := by
  obtain ⟨n, P, b, h1, -, h2, h3, h4, -⟩ := (hf.prodMk hg).exists_levels
  rw [κ.int_eq_sum β (f + g) P h1 h2 h3 (fun i => (b i).1 + (b i).2) fun i x hx => by rw [← h4 i x hx]; rfl,
    κ.int_eq_sum β f P h1 h2 h3 (fun i => (b i).1) fun i x hx => by rw [← h4 i x hx],
    κ.int_eq_sum β g P h1 h2 h3 (fun i => (b i).2) fun i x hx => by rw [← h4 i x hx], ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => map_add _ _ _

theorem int_zero (β : A →+ B →+ C) : κ.int β (0 : X → B) = 0 := by
  rw [κ.int_eq_sum β 0 (fun _ : Unit => univ) (fun _ => isClopen_univ) (fun i j h => absurd rfl h) (iUnion_const _) (fun _ => 0) fun _ _ _ => rfl]
  simp

theorem int_sum [CompactSpace X] (β : A →+ B →+ C) (s : Finset ι) (f : ι → X → B) (hf : ∀ i ∈ s, IsLocallyConstant (f i)) :
    κ.int β (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, κ.int β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact κ.int_zero β
  | insert a s ha ih =>
    have h1 : IsLocallyConstant fun x => ∑ i ∈ s, f i x := by
      have h2 : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp
      rw [h2]
      exact Finset.sum_induction f IsLocallyConstant (fun _ _ h h' => h.add h') (IsLocallyConstant.const 0)
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, ← ih fun i hi => hf i (Finset.mem_insert_of_mem hi), ← κ.int_add β (hf a (Finset.mem_insert_self a s)) h1]
    exact congrArg _ (funext fun x => Finset.sum_insert ha)

open Classical in
/-- The integral of a function that has the value `b` on `U` and vanishes elsewhere. -/
theorem int_indicator (β : A →+ B →+ C) (hU : IsClopen U) (b : B) : κ.int β (fun x => if x ∈ U then b else 0) = β (κ U) b := by
  let P : Bool → Set X := fun i => bif i then U else Uᶜ
  have h1 : ∀ i, IsClopen (P i) := fun i => by cases i; exacts [hU.compl, hU]
  have h2 : Pairwise (Disjoint on P) := fun i j h => by
    cases i <;> cases j
    exacts [absurd rfl h, disjoint_compl_left, disjoint_compl_right, absurd rfl h]
  have h3 : ⋃ i, P i = univ := eq_univ_of_forall fun x => mem_iUnion.2 (by
    by_cases h : x ∈ U
    exacts [⟨true, h⟩, ⟨false, h⟩])
  rw [κ.int_eq_sum β _ P h1 h2 h3 (fun i => bif i then b else 0) fun i x hx => by
    cases i
    exacts [ite_eq_right hx, ite_eq_left hx]]
  simp [P]

theorem int_congr (β : A →+ B →+ C) {f : X → B} (hf : IsLocallyConstant f) (h : ∀ U, IsClopen U → κ U = κ' U) : κ.int β f = κ'.int β f :=
  finsum_congr fun b => by rw [show κ (f ⁻¹' {b}) = κ' (f ⁻¹' {b}) from h _ (hf.isClopen_fiber b)]

/-- The integral of a function of `g x` is the integral against the image of the charge under `g`. -/
theorem int_push (β : A →+ B →+ C) {g : X → Y} (hg : Continuous g) (f : Y → B) : (κ.push hg).int β f = κ.int β (f ∘ g) := rfl

theorem int_charge_add [CompactSpace X] (β : A →+ B →+ C) {f : X → B} (hf : IsLocallyConstant f) :
    (κ + κ').int β f = κ.int β f + κ'.int β f := by
  obtain ⟨n, P, b, h1, -, h2, h3, h4, -⟩ := hf.exists_levels
  rw [int_eq_sum _ β f P h1 h2 h3 b h4, int_eq_sum _ β f P h1 h2 h3 b h4, int_eq_sum _ β f P h1 h2 h3 b h4, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [add_apply, map_add]; rfl

end Charge

end Paper11
