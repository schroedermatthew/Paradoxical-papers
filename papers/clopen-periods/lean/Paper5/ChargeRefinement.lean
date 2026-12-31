import Paper5.ChargeBoxes

/-!
# Additivity of box weights on a finite refinement (§4.1, Lemma 3)

For one row use only the coordinates of the finitely many boxes in it.
In each coordinate sum the indicators against that factor's charge.
An unrestricted side contributes one. This proves refinement independence
before any values on general clopens of the product have been chosen.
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

def line (i : T) (f : Test X R) (x : ∀ i, X i) : LocallyConstant (X i) R :=
  f.comap ⟨fun y => update x i y, continuous_const.update i continuous_id⟩

def average (i : T) : Test X R →+ Test X R where
  toFun f := (slices (f.comap ⟨_, continuous_update i⟩)).map (μ i).integral
  map_zero' := by ext x; exact map_zero (μ i).integral
  map_add' f g := by ext x; exact map_add (μ i).integral (line i f x) (line i g x)

theorem average_apply (i : T) (f : Test X R) (x : ∀ i, X i) :
    average μ i f x = (μ i).integral (line i f x) := rfl

def testOf (f : C((∀ i, X i), ℤ)) : Test X R :=
  (ClopenCharge.asLocal f).map (Int.cast : ℤ → R)

open TopologicalSpace ClopenCharge

/-- The one-dimensional factor in the box formula. -/
theorem integral_side (i : T) (U : Clopens (X i))
    (f : LocallyConstant (X i) R) (h : ∀ x, f x = (charFn U x : R)) :
    (μ i).integral f = (μ i).toClopen.val U := by
  let ν := (μ i).toClopen
  change ν.weighted f Charge.leftMul = ν.val U
  rw [ν.refine_weighted _ (asLocal (charFn U)) (Int.cast : ℤ → R) h,
    ← ν.charFn_integral U, ν.formula]
  exact Finset.sum_congr rfl fun a _ => (zsmul_eq_mul _ _).symm

omit [∀ i, CompactSpace (X i)] in
theorem side_mem (s : Finset T) (U : ∀ i, Clopens (X i)) {i : T}
    (hi : i ∉ s) (x : ∀ i, X i) (y : X i) :
    update x i y ∈ (Box.mk (insert i s) U).region ↔
      y ∈ U i ∧ x ∈ (Box.mk s U).region := by
  rw [Box.mem, Box.mem]
  simp only [Finset.forall_mem_insert, update_self]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
  rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]

theorem average_box (s : Finset T) (U : ∀ i, Clopens (X i)) {i : T}
    (hi : i ∉ s) (c : R) :
    average μ i (c • testOf (charFn (Box.mk (insert i s) U).region)) =
      (c * (μ i).toClopen.val (U i)) • testOf (charFn (Box.mk s U).region) := by
  ext x
  rw [average_apply]
  let F : LocallyConstant (X i) R :=
    line i (testOf (charFn (Box.mk (insert i s) U).region)) x
  change (μ i).integral (c • F) =
    c * (μ i).toClopen.val (U i) * (charFn (Box.mk s U).region x : R)
  rw [(μ i).integral_smul, charFn_apply]
  by_cases hx : x ∈ (Box.mk s U).region
  · rw [ite_eq_left hx, Int.cast_one, mul_one, integral_side μ i (U i) F]
    intro y
    change (charFn _ (update x i y) : R) = _
    rw [charFn_apply, charFn_apply, side_mem s U hi, and_iff_left hx]
  · have he : F = 0 := by
      ext y
      change (charFn (Box.mk (insert i s) U).region (update x i y) : R) = 0
      rw [charFn_apply, side_mem s U hi, ite_eq_right (fun h => hx h.2), Int.cast_zero]
    rw [ite_eq_right hx, Int.cast_zero, mul_zero, he, map_zero, mul_zero]

def indicators : C((∀ i, X i), ℤ) →+ Test X R where
  toFun := testOf
  map_zero' := by ext x; exact Int.cast_zero
  map_add' f p := by ext x; exact Int.cast_add (f x) (p x)

/-- Finite distributivity on a common set of coordinates. The map is
chosen for this finite grid only. No comparison between orders is needed. -/
theorem sum_sides (s : Finset T) :
    ∃ F : Test X R →+ Test X R, ∀ b : Box X, b.support ⊆ s → ∀ c : R,
      F (c • testOf (charFn b.region)) = LocallyConstant.const _ (c * b.weight μ) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨AddMonoidHom.id _, ?_⟩
    rintro ⟨t,U⟩ ht c
    obtain rfl : t = ∅ := Finset.subset_empty.mp ht
    ext x
    change c * (charFn (Box.mk ∅ U).region x : R) = c * _
    simp [charFn_apply, Box.mem, Box.weight]
  | @insert i s hi ih =>
    obtain ⟨F,hF⟩ := ih
    refine ⟨F.comp (average μ i), ?_⟩
    rintro ⟨t,U⟩ ht c
    rw [AddMonoidHom.comp_apply]
    change t ⊆ insert i s at ht
    by_cases hit : i ∈ t
    · have sub : t.erase i ⊆ s := fun j hj =>
        (Finset.mem_insert.mp (ht (Finset.mem_of_mem_erase hj))).resolve_left (Finset.mem_erase.mp hj).1
      have ni := Finset.notMem_erase i t
      have e := average_box μ (t.erase i) U ni c
      rw [Finset.insert_erase hit] at e
      rw [e,hF _ sub]
      simp only [Box.weight, mul_assoc, Finset.mul_prod_erase t (fun j => (μ j).toClopen.val (U j)) hit]
    · have sub : t ⊆ s := fun j hj =>
        (Finset.mem_insert.mp (ht hj)).resolve_left (by rintro rfl; contradiction)
      have e := average_box μ t (Function.update U i ⊤) hit c
      have left : (Box.mk (insert i t) (update U i ⊤)).region = (Box.mk t U).region := by
        apply SetLike.ext
        intro x
        rw [Box.mem, Box.mem, Finset.forall_mem_insert]
        change (x i ∈ update U i ⊤ i ∧ ∀ j ∈ t, x j ∈ update U i ⊤ j) ↔ ∀ j ∈ t, x j ∈ U j
        rw [update_self]
        rw [and_iff_right (show x i ∈ (⊤ : Clopens (X i)) from trivial)]
        refine forall_congr' fun j => forall_congr' fun hj => ?_
        rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      have right : (Box.mk t (update U i ⊤)).region = (Box.mk t U).region := by
        apply SetLike.ext
        intro x
        rw [Box.mem, Box.mem]
        refine forall_congr' fun j => forall_congr' fun hj => ?_
        change x j ∈ update U i ⊤ j ↔ x j ∈ U j
        rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      rw [left,right,update_self,(μ i).toClopen.unit,mul_one] at e
      rw [e,hF _ sub]

variable [∀ i, Nonempty (X i)] {ι κ : Type*} {B : ι → Box X} {C : κ → Box X}
    {W : Clopens (∀ i, X i)}

/-- Summing the partition identity over the sides of a single box. -/
theorem Box.refine [Fintype ι] (b : Box X) (p : Partitions b.region B) :
    b.weight μ = ∑ a, (B a).weight μ := by
  obtain ⟨F,hF⟩ := sum_sides μ (b.support ∪ Finset.univ.biUnion fun a => (B a).support)
  let x : ∀ i, X i := fun _ => Classical.arbitrary _
  let φ := F.comp (indicators (X := X) (R := R))
  have ev (d : Box X) (hd : d.support ⊆ b.support ∪ Finset.univ.biUnion fun a => (B a).support) :
      φ (charFn d.region) = LocallyConstant.const _ (d.weight μ) := by
    have e := hF d hd 1
    rw [one_smul,one_mul] at e
    exact e
  have eq := congrArg φ p.sum_char
  rw [map_sum, ev b Finset.subset_union_left] at eq
  have h := LocallyConstant.congr_fun eq x
  rw [sum_apply] at h
  refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [ev _ (fun i hi => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hi⟩))]
  rfl

/-- Additivity in each row of a grid refinement. -/
theorem Partitions.row [Fintype κ] (p : Partitions W B) (q : Partitions W C) (a : ι) :
    (B a).weight μ = ∑ b, ((B a).inter (C b)).weight μ := by
  have t : Partitions (B a).region (fun b => (B a).inter (C b)) := by
    constructor
    · intro x
      constructor
      · intro hx
        obtain ⟨b,hb⟩ := (q.cover x).mp ((p.cover x).mpr ⟨a,hx⟩)
        exact ⟨b, (Box.mem_inter _ _ _).mpr ⟨hx,hb⟩⟩
      · rintro ⟨b,hb⟩
        exact ((Box.mem_inter _ _ _).mp hb).1
    · intro x b c hb hc
      exact q.unique _ b c ((Box.mem_inter _ _ _).mp hb).2 ((Box.mem_inter _ _ _).mp hc).2
  exact Box.refine μ _ t

/-- Dividing any side into more cells or adjoining further coordinates leaves
the sum unchanged. Count the common refinement first by rows, then by columns. -/
theorem Partitions.independent [Fintype ι] [Fintype κ] (p : Partitions W B)
    (q : Partitions W C) : ∑ a, (B a).weight μ = ∑ b, (C b).weight μ := by
  calc
    _ = ∑ a, ∑ b, ((B a).inter (C b)).weight μ :=
      Finset.sum_congr rfl fun a _ => p.row μ q a
    _ = ∑ b, ∑ a, ((B a).inter (C b)).weight μ := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [q.row μ p b]
      refine Finset.sum_congr rfl fun a _ => ?_
      have e : (C b).inter (B a) = (B a).inter (C b) := by
        simp only [Box.inter, Finset.union_comm (C b).support (B a).support]
        congr 1
        funext i
        exact inf_comm _ _
      rw [e]

/-- Take one finite disjoint partition to define the clopen value. -/
def gridValue (W : Clopens (∀ i, X i)) : R :=
  let P := (partition_exists W).choose_spec
  let _ := P.choose
  ∑ a, (P.choose_spec.choose a).weight μ

/-- All partitions give the chosen value, by the common refinement. -/
theorem grid_sum [Fintype ι] (p : Partitions W B) :
    gridValue μ W = ∑ a, (B a).weight μ := by
  let P := (partition_exists W).choose_spec
  let _ := P.choose
  exact P.choose_spec.choose_spec.independent μ p

theorem grid_box (b : Box X) : gridValue μ b.region = b.weight μ := by
  have p : Partitions b.region (fun _ : Unit => b) :=
    ⟨fun x => ⟨fun h => ⟨(),h⟩,fun ⟨_,h⟩ => h⟩, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  simpa using grid_sum μ p

theorem grid_add (U V : Clopens (∀ i, X i)) (hd : Disjoint U V) :
    gridValue μ (U ⊔ V) = gridValue μ U + gridValue μ V := by
  obtain ⟨ι,_,P,p⟩ := partition_exists U
  obtain ⟨κ,_,Q,q⟩ := partition_exists V
  have dis (x) (a : ι) (b : κ) (ha : x ∈ (P a).region) (hb : x ∈ (Q b).region) : False :=
    Set.disjoint_left.mp (Clopens.coe_disjoint.mpr hd)
      ((p.cover x).mpr ⟨a,ha⟩) ((q.cover x).mpr ⟨b,hb⟩)
  have union : Partitions (U ⊔ V) (Sum.elim P Q) := by
    constructor
    · intro x
      change x ∈ U ∨ x ∈ V ↔ _
      rw [p.cover,q.cover]
      constructor
      · rintro (⟨a,ha⟩|⟨b,hb⟩)
        · exact ⟨.inl a,ha⟩
        · exact ⟨.inr b,hb⟩
      · rintro ⟨a|b,h⟩
        · exact Or.inl ⟨a,h⟩
        · exact Or.inr ⟨b,h⟩
    · rintro x (a|b) (c|d) hx hy
      · exact congrArg Sum.inl (p.unique x _ _ hx hy)
      · exact (dis x a d hx hy).elim
      · exact (dis x c b hy hx).elim
      · exact congrArg Sum.inr (q.unique x _ _ hx hy)
  rw [grid_sum μ union, grid_sum μ p, grid_sum μ q, Fintype.sum_sum_type]
  rfl

/-- A homeomorphism whose inverse images of boxes are boxes with the same
value preserves the charge. Apply this to the inverse for the image version. -/
theorem invariant (e : (∀ i, X i) ≃ₜ (∀ i, X i))
    (he : ∀ b : Box X, ∃ c : Box X, inverseImage e b.region = c.region ∧
      c.weight μ = b.weight μ) (W : Clopens (∀ i, X i)) :
    gridValue μ (inverseImage e W) = gridValue μ W := by
  obtain ⟨A, _, D, hd⟩ := partition_exists W
  choose F eq val using fun a => he (D a)
  have pre (x : ∀ i, X i) (a : A) : x ∈ (F a).region ↔ e x ∈ (D a).region := by
    rw [← eq a]; rfl
  have p : Partitions (inverseImage e W) F := by
    constructor
    · intro x
      exact (hd.cover (e x)).trans (exists_congr fun a => (pre _ _).symm)
    · intro x a b ha hb
      exact hd.unique _ _ _ ((pre x a).mp ha) ((pre x b).mp hb)
  rw [grid_sum μ p, grid_sum μ hd]
  exact Finset.sum_congr rfl fun i _ => val i

end ProductCharge
end Paper5
