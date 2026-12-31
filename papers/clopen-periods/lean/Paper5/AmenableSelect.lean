import Paper5.AmenablePacking
import Paper5.AmenableWeights

/-!
# A clopen selection for the packing

At an anchor z, the finite slice consists of copies indexed by t in a
finite subset T of the group and evaluated at t • z. We test equality
of labels in the group itself. This makes the table locally constant
even at points where stabilizers change. Adjacent ports use the same
table when the anchors agree, which is why the probability estimates
apply without any hypothesis on stabilizers.
-/

noncomputable section
namespace Paper5.Amenable.Triple

open Classical Finset Filter Topology TopologicalSpace Arrows

variable {Γ X I L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] [CompactSpace X]
  [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  (p : Triple Γ X I L) (T : Finset Γ)

abbrev Slice (I : Type) (T : Finset Γ) := I × T

def atAnchor (z : X) (v : Slice I T) : I × X := (v.1,v.2.val • z)

def table (z : X) : Table (Slice I T) := fun v i w j =>
  paired (label p (atAnchor T z v) i) (label p (atAnchor T z w) j) (w.2.val * v.2.val⁻¹)

omit [CompactSpace X] in
theorem lcTable : IsLocallyConstant (table p T) := by
  have cont (v : Slice I T) : Continuous (fun z : X => atAnchor T z v) :=
    continuous_const.prodMk (continuous_const_smul _)
  exact locallyConstant_pi fun v => locallyConstant_pi fun i => locallyConstant_pi fun w =>
    locallyConstant_pi fun j => ((locally p i).comp_continuous (cont v)).comp₂
      ((locally p j).comp_continuous (cont w)) fun l r => paired l r (w.2.val * v.2.val⁻¹)

omit [CompactSpace X] [TopologicalSpace I] [DiscreteTopology I] [Fintype I]
    [ContinuousConstSMul Γ X] in
theorem symm_table (z : X) (v i w j) (h : table p T z v i w j) : table p T z w j v i := by
  refine ⟨h.1.symm, Ne.symm h.2.1, ?_⟩
  simpa using congrArg Inv.inv h.2.2

theorem projection (z : X) (v i w j) (h : table p T z v i w j) :
    (graph p).link (atAnchor T z v) i (atAnchor T z w) j := by
  apply linked p h
  simp [atAnchor,mul_smul]

def put (v : I × X) (s : Γ) : Option Port :=
  if h : s ∈ T then policy (table p T (s⁻¹ • v.2)) (v.1,⟨s,h⟩) else none

omit [CompactSpace X] in
theorem lcPut (s : Γ) : IsLocallyConstant (fun v => put p T v s) := by
  by_cases hs : s ∈ T
  · simp only [put,dite_eq_left hs]
    have a : IsLocallyConstant (Prod.fst : I × X → I) :=
      (IsLocallyConstant.iff_continuous _).mpr continuous_fst
    exact a.comp₂ ((lcTable p T).comp_continuous ((continuous_const_smul s⁻¹).comp continuous_snd))
      fun d t => policy t (d,⟨s,hs⟩)
  · simp only [put,dite_eq_right hs]
    exact .const _

theorem pays (v i w j) (e : (graph p).link v i w j)
    (m : (graph p).Matching) (hm : m.clean (depth (Slice I T))) (hv : m.sel v = none)
    (s : Γ) (hs : s ∈ T) (ht : jump p v i w j * s ∈ T) :
    put p T v s = some i ∨ put p T w (jump p v i w j * s) = some j := by
  let g := jump p v i w j
  let z := s⁻¹ • v.2
  let a : Slice I T := (v.1,⟨s,hs⟩)
  let b : Slice I T := (w.1,⟨g*s,ht⟩)
  have he : g • v.2 = w.2 := reaches p e
  have ha : atAnchor T z a = v := Prod.ext rfl (smul_inv_smul s v.2)
  have hb : atAnchor T z b = w := by
    refine Prod.ext rfl ?_
    change (g*s) • (s⁻¹ • v.2) = w.2
    rw [mul_smul,smul_inv_smul,he]
  have edge : table p T z a i b j := by
    unfold table
    rw [ha,hb]
    exact ⟨e.1,e.2.1,(mul_inv_cancel_right g s).symm⟩
  have root : m.sel (atAnchor T z a) = none := by rwa [ha]
  have ans := charge_of_root (table p T z) (symm_table p T z) _ (projection p T z) m hm edge root
  have hz : (g*s)⁻¹ • w.2 = z := by rw [← he,mul_inv_rev,mul_smul,inv_smul_smul]
  unfold put
  rw [dite_eq_left hs,dite_eq_left ht,hz]
  exact ans

omit [CompactSpace X] in
theorem cont_score (a : C(X,LOne Γ)) (i : Port) :
    Continuous (fun v : I × X => score T (a v.2) (put p T v) i) := by
  refine continuous_finsetSum T (fun s _ => ?_)
  have c : Continuous (fun v : I × X => a v.2 s) :=
    (LOne.continuous_eval s).comp (a.continuous.comp continuous_snd)
  rw [continuous_iff_continuousAt]
  intro x
  have t := (lcPut p T s).eventually_eq x
  by_cases h : put p T x s = some i
  · refine (c.continuousAt (x := x)).congr ?_
    filter_upwards [t] with y hy
    exact (ite_eq_left (hy.trans h)).symm
  · refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [t] with y hy
    exact (ite_eq_right (show put p T y s ≠ some i from fun hy' => h (hy.symm.trans hy'))).symm

include p in
theorem select [ZeroDimensionalSpace X] (ham : TopologicallyAmenable Γ X) :
    Nonempty (Packing Γ X I L) := by
  obtain ⟨a,ha,he⟩ := ham (steps p) (1/10) (by norm_num)
  obtain ⟨S,hs⟩ := finite_mass a ha
  let U := S ∪ (steps p).biUnion (fun g => S.image (fun s => g*s))
  have sub : S ⊆ U := subset_union_left
  let f := fun v : I × X => score U (a v.2) (put p U v)
  have low (v) : ∃ i, f v i < 2/5 := light _ _ (ha _) _
  suffices ∃ u : I × X → Port, IsLocallyConstant u ∧
      ∀ v w, ¬(graph p).link v (u v) w (u w) by
    obtain ⟨u,hu,h⟩ := this
    exact pack p u hu h
  have : ZeroDimensionalSpace (I × X) := by
    apply ZeroDimensionalSpace.of_hasBasis
    rintro ⟨i,x⟩
    rw [nhds_prod_eq]
    refine ⟨_,_,_,?_,(nhds_basis_isClopen i).prod (nhds_basis_isClopen x)⟩
    rintro ⟨s,t⟩ ⟨⟨hs,_⟩,ht,_⟩
    exact hs.prod ht
  apply threshold (graph p) f (cont_score p U a) low (depth (Slice I U))
  intro m hc v hv i w j e
  let g := jump p v i w j
  have hg : g ∈ steps p := mem_steps p v i w j
  have ht (s) (h : s ∈ S) : g*s ∈ U :=
    mem_union_right _ (mem_biUnion.mpr ⟨g,hg,mem_image.mpr ⟨s,h,rfl⟩⟩)
  have ht' := he g hg v.2
  rw [show g • v.2 = w.2 from reaches p e] at ht'
  exact score_conflict S U sub g ht _ _ (ha v.2) (ha w.2) (hs v.2) ht'
    (put p U v) (put p U w) i j (fun s h => pays p U v i w j e m hc hv s (sub h) (ht s h))

end Paper5.Amenable.Triple
