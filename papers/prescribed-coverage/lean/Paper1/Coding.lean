import Paper1.Systems
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Paper 1: recording sets along orbits (Sections 9.1 and 9.5)

A group acts on `D` and on a space `X`, and `j : D → X` is equivariant. For a family of subsets `B l`
of `D` the code of `x ∈ D` consists of `j x` and of the answers to the questions `g⁻¹ • x ∈ B l`. The
closure of the set of codes is an extension of `X`, and each `B l` is the trace of a clopen subset.
-/

namespace Paper1

open Topology TopologicalSpace

variable {Γ Λ D X : Type*} [Group Γ]

/-- **The shift** (Section 9.1): the functions on the group with values in `{0,1}^Λ`. -/
def Shift (Γ Λ : Type*) := Γ → Λ → Bool

namespace Shift

instance : TopologicalSpace (Shift Γ Λ) := inferInstanceAs (TopologicalSpace (Γ → Λ → Bool))
instance : CompactSpace (Shift Γ Λ) := inferInstanceAs (CompactSpace (Γ → Λ → Bool))
instance : T2Space (Shift Γ Λ) := inferInstanceAs (T2Space (Γ → Λ → Bool))
instance : TotallyDisconnectedSpace (Shift Γ Λ) :=
  inferInstanceAs (TotallyDisconnectedSpace (Γ → Λ → Bool))
instance [Countable Γ] [Countable Λ] : MetrizableSpace (Shift Γ Λ) :=
  inferInstanceAs (MetrizableSpace (Γ → Λ → Bool))

/-- The left shift `(h • c) g = c (h⁻¹ g)`. -/
instance : MulAction Γ (Shift Γ Λ) where
  smul h c := fun g => c (h⁻¹ * g)
  one_smul c := funext fun g => by
    change c (1⁻¹ * g) = c g
    rw [inv_one, one_mul]
  mul_smul h k c := funext fun g => by
    change c ((h * k)⁻¹ * g) = c (k⁻¹ * (h⁻¹ * g))
    rw [mul_inv_rev, mul_assoc]

theorem smul_apply (h : Γ) (c : Shift Γ Λ) (g : Γ) : (h • c) g = c (h⁻¹ * g) := rfl

theorem continuous_coord (g : Γ) (l : Λ) : Continuous fun c : Shift Γ Λ => c g l :=
  (continuous_apply l).comp (continuous_apply g)

instance : ContinuousConstSMul Γ (Shift Γ Λ) :=
  ⟨fun h => continuous_pi fun g => continuous_apply (h⁻¹ * g)⟩

end Shift

variable [MulAction Γ D] [MulAction Γ X]

open Classical in
/-- **The code of a point** `x`: the point `j x`, and the answers to the questions `g⁻¹ • x ∈ B l`. -/
noncomputable def code (j : D →[Γ] X) (B : Λ → Set D) (x : D) : X × Shift Γ Λ :=
  (j x, fun g l => decide (g⁻¹ • x ∈ B l))

theorem code_smul (j : D →[Γ] X) (B : Λ → Set D) (h : Γ) (x : D) :
    code j B (h • x) = h • code j B x := by
  classical
  refine Prod.ext (map_smul j h x) (funext fun g => funext fun l => ?_)
  change decide (g⁻¹ • h • x ∈ B l) = decide ((h⁻¹ * g)⁻¹ • x ∈ B l)
  rw [mul_inv_rev, inv_inv, mul_smul]

variable [TopologicalSpace X]

/-- **The space of codes**: the closure of the set of all codes. -/
def CodeSpace (j : D →[Γ] X) (B : Λ → Set D) : Type _ := closure (Set.range (code j B))

namespace CodeSpace

variable {j : D →[Γ] X} {B : Λ → Set D}

instance : TopologicalSpace (CodeSpace j B) :=
  inferInstanceAs (TopologicalSpace (closure (Set.range (code j B))))
instance [CompactSpace X] : CompactSpace (CodeSpace j B) :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact
instance [T2Space X] : T2Space (CodeSpace j B) :=
  inferInstanceAs (T2Space (closure (Set.range (code j B))))
instance [TotallyDisconnectedSpace X] : TotallyDisconnectedSpace (CodeSpace j B) :=
  inferInstanceAs (TotallyDisconnectedSpace (closure (Set.range (code j B))))
instance [Countable Γ] [Countable Λ] [MetrizableSpace X] : MetrizableSpace (CodeSpace j B) :=
  inferInstanceAs (MetrizableSpace (closure (Set.range (code j B))))

/-- The projection to `X`. -/
def proj (y : CodeSpace j B) : X := y.1.1

theorem continuous_proj : Continuous (proj : CodeSpace j B → X) :=
  continuous_fst.comp continuous_subtype_val

/-- The answer at `(g, l)`. -/
def answer (g : Γ) (l : Λ) (y : CodeSpace j B) : Bool := y.1.2 g l

theorem continuous_answer (g : Γ) (l : Λ) :
    Continuous (answer g l : CodeSpace j B → Bool) :=
  (Shift.continuous_coord g l).comp (continuous_snd.comp continuous_subtype_val)

theorem ext_answer {y z : CodeSpace j B} (h : y.proj = z.proj)
    (h' : ∀ g l, y.answer g l = z.answer g l) : y = z :=
  Subtype.ext (Prod.ext h (funext fun g => funext fun l => h' g l))

variable (j B) in
/-- The code of a point, as a point of the space of codes. -/
noncomputable def lift (x : D) : CodeSpace j B :=
  ⟨code j B x, subset_closure (Set.mem_range_self x)⟩

theorem proj_lift (x : D) : (lift j B x).proj = j x := rfl

theorem answer_lift (g : Γ) (l : Λ) (x : D) :
    (lift j B x).answer g l = true ↔ g⁻¹ • x ∈ B l := by
  classical
  exact decide_eq_true_iff

theorem denseRange_lift : DenseRange (lift j B) := by
  intro y
  rw [mem_closure_iff]
  rintro _ ⟨U, hU, rfl⟩ hy
  obtain ⟨_, hU', x, rfl⟩ := mem_closure_iff.1 y.2 U hU hy
  exact ⟨lift j B x, hU', x, rfl⟩

/-! ### Basic cylinders -/

/-- **Basic cylinders form a base.** An open set around `y` contains a basic cylinder: all points whose
projection lies in a given clopen set, and whose answers at finitely many places are those of `y`. -/
theorem exists_cylinder [ZeroDimensionalSpace X] {y : CodeSpace j B} {K : Set (CodeSpace j B)}
    (hK : IsOpen K) (hy : y ∈ K) :
    ∃ U : Set X, IsClopen U ∧ y.proj ∈ U ∧ ∃ I : Finset (Γ × Λ), ∀ z : CodeSpace j B, z.proj ∈ U →
      (∀ q ∈ I, z.answer q.1 q.2 = y.answer q.1 q.2) → z ∈ K := by
  classical
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hK
  obtain ⟨u, v, hu, hv, hyu, hyv, huv⟩ := isOpen_prod_iff.1 hV y.1.1 y.1.2 hy
  obtain ⟨U, hU, hyU, hUu⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open hyu hu
  obtain ⟨I, w, hw, hwv⟩ := isOpen_pi_iff.1 (show IsOpen (v : Set (Γ → Λ → Bool)) from hv) y.1.2 hyv
  choose! J w' hw' hJ using fun g hg => isOpen_pi_iff.1 (hw g hg).1 (y.1.2 g) (hw g hg).2
  refine ⟨U, hU, hyU, I.biUnion fun g => (J g).image fun l => (g, l), fun z hz h =>
    huv ⟨hUu hz, hwv fun g hg => hJ g hg fun l hl => ?_⟩⟩
  have h1 : z.1.2 g l = y.1.2 g l :=
    h (g, l) (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image_of_mem _ hl⟩)
  rw [h1]
  exact (hw' g hg l hl).2

/-- **Clopen sets are finite unions of basic cylinders**, by compactness. So let `p` be a property of
subsets of `D` that passes to complements and to intersections. If it holds for the traces of the clopen
subsets of `X` and for the sets `{x | g⁻¹ • x ∈ B l}` that the answers test, then it holds for the trace of
every clopen subset of the space of codes. -/
theorem trace_of_isClopen [CompactSpace X] [ZeroDimensionalSpace X] (p : Set D → Prop)
    (hcompl : ∀ S, p S → p Sᶜ) (hinter : ∀ S T, p S → p T → p (S ∩ T))
    (hbase : ∀ U : Set X, IsClopen U → p (j ⁻¹' U)) (hcoord : ∀ (g : Γ) l, p {x | g⁻¹ • x ∈ B l})
    {K : Set (CodeSpace j B)} (hK : IsClopen K) : p (lift j B ⁻¹' K) := by
  classical
  have hempty : p ∅ := by
    have h := hcompl _ (hbase Set.univ isClopen_univ)
    rwa [Set.preimage_univ, Set.compl_univ] at h
  have hunion : ∀ S T, p S → p T → p (S ∪ T) := fun S T hS hT => by
    have h := hcompl _ (hinter _ _ (hcompl S hS) (hcompl T hT))
    rwa [← Set.compl_union, compl_compl] at h
  -- one coordinate
  have hone : ∀ (y : CodeSpace j B) g l, p {x | (lift j B x).answer g l = y.answer g l} := by
    intro y g l
    have h1 : {x | (lift j B x).answer g l = true} = {x | g⁻¹ • x ∈ B l} :=
      Set.ext fun x => answer_lift g l x
    rcases Bool.eq_false_or_eq_true (y.answer g l) with h | h
    · rw [h, h1]
      exact hcoord g l
    · have h2 : {x | (lift j B x).answer g l = false} = {x | g⁻¹ • x ∈ B l}ᶜ := by
        rw [← h1]
        ext x
        exact Bool.eq_false_iff
      rw [h, h2]
      exact hcompl _ (hcoord g l)
  -- a basic cylinder: a clopen subset of `X` and finitely many coordinates
  let cyl : CodeSpace j B → Set X → Finset (Γ × Λ) → Set (CodeSpace j B) := fun y U I =>
    {z | z.proj ∈ U ∧ ∀ q ∈ I, z.answer q.1 q.2 = y.answer q.1 q.2}
  have hcyl : ∀ y U, IsClopen U → ∀ I, p (lift j B ⁻¹' cyl y U I) := by
    intro y U hU I
    induction I using Finset.induction_on with
    | empty =>
      have e : lift j B ⁻¹' cyl y U ∅ = j ⁻¹' U := by
        ext x
        simp only [cyl, Set.mem_preimage, Set.mem_setOf_eq, Finset.notMem_empty, false_imp_iff,
          implies_true, and_true]
        rfl
      rw [e]
      exact hbase U hU
    | insert q I _ ih =>
      have e : lift j B ⁻¹' cyl y U (insert q I) =
          {x | (lift j B x).answer q.1 q.2 = y.answer q.1 q.2} ∩ lift j B ⁻¹' cyl y U I := by
        ext x
        simp only [cyl, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_inter_iff, Finset.forall_mem_insert]
        tauto
      rw [e]
      exact hinter _ _ (hone y q.1 q.2) ih
  have hopen : ∀ y U, IsClopen U → ∀ I, IsOpen (cyl y U I) := by
    intro y U hU I
    have e : cyl y U I = proj ⁻¹' U ∩ ⋂ q ∈ I, answer q.1 q.2 ⁻¹' {y.answer q.1 q.2} := by
      ext z
      simp only [cyl, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
        Set.mem_singleton_iff]
    rw [e]
    exact (hU.2.preimage continuous_proj).inter (isOpen_biInter_finset fun q _ =>
      (isOpen_discrete _).preimage (continuous_answer q.1 q.2))
  -- finitely many cylinders inside `K` cover `K`
  obtain ⟨C, h1, h2, h3⟩ : ∃ C, K ⊆ C ∧ C ⊆ K ∧ p (lift j B ⁻¹' C) := by
    refine hK.1.isCompact.induction_on
      (p := fun T => ∃ C, T ⊆ C ∧ C ⊆ K ∧ p (lift j B ⁻¹' C)) ?_ ?_ ?_ ?_
    · exact ⟨∅, subset_rfl, Set.empty_subset K, hempty⟩
    · rintro S T hST ⟨C, h1, h2⟩
      exact ⟨C, hST.trans h1, h2⟩
    · rintro S T ⟨C, h1, h2, h3⟩ ⟨C', h1', h2', h3'⟩
      exact ⟨C ∪ C', Set.union_subset_union h1 h1', Set.union_subset h2 h2', hunion _ _ h3 h3'⟩
    · intro y hy
      obtain ⟨U, hU, hyU, I, hI⟩ := exists_cylinder hK.2 hy
      exact ⟨cyl y U I, mem_nhdsWithin_of_mem_nhds ((hopen y U hU I).mem_nhds ⟨hyU, fun _ _ => rfl⟩),
        cyl y U I, subset_rfl, fun z hz => hI z hz.1 hz.2, hcyl y U hU I⟩
  rwa [← Set.Subset.antisymm h1 h2] at h3

/-- The clopen set of the points whose answer at `(1, l)` is yes. -/
def coord (l : Λ) : Set (CodeSpace j B) := {y | y.answer 1 l = true}

theorem isClopen_coord (l : Λ) : IsClopen (coord l : Set (CodeSpace j B)) :=
  (isClopen_discrete {true}).preimage (continuous_answer 1 l)

/-- The set `B l` is the trace of a clopen subset of the space of codes. -/
theorem preimage_coord (l : Λ) : lift j B ⁻¹' coord l = B l := by
  ext x
  refine (answer_lift 1 l x).trans ?_
  rw [inv_one, one_smul]

variable [ContinuousConstSMul Γ X]

/-- The group acts on the space of codes. -/
instance : MulAction Γ (CodeSpace j B) where
  smul g y := ⟨g • y.1, map_mem_closure (continuous_const_smul g) y.2 (by
    rintro _ ⟨x, rfl⟩
    exact ⟨g • x, code_smul j B g x⟩)⟩
  one_smul y := Subtype.ext (one_smul Γ y.1)
  mul_smul g h y := Subtype.ext (mul_smul g h y.1)

instance : ContinuousConstSMul Γ (CodeSpace j B) :=
  ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

theorem proj_smul (g : Γ) (y : CodeSpace j B) : (g • y).proj = g • y.proj := rfl

theorem answer_smul (h g : Γ) (l : Λ) (y : CodeSpace j B) :
    (h • y).answer g l = y.answer (h⁻¹ * g) l := rfl

theorem lift_smul (g : Γ) (x : D) : lift j B (g • x) = g • lift j B x :=
  Subtype.ext (code_smul j B g x)

/-- **The space of codes is an extension of `X`**, if `X` is compact and the image of `D` is dense. -/
theorem isExtension [CompactSpace X] [T2Space X] (hj : DenseRange j) :
    IsExtension Γ (proj : CodeSpace j B → X) where
  continuous := continuous_proj
  surjective := by
    have h1 : IsClosed (Set.range (proj : CodeSpace j B → X)) :=
      (isCompact_range continuous_proj).isClosed
    have h2 : Set.range j ⊆ Set.range (proj : CodeSpace j B → X) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨lift j B x, rfl⟩
    exact fun x => closure_minimal h2 h1 (hj x)
  map_smul := proj_smul

/-- **Encoding a solution** (proof of Theorem 9.1). If the sets `B n` solve a system on `D`, then the
clopen sets `coord n` solve it on the space of codes. -/
theorem solves_coord {K : Type*} {𝓢 : System Γ K Λ} {c : K → Set X} (hc : ∀ k, IsClopen (c k))
    (h : Solves 𝓢 (fun k => j ⁻¹' c k) B) :
    Solves 𝓢 (fun k => (proj ⁻¹' c k : Set (CodeSpace j B))) coord := by
  refine Solves.of_dense lift_smul denseRange_lift (fun k => (hc k).preimage continuous_proj)
    isClopen_coord ?_
  simp only [preimage_coord]
  exact h

/-- **Singleton fibers.** Suppose that `D` has the topology induced from `X` and that the sets `B l`
are clopen in `D`. Then the code of `x` is the only point of the space of codes over `j x`: near `j x`
each answer is constant on the points that come from `D`. -/
theorem eq_lift [TopologicalSpace D] [ContinuousConstSMul Γ D] (hj : IsInducing j)
    (hB : ∀ l, IsClopen (B l)) {x : D} {y : CodeSpace j B} (h : y.proj = j x) :
    y = lift j B x := by
  refine ext_answer h fun g l => ?_
  by_contra hne
  have h1 : IsOpen {x' : D | (lift j B x').answer g l = (lift j B x).answer g l} := by
    have h2 : IsClopen {x' : D | g⁻¹ • x' ∈ B l} := (hB l).preimage (continuous_const_smul g⁻¹)
    by_cases h3 : g⁻¹ • x ∈ B l
    · rw [(answer_lift g l x).2 h3]
      have e : {x' : D | (lift j B x').answer g l = true} = {x' : D | g⁻¹ • x' ∈ B l} :=
        Set.ext fun x' => answer_lift g l x'
      rw [e]
      exact h2.2
    · have h4 : (lift j B x).answer g l = false :=
        Bool.eq_false_iff.2 fun h5 => h3 ((answer_lift g l x).1 h5)
      rw [h4]
      have e : {x' : D | (lift j B x').answer g l = false} = {x' : D | g⁻¹ • x' ∈ B l}ᶜ :=
        Set.ext fun x' => Bool.eq_false_iff.trans (not_congr (answer_lift g l x'))
      rw [e]
      exact h2.compl.2
  obtain ⟨U, hU, hUe⟩ := hj.isOpen_iff.1 h1
  have hxU : x ∈ j ⁻¹' U := by
    rw [hUe]
    exact rfl
  have h2 : IsOpen {z : CodeSpace j B | z.proj ∈ U ∧ z.answer g l ≠ (lift j B x).answer g l} :=
    (hU.preimage continuous_proj).inter
      ((isOpen_discrete {b | b ≠ (lift j B x).answer g l}).preimage (continuous_answer g l))
  obtain ⟨x', hx', hne'⟩ := denseRange_lift.exists_mem_open h2 ⟨y, by rw [h]; exact hxU, hne⟩
  have h3 : x' ∈ j ⁻¹' U := hx'
  rw [hUe] at h3
  exact hne' h3

/-- **The section is continuous** (Section 9.5), if the sets `B l` are clopen in `D`. The coordinate with the index
`(g, l)` tells whether a point belongs to the clopen set `g • B l`. -/
theorem continuous_lift [TopologicalSpace D] [ContinuousConstSMul Γ D] (hj : Continuous j)
    (hB : ∀ l, IsClopen (B l)) : Continuous (lift j B) := by
  classical
  refine (hj.prodMk (continuous_pi fun g => continuous_pi fun l => ?_)).subtype_mk _
  refine (continuous_bool_rng true).2 ?_
  have e : (fun x : D => decide (g⁻¹ • x ∈ B l)) ⁻¹' {true} = {x | g⁻¹ • x ∈ B l} :=
    Set.ext fun x => decide_eq_true_iff
  rw [e]
  exact (hB l).preimage (continuous_const_smul g⁻¹)

end CodeSpace

end Paper1
