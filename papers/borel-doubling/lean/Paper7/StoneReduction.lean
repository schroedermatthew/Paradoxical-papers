import Paper7.StoneClaims
import Paper7.StoneComplexity
import Paper7.StoneCompare
import Paper7.StoneLift
import Paper7.StoneSplice
import Paper7.ProbabilityInvariant
import Paper7.SurplusProbability

/-! # Paper 7, §2.3. Clopen comparison on the extension

Use the clopen packing given by separation on the whole space. For
a Borel subset use the clopen names of its prescribed pieces. Both
constructions end with a relatively clopen packing on the extension.
-/

noncomputable section
open Set Function Classical TopologicalSpace
namespace Paper7.Stone

variable {G K : Type} [Group G] [Countable G] [TopologicalSpace K] [T2Space K]
    [SecondCountableTopology K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [MulAction G K] [ContinuousConstSMul G K] {n m : ℕ}
    {I : Type} [Countable I] (s : I → Set K)

omit [MeasurableSpace K] [BorelSpace K] in
theorem compare_model (cmp : Comparison G) (a : Amenable G K) (sep : Separates s)
    {B : Set (Model G s)} (cl : IsClopen B) (p : Pack G B (n+1) n)
    (hn : 1 ≤ n) (hm : 2 ≤ m) : Split G B m := by
  let := zero G s sep
  have am := a.pullback (proj G s) (continuous_proj G s) (proj_smul G s)
  exact split_of_pack cl hm (amplify p hn (cmp _ am B cl) hm)

/-- Absence of invariant probability passes to the extension. -/
theorem whole_model [Nonempty K] (cmp : Comparison G) (a : Amenable G K)
    (no : ¬ Flow.HasProbability G K) (sep : Separates s) (hm : 2 ≤ m) :
    Split G (univ : Set (Model G s)) m := by
  let := zero G s sep
  have notInv : ¬ Flow.HasProbability G (Model G s) := by
    intro prob
    exact no (prob.pushforward (fun g => (continuous_const_smul g).measurable)
      (proj G s) (continuous_proj G s).measurable (proj_smul G s)
      (fun g => (continuous_const_smul g).measurable))
  obtain ⟨n,l,hl,one⟩ := Flow.surplus_clopen notInv
  have hn : 1 ≤ n := by
    have := (l (Classical.arbitrary _,0)).2.isLt
    omega
  exact compare_model s cmp a sep isClopen_univ
    ⟨l,hl,fun _ _ => ⟨mem_univ _,mem_univ _⟩,one.injOn⟩ hn hm

/-- Make the given Borel subset and all pieces into clopen coordinates. -/
theorem subset_model (cmp : Comparison G) (a : Amenable G K)
    {A : Set K} (ma : MeasurableSet A) (hn : 1 ≤ n)
    (given : Rearrange G A (n+1) n) (hm : 2 ≤ m) :
    ∃ (D : Set (Set K)) (_ : Countable D) (B : Set (Model G (fun i : D => i.val))),
      (∀ i : D, MeasurableSet i.val) ∧ eval G (fun i : D => i.val) ⁻¹' B = A ∧
      Split G B m := by
  obtain ⟨l,fin,ms,bij⟩ := given
  obtain ⟨base,count,_,hb⟩ := exists_countable_basis K
  let f := fun p : Fin (n+1) × (G × Fin n) => {x | l (x,p.1) = p.2}
  let D := insert A (base ∪ range f)
  have ct : D.Countable := (count.union (countable_range f)).insert A
  let : Countable D := ct.to_subtype
  let t := fun i : D => i.val
  have sep : Separates t := separates_of_basis t hb fun V hv =>
    ⟨⟨V,mem_insert_of_mem _ (Or.inl hv)⟩,rfl⟩
  obtain ⟨B,cl,pre⟩ := hat G t ⟨A,mem_insert _ _⟩
  have lift (i j) : ∃ U : Set (Model G t), IsClopen U ∧ eval G t ⁻¹' U = {x | l (x,i) = j} :=
    hat G t ⟨f (i,j),mem_insert_of_mem _ (Or.inr (mem_range_self (i,j)))⟩
  have p := lift_pack (eval G t) (dense G t) (eval_smul G t) (eval_inj G t)
    A B cl pre l fin lift bij.1 bij.2.1 hn
  refine ⟨D,inferInstance,B,?_,pre,compare_model t cmp a sep cl p hn hm⟩
  rintro ⟨V,hv⟩
  rcases Set.mem_insert_iff.mp hv with rfl|hv
  · exact ma
  rcases hv with hv|⟨j,rfl⟩
  · exact (hb.isOpen hv).measurableSet
  · exact ms _ _

end Paper7.Stone
