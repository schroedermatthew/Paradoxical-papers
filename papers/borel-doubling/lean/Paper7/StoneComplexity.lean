import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Polish
import Paper7.StoneSeparation

/-! # Paper 7, §2.3. Complexity of the evaluation map

For open generators every coordinate test has an open or a closed
preimage. The complement of a finite cylinder therefore pulls back to
a Gδ, as does any countable intersection of such complements.
-/

noncomputable section
open Set Function TopologicalSpace Topology Classical
namespace Paper7.Stone

private theorem cylinders {J K : Type} [Countable J] [TopologicalSpace K]
    (a : K → J → Bool) (test : ∀ j (s : Set Bool), IsGδ {x | a x j ∉ s})
    (O : Set (J → Bool)) (op : IsOpen O) : IsGδ (a ⁻¹' O)ᶜ := by
  have b := isTopologicalBasis_pi (X := fun _ : J => Bool)
    (T := fun _ => {s | IsClopen s}) (fun _ => isTopologicalBasis_isClopen)
  obtain ⟨B,sub,ct,base⟩ := b.exists_countable
  let D := {U ∈ B | U ⊆ O}
  have eq : (a ⁻¹' O)ᶜ = ⋂ U ∈ D, (a ⁻¹' U)ᶜ := by
    ext x
    simp only [mem_iInter,mem_compl_iff,mem_preimage]
    refine ⟨fun h U hU t => h (hU.2 t),fun h t => ?_⟩
    obtain ⟨U,u,m,v⟩ := base.exists_subset_of_mem_open t op
    exact h U ⟨u,v⟩ m
  rw [eq]
  refine IsGδ.biInter (ct.mono (show D ⊆ B from fun _ h => h.1)) ?_
  intro U hu
  obtain ⟨t,F,unused,rfl⟩ := sub hu.1
  clear hu unused
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F _ ih =>
    have e : (a ⁻¹' (↑(insert i F) : Set J).pi t)ᶜ =
        {x | a x i ∉ t i} ∪ (a ⁻¹' (↑F : Set J).pi t)ᶜ := by
      ext x
      simp only [mem_compl_iff,mem_preimage,mem_pi,Finset.mem_coe,Finset.mem_insert,
        mem_union,mem_ofPred_eq]
      grind
    rw [e]
    exact (test i _).union ih

variable (G : Type) [Group G] [Countable G] {K I : Type} [Countable I]
    [TopologicalSpace K] [MulAction G K] [ContinuousConstSMul G K] (s : I → Set K)

omit [Countable G] [Countable I] [ContinuousConstSMul G K] in
private theorem coord (j : I × G) (U : Set Bool) :
    let A := (fun x : K => j.2⁻¹ • x) ⁻¹' s j.1
    let D := {x | bits G s (eval G s x) j ∉ U}
    D = ∅ ∨ D = univ ∨ D = A ∨ D = Aᶜ := by
  dsimp only
  by_cases t : true ∈ U <;> by_cases f : false ∈ U
  · left
    ext x
    cases h : bits G s (eval G s x) j <;> simp [h,t,f]
  · right; right; right
    ext x
    by_cases q : j.2⁻¹ • x ∈ s j.1 <;> simp [bits,eval,graph,q,t,f]
  · right; right; left
    ext x
    by_cases q : j.2⁻¹ • x ∈ s j.1 <;> simp [bits,eval,graph,q,t,f]
  · right; left
    ext x
    cases h : bits G s (eval G s x) j <;> simp [h,t,f]

theorem complexity [CompactSpace K] [PerfectlyNormalSpace K] (sep : Separates s)
    (os : ∀ i, IsOpen (s i)) {U : Set (Model G s)} (hu : IsOpen U) :
    IsGδ (eval G s ⁻¹' U)ᶜ := by
  obtain ⟨O,op,rfl⟩ := (induced G s sep).isOpen_iff.mp hu
  refine cylinders (bits G s ∘ eval G s) ?_ O op
  intro j t
  have h := (os j.1).preimage (continuous_const_smul j.2⁻¹)
  simp only [comp_apply]
  rcases coord G s j t with e|e|e|e <;> rw [e]
  · exact isOpen_empty.isGδ
  · exact isOpen_univ.isGδ
  · exact h.isGδ
  · exact h.isClosed_compl.isGδ

omit [Countable I] [Countable G] in
theorem measurable_eval [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] (ms : ∀ i, MeasurableSet (s i)) :
    Measurable (eval G s) := by
  have h : Measurable (graph G s) := by
    refine measurable_id.prodMk (Measurable.of_eval ?_)
    intro j U _
    have m := (continuous_const_smul (T := K) j.2⁻¹).measurable (ms j.1)
    have q : MeasurableSet {x | bits G s (eval G s x) j ∉ U} := by
      rcases coord G s j U with e|e|e|e <;> rw [e]
      · exact MeasurableSet.empty
      · exact MeasurableSet.univ
      · exact m
      · exact m.compl
    have w : MeasurableSet ((fun x => bits G s (eval G s x) j) ⁻¹' U)ᶜ := q
    change MeasurableSet ((fun x => bits G s (eval G s x) j) ⁻¹' U)
    simpa only [compl_compl] using w.compl
  exact h.subtype_mk

end Paper7.Stone
