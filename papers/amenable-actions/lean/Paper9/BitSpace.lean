import Paper9.BitSpaceDefs
import Mathlib.Topology.ClopenBox

/-! §9.6. Detect an active bit on each clopen subset of its
domain. These tests separate points. Pullback embeds the clopen
algebra into the countable algebra of the compact product. -/
open Set Topology TopologicalSpace
namespace Paper9.Bits
variable {I Y : Type}

variable {U : I → Set Y} [MetricSpace Y] [CompactSpace Y] [TotallyDisconnectedSpace Y]

lemma separated (op : ∀ i, IsOpen (U i)) : TotallySeparatedSpace (Space U) := by
  classical
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro a b ne
  obtain ⟨⟨y,z⟩,rfl⟩ := mk_surjective U a
  obtain ⟨⟨w,t⟩,rfl⟩ := mk_surjective U b
  by_cases e : y = w
  · subst w
    obtain ⟨i,h,n⟩ : ∃ i, y ∈ U i ∧ z i ≠ t i := by
      by_contra! no
      exact ne (mk_eq.mpr ⟨rfl,no⟩)
    obtain ⟨V,c,m,s⟩ := exists_isClopen_mem_of_isOpen (op i) h
    let f (p : Y × (I → ZMod 2)) := if p.1 ∈ V then p.2 i else 0
    have desc : ∀ x y, (related U).r x y → f x = f y := by
      rintro ⟨x,u⟩ ⟨w,v⟩ ⟨a,q⟩
      change x = w at a
      subst w
      by_cases b : x ∈ V
      · simpa only [f,ite_eq_left b] using q i (s b)
      simp [f,b]
    let g : Space U → ZMod 2 := Quotient.lift f desc
    have cg : Continuous g := by
      apply (isQuotientMap_mk U).continuous_iff.mpr
      change Continuous f
      exact Continuous.if (by
          have a : IsClopen {p : Y × (I → ZMod 2) | p.1 ∈ V} := c.preimage continuous_fst
          rw [a.frontier_eq]; simp)
        ((continuous_apply _).comp continuous_snd) continuous_const
    refine ⟨_,(isClopen_discrete {z i}).preimage cg,?_,?_⟩
    · change f (y,z) = z i
      simp [f,m]
    change f (y,t) ≠ z i
    simpa [f,m] using n.symm
  obtain ⟨V,c,m,s⟩ := exists_isClopen_mem_of_isOpen (isClosed_singleton (x := w)).isOpen_compl e
  exact ⟨_,c.preimage (base_continuous U),m,fun a => s a rfl⟩

lemma totallyDisconnected (op : ∀ i, IsOpen (U i)) : TotallyDisconnectedSpace (Space U) := by
  have := separated op
  infer_instance

lemma hausdorff (op : ∀ i, IsOpen (U i)) : T2Space (Space U) := by
  constructor
  intro a b n
  obtain ⟨V,c,v,w⟩ := totallySeparatedSpace_iff_exists_isClopen.mp (separated op) n
  exact ⟨V,Vᶜ,c.isOpen,c.compl.isOpen,v,w,disjoint_compl_right⟩

lemma second_countable [Countable I] (op : ∀ i, IsOpen (U i)) :
    SecondCountableTopology (Space U) := by
  let : CompactSpace (Space U) := compact U
  have := separated op
  have := hausdorff op
  apply Clopens.countable_iff_secondCountable.mp
  let f (W : Clopens (Space U)) : Clopens (Y × (I → ZMod 2)) :=
    ⟨_,W.isClopen.preimage (isQuotientMap_mk U).continuous⟩
  have fi : Function.Injective f := by
    intro W Z e
    apply Clopens.ext
    ext a
    obtain ⟨x,rfl⟩ := mk_surjective U a
    exact show x ∈ f W ↔ x ∈ f Z by rw [e]
  have : Countable (Clopens (Y × (I → ZMod 2))) :=
    Clopens.countable_iff_secondCountable.mpr inferInstance
  exact fi.countable

@[instance_reducible] noncomputable def metric [Countable I] (op : ∀ i, IsOpen (U i)) : MetricSpace (Space U) := by
  have := hausdorff op
  have := compact U
  have := second_countable op
  exact metrizableSpaceMetric _

end Paper9.Bits
