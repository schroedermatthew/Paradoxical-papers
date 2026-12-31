import Paper7.PatchWireSites
import Paper7.PatchWireSlots

/-!
# Paper 7, §11. Implanting a finite array pattern

The source and destination addresses can be any injectively indexed finite
families of tagged group elements. They are realized throughout a nonempty
open patch by a single Borel bijection with finite displacement.
-/

noncomputable section
open Function Set Classical
open Paper7.TreeGame (X)
open Paper7.Arrays.Example (Γ)
open Paper7.Arrows (Rule)

namespace Paper7.Patch

variable {G Y I : Type} [Group G] [Countable G] [MulAction G Y] {n : ℕ}
  [TopologicalSpace Y] [T2Space Y] [ContinuousConstSMul G Y]
  [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
  [Fintype I] [MeasurableSpace I] [StandardBorelSpace I]

/-- A common list of addresses works for the source and target slots.
Their tags distinguish slots at the same address. -/
theorem rewire_indexed {p : Y} (ho : (range fun g : G => g • p).Infinite)
    (b : Rule Y n) (hb : Moves G Prod.fst b)
    (src : I → G × Fin n) (dst : I → G × Fin (n+1))
    (hs : Injective src) (hd : Injective dst) (V : Finset G) :
    ∃ (U : Set Y) (s : G → G) (u : Rule Y n) (S : Finset G),
      IsOpen U ∧ U.Nonempty ∧
      (∀ g ∈ V, ∀ h ∈ V, ∀ x ∈ U, ∀ y ∈ U, s g • x = s h • y → g = h) ∧
      (∀ i, ∀ x ∈ U, u (s (src i).1 • x,(src i).2) = (s (dst i).1 • x,(dst i).2)) ∧
      ∀ a, Lists.Allowed S a.1 (u a).1 := by
  let W := V ∪ (Finset.univ.image (fun i => (src i).1) ∪
    Finset.univ.image (fun i => (dst i).1))
  have vw (g) (h : g ∈ V) : g ∈ W := Finset.mem_union.mpr (.inl h)
  have sw (i) : (src i).1 ∈ W := Finset.mem_union.mpr (.inr
    (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))))
  have dw (i) : (dst i).1 ∈ W := Finset.mem_union.mpr (.inr
    (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))))
  obtain ⟨R,hR⟩ := hb
  obtain ⟨U,s,d,op,ne,sep,res,avo⟩ := choose_patches I ho W (insert 1 R)
  have hg : ∀ g : G, Measurable (fun y : Y => g • y) :=
    fun g => (continuous_const_smul g).measurable
  let f : I × U → Y × Fin n := slot (fun i => s (src i).1) (fun i => (src i).2)
  let g : I × U → Y × Fin (n+1) := slot (fun i => s (dst i).1) (fun i => (dst i).2)
  let z : I × U → Y × Fin (n+1) := slot d (fun _ => 0)
  have ef : MeasurableEmbedding f := by
    apply slot_embedding op.measurableSet hg
    intro i j x hx y hy e t
    exact hs (Prod.ext (sep _ (sw i) _ (sw j) x hx y hy e) t)
  have eg : MeasurableEmbedding g := by
    apply slot_embedding op.measurableSet hg
    intro i j x hx y hy e t
    exact hd (Prod.ext (sep _ (dw i) _ (dw j) x hx y hy e) t)
  have ez : MeasurableEmbedding z := by
    apply slot_embedding op.measurableSet hg
    exact fun i j x hx y hy e _ => res i j x hx y hy e
  have old (a c : I × U) : b (f a) ≠ z c := by
    intro h
    obtain ⟨k,hk,ek⟩ := hR (f a)
    apply avo c.1 _ (sw a.1) k (Finset.mem_insert_of_mem hk)
      _ c.2.property _ a.2.property
    exact (congrArg Prod.fst h).symm.trans ek.symm
  have new (a c : I × U) : z a ≠ g c := by
    intro h
    apply avo a.1 _ (dw c.1) 1 (Finset.mem_insert_self _ _)
      _ a.2.property _ c.2.property
    rw [one_smul]
    exact congrArg Prod.fst h
  obtain ⟨u,⟨S,hS⟩,e⟩ := replace b ef eg ez (slot_moves _ _) (slot_moves _ _)
    (slot_moves _ _) (G := G) ⟨R,hR⟩ old new
  exact ⟨U,s,u,S,op,ne,fun a ha c hc => sep _ (vw a ha) _ (vw c hc),
    fun i x hx => e (i,⟨x,hx⟩),hS⟩

/-- §11. Finite rewiring on the rooted space, with separation of any
additional finite list of addresses requested by the array cylinder. -/
theorem rewire {n : ℕ} (hn : 2 ≤ n)
    (t : (Γ n × Fin n) ≃ (Γ n × Fin (n+1))) (A : Finset (Γ n × Fin n))
    (V : Finset (Γ n)) :
    ∃ (U : Set (X n)) (s : Γ n → Γ n) (u : Rule (X n) n) (S : Finset (Γ n)),
      IsOpen U ∧ U.Nonempty ∧
      (∀ g ∈ V, ∀ h ∈ V, ∀ x ∈ U, ∀ y ∈ U, s g • x = s h • y → g = h) ∧
      (∀ a ∈ A, ∀ x ∈ U, u (s a.1 • x,a.2) = (s (t a).1 • x,(t a).2)) ∧
      ∀ a, Lists.Allowed S a.1 (u a).1 := by
  let : NeZero n := ⟨by omega⟩
  let := Arrays.Example.countable n
  let : MetricSpace (X n) := TopologicalSpace.metrizableSpaceMetric (X n)
  let p := Classical.arbitrary (X n)
  have hg : ∀ g : Γ n, Measurable (fun x : X n => g • x) :=
    fun g => (continuous_const_smul g).measurable
  have upper := (TreeGame.tree_upper n).packs
  obtain ⟨b,S,hS⟩ := Auto.rule_of_equiv hg (spare_copy hg upper (Nat.lt_succ_self _))
  obtain ⟨l,_,_,hi⟩ := upper
  let e := (Fintype.equivFin A).symm
  let a := fun i => (e i).val
  have ha : Injective a := Subtype.val_injective.comp e.injective
  obtain ⟨U,s,u,R,op,ne,sep,eq,hR⟩ := rewire_indexed (infinite_orbit hi p) b ⟨S,hS⟩
    a (t ∘ a) ha (t.injective.comp ha) V
  refine ⟨U,s,u,R,op,ne,sep,?_,hR⟩
  intro z hz x hx
  have he : a (e.symm ⟨z,hz⟩) = z := congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
  simpa only [comp_apply,he] using eq (e.symm ⟨z,hz⟩) x hx

end Paper7.Patch
