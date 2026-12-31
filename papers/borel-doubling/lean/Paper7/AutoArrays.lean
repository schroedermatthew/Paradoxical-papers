import Paper7.AutoHalving
import Paper7.AutoPull
import Paper7.GreedyAction
import Paper7.Mass
import Paper7.Spare

/-!
# Paper 7, §4.2. The universal array test for finite Borel compression

Each color involution moves a point along one of the original pieces,
its inverse, or the identity. Parallel arrows may have different colors.
-/

open Function Set Paper7.Threshold
open Paper7.Arrays.Example (Γ T)
namespace Paper7.Auto
open Arrows

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X] {n : ℕ}

theorem flips_finite {u : Rule X n} (p : Painting u)
    (S : Finset G) (hs : ∀ a, Lists.Allowed S a.1 (u a).1) :
    ∃ F : Finset G, ∀ i x, Lists.Allowed F x (p.flip i x) := by
  classical
  refine ⟨insert 1 (S ∪ S.image Inv.inv),fun i x => ?_⟩
  rcases p.cases_flip i x with e|⟨a,b,_,rfl,he⟩
  · exact ⟨1,Finset.mem_insert_self _ _,by rw [one_smul,e]⟩
  obtain ⟨g,hg,eg⟩ := hs a
  rw [← he]
  cases b
  · exact ⟨g,Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inl hg)),eg⟩
  · refine ⟨g⁻¹,Finset.mem_insert_of_mem (Finset.mem_union.mpr
      (.inr (Finset.mem_image.mpr ⟨g,hg,rfl⟩))),?_⟩
    change g⁻¹ • (u a).1 = a.1
    rw [← eg,inv_smul_smul]

/-- Repack a Borel group equivalence as the measurable bijection used in
the edge-coloring lemma, retaining the finite set of permitted moves. -/
theorem rule_of_equiv [StandardBorelSpace X]
    (hg : ∀ g : G, Measurable (fun x : X => g • x)) (h : BorelEquiv G X n (n+1)) :
    ∃ (u : Rule X n) (S : Finset G), ∀ a, Lists.Allowed S a.1 (u a).1 := by
  classical
  obtain ⟨l,hf,hm,hb⟩ := h
  let e := Equiv.ofBijective (dispatch l) hb
  have he : Measurable e := measurable_dispatch hg hf hm
  have hi : Measurable e.symm := by
    apply (he.measurableEmbedding e.injective).measurable_comp_iff.mp
    rw [show e ∘ e.symm = id from funext e.apply_symm_apply]
    exact measurable_id
  refine ⟨⟨e,he,hi⟩,(hf.image Prod.fst).toFinset,fun a => ?_⟩
  exact ⟨(l a).1,(hf.image Prod.fst).mem_toFinset.mpr ⟨_,mem_range_self a,rfl⟩,rfl⟩

/-- A single array compression works for every standard Borel action
admitting the specified adjacent equivalence. -/
theorem of_array [StandardBorelSpace X] (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (c : FiniteCompression (Γ n) (T n)) (h : BorelEquiv G X n (n+1)) :
    FiniteCompression G X := by
  obtain ⟨u,S,hs⟩ := rule_of_equiv hg h
  obtain ⟨col,hc,hp⟩ := coloring u
  let p : Painting u := ⟨col,hc,hp⟩
  obtain ⟨F,hF⟩ := flips_finite p S hs
  let := Arrays.Example.countable n
  let := p.action
  apply c.transfer p.array p.measurable_array p.equivariant hg p.measurable_move
    TreeGame.generator TreeGame.as_word
  intro i
  exact ⟨F,fun x => by rw [p.one_step]; exact hF i x⟩

def ArrayTest : Prop := ∀ n : ℕ, 2 ≤ n → FiniteCompression (Γ n) (T n)
def TreeTest : Prop := ∀ n : ℕ, 2 ≤ n → FiniteCompression (Γ n) (TreeGame.X n)

theorem UniversalCompression.arrays (h : UniversalCompression) : ArrayTest := by
  intro n _
  let := Arrays.Example.countable n
  apply h (Γ n) (T n)
  exact Flow.no_probability (fun g => (continuous_const_smul g).measurable)
    (Arrays.Example.array_upper n).packs

theorem ArrayTest.trees (h : ArrayTest) : TreeTest := by
  intro n hn
  let := Arrays.Example.countable n
  exact (h n hn).pullback TreeGame.phi TreeGame.phi_continuous.measurable
    TreeGame.phi_equivariant

theorem ArrayTest.universal (h : ArrayTest) : UniversalCompression := by
  intro G X _ _ _ _ _ _ _ _ _ no
  rcases isEmpty_or_nonempty X with empty | nonempty
  · exact ⟨fun _ => 1,(finite_singleton (1 : G)).subset (by simp),fun _ => by simp,
      fun x => isEmptyElim x,fun x => isEmptyElim x⟩
  obtain ⟨n,hp⟩ := Flow.surplus_packs no
  have hg : ∀ g : G, Measurable (fun x : X => g • x) :=
    fun g => (continuous_const_smul g).measurable
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have he := spare_copy hg (pack_pad hp (le_max_left n 2)) (Nat.lt_succ_self _)
  exact of_array hg (h _ (le_max_right n 2)) he

/-- §4.2. The tests start at index two and require no common radius. -/
theorem universal_iff_arrays : UniversalCompression ↔ ArrayTest :=
  ⟨UniversalCompression.arrays,ArrayTest.universal⟩

end Paper7.Auto
