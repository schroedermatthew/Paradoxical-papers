import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-! §8.3, Lemma 8. Ask each row of functions to be dense. This is
a countable family of open dense conditions and yields the required
opposite signs at every pair of distinct points. -/

open Set TopologicalSpace Filter
open scoped Topology
namespace Paper8.Fiber

theorem dense_rows {I E A : Type} [Countable I] [Countable A] [TopologicalSpace E]
    [SecondCountableTopology E] [Nonempty E] [BaireSpace (I × ℕ → E)]
    (T : A → Set (I × ℕ → E)) (op : ∀ a, IsOpen (T a)) (den : ∀ a, Dense (T a)) :
    ∃ f : I × ℕ → E, (∀ a, f ∈ T a) ∧ ∀ i, DenseRange fun n => f (i,n) := by
  let B := ↥(countableBasis E)
  let : Countable B := (countable_countableBasis E).to_subtype
  let W (a : I × B) : Set (I × ℕ → E) := ⋃ n : ℕ, (fun f => f (a.1,n)) ⁻¹' a.2.val
  have wo (a) : IsOpen (W a) := isOpen_iUnion fun _ =>
    ((isBasis_countableBasis E).isOpen a.2.property).preimage (continuous_apply _)
  have wd (a) : Dense (W a) := by
    apply dense_iff_inter_open.mpr
    rintro U hu ⟨f,hf⟩
    obtain ⟨y,hy⟩ := ne_empty_iff_nonempty.mp (show a.2.val ≠ ∅ from
      fun h => empty_notMem_countableBasis E (h ▸ a.2.property))
    let g (n : ℕ) (c : I × ℕ) := if c.2 = n then y else f c
    have lim : Tendsto g atTop (𝓝 f) := by
      apply tendsto_pi_nhds.mpr
      intro c
      exact tendsto_const_nhds.congr' ((eventually_gt_atTop c.2).mono fun n h =>
        (ite_eq_right h.ne).symm)
    obtain ⟨n,hn⟩ := (lim.eventually (hu.eventually_mem hf)).exists
    exact ⟨g n,hn,mem_iUnion.mpr ⟨n,show g n (a.1,n) ∈ a.2.val from by simpa [g]⟩⟩
  let S : A ⊕ (I × B) → Set (I × ℕ → E) := Sum.elim T W
  have d : Dense (⋂ i, S i) := dense_iInter_of_isOpen
    (fun i => by cases i with | inl a => exact op a | inr a => exact wo a)
    (fun i => by cases i with | inl a => exact den a | inr a => exact wd a)
  obtain ⟨f,hf⟩ := d.nonempty
  refine ⟨f,fun a => mem_iInter.mp hf (.inl a),fun i => dense_iff_inter_open.mpr ?_⟩
  rintro U hu ⟨x,hx⟩
  obtain ⟨V,hv,_,sub⟩ := (isBasis_countableBasis E).exists_subset_of_mem_open hx hu
  have hw : f ∈ W (i,⟨V,hv⟩) := mem_iInter.mp hf (.inr (i,⟨V,hv⟩))
  obtain ⟨n,hn⟩ := mem_iUnion.mp hw
  exact ⟨f (i,n),sub hn,⟨n,rfl⟩⟩

theorem separates {P : Type} [MetricSpace P] [CompactSpace P] {f : ℕ → C(P,ℝ)}
    (h : DenseRange f) (x y : P) (ne : x ≠ y) :
    ∃ n, f n x < 0 ∧ 0 < f n y := by
  let U := {g : C(P,ℝ) | g x < 0 ∧ 0 < g y}
  have ev (z : P) : Continuous fun g : C(P,ℝ) => g z :=
    continuous_id.eval continuous_const
  have ho : IsOpen U :=
    (isOpen_lt (ev x) (continuous_const (y := (0 : ℝ)))).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) (ev y))
  have hn : U.Nonempty := by
    refine ⟨⟨fun z => dist z x - dist z y,
      (continuous_id.dist continuous_const).sub (continuous_id.dist continuous_const)⟩,
      sub_neg.mpr ?_,sub_pos.mpr ?_⟩
    · rw [dist_self]
      exact dist_pos.mpr ne
    · rw [dist_self]
      exact dist_pos.mpr ne.symm
  obtain ⟨_,hx,n,rfl⟩ := dense_iff_inter_open.mp h U ho hn
  exact ⟨n,hx⟩

end Paper8.Fiber
