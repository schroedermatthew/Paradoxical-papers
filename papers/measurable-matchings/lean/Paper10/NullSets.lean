import Paper10.Borel
import Paper10.Cuts

/-!
# Paper 10: removal of a null set (Section 2)

If a null set is removed from the space, all components that meet it are removed as well. Together they form a null set `Z` that is a
union of classes. Instead of passing to the subspace we delete all edges of `Z`. This changes neither the edge measure nor the number
of odd components, and no point of `Z` belongs to an alternating path of positive length any more.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {A B Z : Set X} {x y : X} {m : X → X}

/-- A property that holds almost everywhere holds outside a Borel null set that is a union of classes. -/
theorem MPRel.exists_null [MeasurableEq X] (R : MPRel μ) {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∃ Z, MeasurableSet Z ∧ μ Z = 0 ∧ (∀ x y, R.r x y → x ∈ Z → y ∈ Z) ∧ ∀ x ∉ Z, P x := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨{x | ∃ y, R.r x y ∧ y ∈ N}, ?_, ?_, ?_, ?_⟩
  · exact (R.measurable_exists (Q := fun _ y => y ∈ N) measurable_id (h2.mem.comp measurable_snd)).setOf
  · have h4 := R.ae_class (measure_eq_zero_iff_ae_notMem.1 h3)
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h4] with x hx ⟨y, hy, hyN⟩
    exact hx y hy hyN
  · rintro x y hxy ⟨z, hz, hzN⟩
    exact ⟨z, R.trans (R.symm hxy) hz, hzN⟩
  · intro x hx
    by_contra hP
    exact hx ⟨x, R.refl x, h1 hP⟩

section

variable (hG : R.IsGraph G) (hZ : ∀ x y, R.r x y → x ∈ Z → y ∈ Z)
include hG hZ

theorem neighborSet_del (hx : x ∉ Z) : (del G Z).neighborSet x = G.neighborSet x := by
  ext y
  exact ⟨fun h => h.1, fun h => ⟨h, hx, fun hy => hx (hZ y x (R.symm (hG.rel h)) hy)⟩⟩

theorem comp_del (hx : x ∉ Z) : comp (del G Z) A x = comp G A x := by
  refine Subset.antisymm ?_ ?_
  · intro y h
    exact SimpleGraph.Reachable.mono (G := del (del G Z) A) (G' := del G A)
      (fun _ _ (e : (del (del G Z) A).Adj _ _) => ⟨e.1.1, e.2⟩) h
  · rintro y ⟨p⟩
    induction p with
    | nil => exact mem_comp_self
    | cons e _ ih =>
      have h1 := fun hy => hx (hZ _ _ (R.symm (hG.rel e.1)) hy)
      exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable (G := del (del G Z) A) ⟨⟨e.1, hx, h1⟩, e.2⟩) (ih h1)

variable (hZ0 : μ Z = 0)
include hZ0

theorem cut_del : cut μ (del G Z) A B = cut μ G A B := by
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with x hx
  rw [neighborSet_del hG hZ hx]

theorem cost_del : cost (del G Z) =ᵐ[μ] cost G := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with x hx
  rw [cost, cost, deg, deg, neighborSet_del hG hZ hx]

theorem omega_del [MeasurableEq X] (hZm : MeasurableSet Z) (hA : MeasurableSet A) : omega μ (del G Z) A = omega μ G A := by
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with x hx
  rw [(isFam_oddComps (hG.del hZm) hA).tsum_eq, (isFam_oddComps hG hA).tsum_eq]
  have h1 : x ∈ ⋃₀ oddComps (del G Z) A ↔ x ∈ ⋃₀ oddComps G A := by
    rw [sUnion_oddComps, sUnion_oddComps]
    change (x ∉ A ∧ (comp (del G Z) A x).Finite ∧ Odd (comp (del G Z) A x).ncard) ↔ _
    rw [comp_del hG hZ hx]
    exact Iff.rfl
  by_cases h2 : x ∈ ⋃₀ oddComps G A
  · rw [indicator_of_mem h2, indicator_of_mem (h1.2 h2)]
    obtain ⟨K, hK, hxK⟩ := h2
    obtain ⟨L, hL, hxL⟩ := h1.2 ⟨K, hK, hxK⟩
    rw [(isFam_oddComps (hG.del hZm) hA).setOf_eq hL hxL, (isFam_oddComps hG hA).setOf_eq hK hxK, (mem_oddComps_iff hL hxL).2,
      (mem_oddComps_iff hK hxK).2, comp_del hG hZ hx]
  · rw [indicator_of_notMem h2, indicator_of_notMem fun h => h2 (h1.1 h)]

theorem Expands.del {c₀ : ℝ} (h : Expands μ G c₀) : Expands μ (Paper10.del G Z) c₀ := fun A hA => by
  rw [cut_del hG hZ hZ0]; exact h A hA

theorem StrictTutte.del [MeasurableEq X] {c : ℝ} (hZm : MeasurableSet Z) (h : StrictTutte μ G c) : StrictTutte μ (Paper10.del G Z) c :=
  fun A hA => by rw [omega_del hG hZ hZ0 hZm hA]; exact h A hA

end

theorem avg_congr {f f' : X → ℕ} (h : f =ᵐ[μ] f') : avg μ f = avg μ f' := by
  have h1 : fstar μ f = fstar μ f' := by
    funext r
    refine tsum_congr fun a => ?_
    have h2 : μ.real {x | a < f x} = μ.real {x | a < f' x} := measureReal_congr (by
      filter_upwards [h] with x hx
      rw [hx])
    have h3 : μ.real {x | a ≤ f x} = μ.real {x | a ≤ f' x} := measureReal_congr (by
      filter_upwards [h] with x hx
      rw [hx])
    rw [h2, h3]
  funext j
  rw [avg, avg, h1]

open Classical in
/-- The matching without its edges in `Z`. -/
noncomputable def cutOff (Z : Set X) (m : X → X) (x : X) : X := if x ∈ Z then x else m x

theorem cutOff_of_mem (h : x ∈ Z) : cutOff Z m x = x := ite_eq_left h

theorem cutOff_of_notMem (h : x ∉ Z) : cutOff Z m x = m x := ite_eq_right h

theorem measurable_cutOff (hZm : MeasurableSet Z) (hm : Measurable m) : Measurable (cutOff Z m) :=
  Measurable.ite hZm measurable_id hm

theorem IsMatching.cutOff (hG : R.IsGraph G) (hZ : ∀ x y, R.r x y → x ∈ Z → y ∈ Z) (hm : IsMatching G m) :
    IsMatching (del G Z) (cutOff Z m) := by
  have h1 : ∀ x ∉ Z, m x ∉ Z := fun x hx h => hx (hZ _ _ (R.symm (hm.rel hG x)) h)
  constructor
  · intro x
    by_cases hx : x ∈ Z
    · rw [cutOff_of_mem hx, cutOff_of_mem hx]
    · rw [cutOff_of_notMem hx, cutOff_of_notMem (h1 x hx), hm.invol]
  · intro x h
    by_cases hx : x ∈ Z
    · exact absurd (cutOff_of_mem hx) h
    · rw [cutOff_of_notMem hx] at h ⊢
      exact ⟨hm.adj x h, hx, h1 x hx⟩

/-- An alternating path of positive length for the reduced graph and matching avoids `Z`, and it is an alternating path of `G`. -/
theorem Alt.of_cutOff {s l : ℕ} {p : ℕ → X} (h : Alt (del G Z) (cutOff Z m) univ s p l) (hl : 0 < l) :
    Alt G m univ s p l ∧ ∀ i ≤ l, p i ∉ Z := by
  have h1 : ∀ i ≤ l, p i ∉ Z := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · have := (h.adj (i - 1) (by omega)).2.2
      rwa [Nat.sub_add_cancel hl] at this
    · exact (h.adj i hi).2.1
  exact ⟨⟨h.mem, h.inj, fun i hi => (h.adj i hi).1, fun i hi => by rw [← h.alt i hi, cutOff_of_notMem (h1 i hi.le)]⟩, h1⟩

/-- Conversely, an alternating path of `G` that avoids `Z` is an alternating path of the reduced graph. -/
theorem Alt.cutOff {s l : ℕ} {p : ℕ → X} (h : Alt G m univ s p l) (h1 : ∀ i ≤ l, p i ∉ Z) :
    Alt (del G Z) (cutOff Z m) univ s p l :=
  ⟨h.mem, h.inj, fun i hi => ⟨h.adj i hi, h1 i hi.le, h1 (i + 1) hi⟩, fun i hi => by rw [← h.alt i hi, cutOff_of_notMem (h1 i hi.le)]⟩

end Paper10
