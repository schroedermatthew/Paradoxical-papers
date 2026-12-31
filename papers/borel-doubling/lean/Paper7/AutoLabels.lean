import Paper7.AutoGreedy

/-!
# Paper 7, §§8.1 and 9.1. Ranked labels in the chosen generators

Extract the increasing parent labels from the launch construction of §8.
For a fixed generating alphabet, keep the extra identity symbol used for
padding. The final words will omit it. For a suitable finite set of moves,
the packing labels themselves suffice.
-/

noncomputable section
open Classical Filter

namespace Paper7.Auto
open Pairing

variable {G X Y Z I : Type} [Group G] [MulAction G X]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Pointwise stabilization of locally constant choices. -/
def Stable (a : X → Y) : Prop :=
  ∃ b : ℕ → X → Y, (∀ n, IsLocallyConstant (b n)) ∧ ∀ x, ∀ᶠ n in atTop, b n x = a x

/-- Borel choices with the additional regularity in dimension zero. -/
def Regular (a : X → Y) : Prop := BorelChoice a ∧ (ZeroDimensionalSpace X → Stable a)

theorem Stable.regular {a : X → Y} (h : Stable a) : Regular a := by
  obtain ⟨b,hb,he⟩ := h
  exact ⟨borel_limit (fun n y => ((hb n).isClopen_fiber y).1.measurableSet) he,
    fun _ => ⟨b,hb,he⟩⟩

omit [BorelSpace X] in
theorem Regular.comp [Countable Y] {a : X → Y} (h : Regular a) (f : Y → Z) :
    Regular (f ∘ a) := by
  refine ⟨h.1.comp f, ?_⟩
  intro hz
  obtain ⟨b,hb,he⟩ := h.2 hz
  refine ⟨fun n => f ∘ b n, fun n => (hb n).comp f, fun x => ?_⟩
  filter_upwards [he x] with n hn
  exact congrArg f hn

variable [ContinuousConstSMul G X] [CompactSpace X] [T2Space X] [Nonempty X]

/-- §8.1. A fixed generating alphabet, padded by one identity, supplies
a parent label and rank satisfying the strict inequality everywhere. -/
theorem ranked_labels (s : I → G) (hgen : ∀ u : G, ∃ l : List I, (l.map s).prod = u)
    (no : ¬ Flow.HasProbability G X) :
    ∃ (a : X → Option I) (r : X → ℕ), Regular a ∧
      ∀ x, r x < r (parent (moves (pad s)) a x) := by
  by_cases h : ZeroDimensionalSpace X
  · obtain ⟨n,l,hl,hi⟩ := Flow.surplus_clopen no
    let := hl.range_finite.fintype
    let e := (Fintype.equivFin (Set.range l)).symm
    let L := fromPacking l e hi
    obtain ⟨d,P,p,hp⟩ := paths_of_generators (X := X) (pad s) none rfl (pad_gen s hgen) (labels l e)
    refine ⟨P.arrow L.arrow L.rank, _, Stable.regular ?_, P.increases _ _ L.strictly_increases⟩
    have hg : ∀ i, Continuous (moves (labels l e) i (X := X)).symm :=
      fun i => continuous_const_smul (labels l e i)⁻¹
    have hd : IsLocallyConstant L.d := packet_local l e hl
    let b := fun (k : ℕ) x => (L.guess k x,L.time k x)
    have hb (k) : IsLocallyConstant (b k) :=
      (L.guess_local hg hd k).prodMk (L.time_local hg hd k)
    have he (x) : ∀ᶠ k in atTop, b k x = (L.arrow x,L.rank x) := by
      filter_upwards [L.stabilizes x,eventually_ge_atTop (L.rank x)] with k ha hr
      exact Prod.ext ha (L.time_eq x hr)
    have hc (i t) : Continuous (P.loc i t).symm := by
      rw [hp]
      exact continuous_const_smul _
    let v := fun k x => ((b k x).1,fun u => b k (P.source x u))
    have hv (k) : IsLocallyConstant (v k) :=
      ((hb k).comp Prod.fst).prodMk (local_table (fun x u => b k (P.source x u))
        (fun u => (hb k).comp_continuous (hc u.1 u.2.val)))
    refine ⟨fun k => P.next ∘ v k,fun k => (hv k).comp P.next, fun x => ?_⟩
    filter_upwards [he x,eventually_all.mpr (fun u => he (P.source x u))] with k h1 h2
    have eq : v k x = P.data L.arrow L.rank x :=
      Prod.ext (congrArg (Prod.fst (β := ℕ)) h1) (funext h2)
    exact congrArg P.next eq
  · obtain ⟨n,l,hf,hm,hi⟩ := Flow.surplus_packs no
    let := hf.fintype
    let e := (Fintype.equivFin (Set.range l)).symm
    let L := fromPacking l e hi
    obtain ⟨d,P,p,hp⟩ := paths_of_generators (X := X) (pad s) none rfl (pad_gen s hgen) (labels l e)
    refine ⟨P.arrow L.arrow L.rank, _, ⟨?_,fun h' => (h h').elim⟩,
      P.increases _ _ L.strictly_increases⟩
    have hg : ∀ i, Measurable (moves (labels l e) i (X := X)).symm :=
      fun i => (continuous_const_smul (labels l e i)⁻¹).measurable
    have hd := packet_borel l e hm
    have ha := L.arrow_borel hg hd
    have hr := L.rank_borel hg hd
    have hc (i t) : Measurable (P.loc i t).symm := by
      rw [hp]
      exact (continuous_const_smul _).measurable
    have hh : BorelChoice (P.data L.arrow L.rank) :=
      ha.prod (borel_table (fun x u => (L.arrow (P.source x u),L.rank (P.source x u)))
        (fun u => (ha.prod hr).pre (hc u.1 u.2.val)))
    exact hh.comp P.next

/-- For the arbitrary-group statement take a finite move family directly
from the labels on the packing. -/
theorem some_ranked_labels (no : ¬ Flow.HasProbability G X) :
    ∃ (k : ℕ) (s : Fin k → G) (a : X → Fin k) (r : X → ℕ), Regular a ∧
      ∀ x, r x < r (parent (moves s) a x) := by
  by_cases h : ZeroDimensionalSpace X
  · obtain ⟨n,l,hl,hi⟩ := Flow.surplus_clopen no
    let := hl.range_finite.fintype
    let e := (Fintype.equivFin (Set.range l)).symm
    let L := fromPacking l e hi
    have hg : ∀ i, Continuous (moves (labels l e) i (X := X)).symm :=
      fun i => continuous_const_smul (labels l e i)⁻¹
    exact ⟨_,labels l e,L.arrow,L.rank,
      Stable.regular ⟨L.guess,L.guess_local hg (packet_local l e hl),L.stabilizes⟩,
      L.strictly_increases⟩
  · obtain ⟨n,l,hf,hm,hi⟩ := Flow.surplus_packs no
    let := hf.fintype
    let e := (Fintype.equivFin (Set.range l)).symm
    let L := fromPacking l e hi
    have hg : ∀ i, Measurable (moves (labels l e) i (X := X)).symm :=
      fun i => (continuous_const_smul (labels l e i)⁻¹).measurable
    exact ⟨_,labels l e,L.arrow,L.rank,
      ⟨L.arrow_borel hg (packet_borel l e hm),fun h' => (h h').elim⟩, L.strictly_increases⟩

end Paper7.Auto

