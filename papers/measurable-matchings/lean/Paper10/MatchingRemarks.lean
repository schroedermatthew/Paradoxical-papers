import Paper10.Signless
import Paper10.CliqueMatching

/-! Two observations from §§10.3 and 10.4 of Paper 10. -/

namespace Paper10
open MeasureTheory Set
open scoped ENNReal

/-- The Borel matching from §1.1 gives a nonzero symmetric square-integrable
edge function with zero vertex sums almost everywhere. -/
theorem edge_witness {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {μ : Measure X} [IsProbabilityMeasure μ] {R : MPRel μ}
    {G : SimpleGraph X} {d : ℕ} (hG : R.IsGraph G)
    (hreg : ∀ x, deg G x = d) (hd : 2 ≤ d) {m : X → X} (hm : IsMatching G m)
    (hmm : Measurable m) (hcov : ∀ᵐ x ∂μ, m x ≠ x) :
    let g := fun e => edgeInd m e - 1 / (d : ℝ)
    Measurable g ∧ (∀ x y, g (x,y) = g (y,x)) ∧ MemLp g 2 (edgeMeasure hG) ∧
      (∫ e, g e ^ 2 ∂edgeMeasure hG) ≠ 0 ∧ ∀ᵐ x ∂μ, sumAt G g x = 0 := by
  classical
  intro g
  have := isFiniteKernel_nb hG fun x => (hreg x).le
  have hν : IsFiniteMeasure (edgeMeasure hG) := by rw [edgeMeasure]; infer_instance
  have hI : Measurable (edgeInd m) := by
    exact Measurable.ite ((hmm.comp measurable_fst).eq measurable_snd).setOf measurable_const measurable_const
  have hg : Measurable g := hI.sub measurable_const
  have hgL : MemLp g 2 (edgeMeasure hG) := by
    refine MemLp.of_bound hg.aestronglyMeasurable (1 + |1 / (d : ℝ)|) (Filter.Eventually.of_forall fun e => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    rw [edgeInd]
    split_ifs <;> norm_num
  obtain ⟨hB,hne⟩ := sumAt_matching hG hreg hd hm hcov
  refine ⟨hg, fun x y => ?_, hgL, ?_, hB⟩
  · simp only [g,edgeInd]
    rw [show (m x = y) = (m y = x) from propext hm.eq_iff]
  · intro hzero
    have haz := (integral_eq_zero_iff_of_nonneg (fun e => sq_nonneg (g e)) hgL.integrable_sq).1 hzero
    have h0 : edgeMeasure hG univ = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [haz] with e he
      exact fun _ => (pow_ne_zero 2 (hne e)) he
    have hmap := congrArg (fun ν : Measure X => ν univ) (map_fst_edge hG hreg)
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, h0,
      _root_.smul_apply, smul_eq_mul, measure_univ, mul_one] at hmap
    exact (Nat.ne_of_gt (show 0 < d by omega)) (by exact_mod_cast hmap.symm)

/-- Any symmetric selection of one or three incident edges at each vertex
extends to a perfect matching with exactly these external edges. -/
theorem selected_extension {X : Type*} [MeasurableSpace X] {G : SimpleGraph X}
    {ℓ : X → X → Fin 4} (hℓ : IsLabeling G ℓ) {port : Fin 4 → Fin 5}
    (hi : Function.Injective port) (S : X → X → Prop)
    (hs : ∀ x y, S x y → S y x) (ha : ∀ x y, S x y → G.Adj x y)
    (hc : ∀ x, {y | S x y}.ncard = 1 ∨ {y | S x y}.ncard = 3) :
    ∃ m, IsMatching (Paper10.replace G ℓ ⊤ port) m ∧ (∀ q, m q ≠ q) ∧
      (∀ x y, S x y → m (x, port (ℓ x y)) = (y, port (ℓ y x))) ∧
      ∀ x u, (m (x,u)).1 ≠ x → S x (m (x,u)).1 := by
  classical
  let U : X → Set (Fin 5) := fun x => (fun y => port (ℓ x y)) '' {y | S x y}
  have unique : ∀ {x y z}, S x y → S x z → port (ℓ x y) = port (ℓ x z) → y = z :=
    fun a b e => hℓ.injOn (ha _ _ a) (ha _ _ b) (hi e)
  have even : ∀ x, Even ((U x)ᶜ.toFinset.card) := by
    intro x
    have he : (U x).ncard = {y | S x y}.ncard :=
      InjOn.ncard_image fun y hy z hz e => unique hy hz e
    have h := ncard_add_ncard_compl (U x)
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, he] at h
    rw [← ncard_eq_toFinset_card', Nat.even_iff]
    rcases hc x with h' | h' <;> omega
  choose pairing ok using fun (s : Finset (Fin 5)) (h : Even s.card) =>
    exists_involution s h
  let pair (x : X) := pairing (U x)ᶜ.toFinset (even x)
  have hp := fun x => ok (U x)ᶜ.toFinset (even x)
  have hp' : ∀ x u, u ∉ U x → pair x u ∉ U x ∧ pair x u ≠ u ∧ pair x (pair x u) = u := by
    simpa only [Set.mem_toFinset, Set.mem_compl_iff] using hp
  let m : X × Fin 5 → X × Fin 5 := fun q =>
    if h : q.2 ∈ U q.1 then (h.choose, port (ℓ h.choose q.1)) else (q.1, pair q.1 q.2)
  have outer : ∀ x y, S x y → m (x, port (ℓ x y)) = (y, port (ℓ y x)) := by
    intro x y e
    have h : port (ℓ x y) ∈ U x := ⟨y,e,rfl⟩
    change (if z : port (ℓ x y) ∈ U x then (z.choose, port (ℓ z.choose x)) else _) = _
    rw [dite_eq_left h, unique h.choose_spec.1 e h.choose_spec.2]
  have inner : ∀ x u, u ∉ U x → m (x,u) = (x,pair x u) := by
    intro x u h
    simp only [m, dite_eq_right h]
  have edges : ∀ q, (Paper10.replace G ℓ ⊤ port).Adj q (m q) := by
    rintro ⟨x,u⟩
    by_cases h : u ∈ U x
    · obtain ⟨y,e,rfl⟩ := h
      rw [outer _ _ e]
      exact .inr ⟨ha _ _ e,rfl,rfl⟩
    · rw [inner _ _ h]
      exact .inl ⟨rfl,(SimpleGraph.top_adj _ _).2 (hp' x u h).2.1.symm⟩
  refine ⟨m, ⟨?_, fun q _ => edges q⟩,fun q => (edges q).ne.symm,outer,?_⟩
  · rintro ⟨x,u⟩
    by_cases h : u ∈ U x
    · obtain ⟨y,e,rfl⟩ := h
      rw [outer _ _ e,outer _ _ (hs _ _ e)]
    · obtain ⟨h',_,h''⟩ := hp' x u h
      rw [inner _ _ h,inner _ _ h',h'']
  · intro x u
    by_cases h : u ∈ U x
    · obtain ⟨y,e,rfl⟩ := h
      rw [outer _ _ e]
      exact fun _ => e
    · rw [inner _ _ h]
      exact fun h' => False.elim (h' rfl)

end Paper10
