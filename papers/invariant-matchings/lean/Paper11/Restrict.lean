import Paper11.NameLoads
import Paper11.Relative

/-!
# Paper 11: the graph on an invariant set (Corollary C)

An invariant set is a union of components. The graph on it has the same colors, with the relative topology and the relative Borel sets. A load on the set is a load on the whole space
after extension by zero, and a load that is relatively locally constant on the set gives relatively clopen instructions.
-/

namespace Paper11

open Set Paper3 Filter Topology

variable {V I : Type*} [TopologicalSpace V]

/-- The set contains the partners of its points: it is a union of components. -/
def Invariant (G : ColorGraph V I) (W : Set V) : Prop := ∀ i, ∀ x ∈ G.active i, x ∈ W → G.turn i x ∈ W

theorem Invariant.iff {G : ColorGraph V I} {W : Set V} (h : Invariant G W) {i : I} {x : V} (hx : x ∈ G.active i) : G.turn i x ∈ W ↔ x ∈ W :=
  ⟨fun h1 => by have h2 := h i _ (G.stays i x hx) h1; rwa [G.invol] at h2, h i x hx⟩

/-- An invariant set is a union of components. -/
theorem invariant_iff_components {G : ColorGraph V I} {W : Set V} : Invariant G W ↔ ∀ x ∈ W, ∀ y, G.toSimpleGraph.Reachable x y → y ∈ W := by
  constructor
  · intro h x hx y hxy
    obtain ⟨w⟩ := hxy
    induction w with
    | nil => exact hx
    | cons hadj _ ih =>
      obtain ⟨i, hi, rfl⟩ := hadj
      exact ih (h i _ hi hx)
  · exact fun h i x hx hxW => h x hxW _ (SimpleGraph.Adj.reachable ⟨i, hx, rfl⟩)

section Restrict

variable (G : ColorGraph V I) (W : Set V) (hW : Invariant G W)

open Classical in
/-- The partner of a point of the invariant set. -/
noncomputable def turnOn (i : I) (x : W) : W := if h : x.1 ∈ G.active i then ⟨G.turn i x.1, hW i x.1 h x.2⟩ else x

theorem turnOn_of_mem {i : I} {x : W} (h : x.1 ∈ G.active i) : (turnOn G W hW i x).1 = G.turn i x.1 := by rw [turnOn, dite_eq_left h]
theorem turnOn_of_notMem {i : I} {x : W} (h : x.1 ∉ G.active i) : turnOn G W hW i x = x := dite_eq_right h

theorem turnOn_turnOn (i : I) (x : W) : turnOn G W hW i (turnOn G W hW i x) = x := by
  by_cases h : x.1 ∈ G.active i
  · have h1 := turnOn_of_mem G W hW h
    have h2 : (turnOn G W hW i x).1 ∈ G.active i := by rw [h1]; exact G.stays i _ h
    exact Subtype.ext (by rw [turnOn_of_mem G W hW h2, h1, G.invol])
  · rw [turnOn_of_notMem G W hW h, turnOn_of_notMem G W hW h]

theorem continuous_turnOn (i : I) : Continuous (turnOn G W hW i) := continuous_iff_continuousAt.2 fun x => by
  by_cases h : x.1 ∈ G.active i
  · rw [ContinuousAt, tendsto_subtype_rng]
    refine (((G.turn i).continuous.comp continuous_subtypeVal).continuousAt (x := x)).tendsto.congr' ?_ |>.trans (by rw [turnOn_of_mem G W hW h]; exact le_rfl)
    filter_upwards [((G.active_clopen i).2.preimage continuous_subtypeVal).mem_nhds h] with y hy
    exact (turnOn_of_mem G W hW hy).symm
  · refine continuousAt_id.congr ?_
    filter_upwards [((G.active_clopen i).1.isOpen_compl.preimage continuous_subtypeVal).mem_nhds h] with y hy
    exact (turnOn_of_notMem G W hW hy).symm

/-- **The graph on an invariant set.** -/
noncomputable def restrict : ColorGraph W I where
  side x := G.side x.1
  side_lc := G.side_lc.comp_continuous continuous_subtypeVal
  active i := Subtype.val ⁻¹' G.active i
  active_clopen i := (G.active_clopen i).preimage continuous_subtypeVal
  turn i := ⟨⟨turnOn G W hW i, turnOn G W hW i, turnOn_turnOn G W hW i, turnOn_turnOn G W hW i⟩, continuous_turnOn G W hW i, continuous_turnOn G W hW i⟩
  invol := turnOn_turnOn G W hW
  stays i x hx := by
    change (turnOn G W hW i x).1 ∈ G.active i
    rw [turnOn_of_mem G W hW hx]; exact G.stays i _ hx
  changes i x hx := by
    change G.side (turnOn G W hW i x).1 = _
    rw [turnOn_of_mem G W hW hx]; exact G.changes i _ hx
  unique x i j hi hj h := by
    have h1 : (turnOn G W hW i x).1 = (turnOn G W hW j x).1 := congrArg Subtype.val h
    rw [turnOn_of_mem G W hW hi, turnOn_of_mem G W hW hj] at h1
    exact G.unique x.1 i j hi hj h1

theorem restrict_turn {i : I} {x : W} (h : x.1 ∈ G.active i) : ((restrict G W hW).turn i x).1 = G.turn i x.1 := turnOn_of_mem G W hW h

open Classical in
/-- The extension of a load by zero. -/
noncomputable def extendLoad (ℓ : W → I → ℕ) (x : V) (i : I) : ℕ := if h : x ∈ W then ℓ ⟨x, h⟩ i else 0

variable {G W hW}

theorem extendLoad_of_mem {ℓ : W → I → ℕ} {x : V} (h : x ∈ W) (i : I) : extendLoad W ℓ x i = ℓ ⟨x, h⟩ i := dite_eq_left h
theorem extendLoad_of_notMem {ℓ : W → I → ℕ} {x : V} (h : x ∉ W) (i : I) : extendLoad W ℓ x i = 0 := dite_eq_right h

/-- The extension by zero is a load on the whole space. -/
theorem valid_extendLoad {ℓ : W → I → ℕ} (hℓ : (restrict G W hW).ValidLoad ℓ) : G.ValidLoad (extendLoad W ℓ) where
  off x i hi := by
    by_cases h : x ∈ W
    · rw [extendLoad_of_mem h]; exact hℓ.off ⟨x, h⟩ i hi
    · exact extendLoad_of_notMem h i
  symm x i hi := by
    by_cases h : x ∈ W
    · have h1 : (restrict G W hW).turn i ⟨x, h⟩ = ⟨G.turn i x, (hW.iff hi).2 h⟩ := Subtype.ext (restrict_turn G W hW hi)
      rw [extendLoad_of_mem h, extendLoad_of_mem ((hW.iff hi).2 h)]
      exact (congrArg (fun v => ℓ v i) h1).symm.trans (hℓ.symm ⟨x, h⟩ i hi)
    · rw [extendLoad_of_notMem h, extendLoad_of_notMem fun h1 => h ((hW.iff hi).1 h1)]

/-- The extension by zero of a Borel load on a Borel set is Borel. -/
theorem borel_extendLoad [MeasurableSpace V] [Finite I] {ℓ : W → I → ℕ} (hm : MeasurableSet W) (hℓ : IsBorelMap ℓ) (i : I) : Measurable fun x => extendLoad W ℓ x i := by
  classical
  exact Measurable.dite (isBorelMap_iff_measurable.1 (hℓ.eval i)) measurable_const hm

/-- A function that is relatively locally constant on a set is locally constant on this set with the relative topology. -/
theorem lc_of_relLC {α : Type*} {f : V → α} (h : RelLC W f) : IsLocallyConstant fun x : W => f x.1 := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h1 := h x.1 x.2
  rw [← map_nhds_subtypeVal] at h1
  exact h1

/-- A load on the whole space that has all sums `k` on the invariant set gives a perfect load on this set. -/
theorem perfect_restrict [Fintype I] {ℓ : V → I → ℕ} (hℓ : G.ValidLoad ℓ) {k : ℕ} (hk : ∀ x ∈ W, ∑ i, ℓ x i = k) : (restrict G W hW).PerfectLoad k fun x => ℓ x.1 where
  off x i hi := hℓ.off x.1 i hi
  symm x i hi := by
    rw [restrict_turn G W hW hi]; exact hℓ.symm x.1 i hi
  total x := hk x.1 x.2

end Restrict

namespace Paint

variable {I X C : Type} [TopologicalSpace X] [Fintype I] [Fintype C] {M : Sys I X} (Q : Paint M C) (hM : M.Top) (hF : M.Forest)

/-- **Relatively clopen instructions on an invariant set** from a load on the names that is relatively locally constant there. -/
theorem clopen_restrict {W : Set X} (hW : Invariant (Q.graph hM hF) W) {k : ℕ} {f : I → X → ℕ} (hf : IsLoad M f) (hk : ∀ x ∈ W, ∑ i, f i x = k) (hlc : ∀ i, RelLC W (f i)) :
    k ∈ (restrict (Q.graph hM hF) W hW).clopenPerfect := by
  rw [ColorGraph.mem_clopenPerfect_iff_load]
  refine ⟨fun x => Q.toColors f x.1, perfect_restrict (Q.valid_toColors hM hF hf) fun x hx => by rw [Q.sum_toColors hf]; exact hk x hx, ?_⟩
  exact lc_of_relLC (Q.reg_toColors (R := fun f => RelLC W f) hM ⟨fun F _ _ ha hb => (RelLC.of_lc ha).comb F hb, fun h => RelLC.pi h⟩ hlc)

/-- **A Borel cover on an invariant Borel set** gives a load on the names of the whole space, bounded by `k`, with the sums of a cover on the set. -/
theorem load_of_restrict [MeasurableSpace X] [BorelSpace X] {W : Set X} (hW : Invariant (Q.graph hM hF) W) (hm : MeasurableSet W) {s : Bool} {k : ℕ}
    (hk : k ∈ (restrict (Q.graph hM hF) W hW).borelSide s) : ∃ f : I → X → ℕ, IsLoad M f ∧ (∀ i x, f i x ≤ k) ∧ (∀ i, Measurable (f i)) ∧
      (∀ x ∈ W, Q.side x = s → k ≤ ∑ i, f i x) ∧ ∀ x ∈ W, Q.side x = !s → ∑ i, f i x ≤ k := by
  rw [ColorGraph.mem_borelSide_iff_load] at hk
  obtain ⟨ℓ, h1, h2⟩ := hk
  have hv := valid_extendLoad (hW := hW) h1.toValidLoad
  have hsum : ∀ x (hx : x ∈ W), ∑ i, Q.toNames (extendLoad W ℓ) i x = ∑ c, ℓ ⟨x, hx⟩ c := fun x hx => by
    rw [Q.sum_toNames hM hF hv]; exact Finset.sum_congr rfl fun c _ => extendLoad_of_mem hx c
  have hload := Q.isLoad_toNames hM hF hv
  refine ⟨Q.toNames (extendLoad W ℓ), hload, fun i x => ?_, fun i => ?_, fun x hx hs => ?_, fun x hx hs => ?_⟩
  · -- the bound
    have h3 : ∀ y ∈ W, Q.side y = !s → Q.toNames (extendLoad W ℓ) i y ≤ k := fun y hy hs =>
      (Finset.single_le_sum (f := fun j => Q.toNames (extendLoad W ℓ) j y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by rw [hsum y hy]; exact h1.target ⟨y, hy⟩ hs)
    by_cases hx : x ∈ W
    · by_cases hs : Q.side x = !s
      · exact h3 x hx hs
      · by_cases ha : x ∈ M.act i
        · rw [← hload.inv i x ha]
          have h4 : M.t i x ∈ W := by
            have h5 := hW (Q.col i x) x ⟨i, ha, rfl⟩ hx
            rwa [show (Q.graph hM hF).turn (Q.col i x) x = M.t i x from Q.turn_eq hM hF ha] at h5
          exact h3 _ h4 (by rw [Q.changes i x ha]; cases h6 : Q.side x <;> cases s <;> simp_all)
        · rw [hload.off i x ha]; exact Nat.zero_le _
    · have h4 : Q.toNames (extendLoad W ℓ) i x = 0 := by
        rw [toNames]
        by_cases ha : x ∈ M.act i
        · rw [ite_eq_left ha]; exact extendLoad_of_notMem hx _
        · exact ite_eq_right ha
      rw [h4]; exact Nat.zero_le _
  · refine isBorelMap_iff_measurable.1 (Q.reg_toNames (R := fun f => IsBorelMap f) hM isReg_borel ?_ i)
    exact isBorelMap_pi fun c => isBorelMap_iff_measurable.2 (borel_extendLoad hm h2 c)
  · rw [hsum x hx]; exact h1.source ⟨x, hx⟩ hs
  · rw [hsum x hx]; exact h1.target ⟨x, hx⟩ hs

end Paint

end Paper11
