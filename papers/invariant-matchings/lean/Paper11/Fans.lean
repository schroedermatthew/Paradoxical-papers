import Mathlib.Topology.ClopenBox
import Mathlib.Topology.MetricSpace.Thickening
import Paper11.FillHomeo
import Paper11.SwapSpace

/-!
# Paper 11: maps that respect the slices (Section 7.3, the argument of Lemma 13)

A fan is a clopen set `whole` that consists of clopen slices `sl 0, sl 1, …` and a part at infinity, a copy of a space `E`. A map `ret` onto `E` describes the
convergence: a clopen set meets all but finitely many slices in the lift of its part at infinity. Take two fans in one space and a homeomorphism `g` of their
parts at infinity. We choose swaps of the slices that follow `g`. Together with `g` they give one swap of the two fans, and it stays continuous if the swaps
of the slices are changed by a small amount that tends to zero.
-/

namespace Paper11

open Set Function Filter Topology

/-- A clopen set that consists of slices converging to a part at infinity. -/
structure Fan (X E : Type*) [TopologicalSpace X] [TopologicalSpace E] where
  whole : Set X
  sl : ℕ → Set X
  inf : E → X
  ret : X → E
  isClopen_whole : IsClopen whole
  isClopen_sl : ∀ n, IsClopen (sl n)
  sl_subset : ∀ n, sl n ⊆ whole
  sl_disjoint : Pairwise (Disjoint on sl)
  inf_mem : ∀ e, inf e ∈ whole
  inf_notMem : ∀ e n, inf e ∉ sl n
  cover : ∀ x ∈ whole, (∃ e, x = inf e) ∨ ∃ n, x ∈ sl n
  cont_inf : Continuous inf
  cont_ret : ContinuousOn ret whole
  ret_inf : ∀ e, ret (inf e) = e
  tail : ∀ U, IsClopen U → ∀ᶠ n in atTop, ∀ x ∈ sl n, (x ∈ U ↔ inf (ret x) ∈ U)

namespace Fan

variable {X E E' : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace E'] (F : Fan X E) (F' : Fan X E')

/-- The points over a subset of the part at infinity. -/
def over (V : Set E) : Set X := F.whole ∩ F.ret ⁻¹' V

/-- The lift of a set to the slice `n`. -/
def lift (V : Set E) (n : ℕ) : Set X := F.sl n ∩ F.ret ⁻¹' V

theorem isClopen_over {V : Set E} (hV : IsClopen V) : IsClopen (F.over V) :=
  ⟨F.cont_ret.preimage_isClosed_of_isClosed F.isClopen_whole.1 hV.1, F.cont_ret.isOpen_inter_preimage F.isClopen_whole.2 hV.2⟩

theorem lift_eq (V : Set E) (n : ℕ) : F.lift V n = F.over V ∩ F.sl n := by
  ext x; exact ⟨fun h => ⟨⟨F.sl_subset n h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

theorem isClopen_lift {V : Set E} (hV : IsClopen V) (n : ℕ) : IsClopen (F.lift V n) := by
  rw [lift_eq]; exact (F.isClopen_over hV).inter (F.isClopen_sl n)

/-- The swaps `θ n` of the slices follow the map `g` of the parts at infinity. -/
def Follows (g : E ≃ₜ E') (θ : ℕ → X → X) : Prop := ∀ W : Set E', IsClopen W → ∀ᶠ n in atTop, ∀ x ∈ F.sl n, (F'.ret (θ n x) ∈ W ↔ g (F.ret x) ∈ W)

variable {F F'} {g : E ≃ₜ E'} {θ : ℕ → X → X}

theorem Follows.symm (h : Follows F F' g θ) (hθ : ∀ n, IsSwap (F.sl n) (F'.sl n) (θ n)) : Follows F' F g.symm θ := fun V hV => by
  filter_upwards [h (g '' V) ⟨g.isClosedMap _ hV.1, g.isOpenMap _ hV.2⟩] with n hn
  intro x hx
  have h1 := hn (θ n x) ((hθ n).right x hx)
  rw [(hθ n).invol] at h1
  have h2 : ∀ e : E, g e ∈ g '' V ↔ e ∈ V := fun e => g.injective.mem_set_image
  rw [h2] at h1
  rw [← h1]
  constructor
  · rintro ⟨e, he, h3⟩; rw [← h3, g.symm_apply_apply]; exact he
  · intro h3; exact ⟨g.symm (F'.ret x), h3, g.apply_symm_apply _⟩

open Classical in
/-- The swaps of the slices together with the map at infinity. -/
noncomputable def join (F : Fan X E) (F' : Fan X E') (g : E ≃ₜ E') (θ : ℕ → X → X) (x : X) : X :=
  if h : ∃ n, x ∈ F.sl n ∪ F'.sl n then θ h.choose x
  else if x ∈ F.whole then F'.inf (g (F.ret x)) else if x ∈ F'.whole then F.inf (g.symm (F'.ret x)) else x

variable (hd : Disjoint F.whole F'.whole)
include hd

theorem join_slice {n : ℕ} {x : X} (h : x ∈ F.sl n ∪ F'.sl n) : join F F' g θ x = θ n x := by
  have h1 : ∃ n, x ∈ F.sl n ∪ F'.sl n := ⟨n, h⟩
  rw [join, dite_eq_left h1]
  have h2 : h1.choose = n := by
    by_contra hne
    rcases h1.choose_spec with h3 | h3 <;> rcases h with h4 | h4
    · exact disjoint_left.1 (F.sl_disjoint hne) h3 h4
    · exact disjoint_left.1 hd (F.sl_subset _ h3) (F'.sl_subset _ h4)
    · exact disjoint_left.1 hd (F.sl_subset _ h4) (F'.sl_subset _ h3)
    · exact disjoint_left.1 (F'.sl_disjoint hne) h3 h4
  rw [h2]

theorem inf_notMem_slices (e : E) : ¬ ∃ n, F.inf e ∈ F.sl n ∪ F'.sl n := by
  rintro ⟨n, h | h⟩
  · exact F.inf_notMem e n h
  · exact disjoint_left.1 hd (F.inf_mem e) (F'.sl_subset n h)

theorem inf_notMem_slices' (e : E') : ¬ ∃ n, F'.inf e ∈ F.sl n ∪ F'.sl n := by
  rintro ⟨n, h | h⟩
  · exact disjoint_left.1 hd (F.sl_subset n h) (F'.inf_mem e)
  · exact F'.inf_notMem e n h

theorem join_inf (e : E) : join F F' g θ (F.inf e) = F'.inf (g e) := by
  rw [join, dite_eq_right (inf_notMem_slices hd e), ite_eq_left (F.inf_mem e), F.ret_inf]

theorem join_inf' (e : E') : join F F' g θ (F'.inf e) = F.inf (g.symm e) := by
  rw [join, dite_eq_right (inf_notMem_slices' hd e), ite_eq_right fun h => disjoint_left.1 hd h (F'.inf_mem e), ite_eq_left (F'.inf_mem e), F'.ret_inf]

theorem join_off {x : X} (h : x ∉ F.whole) (h' : x ∉ F'.whole) : join F F' g θ x = x := by
  rw [join, dite_eq_right, ite_eq_right h, ite_eq_right h']
  rintro ⟨n, h1 | h1⟩
  · exact h (F.sl_subset n h1)
  · exact h' (F'.sl_subset n h1)

/-- The joined map is continuous at the points at infinity of the first fan. -/
theorem continuousAt_join_inf [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] (hθ : ∀ n, IsSwap (F.sl n) (F'.sl n) (θ n))
    (hf : Follows F F' g θ) (e : E) : ContinuousAt (join F F' g θ) (F.inf e) := by
  rw [ContinuousAt, join_inf hd, tendsto_def]
  intro O' hO'
  obtain ⟨O, hO, heO, hOO⟩ := (isTopologicalBasis_isClopen (X := X)).mem_nhds_iff.1 hO'
  have hO : IsClopen O := hO
  let W : Set E' := F'.inf ⁻¹' O
  have hW : IsClopen W := hO.preimage F'.cont_inf
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((F'.tail O hO).and (hf W hW))
  -- a neighborhood that avoids the first slices
  have h1 : IsOpen (F.over (g ⁻¹' W) \ ⋃ n ∈ Finset.range N, F.sl n) :=
    (F.isClopen_over (hW.preimage g.continuous)).2.sdiff (isClopen_biUnion_finset fun n _ => F.isClopen_sl n).1
  have h2 : F.inf e ∈ F.over (g ⁻¹' W) \ ⋃ n ∈ Finset.range N, F.sl n := by
    refine ⟨⟨F.inf_mem e, ?_⟩, fun h => ?_⟩
    · rw [mem_preimage, F.ret_inf]; exact heO
    · obtain ⟨n, -, hn⟩ := mem_iUnion₂.1 h; exact F.inf_notMem e n hn
  filter_upwards [h1.mem_nhds h2] with x hx
  refine hOO ?_
  rcases F.cover x hx.1.1 with ⟨e', rfl⟩ | ⟨n, hn⟩
  · rw [join_inf hd]
    have h3 := hx.1.2
    rwa [mem_preimage, F.ret_inf] at h3
  · have hnN : N ≤ n := by
      by_contra h
      exact hx.2 (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 (not_le.1 h), hn⟩)
    obtain ⟨h3, h4⟩ := hN n hnN
    rw [join_slice hd (Or.inl hn)]
    exact (h3 _ ((hθ n).left x hn)).2 ((h4 x hn).2 hx.1.2)

/-- The joined map is its own inverse, up to the exchange of the two fans. -/
theorem join_symm : join F' F g.symm θ = join F F' g θ := by
  funext x
  by_cases h : ∃ n, x ∈ F.sl n ∪ F'.sl n
  · obtain ⟨n, hn⟩ := h
    rw [join_slice hd hn, join_slice hd.symm (union_comm _ _ ▸ hn)]
  · by_cases hx : x ∈ F.whole
    · obtain ⟨e, rfl⟩ := (F.cover x hx).resolve_right fun ⟨n, hn⟩ => h ⟨n, Or.inl hn⟩
      rw [join_inf hd, join_inf' hd.symm]; rfl
    · by_cases hx' : x ∈ F'.whole
      · obtain ⟨e, rfl⟩ := (F'.cover x hx').resolve_right fun ⟨n, hn⟩ => h ⟨n, Or.inr hn⟩
        rw [join_inf' hd, join_inf hd.symm]
      · rw [join_off hd hx hx', join_off hd.symm hx' hx]

/-- **The union of the maps of the slices and of the map at infinity is a swap of the two fans.** -/
theorem isSwap_join [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] (hθ : ∀ n, IsSwap (F.sl n) (F'.sl n) (θ n)) (hf : Follows F F' g θ) :
    IsSwap F.whole F'.whole (join F F' g θ) := by
  have hθ' : ∀ n, IsSwap (F'.sl n) (F.sl n) (θ n) := fun n => (hθ n).symm
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x h h' => join_off hd h h'⟩
  · by_cases h : ∃ n, x ∈ F.sl n ∪ F'.sl n
    · obtain ⟨n, hn⟩ := h
      refine ((hθ n).cont.continuousAt).congr ?_
      filter_upwards [((F.isClopen_sl n).2.union (F'.isClopen_sl n).2).mem_nhds hn] with y hy
      exact (join_slice hd hy).symm
    · by_cases hx : x ∈ F.whole
      · obtain ⟨e, rfl⟩ := (F.cover x hx).resolve_right fun ⟨n, hn⟩ => h ⟨n, Or.inl hn⟩
        exact continuousAt_join_inf hd hθ hf e
      · by_cases hx' : x ∈ F'.whole
        · obtain ⟨e, rfl⟩ := (F'.cover x hx').resolve_right fun ⟨n, hn⟩ => h ⟨n, Or.inr hn⟩
          rw [← join_symm hd]
          exact continuousAt_join_inf hd.symm hθ' (hf.symm hθ) e
        · refine continuousAt_id.congr ?_
          filter_upwards [F.isClopen_whole.compl.2.mem_nhds hx, F'.isClopen_whole.compl.2.mem_nhds hx'] with y hy hy'
          exact (join_off hd hy hy').symm
  · by_cases h : ∃ n, x ∈ F.sl n ∪ F'.sl n
    · obtain ⟨n, hn⟩ := h
      rw [join_slice hd hn, join_slice hd ((hθ n).mem hn), (hθ n).invol]
    · by_cases hx : x ∈ F.whole
      · obtain ⟨e, rfl⟩ := (F.cover x hx).resolve_right fun ⟨n, hn⟩ => h ⟨n, Or.inl hn⟩
        rw [join_inf hd, join_inf' hd, g.symm_apply_apply]
      · by_cases hx' : x ∈ F'.whole
        · obtain ⟨e, rfl⟩ := (F'.cover x hx').resolve_right fun ⟨n, hn⟩ => h ⟨n, Or.inr hn⟩
          rw [join_inf' hd, join_inf hd, g.apply_symm_apply]
        · rw [join_off hd hx hx', join_off hd hx hx']
  · rcases F.cover x hx with ⟨e, rfl⟩ | ⟨n, hn⟩
    · rw [join_inf hd]; exact F'.inf_mem _
    · rw [join_slice hd (Or.inl hn)]; exact F'.sl_subset n ((hθ n).left x hn)
  · rcases F'.cover x hx with ⟨e, rfl⟩ | ⟨n, hn⟩
    · rw [join_inf' hd]; exact F.inf_mem _
    · rw [join_slice hd (Or.inr hn)]; exact F.sl_subset n ((hθ n).right x hn)

omit hd in
/-- The charge of a clopen part of a fan, split into finitely many slices and the rest, which is a lift. -/
theorem charge_split {G : Type*} [AddCommGroup G] (κ : Charge X G) {U : Set X} (hU : IsClopen U) (hUF : U ⊆ F.whole) {V : Set E} (hV : IsClopen V) {N : ℕ}
    (hN : ∀ n ≥ N, ∀ x ∈ F.sl n, (x ∈ U ↔ F.ret x ∈ V)) (hinf : ∀ e, F.inf e ∈ U ↔ e ∈ V) :
    κ U = ∑ n ∈ Finset.range N, κ (U ∩ F.sl n) + (κ (F.over V) - ∑ n ∈ Finset.range N, κ (F.lift V n)) := by
  have hT : IsClopen (⋃ n ∈ Finset.range N, F.sl n) := isClopen_biUnion_finset fun n _ => F.isClopen_sl n
  have hsum : ∀ {S : Set X}, IsClopen S → κ (S ∩ ⋃ n ∈ Finset.range N, F.sl n) = ∑ n ∈ Finset.range N, κ (S ∩ F.sl n) := fun {S} hS => by
    rw [inter_iUnion₂, κ.biUnion _ _ (fun n _ => hS.inter (F.isClopen_sl n))]
    exact fun n _ m _ hnm => (F.sl_disjoint hnm).mono inter_subset_right inter_subset_right
  have h1 : U \ (⋃ n ∈ Finset.range N, F.sl n) = F.over V \ ⋃ n ∈ Finset.range N, F.sl n := by
    ext x
    refine and_congr_left fun hx => ?_
    have h2 : ∀ {n}, x ∈ F.sl n → N ≤ n := fun {n} hn => by
      by_contra h
      exact hx (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 (not_le.1 h), hn⟩)
    constructor
    · intro hxU
      refine ⟨hUF hxU, ?_⟩
      rcases F.cover x (hUF hxU) with ⟨e, rfl⟩ | ⟨n, hn⟩
      · rw [mem_preimage, F.ret_inf]; exact (hinf e).1 hxU
      · exact (hN n (h2 hn) x hn).1 hxU
    · intro hxV
      rcases F.cover x hxV.1 with ⟨e, rfl⟩ | ⟨n, hn⟩
      · have h3 := hxV.2
        rw [mem_preimage, F.ret_inf] at h3
        exact (hinf e).2 h3
      · exact (hN n (h2 hn) x hn).2 hxV.2
  have hO := F.isClopen_over hV
  rw [← κ.inter_add_diff hU hT, hsum hU, h1]
  congr 1
  rw [← κ.inter_add_diff hO hT, hsum hO, Finset.sum_congr rfl fun n _ => by rw [← F.lift_eq V n]]
  abel

/-- **The union carries the charges** if the maps of the slices do and if `g` respects the charges of the lifts, on the slices and on the whole fans. -/
theorem carries_join {G : Type*} [AddCommGroup G] {κ κ' : Charge X G} (hθ : ∀ n, IsSwap (F.sl n) (F'.sl n) (θ n)) (hc : ∀ n, Carries κ κ' (F.sl n) (θ n))
    (hf : Follows F F' g θ) [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    (h1 : ∀ V, IsClopen V → ∀ n, κ' (F'.lift (g '' V) n) = κ (F.lift V n)) (h2 : ∀ V, IsClopen V → κ' (F'.over (g '' V)) = κ (F.over V)) :
    Carries κ κ' F.whole (join F F' g θ) := fun U hUF hU => by
  have hs := isSwap_join hd hθ hf
  let V : Set E := F.inf ⁻¹' U
  have hV : IsClopen V := hU.preimage F.cont_inf
  have hgV : IsClopen (g '' V) := ⟨g.isClosedMap _ hV.1, g.isOpenMap _ hV.2⟩
  have hU' : IsClopen (join F F' g θ ⁻¹' U) := hU.preimage hs.cont
  have hmem : ∀ e : E', e ∈ g '' V ↔ g.symm e ∈ V := fun e => by
    constructor
    · rintro ⟨v, hv, rfl⟩; rwa [g.symm_apply_apply]
    · intro h; exact ⟨_, h, g.apply_symm_apply e⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((F.tail U hU).and (hf.symm hθ V hV))
  rw [charge_split κ hU hUF hV (N := N) (fun n hn x hx => (hN n hn).1 x hx) fun e => Iff.rfl,
    charge_split κ' hU' (hs.preimage_subset hUF) hgV (N := N) (fun n hn x hx => ?_) fun e => ?_, h2 V hV,
    Finset.sum_congr rfl fun n _ => h1 V hV n]
  · congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← hc n (U ∩ F.sl n) inter_subset_right (hU.inter (F.isClopen_sl n))]
    congr 1
    ext x
    constructor
    · rintro ⟨h3, h4⟩
      rw [mem_preimage, join_slice hd (Or.inr h4)] at h3
      exact ⟨h3, (hθ n).right x h4⟩
    · rintro ⟨h3, h4⟩
      have h5 : x ∈ F'.sl n := by
        have h6 := (hθ n).left _ h4
        rwa [(hθ n).invol] at h6
      exact ⟨by rw [mem_preimage, join_slice hd (Or.inr h5)]; exact h3, h5⟩
  · -- far out the preimage of `U` is the lift
    rw [mem_preimage, join_slice hd (Or.inr hx), (hN n hn).1 _ ((hθ n).right x hx), hmem]
    exact (hN n hn).2 x hx
  · rw [mem_preimage, join_inf' hd, hmem]; rfl

/-! ### The choice of the maps of the slices -/

omit hd in
/-- A sequence of finer and finer finite clopen partitions: a clopen set is a union of cells of all but finitely many of them. -/
theorem exists_partitions (E : Type*) [TopologicalSpace E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [SecondCountableTopology E] :
    ∃ c : ℕ → E → List Bool, (∀ n, IsLocallyConstant (c n)) ∧ ∀ V : Set E, IsClopen V → ∀ᶠ n in atTop, ∃ S : Set (List Bool), V = c n ⁻¹' S := by
  classical
  have h0 : Countable (TopologicalSpace.Clopens E) := TopologicalSpace.Clopens.countable_iff_secondCountable.2 inferInstance
  obtain ⟨W, hW⟩ := exists_surjective_nat (TopologicalSpace.Clopens E)
  let c : ℕ → E → List Bool := fun n => Nat.rec (fun _ => []) (fun n f x => decide (x ∈ W n) :: f x) n
  have hc : ∀ n x, c (n + 1) x = decide (x ∈ W n) :: c n x := fun n x => rfl
  refine ⟨c, fun n => ?_, fun V hV => ?_⟩
  · induction n with
    | zero => exact IsLocallyConstant.const []
    | succ n ih =>
      have h1 : IsLocallyConstant fun x => decide (x ∈ (W n : Set E)) := locallyConstant_test (W n).isClopen
      exact (h1.prodMk ih).comp fun q : Bool × List Bool => q.1 :: q.2
  · obtain ⟨k, hk⟩ := hW ⟨V, hV⟩
    filter_upwards [eventually_gt_atTop k] with n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨{l | l.head? = some true}, ?_⟩
      ext x
      change x ∈ V ↔ (decide (x ∈ W k) :: c k x).head? = some true
      rw [List.head?_cons, Option.some.injEq, decide_eq_true_iff, hk]; rfl
    | succ n _ ih =>
      obtain ⟨S, hS⟩ := ih
      refine ⟨{l | l.tail ∈ S}, ?_⟩
      ext x
      change x ∈ V ↔ (decide (x ∈ W n) :: c n x).tail ∈ S
      rw [List.tail_cons, hS]; rfl

variable {k Γ : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k] [AddCommGroup Γ] {κ κ' : Charge X (k × Γ)}

/-- **The maps of the slices.** If the charges of the lifts agree on every slice, there are swaps of the slices that carry the charges and follow `g`. -/
theorem exists_follows [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [SecondCountableTopology X] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] [SecondCountableTopology E] (hκ : ∀ n, FillsOn κ (F.sl n)) (hκ' : ∀ n, FillsOn κ' (F'.sl n))
    (h : ∀ V, IsClopen V → ∀ n, κ' (F'.lift (g '' V) n) = κ (F.lift V n)) :
    ∃ θ : ℕ → X → X, (∀ n, IsSwap (F.sl n) (F'.sl n) (θ n)) ∧ (∀ n, Carries κ κ' (F.sl n) (θ n)) ∧ Follows F F' g θ := by
  obtain ⟨c, hc, hcV⟩ := exists_partitions E
  -- one slice: map every cell to the cell given by `g`
  have h1 : ∀ n, ∃ τ, IsSwap (F.sl n) (F'.sl n) τ ∧ Carries κ κ' (F.sl n) τ ∧ ∀ x ∈ F.sl n, c n (g.symm (F'.ret (τ x))) = c n (F.ret x) := fun n => by
    let ι := range (c n)
    have hfin : Finite ι := (hc n).range_finite.to_subtype
    let V : ι → Set E := fun t => c n ⁻¹' {t.1}
    have hV : ∀ t, IsClopen (V t) := fun t => (hc n).isClopen_fiber _
    have hgV : ∀ t, IsClopen (g '' V t) := fun t => ⟨g.isClosedMap _ (hV t).1, g.isOpenMap _ (hV t).2⟩
    have hU : ∀ t, IsClopen (F.lift (V t) n) := fun t => F.isClopen_lift (hV t) n
    have hU' : ∀ t, IsClopen (F'.lift (g '' V t) n) := fun t => F'.isClopen_lift (hgV t) n
    have hdd : Pairwise (Disjoint on fun t => F.lift (V t) n ∪ F'.lift (g '' V t) n) := fun t t' htt => by
      have h2 : ∀ {A B : Set X}, A ⊆ F.whole → B ⊆ F'.whole → Disjoint A B := fun hA hB => hd.mono hA hB
      have h3 : F.lift (V t) n ⊆ F.whole := fun x hx => F.sl_subset n hx.1
      have h4 : F.lift (V t') n ⊆ F.whole := fun x hx => F.sl_subset n hx.1
      have h5 : F'.lift (g '' V t) n ⊆ F'.whole := fun x hx => F'.sl_subset n hx.1
      have h6 : F'.lift (g '' V t') n ⊆ F'.whole := fun x hx => F'.sl_subset n hx.1
      refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, h2 h3 h6⟩, disjoint_union_right.2 ⟨(h2 h4 h5).symm, ?_⟩⟩
      · exact disjoint_left.2 fun x hx hx' => htt (Subtype.ext ((Eq.symm hx.2).trans hx'.2))
      · refine disjoint_left.2 fun x hx hx' => ?_
        obtain ⟨e, he, h7⟩ := hx.2
        obtain ⟨e', he', h8⟩ := hx'.2
        have h9 : e = e' := g.injective (h7.trans h8.symm)
        rw [h9] at he
        exact htt (Subtype.ext ((Eq.symm he).trans he'))
    have h2 : ∀ t, ∃ σ, IsSwap (F.lift (V t) n) (F'.lift (g '' V t) n) σ ∧ Carries κ κ' (F.lift (V t) n) σ := fun t =>
      exists_swap (hU t) (hU' t) (hd.mono (fun x hx => F.sl_subset n hx.1) fun x hx => F'.sl_subset n hx.1) ((hκ n).mono inter_subset_left)
        ((hκ' n).mono inter_subset_left) (h _ (hV t) n).symm
    choose σ hσ hσc using h2
    have h3 : ⋃ t, F.lift (V t) n = F.sl n := by
      ext x
      rw [mem_iUnion]
      exact ⟨fun ⟨t, ht⟩ => ht.1, fun hx => ⟨⟨c n (F.ret x), mem_range_self _⟩, hx, rfl⟩⟩
    have h4 : ⋃ t, F'.lift (g '' V t) n = F'.sl n := by
      ext x
      rw [mem_iUnion]
      exact ⟨fun ⟨t, ht⟩ => ht.1, fun hx => ⟨⟨c n (g.symm (F'.ret x)), mem_range_self _⟩, hx, _, rfl, g.apply_symm_apply _⟩⟩
    obtain ⟨τ, hτ, hτσ⟩ := IsSwap.glue hU hU' hdd hσ
    have hτc := Carries.glue hU hdd hτ hσ hτσ hσc
    rw [h3, h4] at hτ
    rw [h3] at hτc
    refine ⟨τ, hτ, hτc, fun x hx => ?_⟩
    let t : ι := ⟨c n (F.ret x), mem_range_self _⟩
    have h5 : x ∈ F.lift (V t) n := ⟨hx, rfl⟩
    rw [hτσ t x (Or.inl h5)]
    obtain ⟨e, he, h6⟩ := ((hσ t).left x h5).2
    rw [← h6, g.symm_apply_apply]
    exact he
  choose θ hθ hθc hθt using h1
  refine ⟨θ, hθ, hθc, fun W hW => ?_⟩
  filter_upwards [hcV (g ⁻¹' W) (hW.preimage g.continuous)] with n ⟨S, hS⟩ x hx
  have h2 : ∀ e : E, g e ∈ W ↔ c n e ∈ S := fun e => Set.ext_iff.1 hS e
  rw [h2, ← hθt n x hx, ← h2, g.apply_symm_apply]

omit hd in
/-- **Small changes.** Swaps of the slices whose distance to swaps that follow `g` tends to zero follow `g` as well. -/
theorem Follows.of_close {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {F : Fan X E} {F' : Fan X E'} {θ θ' : ℕ → X → X} (h : Follows F F' g θ)
    (hθ : ∀ n, ∀ x ∈ F.sl n, θ n x ∈ F'.sl n) (hθ' : ∀ n, ∀ x ∈ F.sl n, θ' n x ∈ F'.sl n)
    (hc : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ F.sl n, dist (θ' n x) (θ n x) < ε) : Follows F F' g θ' := fun W hW => by
  have hO := F'.isClopen_over hW
  -- the points over `W` have a positive distance from the others
  obtain ⟨δ, hδ, h1⟩ := hO.1.isCompact.exists_thickening_subset_open hO.2 subset_rfl
  obtain ⟨δ', hδ', h2⟩ := hO.compl.1.isCompact.exists_thickening_subset_open hO.compl.2 subset_rfl
  filter_upwards [h W hW, hc (min δ δ') (lt_min hδ hδ')] with n h3 h4 x hx
  rw [← h3 x hx]
  have h5 := h4 x hx
  have h6 : ∀ y ∈ F'.sl n, (y ∈ F'.over W ↔ F'.ret y ∈ W) := fun y hy => and_iff_right (F'.sl_subset n hy)
  rw [← h6 _ (hθ' n x hx), ← h6 _ (hθ n x hx)]
  constructor
  · intro h7
    refine h1 (Metric.mem_thickening_iff.2 ⟨_, h7, ?_⟩)
    rw [dist_comm]; exact h5.trans_le (min_le_left _ _)
  · intro h7
    by_contra h8
    refine h2 (Metric.mem_thickening_iff.2 ⟨_, h8, ?_⟩) h7
    rw [dist_comm]; exact h5.trans_le (min_le_right _ _)

end Fan

end Paper11
