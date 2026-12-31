import InvariantSampling.Menus

/-!
# Section 5: no invariant eventual bound on a nonsmooth relation

This proves the nonsmooth implication of [CS, Proposition 3.2] used by Theorem C.
On the product of Section 3 with singleton menu bounds, encode a bit by inclusion of
a fixed block of more than half the list size. Either bit can be set independently
at all sufficiently late coordinates of a basic open set. The waiting time to
the next one thus exceeds each fixed proposed bound infinitely often on a residual set.
The Borel reduction from Glimm–Effros transfers the obstruction.
-/

namespace InvariantSampling.Menus

open Filter Set
open scoped Classical

namespace Clock

/-- We use singleton menu bounds so that at coordinate i the list has size i+1. -/
abbrev one : ℕ → ℕ := fun _ => 1
abbrev Space := Z one
abbrev Symbols (i : ℕ) := Fin (width one i)

private lemma quota_eq (i : ℕ) : quota one i = i+1 := Nat.mul_one _

private lemma width_ge (i : ℕ) : (i+1)*2 ≤ width one i := by
  unfold width
  rw [quota_eq]
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) 2)

private def size (i : ℕ) : ℕ := (i+1)/2+1

/-- Two disjoint blocks, each too large to fit alongside the other in one list. -/
private lemma blocks (i : ℕ) : ∃ a : Finset (Symbols i), a.card = size i ∧
    ∃ b : Finset (Symbols i), b.card = size i ∧ Disjoint a b := by
  have hsize : 2*size i ≤ (Finset.univ : Finset (Symbols i)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h := width_ge i
    unfold size
    omega
  obtain ⟨a,ha,ea⟩ := Finset.exists_subset_card_eq
    (show size i ≤ (Finset.univ : Finset (Symbols i)).card by omega)
  have h : size i ≤ (Finset.univ \ a).card := by
    rw [Finset.card_sdiff_of_subset ha,ea]
    omega
  obtain ⟨b,hb,eb⟩ := Finset.exists_subset_card_eq h
  exact ⟨a,ea,b,eb,Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => (Finset.mem_sdiff.mp (hb h₂)).2 h₁)⟩

/-- The signal is one exactly when the row contains the first block. -/
def Signal (i : ℕ) (s : Row one i) : Prop := (blocks i).choose ⊆ s.val

private lemma fill_block (c : Box one) (i : ℕ) (hi : 2*c.req.card < i)
    (a : Finset (Symbols i)) (ha : a.card = size i) :
    ∃ s : Row one i, a ⊆ s.val ∧ ∀ m ∈ c.req, (m i).val ⊆ s.val := by
  let t := c.req.biUnion (fun m => (m i).val)
  have ht : t.card ≤ c.req.card * 1 :=
    union_bound c.req (fun m => (m i).val) le_rfl (fun m => (m i).property)
  have hs : (a ∪ t).card ≤ quota one i := by
    have huu := Finset.card_union_le a t
    rw [quota_eq]
    unfold size at ha
    omega
  have hq : quota one i ≤ Fintype.card (Symbols i) := by
    rw [Fintype.card_fin,quota_eq]
    have h := width_ge i
    omega
  obtain ⟨s,hs',es⟩ := Finset.exists_superset_card_eq hs hq
  refine ⟨⟨s,es⟩,fun _ h => hs' (Finset.mem_union.mpr (Or.inl h)), ?_⟩
  intro m hm _ h
  exact hs' (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨m,hm,h⟩)))

private lemma choose_bit (c : Box one) (i : ℕ) (hi : 2*c.req.card < i) (p : Prop) :
    ∃ s : Row one i, (∀ m ∈ c.req, (m i).val ⊆ s.val) ∧ (Signal i s ↔ p) := by
  obtain ⟨ha,b,hb,hab⟩ := (blocks i).choose_spec
  by_cases h : p
  · obtain ⟨s,hs,hc⟩ := fill_block c i hi _ ha
    exact ⟨s,hc,iff_of_true hs h⟩
  · obtain ⟨s,hs,hc⟩ := fill_block c i hi b hb
    refine ⟨s,hc,iff_of_false ?_ h⟩
    intro ha'
    have hh := Finset.card_le_card (Finset.union_subset ha' hs)
    rw [Finset.card_union_of_disjoint hab,ha,hb,s.property,quota_eq] at hh
    unfold size at hh
    omega

/-- Arbitrary signal bits can be imposed on a sufficiently late tail in every box. -/
lemma prescribe (c : Box one) (n : ℕ) (hn : c.len ≤ n) (hc : 2*c.req.card < n)
    (p : ℕ → Prop) : ∃ z : Space, Fits c z ∧ ∀ i, n ≤ i → (Signal i (z i) ↔ p i) := by
  obtain ⟨x,hx⟩ := fits_exists c
  have e (i : ℕ) (hi : n ≤ i) := choose_bit c i (hc.trans_le hi) (p i)
  let z : Space := fun i => if h : n ≤ i then (e i h).choose else x i
  refine ⟨z, ⟨?_,?_⟩, ?_⟩
  · intro i hi
    simpa [z,not_le.mpr (hi.trans_le hn)] using hx.1 i hi
  · intro i hi
    by_cases h : n ≤ i
    · simpa [z,h] using (e i h).choose_spec.1
    · simpa [z,h] using hx.2 i hi
  · intro i hi
    simpa [z,hi] using (e i hi).choose_spec.2

private def hit (n : ℕ) (z : Space) (i : ℕ) : Prop := n ≤ i ∧ Signal i (z i)

private def stop (n : ℕ) (z : Space) (i : ℕ) : Prop :=
  hit n z i ∨ ¬∃ j, hit n z j

private lemma stop_exists (n : ℕ) (z : Space) : ∃ i, stop n z i := by
  by_cases h : ∃ j, hit n z j
  · obtain ⟨j,hj⟩ := h
    exact ⟨j,Or.inl hj⟩
  · exact ⟨0,Or.inr h⟩

/-- The first signal at or beyond time n, or zero when there is none. -/
noncomputable def delay (n : ℕ) (z : Space) := Nat.find (stop_exists n z)

lemma measurable_delay (n : ℕ) : Measurable (delay n) := by
  have hhit (i : ℕ) : MeasurableSet {z | hit n z i} := by
    have ev : Measurable (fun z : Space => z i) := measurable_id.eval
    exact (Set.to_countable {s : Row one i | n ≤ i ∧ Signal i s}).measurableSet.preimage ev
  have hm : MeasurableSet {z | ∃ j, hit n z j} := by
    simpa only [Set.ofPred_exists] using MeasurableSet.iUnion hhit
  exact measurable_find (stop_exists n) (fun i => (hhit i).union hm.compl)

private lemma delay_eq {n m : ℕ} {z : Space} (hn : n ≤ m)
    (h : ∀ i, n ≤ i → i ≤ m → (Signal i (z i) ↔ i = m)) : delay n z = m := by
  have hm : hit n z m := ⟨hn,(h m hn le_rfl).mpr rfl⟩
  apply (Nat.find_eq_iff (stop_exists n z)).mpr
  refine ⟨Or.inl hm,fun i hi => ?_⟩
  rintro (⟨hni,hs⟩ | hh)
  · exact hi.ne ((h i hni hi.le).mp hs)
  · exact hh ⟨m,hm⟩

/-- A long stretch without a one followed by one signal beats a proposed bound. -/
theorem delay_dense (b : ℕ → ℕ) (N : ℕ) :
    DenseTest (fun z : Space => ∃ n, N ≤ n ∧ b n < delay n z) := by
  intro c
  let n := N + c.len + 2*c.req.card + 1
  have hn : c.len ≤ n := by unfold n; omega
  let m := n + b n + 1
  have hm : n ≤ m := by unfold m; omega
  obtain ⟨z,hz,hs⟩ := prescribe c n hn (by unfold n; omega) (fun i => i = m)
  let d : Box one := ⟨m+1,z,c.req,c.small.trans (by omega)⟩
  refine ⟨d,refines_of hz (by change c.len ≤ m+1; omega)
    (fun _ h => h) (fun _ _ => rfl), ?_⟩
  intro y hy
  refine ⟨n,by unfold n; omega,?_⟩
  have eq : delay n y = m := by
    apply delay_eq hm
    intro i hi hi'
    have he : y i = z i := hy.1 i (show i < m+1 by omega)
    rw [he]
    exact hs i hi
  rw [eq]
  unfold m
  omega

theorem no_invariant_bound : ¬ ∃ H : ℕ → Space → ℕ,
    (∀ n, Measurable (H n)) ∧ (∀ n x y, SameTail x y → H n x = H n y) ∧
    ∀ x, ∀ᶠ n in atTop, delay n x ≤ H n x := by
  rintro ⟨H,hm,hi,h⟩
  choose b hb using fun n => coordinate_constant (hm n) (hi n)
  obtain ⟨x,hx,hd⟩ := ((residual_all hb).and
    (residual_all fun N => (delay_dense b N).residual)).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h x)
  obtain ⟨n,hn,hn'⟩ := hd N
  exact hn'.not_ge ((hN n hn).trans_eq (hx n))

end Clock

/-- Section 5, the nonsmooth implication of [CS, Proposition 3.2].
Glimm–Effros is the same explicit hypothesis as in Theorem B. -/
theorem no_bound {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] (E : Setoid X)
    (ge : GlimmEffros E) (ns : ¬Smooth E) :
    ∃ u : ℕ → X → ℕ, (∀ n, Measurable (u n)) ∧
    ¬ ∃ H : ℕ → X → ℕ, (∀ n, Measurable (H n)) ∧
      (∀ n x y, E.r x y → H n x = H n y) ∧ ∀ x, ∀ᶠ n in atTop, u n x ≤ H n x := by
  obtain ⟨g,hg,hg',hr⟩ := ge ns
  have hk : ∀ n, 0 < Clock.one n := fun _ => Nat.zero_lt_succ _
  let _ : Nonempty Clock.Space := z_nonempty Clock.one
  let f := g ∘ encode hk
  have hf : MeasurableEmbedding f := (hg.comp (encode_measurable hk)).measurableEmbedding
    (hg'.comp (encode_injective hk))
  refine ⟨fun n x => Clock.delay n (hf.invFun x),
    fun n => (Clock.measurable_delay n).comp hf.measurable_invFun, ?_⟩
  rintro ⟨H,hm,hi,h⟩
  apply Clock.no_invariant_bound
  refine ⟨fun n y => H n (f y),fun n => (hm n).comp hf.measurable,?_,?_⟩
  · intro n x y hxy
    exact hi n _ _ ((hr _ _).mpr ((encode_tail hk x y).mpr hxy))
  · intro x
    simpa only [hf.leftInverse_invFun x] using h (f x)

end InvariantSampling.Menus
