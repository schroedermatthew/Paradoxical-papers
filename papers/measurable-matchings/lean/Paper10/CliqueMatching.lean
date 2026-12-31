import Paper10.Fiber
import Paper10.ParityRule
import Paper10.Paths

/-!
# Paper 10: a matching of the graph with cliques (proof of Proposition 13)

Every vertex of the base graph is replaced by a clique with an odd number of vertices. Suppose that a Borel set of base edges has an odd number
of edges at almost every vertex. The new edges of the selected base edges leave an even number of vertices in every clique, and these are
paired inside the clique. This gives a Borel matching that covers almost every vertex (`clique_matching`).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

/-- The elements of a finite set with an even number of elements can be paired. -/
theorem exists_involution {V : Type*} [DecidableEq V] (s : Finset V) (h : Even s.card) :
    ∃ f : V → V, ∀ u ∈ s, f u ∈ s ∧ f u ≠ u ∧ f (f u) = u := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨id, fun u hu => absurd hu (Finset.notMem_empty u)⟩
    · have h1 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
      have h2 : (s.erase a).Nonempty := by
        rw [← Finset.card_pos]; obtain ⟨k, hk⟩ := h; omega
      obtain ⟨b, hb⟩ := h2
      have h3 : ((s.erase a).erase b).card + 1 = (s.erase a).card := Finset.card_erase_add_one hb
      have hba : b ≠ a := Finset.ne_of_mem_erase hb
      have hbs : b ∈ s := Finset.mem_of_mem_erase hb
      obtain ⟨f, hf⟩ := ih ((s.erase a).erase b).card (by omega) _ (by obtain ⟨k, hk⟩ := h; exact ⟨k - 1, by omega⟩) rfl
      refine ⟨fun u => if u = a then b else if u = b then a else f u, fun u hu => ?_⟩
      by_cases hua : u = a
      · subst hua
        simp only [ite_true, hba, ite_false]
        exact ⟨hbs, hba, trivial⟩
      · by_cases hub : u = b
        · subst hub
          simp only [hua, ite_true, ite_false]
          exact ⟨ha, Ne.symm hba, trivial⟩
        · obtain ⟨h4, h5, h6⟩ := hf u (Finset.mem_erase.2 ⟨hub, Finset.mem_erase.2 ⟨hua, hu⟩⟩)
          have h7 := Finset.mem_erase.1 h4
          have h8 := Finset.mem_erase.1 h7.2
          simp only [hua, hub, ite_false, h8.1, h7.1]
          exact ⟨h8.2, h5, h6⟩

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nonempty V]
  [IsProbabilityMeasure μ] [MeasurableEq X] {R : MPRel μ} {d : ℕ} {G : SimpleGraph X} {ℓ : X → X → Fin d} {port : Fin d → V}

theorem ae_fiber {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ q ∂fiberMeasure V μ, P q.1 := by
  rw [fiberMeasure]
  exact Measure.quasiMeasurePreserving_fst.ae h

/-- **The matching.** Let `V` have an odd number of elements, and let `S` be a Borel set of base edges with an odd number of edges at every
vertex outside a null set `Z`, which is a union of components. Then the graph with cliques has a Borel matching that covers almost every
vertex. -/
theorem clique_matching (hG : R.IsGraph G) (hℓ : IsLabeling G ℓ) (hport : Injective port) (hV : Odd (Fintype.card V)) {Z : Set X}
    (hZ : MeasurableSet Z) (hZ0 : μ Z = 0) (hZs : ∀ x y, R.r x y → x ∈ Z → y ∈ Z) {S : X → X → Prop}
    (hS : Measurable fun q : X × X => S q.1 q.2) (hSs : ∀ x y, S x y → S y x) (hSa : ∀ x y, S x y → G.Adj x y)
    (hodd : ∀ x ∉ Z, Odd {y | S x y}.ncard) :
    ∃ m : X × V → X × V, IsMatching (replace G ℓ ⊤ port) m ∧ Measurable m ∧ ∀ᵐ q ∂fiberMeasure V μ, m q ≠ q := by
  classical
  -- the ports that are used at `x`
  let U : X → Finset V := fun x => Finset.univ.filter fun u => ∃ y, S x y ∧ port (ℓ x y) = u
  have hU : ∀ x u, u ∈ U x ↔ ∃ y, S x y ∧ port (ℓ x y) = u := fun x u => by simp [U]
  have huniq : ∀ {x y z}, S x y → S x z → port (ℓ x y) = port (ℓ x z) → y = z := fun h1 h2 h =>
    hℓ.injOn (hSa _ _ h1) (hSa _ _ h2) (hport h)
  have hUcard : ∀ x, (U x).card = {y | S x y}.ncard := fun x => by
    have h1 : ((U x : Finset V) : Set V) = (fun y => port (ℓ x y)) '' {y | S x y} := by ext u; exact hU x u
    rw [← ncard_coe_finset, h1]
    exact InjOn.ncard_image fun y hy z hz h => huniq hy hz h
  have hUeven : ∀ x ∉ Z, Even (U x)ᶜ.card := fun x hx => by
    have h1 := hodd x hx
    have h2 := Finset.card_add_card_compl (U x)
    rw [hUcard] at h2
    rw [← h2] at hV
    exact (Nat.odd_add.1 hV).1 h1
  -- the pairs inside the cliques
  have hpair : ∀ W : Finset V, ∃ f : V → V, Even Wᶜ.card → ∀ u ∉ W, f u ∉ W ∧ f u ≠ u ∧ f (f u) = u := fun W => by
    by_cases h : Even Wᶜ.card
    · obtain ⟨f, hf⟩ := exists_involution Wᶜ h
      exact ⟨f, fun _ u hu => by
        obtain ⟨h1, h2, h3⟩ := hf u (Finset.mem_compl.2 hu); exact ⟨Finset.mem_compl.1 h1, h2, h3⟩⟩
    · exact ⟨id, fun h' => absurd h' h⟩
  choose π hπ using hpair
  -- the partner map as a relation
  let P : X × V → X × V → Prop := fun q q' => (q.1 ∈ Z ∧ q = q') ∨ (q.1 ∉ Z ∧
    ((S q.1 q'.1 ∧ q.2 = port (ℓ q.1 q'.1) ∧ q'.2 = port (ℓ q'.1 q.1)) ∨ (q.2 ∉ U q.1 ∧ q.1 = q'.1 ∧ π (U q.1) q.2 = q'.2)))
  have hP : ∀ q, ∃ q', P q q' := by
    rintro ⟨x, u⟩
    by_cases hx : x ∈ Z
    · exact ⟨_, .inl ⟨hx, rfl⟩⟩
    · by_cases hu : u ∈ U x
      · obtain ⟨y, hy, h⟩ := (hU x u).1 hu
        exact ⟨(y, port (ℓ y x)), .inr ⟨hx, .inl ⟨hy, h.symm, rfl⟩⟩⟩
      · exact ⟨(x, π (U x) u), .inr ⟨hx, .inr ⟨hu, rfl, rfl⟩⟩⟩
  have hPu : ∀ q q' q'', P q q' → P q q'' → q' = q'' := by
    rintro ⟨x, u⟩ ⟨y, v⟩ ⟨z, w⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · exact h2.symm.trans h4
    · exact absurd h1 h3
    · exact absurd h3 h1
    · rcases h2 with ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩ <;> rcases h4 with ⟨h8, h9, h10⟩ | ⟨h8, h9, h10⟩ <;>
        simp only at h5 h6 h7 h8 h9 h10
      · obtain rfl := huniq h5 h8 (h6.symm.trans h9)
        rw [h7, h10]
      · exact absurd ((hU x u).2 ⟨y, h5, h6.symm⟩) h8
      · exact absurd ((hU x u).2 ⟨z, h8, h9.symm⟩) h5
      · rw [← h6, ← h9, ← h7, ← h10]
  choose m hm using hP
  have hmiff : ∀ q q', m q = q' ↔ P q q' := fun q q' => ⟨fun h => h ▸ hm q, fun h => hPu q _ _ (hm q) h⟩
  have hPs : ∀ q q', P q q' → P q' q := by
    rintro ⟨x, u⟩ ⟨y, v⟩ (⟨h1, h2⟩ | ⟨h1, ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩⟩)
    · exact .inl ⟨by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact h1, h2.symm⟩
    · refine .inr ⟨fun h => h1 (hZs _ _ (hG.rel (hSa _ _ h5).symm) h), .inl ⟨hSs _ _ h5, h7, h6⟩⟩
    · simp only at h5 h6 h7
      subst h6
      obtain ⟨h8, -, h9⟩ := hπ _ (hUeven x h1) u h5
      refine .inr ⟨h1, .inr ⟨?_, rfl, ?_⟩⟩
      · simp only; rw [← h7]; exact h8
      · simp only; rw [← h7]; exact h9
  have hne : ∀ q : X × V, q.1 ∉ Z → m q ≠ q := by
    rintro ⟨x, u⟩ hx h
    rcases (hmiff _ _).1 h with ⟨h1, _⟩ | ⟨h1, ⟨h5, _, _⟩ | ⟨h5, _, h7⟩⟩
    · exact hx h1
    · exact G.loopless.irrefl x (hSa _ _ h5)
    · exact (hπ _ (hUeven x h1) u h5).2.1 h7
  refine ⟨m, ⟨fun q => (hmiff _ _).2 (hPs _ _ (hm q)), fun q hq => ?_⟩, ?_, ?_⟩
  · rcases hm q with ⟨h1, h2⟩ | ⟨h1, ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩⟩
    · exact absurd h2.symm hq
    · exact .inr ⟨hSa _ _ h5, h6, h7⟩
    · refine .inl ⟨h6, ?_⟩
      rw [SimpleGraph.top_adj]
      exact fun h => hq (Prod.ext h6.symm h.symm)
  · -- the graph of the partner map is Borel
    refine (R.fiber V).measurable_of_graph (fun q => ?_) ?_
    · change R.r q.1 (m q).1
      rcases hm q with ⟨h1, h2⟩ | ⟨h1, ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩⟩
      · rw [← h2]; exact R.refl _
      · exact hG.rel (hSa _ _ h5)
      · rw [← h6]; exact R.refl _
    · have h1 : (fun q : (X × V) × (X × V) => m q.1 = q.2) = fun q => P q.1 q.2 := funext fun q => propext (hmiff _ _)
      rw [h1]
      have a1 : Measurable fun q : (X × V) × (X × V) => q.1.1 := measurable_fst.comp measurable_fst
      have a2 : Measurable fun q : (X × V) × (X × V) => q.1.2 := measurable_snd.comp measurable_fst
      have b1 : Measurable fun q : (X × V) × (X × V) => q.2.1 := measurable_fst.comp measurable_snd
      have b2 : Measurable fun q : (X × V) × (X × V) => q.2.2 := measurable_snd.comp measurable_snd
      have hUu : ∀ u, Measurable fun x => u ∈ U x := fun u => by
        have h2 : (fun x => u ∈ U x) = fun x => ∃ y, R.r x y ∧ (S x y ∧ port (ℓ x y) = u) := by
          funext x; rw [hU]
          exact propext ⟨fun ⟨y, h3, h4⟩ => ⟨y, hG.rel (hSa _ _ h3), h3, h4⟩, fun ⟨y, _, h3⟩ => ⟨y, h3⟩⟩
        rw [h2]
        exact R.measurable_exists measurable_id (hS.and (((Measurable.of_discrete (f := port)).comp hℓ.measurable).eq measurable_const))
      -- the condition depends on `x` only through the finite set `U x`
      have hWs : ∀ W : Finset V, Measurable fun x => U x = W := fun W => by
        have h2 : (fun x => U x = W) = fun x => ∀ u, u ∈ U x ↔ u ∈ W := funext fun x => propext Finset.ext_iff
        rw [h2]; exact Measurable.forall fun u => (hUu u).iff measurable_const
      have h3 : Measurable fun q : (X × V) × (X × V) => q.1.2 ∉ U q.1.1 ∧ q.1.1 = q.2.1 ∧ π (U q.1.1) q.1.2 = q.2.2 := by
        have h4 : (fun q : (X × V) × (X × V) => q.1.2 ∉ U q.1.1 ∧ q.1.1 = q.2.1 ∧ π (U q.1.1) q.1.2 = q.2.2) =
            fun q => ∃ W : Finset V, U q.1.1 = W ∧ (q.1.2 ∉ W ∧ q.1.1 = q.2.1 ∧ π W q.1.2 = q.2.2) := by
          funext q; exact propext ⟨fun h => ⟨_, rfl, h⟩, fun ⟨W, h, h'⟩ => by rw [h]; exact h'⟩
        rw [h4]
        refine Measurable.exists fun W => ((hWs W).comp a1).and (Measurable.and ?_ ((a1.eq b1).and ?_))
        · exact ((Measurable.of_discrete (f := fun u : V => u ∉ W)).comp a2)
        · exact ((Measurable.of_discrete (f := π W)).comp a2).eq b2
      have h0 : Measurable fun q : (X × V) × (X × V) => q.1 = q.2 := by
        have h4 : (fun q : (X × V) × (X × V) => q.1 = q.2) = fun q => q.1.1 = q.2.1 ∧ q.1.2 = q.2.2 := funext fun q => propext Prod.ext_iff
        rw [h4]; exact (a1.eq b1).and (a2.eq b2)
      refine ((hZ.mem.comp a1).and h0).or (((hZ.mem.comp a1).not).and (Measurable.or ?_ h3))
      refine (hS.comp (a1.prodMk b1)).and (Measurable.and ?_ ?_)
      · exact a2.eq ((Measurable.of_discrete (f := port)).comp (hℓ.measurable.comp (a1.prodMk b1)))
      · exact b2.eq ((Measurable.of_discrete (f := port)).comp (hℓ.measurable.comp (b1.prodMk a1)))
  · have h1 : ∀ᵐ x ∂μ, x ∉ Z := measure_eq_zero_iff_ae_notMem.1 hZ0
    filter_upwards [ae_fiber (V := V) h1] with q hq using hne q hq

end Paper10
