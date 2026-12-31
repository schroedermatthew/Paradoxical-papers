import Paper1.TheoremCa
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Paper 1: the numerical version of the finite test, and Figure 2 (Section 2.1)

`card_selections_eq_coeff` is the numerical version. `figure2` shows that the test in Figure 2 fails with one cell and
succeeds with two, and `figure2_polynomial` evaluates the polynomial for two cells.
-/

namespace Paper1

open Topology

/-- The coefficient of `∏_{C ∈ J} z_C` in `∏_b (1 + ∏_{C ∈ E b} z_C)` counts the sets of indices `b`
for which each `C ∈ J` lies in exactly one of the chosen sets `E b`. -/
theorem coeff_prod_one_add {β γ : Type*} [DecidableEq β] [DecidableEq γ] (S : Finset β)
    (E : β → Finset γ) (J : Finset γ) (hE : ∀ b ∈ S, E b ⊆ J) :
    (∏ b ∈ S, (1 + ∏ C ∈ E b, (MvPolynomial.X C : MvPolynomial γ ℕ))).coeff
      (∑ C ∈ J, Finsupp.single C 1) =
      (S.powerset.filter fun T => ∀ C ∈ J, (T.filter fun b => C ∈ E b).card = 1).card := by
  rw [Finset.prod_one_add, MvPolynomial.coeff_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun T hT => ?_
  have h1 : ∏ b ∈ T, ∏ C ∈ E b, (MvPolynomial.X C : MvPolynomial γ ℕ) =
      MvPolynomial.monomial (∑ b ∈ T, ∑ C ∈ E b, Finsupp.single C 1) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [MvPolynomial.monomial_sum_one]
    rfl
  rw [h1, MvPolynomial.coeff_monomial]
  refine if_congr ?_ rfl rfl
  have h2 : ∀ C, (∑ b ∈ T, ∑ D ∈ E b, Finsupp.single D 1 : γ →₀ ℕ) C =
      (T.filter fun b => C ∈ E b).card := by
    intro C
    rw [Finsupp.finsetSum_apply, Finset.card_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have h3 : ∀ C, (∑ D ∈ J, Finsupp.single D 1 : γ →₀ ℕ) C = if C ∈ J then 1 else 0 := by
    intro C
    rw [Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  constructor
  · intro h C hC
    rw [← h2, ← h, h3, if_pos hC]
  · intro h
    ext C
    rw [h3, h2]
    split_ifs with hC
    · exact (h C hC).symm
    · refine Eq.symm (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun b hb hCb => ?_))
      exact hC (hE b (Finset.mem_powerset.1 hT hb) hCb)

variable {V ι : Type*} [TopologicalSpace V]

/-- The set `E_B` of cells used by a component. -/
noncomputable def cellsOf {h : ι → PartialHomeomorph V V} {J : Finset (Set V)}
    (B : (testGraph h J).ConnectedComponent) : Finset (Set V) :=
  open Classical in J.filter fun C => ∃ p ∈ B.supp, p.1.1 = C

theorem mem_cellsOf {h : ι → PartialHomeomorph V V} {J : Finset (Set V)}
    {B : (testGraph h J).ConnectedComponent} {C : Set V} :
    C ∈ cellsOf B ↔ ∃ p : Instruction h J, p.1.1 = C ∧ (testGraph h J).connectedComponentMk p = B := by
  classical
  rw [cellsOf, Finset.mem_filter]
  constructor
  · rintro ⟨_, p, hp, hpC⟩
    exact ⟨p, hpC, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hp⟩
  · rintro ⟨p, rfl, hp⟩
    exact ⟨p.2.1, p, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 hp, rfl⟩

theorem cellsOf_subset {h : ι → PartialHomeomorph V V} {J : Finset (Set V)}
    (B : (testGraph h J).ConnectedComponent) : cellsOf B ⊆ J := fun C hC => by
  obtain ⟨p, rfl, _⟩ := mem_cellsOf.1 hC
  exact p.2.1

/-- Under (LS) the graph of a test on nonempty cells is finite. -/
theorem finite_components {h : ι → PartialHomeomorph V V} (hLS : LS h) {J : Finset (Set V)}
    (hne : ∀ C ∈ J, C.Nonempty) : Finite (testGraph h J).ConnectedComponent := by
  classical
  have h1 : {p : Set V × (ι × Bool) | p.1 ∈ J ∧ p.1 ⊆ signedDom h p.2}.Finite := by
    have h2 : ∀ C ∈ J, {s : ι × Bool | C ⊆ signedDom h s}.Finite := by
      intro C hC
      obtain ⟨x, hx⟩ := hne C hC
      exact (hLS x).1.subset fun s hs => hs hx
    refine (J.finite_toSet.biUnion fun C hC => (h2 C hC).image fun s => (C, s)).subset ?_
    rintro ⟨C, s⟩ ⟨hC, hs⟩
    exact Set.mem_iUnion₂.2 ⟨C, hC, s, hs, rfl⟩
  haveI : Finite (Instruction h J) := h1.to_subtype
  exact Quot.finite _

/-- For surviving components, a cell is used by exactly one chosen component if and only if exactly
one instruction on it is chosen. -/
theorem card_eq_one_iff {h : ι → PartialHomeomorph V V} {J : Finset (Set V)}
    {T : Finset (testGraph h J).ConnectedComponent} (hT : ∀ B ∈ T, Survives B) {C : Set V}
    [DecidablePred fun B : (testGraph h J).ConnectedComponent => C ∈ cellsOf B] :
    (T.filter fun B => C ∈ cellsOf B).card = 1 ↔
      ∃! p : Instruction h J, p.1.1 = C ∧ (testGraph h J).connectedComponentMk p ∈ T := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨B, hB⟩
    have h1 : B ∈ T.filter fun B => C ∈ cellsOf B := by
      rw [hB]
      exact Finset.mem_singleton_self B
    obtain ⟨hBT, hBC⟩ := Finset.mem_filter.1 h1
    obtain ⟨p, hpC, hpB⟩ := mem_cellsOf.1 hBC
    refine ⟨p, ⟨hpC, by rw [hpB]; exact hBT⟩, ?_⟩
    rintro q ⟨hqC, hqT⟩
    have h2 : (testGraph h J).connectedComponentMk q ∈ T.filter fun B => C ∈ cellsOf B :=
      Finset.mem_filter.2 ⟨hqT, mem_cellsOf.2 ⟨q, hqC, rfl⟩⟩
    rw [hB, Finset.mem_singleton] at h2
    exact hT B hBT q ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 h2) p
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 hpB) (hqC.trans hpC.symm)
  · rintro ⟨p, ⟨hpC, hpT⟩, huniq⟩
    refine ⟨(testGraph h J).connectedComponentMk p, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨hpT, mem_cellsOf.2 ⟨p, hpC, rfl⟩⟩, fun B hB => ?_⟩⟩
    obtain ⟨hBT, hBC⟩ := Finset.mem_filter.1 hB
    obtain ⟨q, hqC, rfl⟩ := mem_cellsOf.1 hBC
    rw [huniq q ⟨hqC, hBT⟩]

open Classical in
/-- **The numerical version of the test** (Section 2.1). The number of selections of surviving
components that use each cell in `J` exactly once is the coefficient of `∏_{C ∈ J} z_C` in the product
of the factors `1 + ∏_{C ∈ E_B} z_C` over the surviving components `B`. -/
theorem card_selections_eq_coeff (h : ι → PartialHomeomorph V V) (J : Finset (Set V))
    [Fintype (testGraph h J).ConnectedComponent] :
    (Finset.univ.filter fun T : Finset (testGraph h J).ConnectedComponent =>
      (∀ B ∈ T, Survives B) ∧ ∀ C ∈ J, ∃! p : Instruction h J,
        p.1.1 = C ∧ (testGraph h J).connectedComponentMk p ∈ T).card =
      (∏ B : (testGraph h J).ConnectedComponent with Survives B,
        (1 + ∏ C ∈ cellsOf B, (MvPolynomial.X C : MvPolynomial (Set V) ℕ))).coeff
        (∑ C ∈ J, Finsupp.single C 1) := by
  rw [coeff_prod_one_add _ (fun B => cellsOf B) J fun B _ => cellsOf_subset B]
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun B hB => Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 B hB⟩,
      fun C hC => (card_eq_one_iff h1).2 (h2 C hC)⟩
  · rintro ⟨h1, h2⟩
    have h3 : ∀ B ∈ T, Survives B := fun B hB => (Finset.mem_filter.1 (h1 hB)).2
    exact ⟨h3, fun C hC => (card_eq_one_iff h3).1 (h2 C hC)⟩

open Classical in
/-- The coefficient is positive exactly when the test is passed. -/
theorem passesTest_iff_coeff_pos (h : ι → PartialHomeomorph V V) (J : Finset (Set V))
    [Fintype (testGraph h J).ConnectedComponent] :
    PassesTest h J ↔ 0 < (∏ B : (testGraph h J).ConnectedComponent with Survives B,
      (1 + ∏ C ∈ cellsOf B, (MvPolynomial.X C : MvPolynomial (Set V) ℕ))).coeff
      (∑ C ∈ J, Finsupp.single C 1) := by
  rw [← card_selections_eq_coeff, Finset.card_pos]
  constructor
  · rintro ⟨𝒮, h1, h2⟩
    refine ⟨Finset.univ.filter fun B => B ∈ 𝒮, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · exact fun B hB => h1 B (Finset.mem_filter.1 hB).2
    · intro C hC
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h2 C hC
  · rintro ⟨T, hT⟩
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hT
    exact ⟨T, h1, h2⟩

/-! ### Figure 2 -/

/-- The only map interchanges two discrete points. -/
def swapMap (_ : Unit) : PartialHomeomorph Bool Bool where
  toFun := not
  invFun := not
  source := Set.univ
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := Set.mem_univ _
  left_inv' b _ := Bool.not_not b
  right_inv' b _ := Bool.not_not b
  continuousOn_toFun := continuous_of_discreteTopology.continuousOn
  continuousOn_invFun := continuous_of_discreteTopology.continuousOn

theorem swapMap_dom (s : Unit × Bool) : signedDom swapMap s = Set.univ := by
  obtain ⟨_, _ | _⟩ := s <;> rfl

theorem swapMap_apply (s : Unit × Bool) (b : Bool) : signedMap swapMap s b = !b := by
  obtain ⟨_, _ | _⟩ := s <;> rfl

/-- **Figure 2.** With one cell the test fails, because each sign forces the other one on the same
cell. With two singleton cells it is passed. -/
theorem figure2 : ¬PassesTest swapMap {Set.univ} ∧ PassesTest swapMap {{false}, {true}} := by
  classical
  have hlist : ∀ J : Finset (Set Bool), ∀ C ∈ J, ∀ x ∈ C, ∀ s, x ∈ signedDom swapMap s →
      C ⊆ signedDom swapMap s := fun J C _ x _ s _ => by
    rw [swapMap_dom]
    exact Set.subset_univ C
  constructor
  · intro hT
    obtain ⟨f, _, hf⟩ := (passesTest_iff (hlist _)).1 hT
    have hC : (Set.univ : Set Bool) ∈ (({Set.univ} : Finset (Set Bool)) : Set (Set Bool)) :=
      Finset.mem_coe.2 (Finset.mem_singleton_self _)
    exact inverseLabel_ne _ (hf ⟨Set.univ, hC⟩ ⟨Set.univ, hC⟩
      ⟨_, ⟨true, Set.mem_univ _, rfl⟩, Set.mem_univ _⟩).symm
  · refine (passesTest_iff (hlist _)).2 ⟨fun C => ((), if true ∈ (C : Set Bool) then true else false),
      fun C => ?_, fun C D hCD => ?_⟩
    · rw [swapMap_dom]
      exact Set.subset_univ _
    · obtain ⟨C, hC⟩ := C
      obtain ⟨D, hD⟩ := D
      obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := hCD
      rw [swapMap_apply] at hy
      have hx : x ∈ C := hx
      have hy : (!x) ∈ D := hy
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hC) with rfl | hC
      · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hD) with rfl | hD
        · rw [Set.mem_singleton_iff.1 hx] at hy
          exact absurd (Set.mem_singleton_iff.1 hy) (by decide)
        · rw [Finset.mem_singleton] at hD
          subst hD
          simp [inverseLabel]
      · rw [Finset.mem_singleton] at hC
        subst hC
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hD) with rfl | hD
        · simp [inverseLabel]
        · rw [Finset.mem_singleton] at hD
          subst hD
          rw [Set.mem_singleton_iff.1 hx] at hy
          exact absurd (Set.mem_singleton_iff.1 hy) (by decide)

open Classical in
/-- The refined example in Figure 2, for a family `J` that consists of the two singleton cells. -/
theorem figure2_product {J : Finset (Set Bool)} (hJ : J = {{false}, {true}})
    [Fintype (testGraph swapMap J).ConnectedComponent] :
    Fintype.card (testGraph swapMap J).ConnectedComponent = 2 ∧
    (∏ B : (testGraph swapMap J).ConnectedComponent with Survives B,
      (1 + ∏ C ∈ cellsOf B, (MvPolynomial.X C : MvPolynomial (Set Bool) ℕ))) =
        (1 + MvPolynomial.X {false} * MvPolynomial.X {true}) ^ 2 := by
  have hne : ({false} : Set Bool) ≠ {true} := by simp
  have hmem : ∀ c : Bool, ({c} : Set Bool) ∈ J := by
    intro c
    cases c <;> simp [hJ]
  have hJc : ∀ C ∈ J, ∃ c : Bool, C = {c} := by
    intro C hC
    rw [hJ, Finset.mem_insert, Finset.mem_singleton] at hC
    exact hC.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  -- the four instructions
  let inst : Bool → Bool → Instruction swapMap J := fun c b =>
    ⟨({c}, ((), b)), hmem c, by rw [swapMap_dom]; exact Set.subset_univ _⟩
  have hinst : ∀ p : Instruction swapMap J, ∃ c b, p = inst c b := by
    rintro ⟨⟨C, ⟨⟩, b⟩, hC, hs⟩
    obtain ⟨c, rfl⟩ := hJc C hC
    exact ⟨c, b, rfl⟩
  have hadj : ∀ c b c' b', (testGraph swapMap J).Adj (inst c b) (inst c' b') ↔ b' = !b ∧ c' = !c := by
    intro c b c' b'
    rw [testGraph_adj]
    constructor
    · rintro ⟨h1, _, ⟨x, hx, rfl⟩, hy⟩
      have hx : x = c := hx
      have hy : signedMap swapMap ((), b) x = c' := hy
      rw [swapMap_apply, hx] at hy
      exact ⟨congrArg Prod.snd h1, hy.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, !c, ⟨c, rfl, swapMap_apply _ _⟩, rfl⟩
  -- the two rows of the figure
  let row : Instruction swapMap J → Bool := fun p => xor (decide (true ∈ p.1.1)) p.1.2.2
  have hrow : ∀ c b, row (inst c b) = xor c b := by
    intro c b
    cases c <;> simp [row, inst]
  have hstep : ∀ p q, (testGraph swapMap J).Adj p q → row p = row q := by
    intro p q hpq
    obtain ⟨c, b, rfl⟩ := hinst p
    obtain ⟨c', b', rfl⟩ := hinst q
    obtain ⟨rfl, rfl⟩ := (hadj c b c' b').1 hpq
    rw [hrow, hrow]
    cases c <;> cases b <;> rfl
  have hwalk : ∀ p q, (testGraph swapMap J).Walk p q → row p = row q := by
    intro p q w
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hstep _ _ h).trans ih
  have hsame : ∀ p q, row p = row q → (testGraph swapMap J).connectedComponentMk p =
      (testGraph swapMap J).connectedComponentMk q := by
    intro p q h
    obtain ⟨c, b, rfl⟩ := hinst p
    obtain ⟨c', b', rfl⟩ := hinst q
    rw [hrow, hrow] at h
    by_cases hc : c = c'
    · subst hc
      have hb : b = b' := by revert h; cases c <;> cases b <;> cases b' <;> simp
      rw [hb]
    · refine SimpleGraph.ConnectedComponent.sound ((hadj c b c' b').2 ?_).reachable
      revert h hc
      cases c <;> cases b <;> cases c' <;> cases b' <;> simp
  let F : (testGraph swapMap J).ConnectedComponent → Bool :=
    SimpleGraph.ConnectedComponent.lift row fun p q w _ => hwalk p q w
  have hF : Function.Bijective F := by
    constructor
    · intro A B
      exact SimpleGraph.ConnectedComponent.ind₂ (fun p q h => hsame p q h) A B
    · intro b
      exact ⟨(testGraph swapMap J).connectedComponentMk (inst false b), (hrow false b).trans (by simp)⟩
  have hcard : Fintype.card (testGraph swapMap J).ConnectedComponent = 2 := by
    rw [Fintype.card_of_bijective hF, Fintype.card_bool]
  have hsupp : ∀ (B : (testGraph swapMap J).ConnectedComponent) p, p ∈ B.supp ↔ row p = F B := by
    intro B p
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact ⟨fun h => h ▸ rfl, fun h => hF.1 h⟩
  have hsurv : ∀ B : (testGraph swapMap J).ConnectedComponent, Survives B := by
    intro B p hp q hq hpq
    have h1 := ((hsupp B p).1 hp).trans ((hsupp B q).1 hq).symm
    obtain ⟨c, b, rfl⟩ := hinst p
    obtain ⟨c', b', rfl⟩ := hinst q
    have hc : c = c' := Set.singleton_injective hpq
    subst hc
    rw [hrow, hrow] at h1
    have hb : b = b' := by revert h1; cases c <;> cases b <;> cases b' <;> simp
    rw [hb]
  have hcells : ∀ B : (testGraph swapMap J).ConnectedComponent, cellsOf B = J := by
    intro B
    refine Finset.Subset.antisymm (cellsOf_subset B) fun C hC => ?_
    obtain ⟨c, rfl⟩ := hJc C hC
    refine mem_cellsOf.2 ⟨inst c (xor c (F B)), rfl, hF.1 ?_⟩
    change row (inst c (xor c (F B))) = F B
    rw [hrow]
    cases c <;> simp
  refine ⟨hcard, ?_⟩
  rw [Finset.filter_true_of_mem fun B _ => hsurv B]
  simp only [hcells]
  rw [Finset.prod_const, Finset.card_univ, hcard, hJ, Finset.prod_pair hne]

noncomputable instance : Fintype (testGraph swapMap {{false}, {true}}).ConnectedComponent :=
  haveI : Finite (Instruction swapMap {{false}, {true}}) :=
    inferInstanceAs (Finite {p : Set Bool × (Unit × Bool) //
      p.1 ∈ ({{false}, {true}} : Finset (Set Bool)) ∧ p.1 ⊆ signedDom swapMap p.2})
  haveI : Finite (testGraph swapMap {{false}, {true}}).ConnectedComponent := Quot.finite _
  Fintype.ofFinite _

open Classical in
/-- **The polynomial of the refined example** (Section 2.1, Figure 2). The graph of the test on the two singleton cells
has two components. Both survive, and each of them uses both cells. So the product is `(1 + z_x z_y)²`, and its
coefficient at `z_x z_y` is `2`: there are two instructions for orienting the one pair. -/
theorem figure2_polynomial :
    Fintype.card (testGraph swapMap {{false}, {true}}).ConnectedComponent = 2 ∧
    (∏ B : (testGraph swapMap {{false}, {true}}).ConnectedComponent with Survives B,
      (1 + ∏ C ∈ cellsOf B, (MvPolynomial.X C : MvPolynomial (Set Bool) ℕ))) =
        (1 + MvPolynomial.X {false} * MvPolynomial.X {true}) ^ 2 ∧
    ((1 + MvPolynomial.X {false} * MvPolynomial.X {true}) ^ 2 : MvPolynomial (Set Bool) ℕ).coeff
      (Finsupp.single {false} 1 + Finsupp.single {true} 1) = 2 := by
  refine ⟨(figure2_product rfl).1, (figure2_product rfl).2, ?_⟩
  have hne : ({false} : Set Bool) ≠ {true} := by simp
  obtain ⟨m, hm⟩ : ∃ m : Set Bool →₀ ℕ, m = Finsupp.single {false} 1 + Finsupp.single {true} 1 := ⟨_, rfl⟩
  have h1 : (MvPolynomial.X {false} * MvPolynomial.X {true} : MvPolynomial (Set Bool) ℕ) =
      MvPolynomial.monomial m 1 := by
    rw [hm, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  have h2 : m {false} = 1 := by
    rw [hm, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, Nat.add_zero]
  have h3 : m ≠ 0 := by
    rintro rfl
    simp at h2
  have h4 : (1 + MvPolynomial.monomial m 1 : MvPolynomial (Set Bool) ℕ) ^ 2 =
      1 + MvPolynomial.monomial m 1 + MvPolynomial.monomial m 1 + MvPolynomial.monomial (m + m) 1 := by
    have h5 : (MvPolynomial.monomial (m + m) 1 : MvPolynomial (Set Bool) ℕ) =
        MvPolynomial.monomial m 1 * MvPolynomial.monomial m 1 := by
      rw [MvPolynomial.monomial_mul, one_mul]
    rw [h5]
    ring
  rw [← hm, h1, h4]
  simp [MvPolynomial.coeff_monomial, MvPolynomial.coeff_one, h3]

end Paper1
