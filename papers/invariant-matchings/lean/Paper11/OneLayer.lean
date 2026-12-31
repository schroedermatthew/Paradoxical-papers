import Paper11.EntryLoads
import Paper11.Exclusion
import Paper11.JoinMinimal
import Paper11.RecipeReg
import Paper3.InvProbFullSupp

/-!
# Paper 11: the spectra of the forest `Y` (Section 8 and Section 13 for `q = 1`)

The three vectors generate the three monoids. For one layer the forest `Y` is regular, and its clopen spectra are `M`. Every count in `T_s` has a matching of Baire class one
that covers side `s`, and every count in `T_0 ∩ T_1` has a perfect matching of Baire class one. A Borel count on side `s` below `h ^ (2 m)` belongs to `T_s`.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology

/-- The vectors generate the monoids, and the depth is large enough for the multiples of `q`. -/
structure Par.Gen (p : Par) (M : AddSubmonoid ℕ) (T : Bool → AddSubmonoid ℕ) (q : ℕ) : Prop where
  gen_M : AddSubmonoid.closure (range p.g) = M
  gen_T : ∀ s, AddSubmonoid.closure (range (p.av s)) = T s
  d_mem : p.d ∈ M
  le : ∀ s, M ≤ T s
  mul_mem : ∀ s, ∀ x ∈ T s, p.h * x ∈ T (!s)
  bound : ∀ s k, q ∣ k → p.h ^ (2 * p.m) ≤ k → k ∈ T s

variable {p : Par} {M : AddSubmonoid ℕ} {T : Bool → AddSubmonoid ℕ} {q : ℕ}

theorem Par.Gen.g_mem (h : p.Gen M T q) (r : Fin p.d) : p.g r ∈ M := h.gen_M ▸ AddSubmonoid.subset_closure ⟨r, rfl⟩
theorem Par.Gen.av_mem (h : p.Gen M T q) (s : Bool) (r : Fin p.d) : p.av s r ∈ T s := h.gen_T s ▸ AddSubmonoid.subset_closure ⟨r, rfl⟩

theorem Par.Gen.fits (h : p.Gen M T q) : p.Fits T :=
  ⟨fun s => h.le s h.d_mem, fun r => h.av_mem false r, fun r => h.av_mem true r, fun s r => h.le s (h.g_mem r), h.mul_mem⟩

/-- The monoid in the test of the clopen lists. -/
theorem Par.Gen.closure_insert (h : p.Gen M T q) : AddSubmonoid.closure (insert p.d (range p.g)) = M := by
  refine le_antisymm (AddSubmonoid.closure_le.2 ?_) (h.gen_M ▸ AddSubmonoid.closure_mono (subset_insert _ _))
  rintro _ (rfl | ⟨r, rfl⟩)
  · exact h.d_mem
  · exact h.g_mem r

namespace Frame

variable {S : Frame p} (J : S.Join)

/-- The counts of the clopen perfect loads. -/
def clopenGood : AddSubmonoid ℕ where
  carrier := {k | ∃ f, Perfect J.sys k f ∧ ∀ n, IsLocallyConstant (f n)}
  zero_mem' := ⟨0, Perfect.zero, fun _ => IsLocallyConstant.const 0⟩
  add_mem' := by
    rintro k k' ⟨f, h1, h2⟩ ⟨f', h1', h2'⟩
    exact ⟨f + f', h1.add h1', fun n => (h2 n).comp₂ (h2' n) fun a b => a + b⟩

/-- **Section 8.3**, the second inclusion: the loads of the entries of `g`. -/
theorem closure_le_clopenGood : AddSubmonoid.closure (range p.g) ≤ clopenGood J := by
  rw [AddSubmonoid.closure_le]
  rintro _ ⟨r, rfl⟩
  exact ⟨(genRecipe J r fun _ => p.g r).load, ⟨Recipe.isLoad _, fun y => genRecipe_sum J r _ y fun _ _ _ => rfl⟩,
    fun n => Recipe.load_lc (genRecipe_reg J r (IsLocallyConstant.const _)) n⟩

/-- **Section 8.3**, the clopen perfect spectrum. -/
theorem Join.clopenPerfect_eq (h : p.Gen M T q) : J.graph.clopenPerfect = M := by
  ext k
  change k ∈ (J.paint.graph J.top J.forest').clopenPerfect ↔ _
  rw [Paint.mem_clopenPerfect]
  constructor
  · rintro ⟨f, h1, h2⟩
    have h3 := J.mem_of_clopen h1 h2
    rw [h.closure_insert] at h3; exact h3
  · intro hk
    have h1 := closure_le_clopenGood J
    rw [h.gen_M] at h1
    exact h1 hk

/-- **Section 8.3**, all clopen spectra: with full support the lists of the two sides and the perfect list agree. -/
theorem Join.clopenSide_eq (hL : S.L = 0) (h : p.Gen M T q) (s : Bool) : J.graph.clopenSide s = M := by
  have h1 := InvariantProb.clopenSide_eq_clopenPerfect_of_fullSupport (J.regular hL) (by have := p.three_le; omega) J.fullSupport
  rw [← J.clopenPerfect_eq h]
  cases s
  · exact h1.1.symm
  · exact h1.2.symm

instance : TopologicalSpace.MetrizableSpace S.Y := TopologicalSpace.metrizableSpace_of_t3_secondCountable _

theorem basis_Y (S : Frame p) : TopologicalSpace.IsTopologicalBasis {U : Set S.Y | IsClopen U} := isTopologicalBasis_isClopen

/-- **Section 8.5** with Section 13.2: the counts in `T_s` have matchings of Baire class one that cover side `s`. -/
theorem Join.baireSide_of_mem (h : p.Gen M T q) {s : Bool} {k : ℕ} (hk : k ∈ T s) : k ∈ J.graph.baireSide s := by
  rw [← h.gen_T s] at hk
  obtain ⟨f, h1, h2⟩ := good_of_closure J s hk
  exact J.paint.baireSide_of_pieces J.top J.forest' S.basis_Y h1 h2

/-- **Section 13.2**: the counts in `T_0 ∩ T_1` have perfect matchings of Baire class one. -/
theorem Join.bairePerfect_of_mem (h : p.Gen M T q) {k : ℕ} (h0 : k ∈ T false) (h1 : k ∈ T true) : k ∈ J.graph.bairePerfect := by
  have h2 : ∀ s, k ∈ T s := fun s => by cases s <;> assumption
  have h3 : ∀ s, ∃ f, Exact J.sys S.side s k f ∧ Piecewise J.sys S.zones f := fun s => by
    have h4 := h2 s
    rw [← h.gen_T s] at h4
    exact good_of_closure J s h4
  choose f hf hP using h3
  exact J.paint.bairePerfect_of_pieces J.top J.forest' S.basis_Y hf hP

/-- **Section 8.4**: a Borel count on side `s` below `h ^ (2 m)` belongs to `T_s`. -/
theorem Join.mem_of_borelSide [MeasurableSpace S.Y] [BorelSpace S.Y] (h : p.Gen M T q) {s : Bool} {k : ℕ} (hk : k ∈ J.graph.borelSide s)
    (hb : k < p.h ^ (2 * p.m)) : k ∈ T s := by
  change k ∈ (J.paint.graph J.top J.forest').borelSide s at hk
  rw [Paint.mem_borelSide] at hk
  obtain ⟨f, h1, h2⟩ := hk
  exact J.mem_of_borel h.fits hb h1 h2

/-- **The spectra of `Y` for `q = 1`.** The realization of Theorem A in this case. -/
theorem Join.spectra [MeasurableSpace S.Y] [BorelSpace S.Y] (hL : S.L = 0) (h : p.Gen M T 1) :
    J.graph.clopenPerfect = M ∧ (∀ s, J.graph.clopenSide s = M) ∧ (∀ s, J.graph.borelSide s = T s) ∧ (∀ s, J.graph.baireSide s = T s) ∧
      J.graph.borelPerfect = (T false : Set ℕ) ∩ T true ∧ J.graph.bairePerfect = (T false : Set ℕ) ∩ T true := by
  have h1 : ∀ s, J.graph.borelSide s ⊆ T s := fun s k hk => by
    by_cases hb : k < p.h ^ (2 * p.m)
    · exact J.mem_of_borelSide h hk hb
    · exact h.bound s k (one_dvd k) (not_lt.1 hb)
  have h2 : ∀ s, (T s : Set ℕ) ⊆ J.graph.baireSide s := fun s k hk => J.baireSide_of_mem h hk
  have h3 : ∀ s, J.graph.baireSide s ⊆ J.graph.borelSide s := fun s => J.graph.baireSide_subset_borelSide s
  have h4 : ∀ s, J.graph.borelSide s = T s := fun s => Subset.antisymm (h1 s) ((h2 s).trans (h3 s))
  have h5 : J.graph.borelPerfect = (T false : Set ℕ) ∩ T true := by rw [J.graph.borelPerfect_eq_inter, h4, h4]
  refine ⟨J.clopenPerfect_eq h, J.clopenSide_eq hL h, h4, fun s => Subset.antisymm ((h3 s).trans (h1 s)) (h2 s), h5, Subset.antisymm ?_ ?_⟩
  · exact J.graph.bairePerfect_subset_borelPerfect.trans h5.subset
  · exact fun k hk => J.bairePerfect_of_mem h hk.1 hk.2

end Frame

end Paper11
