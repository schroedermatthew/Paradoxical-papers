import Mathlib.Basic.Countable.Basic
import Mathlib.Topology.ClopenBox
import Mathlib.Topology.LocallyConstant.Algebra
import Paper11.Product
import Paper11.Requests

/-!
# Paper 11: charges on the new coordinate (Section 9.3, Lemma 14 and formula (7))

The second charge on the binary sequences has values in the space of the locally constant functions on `F × Z`. The value of a cylinder of length `n ≥ 1` depends on the new
coordinate only through its first `n - 1` digits. So the integral of the profile `t` over a proper part `A` of `Z` cannot be the indicator function of `F × A`.
-/

namespace Paper11

open Set Function Topology Word

/-- There are only countably many locally constant functions with countably many values. -/
theorem countable_locallyConstant {X K : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [SecondCountableTopology X]
    [Countable K] : Countable (LocallyConstant X K) := by
  classical
  have h1 : Countable (TopologicalSpace.Clopens X) := TopologicalSpace.Clopens.countable_iff_secondCountable.2 inferInstance
  let g : LocallyConstant X K → Finset (TopologicalSpace.Clopens X × K) := fun f =>
    (IsLocallyConstant.range_finite f.isLocallyConstant).toFinset.image fun v => (⟨f ⁻¹' {v}, f.isLocallyConstant.isClopen_fiber v⟩, v)
  have hg : Injective g := fun f f' h => by
    ext x
    have h2 : ((⟨f ⁻¹' {f x}, f.isLocallyConstant.isClopen_fiber _⟩, f x) : TopologicalSpace.Clopens X × K) ∈ g f :=
      Finset.mem_image.2 ⟨f x, (Set.Finite.mem_toFinset _).2 ⟨x, rfl⟩, rfl⟩
    rw [h] at h2
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h2
    have h3 : v = f x := congrArg Prod.snd hv
    have h4 : f' ⁻¹' {v} = f ⁻¹' {f x} := congrArg (fun q : TopologicalSpace.Clopens X × K => (q.1 : Set X)) hv
    have h5 : x ∈ f' ⁻¹' {v} := by rw [h4]; exact rfl
    exact (h3.symm.trans (Eq.symm h5))
  exact hg.countable

variable (K : Subfield ℝ) (𝓕 F : Type) [TopologicalSpace F]

/-- The values of the two charges: `G₁ × G₂`. -/
abbrev Charges := (𝓕 → K) × LocallyConstant (F × Cube) K

/-- The pairs whose second entry depends on the new coordinate only through the first `n` digits. -/
def digitGroup (n : ℕ) : AddSubgroup (Charges K 𝓕 F) where
  carrier := {v | ∀ x ω ω', pre n ω = pre n ω' → v.2 (x, ω) = v.2 (x, ω')}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := fun {a b} h h' x ω ω' hω => by
    change a.2 (x, ω) + b.2 (x, ω) = a.2 (x, ω') + b.2 (x, ω')
    rw [h x ω ω' hω, h' x ω ω' hω]
  neg_mem' := fun {a} h x ω ω' hω => by
    change -a.2 (x, ω) = -a.2 (x, ω')
    rw [h x ω ω' hω]

theorem monotone_digitGroup : Monotone (digitGroup K 𝓕 F) := fun _ m hnm _ hv x ω ω' hω => hv x ω ω' (pre_congr _ fun i hi => digits_of_pre m hω i (hi.trans_le hnm))

/-- Every locally constant function depends on finitely many digits. -/
theorem exists_digitGroup [CompactSpace F] (v : Charges K 𝓕 F) : ∃ n, v ∈ digitGroup K 𝓕 F n := by
  have h1 : IsLocallyConstant fun ω : Cube => fun x : F => v.2 (x, ω) := by
    obtain ⟨m, P, b, hP, -, -, hU, hb, -⟩ := v.2.isLocallyConstant.exists_levels
    have h2 : ∀ i, IsLocallyConstant fun ω : Cube => {x : F | (ω, x) ∈ Prod.swap ⁻¹' P i} := fun i => locallyConstant_section ((hP i).preimage continuous_swap)
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ω
    filter_upwards [Filter.eventually_all.2 fun i => (IsLocallyConstant.iff_eventually_eq _).1 (h2 i) ω] with ω' h
    funext x
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hU ▸ mem_univ (x, ω))
    have h3 : (x, ω') ∈ P i := (Set.ext_iff.1 (h i) x).2 hi
    exact (hb i _ h3).trans (hb i _ hi).symm
  obtain ⟨n, hn⟩ := exists_level h1
  exact ⟨n, fun x ω ω' h => congrFun (hn ω ω' h) x⟩

/-- The half of the space: `Z₊` for `true` and `Z₋` for `false`. -/
def half (b : Bool) : Set Cube := {ω | ω 0 = b}

theorem isClopen_half (b : Bool) : IsClopen (half b) := (isClopen_discrete {b}).preimage (continuous_apply 0)

theorem half_union : half true ∪ half false = univ := eq_univ_of_forall fun ω => by
  change ω 0 = true ∨ ω 0 = false
  cases ω 0
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem half_disjoint : Disjoint (half true) (half false) := disjoint_left.2 fun ω h h' => by
  have h1 : true = false := (Eq.symm h).trans h'
  cases h1

/-- The sign of a half. -/
noncomputable def sgn (b : Bool) : K := if b then 1 else -1

/-- **The new coordinate.** A probability with values in `K` and two charges on the binary sequences, with the properties of Lemma 14. -/
structure NewCoord (ε : K) where
  κ : Charge Cube (K × Charges K 𝓕 F)
  fills : FillsOn κ univ
  halves : ∀ b, κ (half b) = (1 / 2, 0, LocallyConstant.const _ (sgn K b * (2 * ε)⁻¹))
  digits : ∀ n (w : Word (n + 1)) x ω ω', pre n ω = pre n ω' → (κ (cyl w)).2.2 (x, ω) = (κ (cyl w)).2.2 (x, ω')

/-- **Lemma 14 (charges on the new coordinate).** -/
theorem lemma14 [Countable K] [Finite 𝓕] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [SecondCountableTopology F] (ε : K) :
    Nonempty (NewCoord K 𝓕 F ε) := by
  have h0 : Countable (LocallyConstant (F × Cube) K) := countable_locallyConstant
  have h1 : Countable (Charges K 𝓕 F) := inferInstanceAs (Countable ((𝓕 → K) × LocallyConstant (F × Cube) K))
  obtain ⟨κ, h2, h3, h4⟩ := exists_cube_charge (K := K) (Γ := Charges K 𝓕 F) (D := digitGroup K 𝓕 F)
    (c := fun b => (0, LocallyConstant.const _ (sgn K b * (2 * ε)⁻¹))) (monotone_digitGroup K 𝓕 F) (exists_digitGroup K 𝓕 F) fun b x ω ω' _ => rfl
  exact ⟨⟨κ, h2, h3, fun n w x ω ω' h => h4 n w x ω ω' h⟩⟩

variable {K 𝓕 F}

namespace NewCoord

variable {ε : K} (N : NewCoord K 𝓕 F ε)

/-- The probability `ρ`. -/
def ρ (A : Set Cube) : K := (N.κ A).1
/-- The first charge. -/
def ζ (A : Set Cube) : 𝓕 → K := (N.κ A).2.1
/-- The second charge. -/
def θ (A : Set Cube) : LocallyConstant (F × Cube) K := (N.κ A).2.2

/-- The whole space has mass one and first and second charge zero. -/
theorem κ_univ : N.κ univ = (1, 0) := by
  rw [← half_union, N.κ.union (isClopen_half _) (isClopen_half _) half_disjoint, N.halves, N.halves]
  refine Prod.ext ?_ (Prod.ext (add_zero _) ?_)
  · change (1 / 2 : K) + 1 / 2 = 1; ring
  · ext q
    change ((sgn K true * (2 * ε)⁻¹ + sgn K false * (2 * ε)⁻¹ : K) : ℝ) = ((0 : K) : ℝ)
    rw [sgn, sgn]
    congr 1
    simp

/-- The integral of the profile `t` over a clopen set against the second charge. -/
noncomputable def tInt (A : Set Cube) : LocallyConstant (F × Cube) K := ε • N.θ (A ∩ half true) - ε • N.θ (A ∩ half false)

/-- The integral over the whole space is the constant one. -/
theorem tInt_univ (hε : ε ≠ 0) : N.tInt univ = LocallyConstant.const _ 1 := by
  have h1 : ∀ b, N.θ (half b) = LocallyConstant.const _ (sgn K b * (2 * ε)⁻¹) := fun b => by rw [θ, N.halves]
  rw [tInt, univ_inter, univ_inter, h1, h1]
  ext q
  change ((ε * (sgn K true * (2 * ε)⁻¹) - ε * (sgn K false * (2 * ε)⁻¹) : K) : ℝ) = ((1 : K) : ℝ)
  congr 1
  rw [sgn, sgn]; simp only [ite_true, Bool.false_eq_true, ite_false]
  field_simp; ring

/-- The indicator function of `F × A`. -/
noncomputable def slabInd {A : Set Cube} (hA : IsClopen A) : LocallyConstant (F × Cube) K := by
  classical
  exact ⟨fun q => if q.2 ∈ A then 1 else 0, (locallyConstant_test' hA).comp_continuous continuous_snd⟩
where
  locallyConstant_test' {A : Set Cube} [DecidablePred (· ∈ A)] (hA : IsClopen A) : IsLocallyConstant fun ω => if ω ∈ A then (1 : K) else 0 := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ω
    by_cases h : ω ∈ A
    · filter_upwards [hA.2.mem_nhds h] with ω' h'; rw [ite_eq_left h, ite_eq_left h']
    · filter_upwards [hA.1.isOpen_compl.mem_nhds h] with ω' h'; rw [ite_eq_right h, ite_eq_right h']

/-- **Formula (7).** For every nonempty proper clopen part `A` of `Z` the integral of `t` over `A` is not the indicator function of `F × A`. -/
theorem formula7 [Nonempty F] {A : Set Cube} (hA : IsClopen A) (hne : A.Nonempty) (hprop : A ≠ univ) : N.tInt A ≠ slabInd hA := fun h => by
  classical
  obtain ⟨x⟩ := ‹Nonempty F›
  -- the least length that resolves the set
  have hex := exists_resolves hA
  have hn := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := fun h0 => by
    rw [h0] at hn
    obtain ⟨ω, hω⟩ := hne
    exact hprop (eq_univ_of_forall fun ω' => (hn ω ω' rfl).1 hω)
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  rw [hn'] at hn
  -- the integral depends on the first `n` digits
  have h1 : ∀ B : Set Cube, IsClopen B → Resolves (n + 1) B → ∀ ω ω', pre n ω = pre n ω' → N.θ B (x, ω) = N.θ B (x, ω') := fun B _ hB ω ω' hω => by
    let ev : ∀ ω : Cube, K × Charges K 𝓕 F →+ K := fun ω =>
      { toFun := fun v => v.2.2 (x, ω), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have h2 : ∀ ω, N.θ B (x, ω) = ∑ w : {w : Word (n + 1) // cyl w ⊆ B}, (N.κ (cyl w.1)).2.2 (x, ω) := fun ω => by
      have h3 : N.κ B = ∑ w : {w : Word (n + 1) // cyl w ⊆ B}, N.κ (cyl w.1) := by
        conv_lhs => rw [hB.eq_iUnion]
        exact N.κ.iUnion _ (fun w => isClopen_cyl w.1) fun w w' hw => cyl_disjoint fun h' => hw (Subtype.ext h')
      have h4 := congrArg (ev ω) h3
      rw [map_sum] at h4
      exact h4
    rw [h2, h2]
    exact Finset.sum_congr rfl fun w _ => N.digits n w.1 x ω ω' hω
  have hhalf : ∀ b, Resolves (n + 1) (half b) := fun b ω ω' hω => by
    change ω 0 = b ↔ ω' 0 = b
    rw [digits_of_pre _ hω 0 (Nat.succ_pos n)]
  have hcut : ∀ b, Resolves (n + 1) (A ∩ half b) := fun b ω ω' hω => and_congr (hn ω ω' hω) (hhalf b ω ω' hω)
  -- so the shorter length resolves the set
  refine Nat.find_min hex (m := n) (by omega) fun ω ω' hω => ?_
  have h5 : N.tInt A (x, ω) = N.tInt A (x, ω') := by
    change ε * N.θ (A ∩ half true) (x, ω) - ε * N.θ (A ∩ half false) (x, ω) = ε * N.θ (A ∩ half true) (x, ω') - ε * N.θ (A ∩ half false) (x, ω')
    rw [h1 _ (hA.inter (isClopen_half _)) (hcut true) ω ω' hω, h1 _ (hA.inter (isClopen_half _)) (hcut false) ω ω' hω]
  rw [h] at h5
  have h6 : ∀ ω, (slabInd (F := F) (K := K) hA) (x, ω) = if ω ∈ A then 1 else 0 := fun ω => rfl
  rw [h6, h6] at h5
  by_cases h7 : ω ∈ A <;> by_cases h8 : ω' ∈ A <;> simp_all

end NewCoord

end Paper11
