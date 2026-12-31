import Paper1.Theorem95
import Paper1.TheoremC
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Paper 1: what descends to the original action (Section 9.6)

* Solutions of systems descend to `D` from every compact extension with singleton fibers over `D`, and
  the extension of Theorem 9.5 has all of them.
* A clopen matching of a lifted presentation, on any set of vertices, descends to `X` exactly when its pieces are
  unions of fibers.
* The ordinary Tutte condition is not enough in Theorem 9.5: see `example96`.
-/

namespace Paper1

open Topology TopologicalSpace

/-! ### Solutions of systems -/

section Systems

variable {Γ X Y Y' : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y] [MulAction Γ Y']
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y'] [ContinuousConstSMul Γ X]
  [ContinuousConstSMul Γ Y] {D : SubMulAction Γ X} {π : Y → X} {s : D → Y}

/-- **Section 9.6.** A finite system with clopen constants on `X` has a clopen solution on the extension
of Theorem 9.5 exactly when it has a relatively clopen solution on `D`. -/
theorem IsFineExtension.base_systems (h : IsFineExtension D π s) {k n : ℕ}
    (𝓢 : System Γ (Fin k) (Fin n)) {c : Fin k → Set X} (hc : ∀ i, IsClopen (c i)) :
    (∃ P : Fin n → Set Y, (∀ i, IsClopen (P i)) ∧ Solves 𝓢 (fun i => π ⁻¹' c i) P) ↔
      ∃ Q : Fin n → Set D, (∀ i, IsClopen (Q i)) ∧
        Solves 𝓢 (fun i => Subtype.val ⁻¹' c i) Q := by
  have h1 := h.systems k n 𝓢 (fun i => π ⁻¹' c i) fun i => (hc i).preimage h.extension.continuous
  have h2 : (fun i => s ⁻¹' (π ⁻¹' c i)) = fun i => Subtype.val ⁻¹' c i := by
    funext i
    ext x
    rw [Set.mem_preimage, Set.mem_preimage, h.fibers.proj_section, Set.mem_preimage]
  rwa [h2] at h1

/-- **Section 9.6.** If the system has a clopen solution on some compact extension with singleton fibers
over `D`, it has one on the extension of Theorem 9.5. -/
theorem IsFineExtension.of_extension [T2Space X] [CompactSpace Y'] (h : IsFineExtension D π s)
    {k n : ℕ} (𝓢 : System Γ (Fin k) (Fin n)) {c : Fin k → Set X} (hc : ∀ i, IsClopen (c i))
    {π' : Y' → X} {s' : D → Y'} (hs' : SingletonFibers π' s') (hπ' : IsExtension Γ π')
    (h' : ∃ P : Fin n → Set Y', (∀ i, IsClopen (P i)) ∧ Solves 𝓢 (fun i => π' ⁻¹' c i) P) :
    ∃ P : Fin n → Set Y, (∀ i, IsClopen (P i)) ∧ Solves 𝓢 (fun i => π ⁻¹' c i) P :=
  (h.base_systems 𝓢 hc).2 (hs'.exists_solution_of_extension hπ' h')

end Systems

/-! ### Matchings -/

section Matchings

variable {Γ X Y J I : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y] [TopologicalSpace X]
  [TopologicalSpace Y] [ContinuousConstSMul Γ X] [ContinuousConstSMul Γ Y] [TopologicalSpace J]
  [DiscreteTopology J] [Finite J]

/-- **A closed map and a union of fibers** (Section 9.6). Let `p` take closed sets to closed sets, and let `U` be a
union of fibers. Then `p` takes relatively closed subsets of `U` to relatively closed subsets of `p(U)`. -/
theorem isClosed_image_of_fibers {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z'] {p : Z → Z'}
    (hp : IsClosedMap p) {U A : Set Z} (hU : ∀ v w, v ∈ U → p v = p w → w ∈ U) (hAU : A ⊆ U)
    (hA : IsClosed (Subtype.val ⁻¹' A : Set U)) :
    IsClosed (Subtype.val ⁻¹' (p '' A) : Set (p '' U)) := by
  obtain ⟨C, hC, hCA⟩ := isClosed_induced_iff.1 hA
  have hmem : ∀ v (hv : v ∈ U), v ∈ C ↔ v ∈ A := fun v hv => Set.ext_iff.1 hCA ⟨v, hv⟩
  -- `p(U ∩ C) = p(U) ∩ p(C)`
  have h1 : (Subtype.val ⁻¹' (p '' A) : Set (p '' U)) = Subtype.val ⁻¹' (p '' C) := by
    ext ⟨_, u, hu, rfl⟩
    constructor
    · rintro ⟨a, ha, e⟩
      exact ⟨a, (hmem a (hAU ha)).2 ha, e⟩
    · rintro ⟨c, hc, e⟩
      exact ⟨c, (hmem c (hU u c hu e.symm)).1 hc, e⟩
  rw [h1]
  exact (hp C hC).preimage continuous_subtype_val

/-- **Descent of a matching** (Section 9.6). Let `Y` be a compact extension of a Hausdorff space `X`. A clopen
matching of the lifted presentation on a set `U` is the inverse image of a clopen matching on `X` exactly when its
pieces are unions of fibers. The set `U` need not be open or closed. -/
theorem Presentation.descends_iff [CompactSpace Y] [T2Space X] {π : Y → X} (hπ : IsExtension Γ π)
    (R : Presentation Γ J I X) {U : Set (J × Y)} {P : I → Set (J × Y)}
    (hP : ClopenMatchingOn (R.pull hπ.continuous hπ.map_smul).label U P) :
    (∃ U' P', ClopenMatchingOn R.label U' P' ∧ U = Prod.map id π ⁻¹' U' ∧
      ∀ i, P i = Prod.map id π ⁻¹' P' i) ↔
      ∀ i v w, v ∈ P i → Prod.map id π v = Prod.map id π w → w ∈ P i := by
  constructor
  · rintro ⟨_, P', _, _, h⟩ i v w hv e
    rw [h i] at hv ⊢
    rw [Set.mem_preimage, ← e]
    exact hv
  intro hsat
  have hsurj : Function.Surjective (Prod.map id π : J × Y → J × X) :=
    Function.surjective_id.prodMap hπ.surjective
  have hclosed : IsClosedMap (Prod.map id π : J × Y → J × X) :=
    (continuous_id.prodMap hπ.continuous).isClosedMap
  have hlabel := R.label_pull hπ.continuous hπ.map_smul
  -- the labels carry fibers to fibers
  have key : ∀ a w, Prod.map id π w ∈ piece R.label (fun i => Prod.map id π '' P i) a ↔
      w ∈ piece (R.pull hπ.continuous hπ.map_smul).label P a := by
    rintro ⟨i, _ | _⟩ w
    · constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, e⟩
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
        have hv1 : v.1 = R.src i := (hP.dom i hv).1
        have e3 : π ((R.move i)⁻¹ • w.2) = π v.2 := by
          rw [hπ.map_smul, inv_smul_eq_iff]
          exact e2.symm
        exact ⟨(R.src i, (R.move i)⁻¹ • w.2),
          hsat i v _ hv (Prod.ext hv1 e3.symm), Prod.ext e1 (smul_inv_smul _ _)⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, ⟨v, hv, rfl⟩, hlabel i v⟩
    · exact ⟨fun ⟨v, hv, e⟩ => hsat i v w hv e, fun hw => ⟨w, hw, rfl⟩⟩
  -- so all pieces are unions of fibers, and so is `U`
  have hpiece : ∀ a v w, v ∈ piece (R.pull hπ.continuous hπ.map_smul).label P a →
      Prod.map id π v = Prod.map id π w → w ∈ piece (R.pull hπ.continuous hπ.map_smul).label P a :=
    fun a v w hv e => (key a w).1 (e ▸ (key a v).2 hv)
  have hU : ∀ v w, v ∈ U → Prod.map id π v = Prod.map id π w → w ∈ U := fun v w hv e => by
    obtain ⟨a, ha, _⟩ := hP.unique v hv
    exact hP.sub a (hpiece a v w ha e)
  have himage : ∀ a, piece R.label (fun i => Prod.map id π '' P i) a =
      Prod.map id π '' piece (R.pull hπ.continuous hπ.map_smul).label P a := by
    intro a
    ext x
    obtain ⟨w, rfl⟩ := hsurj x
    exact ⟨fun h => ⟨w, (key a w).1 h, rfl⟩, fun ⟨v, hv, e⟩ => (key a w).2 (hpiece a v w hv e)⟩
  refine ⟨Prod.map id π '' U, fun i => Prod.map id π '' P i, ⟨?_, fun a => ?_, fun a => ?_, ?_⟩,
    Set.Subset.antisymm (Set.subset_preimage_image _ _) fun w ⟨v, hv, e⟩ => hU v w hv e,
    fun i => Set.Subset.antisymm (Set.subset_preimage_image _ _) fun w ⟨v, hv, e⟩ => hsat i v w hv e⟩
  · rintro i _ ⟨v, hv, rfl⟩
    exact hP.dom i hv
  · rw [himage]
    exact Set.image_mono (hP.sub a)
  · -- the images of a piece and of its complement in `U` are relatively closed and disjoint
    rw [himage]
    refine ⟨isClosed_image_of_fibers hclosed hU (hP.sub a) (hP.clopen a).1, isClosed_compl_iff.1 ?_⟩
    have h1 : IsClosed (Subtype.val ⁻¹'
        (U \ piece (R.pull hπ.continuous hπ.map_smul).label P a) : Set U) := by
      have e : (Subtype.val ⁻¹' (U \ piece (R.pull hπ.continuous hπ.map_smul).label P a) : Set U) =
          (Subtype.val ⁻¹' piece (R.pull hπ.continuous hπ.map_smul).label P a)ᶜ :=
        Set.ext fun v => ⟨fun h => h.2, fun h => ⟨v.2, h⟩⟩
      rw [e]
      exact (hP.clopen a).compl.1
    convert isClosed_image_of_fibers hclosed hU Set.diff_subset h1 using 1
    ext ⟨_, u, hu, rfl⟩
    constructor
    · exact fun h => ⟨u, ⟨hu, fun h' => h ⟨u, h', rfl⟩⟩, rfl⟩
    · rintro ⟨v, hv, e⟩ ⟨w, hw, e'⟩
      exact hv.2 (hpiece a w v hw (e'.trans e.symm))
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, ha, huniq⟩ := hP.unique w hw
    exact ⟨a, (key a w).2 ha, fun b hb => huniq b ((key b w).1 hb)⟩

end Matchings

/-! ### The 3-adic integers -/

/-- The group of integers acts on the 3-adic integers by translations. -/
noncomputable instance : MulAction (Multiplicative ℤ) ℤ_[3] where
  smul n x := ((Multiplicative.toAdd n : ℤ) : ℤ_[3]) + x
  one_smul x := by
    change ((0 : ℤ) : ℤ_[3]) + x = x
    rw [Int.cast_zero, zero_add]
  mul_smul m n x := by
    change ((Multiplicative.toAdd m + Multiplicative.toAdd n : ℤ) : ℤ_[3]) + x =
      ((Multiplicative.toAdd m : ℤ) : ℤ_[3]) + (((Multiplicative.toAdd n : ℤ) : ℤ_[3]) + x)
    rw [Int.cast_add, add_assoc]

instance : ContinuousConstSMul (Multiplicative ℤ) ℤ_[3] :=
  ⟨fun _ => continuous_const.add continuous_id⟩

/-- The translation `T x = x + 1`, as an element of the group. -/
def addOne : Multiplicative ℤ := Multiplicative.ofAdd 1

theorem addOne_smul (x : ℤ_[3]) : addOne • x = 1 + x := by
  change ((1 : ℤ) : ℤ_[3]) + x = 1 + x
  rw [Int.cast_one]

/-- The set of ordinary integers, one orbit in the 3-adic integers. -/
noncomputable def ordinaryIntegers : SubMulAction (Multiplicative ℤ) ℤ_[3] where
  carrier := Set.range (Int.cast : ℤ → ℤ_[3])
  smul_mem' n := by
    rintro _ ⟨m, rfl⟩
    exact ⟨Multiplicative.toAdd n + m, Int.cast_add _ _⟩

/-- An ordinary integer, as a point of `ordinaryIntegers`. -/
noncomputable def ordinary (n : ℤ) : ordinaryIntegers := ⟨(n : ℤ_[3]), n, rfl⟩

/-- **Alternate edges.** The graph of `T` on the 3-adic integers has an ordinary perfect matching: `X` is
the disjoint union of some set `P` and of `T P`. -/
theorem exists_alternate_edges : ∃ P : Set ℤ_[3], ∀ x, x ∈ P ↔ x ∉ (fun z => addOne • z) '' P := by
  -- count the steps from a representative of the orbit
  let r : ℤ_[3] → ℤ_[3] := fun x =>
    (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℤ_[3]) x).out
  have hr : ∀ x, ∃ n : ℤ, x = n + r x := by
    intro x
    have h : (MulAction.orbitRel (Multiplicative ℤ) ℤ_[3]).r (r x) x :=
      Quotient.exact (Quotient.out_eq _)
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
    exact ⟨Multiplicative.toAdd g⁻¹, by
      rw [← hg]
      exact (inv_smul_smul g x).symm⟩
  have hr1 : ∀ x, r (addOne⁻¹ • x) = r x := by
    intro x
    have h : Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℤ_[3]) (addOne⁻¹ • x) =
        Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) ℤ_[3]) x :=
      Quotient.sound (MulAction.orbitRel_apply.2 ⟨addOne⁻¹, rfl⟩)
    exact congrArg Quotient.out h
  choose n hn using hr
  have hstep : ∀ x, n x = n (addOne⁻¹ • x) + 1 := by
    intro x
    have h1 : (addOne⁻¹ • x : ℤ_[3]) = n (addOne⁻¹ • x) + r x := by
      have h2 := hn (addOne⁻¹ • x)
      rwa [hr1] at h2
    have h3 : x = 1 + (addOne⁻¹ • x : ℤ_[3]) := by
      rw [← addOne_smul, smul_inv_smul]
    have h4 : ((n x : ℤ) : ℤ_[3]) = ((n (addOne⁻¹ • x) + 1 : ℤ) : ℤ_[3]) := by
      have h5 : (n x : ℤ_[3]) + r x = (n (addOne⁻¹ • x) + 1) + r x :=
        calc (n x : ℤ_[3]) + r x = x := (hn x).symm
          _ = 1 + (addOne⁻¹ • x : ℤ_[3]) := h3
          _ = 1 + (n (addOne⁻¹ • x) + r x) := congrArg (fun y => 1 + y) h1
          _ = (n (addOne⁻¹ • x) + 1) + r x := by ring
      rw [Int.cast_add, Int.cast_one]
      exact add_right_cancel h5
    exact Int.cast_injective h4
  refine ⟨{x | Even (n x)}, fun x => ?_⟩
  rw [mem_translate]
  change Even (n x) ↔ ¬Even (n (addOne⁻¹ • x))
  rw [hstep x, Int.even_add_one]

/-- **Why the ordinary Tutte condition is not enough** (Section 9.6). The integers act on the compact
space of 3-adic integers by translations, and the ordinary integers are a countable dense orbit. The
graph of `T x = x + 1` has an ordinary perfect matching. But no compact extension with singleton fibers
over the ordinary integers has a clopen perfect matching along the lifted edges of `T`. -/
theorem example96 : (ordinaryIntegers : Set ℤ_[3]).Countable ∧
    Dense (ordinaryIntegers : Set ℤ_[3]) ∧
    (∃ P : Set ℤ_[3], ∀ x, x ∈ P ↔ x ∉ (fun z => addOne • z) '' P) ∧
    ∀ (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] [MulAction (Multiplicative ℤ) Y]
      (π : Y → ℤ_[3]) (s : ordinaryIntegers → Y), IsExtension (Multiplicative ℤ) π →
      SingletonFibers π s →
      ¬∃ P : Set Y, IsClopen P ∧ ∀ y, y ∈ P ↔ y ∉ (fun z => addOne • z) '' P := by
  refine ⟨Set.countable_range _, PadicInt.denseRange_intCast, exists_alternate_edges, ?_⟩
  rintro Y _ _ _ π s hπ hs ⟨P, hP, h⟩
  -- membership alternates along the orbit
  have hstep : ∀ n : ℤ, s (ordinary (n + 1)) ∈ P ↔ s (ordinary n) ∉ P := by
    intro n
    have h1 : ordinary (n + 1) = addOne • ordinary n := Subtype.ext (by
      change ((n + 1 : ℤ) : ℤ_[3]) = addOne • (n : ℤ_[3])
      rw [addOne_smul, Int.cast_add, Int.cast_one, add_comm])
    rw [h1, hs.section_smul hπ, h, mem_translate, inv_smul_smul]
  have hodd : ∀ m : ℕ, s (ordinary (2 * m + 1)) ∈ P ↔ s (ordinary 0) ∉ P := by
    intro m
    induction m with
    | zero =>
      have h1 := hstep 0
      rw [zero_add] at h1
      simpa using h1
    | succ m ih =>
      have h1 := hstep (2 * m + 1)
      have h2 := hstep (2 * m + 1 + 1)
      have e : (2 * ((m + 1 : ℕ) : ℤ) + 1) = 2 * m + 1 + 1 + 1 := by
        push_cast
        ring
      rw [e, h2, h1, not_not, ih]
  -- the odd numbers `3 ^ k` tend to `0`
  have hpow : ∀ k : ℕ, s (ordinary (3 ^ k)) ∈ P ↔ s (ordinary 0) ∉ P := by
    intro k
    obtain ⟨m, hm⟩ : Odd (3 ^ k) := Odd.pow (by decide)
    have e : (3 ^ k : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
    rw [e]
    exact hodd m
  have hlim : Filter.Tendsto (fun k : ℕ => ordinary (3 ^ k)) Filter.atTop (𝓝 (ordinary 0)) := by
    refine tendsto_subtype_rng.2 ?_
    have h1 : ‖(3 : ℤ_[3])‖ < 1 := by
      have h2 := PadicInt.norm_p (p := 3)
      norm_num at h2 ⊢
      rw [h2]
      norm_num
    have h3 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1
    have e1 : (fun k : ℕ => ((ordinary (3 ^ k) : ordinaryIntegers) : ℤ_[3])) =
        fun k => (3 : ℤ_[3]) ^ k := by
      funext k
      change ((3 ^ k : ℤ) : ℤ_[3]) = 3 ^ k
      push_cast
      rfl
    have e2 : ((ordinary 0 : ordinaryIntegers) : ℤ_[3]) = 0 := Int.cast_zero
    rw [e1, e2]
    exact h3
  have hlim' := ((hs.continuous_section hπ).tendsto (ordinary 0)).comp hlim
  by_cases h0 : s (ordinary 0) ∈ P
  · obtain ⟨k, hk⟩ := (hlim'.eventually (hP.2.mem_nhds h0)).exists
    exact (hpow k).1 hk h0
  · obtain ⟨k, hk⟩ := (hlim'.eventually (hP.compl.2.mem_nhds h0)).exists
    exact hk ((hpow k).2 h0)

end Paper1
