import Paper2.EqualCells
import Paper2.Transport
import Paper2.SignedFilling
import Paper2.ThreeSheets

/-!
# Paper 2, §4. Prescribing signed charges and permitted pairs

Rule 1 requires a nonempty cell for *every* entry of the list, including
zeros. For Rule 3 we apply Rule 1 to the incident edges of each cell, pair
their pieces by Rule 2, and glue the resulting maps.
-/

noncomputable section
open Classical TopologicalSpace

namespace Paper2.Filling
open Avoidance Pairing Cells

variable {X Y I K J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {μ : J → Set X → ℚ} {ν : J → Set Y → ℚ}

private theorem split_list (h : ∀ j, ClopenCharge (μ j)) (hf : Fills μ)
    {D : Set X} (hd : IsClopen D) (hne : D.Nonempty) {n : ℕ} (hn : 0 < n)
    (a : Fin n → J → ℚ) (he : ∑ i, a i = vector μ D) :
    ∃ P : Fin n → Set X, (∀ i, IsClopen (P i) ∧ (P i).Nonempty) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = D ∧
      ∀ i, vector μ (P i) = a i := by
  induction n generalizing D with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n = 0
    · subst n
      refine ⟨fun _ => D, fun _ => ⟨hd, hne⟩, ?_, ?_, ?_⟩
      · exact fun i j hij => (hij (Fin.ext (by omega))).elim
      · ext x
        exact Set.mem_iUnion.trans ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨0, hx⟩⟩
      · intro i
        rw [show i = 0 from Fin.ext (by omega)]
        rw [Fin.sum_univ_succ] at he
        simpa using he.symm
    rw [Fin.sum_univ_succ] at he
    obtain ⟨U, hu, hnu, hs, hv⟩ := hf D hd hne (a 0)
    have rem : ∑ i : Fin n, a i.succ = vector μ (D \ U) := by
      have hpart := partition (vector_value h) hd hu
      rw [Set.inter_eq_self_of_subset_right hs.1, show vector μ U = a 0 from funext hv] at hpart
      exact add_left_cancel (he.trans hpart.symm)
    obtain ⟨P, hp, hdis, hcov, heq⟩ :=
      ih (hd.diff hu) (Set.sdiff_nonempty.mpr hs.2) (Nat.pos_of_ne_zero hn') _ rem
    have sep (i : Fin n) : Disjoint U (P i) := by
      have sub : P i ⊆ D \ U := hcov ▸ Set.subset_iUnion P i
      exact Set.disjoint_left.mpr fun _ hx hy => (sub hy).2 hx
    refine ⟨Fin.cons U P, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hu, hnu⟩
      | succ i => simpa using hp i
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun h => (h rfl).elim
      · rename_i j
        exact fun _ => by simpa using sep j
      · rename_i i
        exact fun _ => by simpa using (sep i).symm
      · rename_i i j
        intro hij
        simpa using @hdis i j (fun e => hij (congrArg Fin.succ e))
    · rw [Set.iUnion_fin_add_one_eq_iUnion_succ]
      simp [Function.comp_def, hcov, hs.1]
    · intro i
      cases i using Fin.cases with
      | zero => exact funext hv
      | succ i => simpa using heq i

/-- §4, Rule 1. Split a nonempty clopen into nonempty pieces of any prescribed
finite family of signed charges with the correct total. -/
theorem split_family [Fintype I] [Nonempty I] (h : ∀ j, ClopenCharge (μ j)) (hf : Fills μ)
    {D : Set X} (hd : IsClopen D) (hne : D.Nonempty)
    (a : I → J → ℚ) (he : ∑ i, a i = vector μ D) :
    ∃ P : I → Set X, (∀ i, IsClopen (P i) ∧ (P i).Nonempty) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = D ∧
      ∀ i, vector μ (P i) = a i := by
  let e := Fintype.equivFin I
  obtain ⟨P, hp, hdj, hD, hv⟩ :=
    split_list h hf hd hne Fintype.card_pos (a ∘ e.symm) ((e.symm.sum_comp a).trans he)
  refine ⟨P ∘ e, fun i => hp _, fun _ _ hij => hdj (e.injective.ne hij), ?_, ?_⟩
  · exact (e.surjective.iUnion_comp P).trans hD
  · intro i
    simpa using hv (e i)

/-- Split each source cell along exactly its incident edges. The resulting
cells are indexed by permitted pairs, including pairs assigned charge zero. -/
private theorem split_incident [Fintype K]
    (h : ∀ j, ClopenCharge (μ j)) (hf : Fills μ)
    {p : X → I} (hp : IsLocallyConstant p) (hs : Function.Surjective p)
    {E : I → K → Prop} (ht : ∀ i, ∃ k, E i k)
    (w : I → K → J → ℚ) (hz : ∀ i k, ¬ E i k → w i k = 0)
    (hw : ∀ i, ∑ k, w i k = vector μ {x | p x = i}) :
    ∃ A : {z : I × K // E z.1 z.2} → Set X,
      (∀ z, IsClopen (A z) ∧ (A z).Nonempty) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (⋃ z, A z) = Set.univ ∧
      (∀ z, vector μ (A z) = w z.1.1 z.1.2) ∧
      ∀ z, ∀ x ∈ A z, p x = z.1.1 := by
  have split (i : I) :
      ∃ P : {k // E i k} → Set X, (∀ k, IsClopen (P k) ∧ (P k).Nonempty) ∧
        Pairwise (fun k l => Disjoint (P k) (P l)) ∧ (⋃ k, P k) = {x | p x = i} ∧
        ∀ k, vector μ (P k) = w i k.val := by
    have : Nonempty {k // E i k} := by
      obtain ⟨k, hk⟩ := ht i
      exact ⟨⟨k, hk⟩⟩
    apply split_family h hf (hp.isClopen_fiber i) (hs i)
    refine Eq.trans ?_ (hw i)
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ fun _ => rfl
    exact fun k hk => hz i k fun he => hk ⟨⟨k, he⟩, rfl⟩
  choose P hc hd hu hv using split
  have sub (i : I) (k : {k // E i k}) : P i k ⊆ {x | p x = i} :=
    (hu i) ▸ Set.subset_iUnion (P i) k
  refine ⟨fun z => P z.1.1 ⟨z.1.2, z.2⟩, fun _ => hc _ _, ?_, ?_, fun _ => hv _ _,
    fun _ _ hx => sub _ _ hx⟩
  · rintro ⟨⟨i,k⟩,hik⟩ ⟨⟨j,l⟩,hjl⟩ hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : p x = i := sub i ⟨k,hik⟩ hx
    have hy' : p x = j := sub j ⟨l,hjl⟩ hy
    obtain rfl := hx'.symm.trans hy'
    have hkl : (⟨k,hik⟩ : {k // E i k}) ≠ ⟨l,hjl⟩ := fun e => hne
      (Subtype.ext (Prod.ext rfl (congrArg Subtype.val e)))
    exact Set.disjoint_left.mp (hd i hkl) hx hy
  · refine Set.iUnion_eq_univ_iff.mpr fun x => ?_
    have hx : x ∈ ⋃ k, P (p x) k := by rw [hu]; exact rfl
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨(p x, k.val), k.property⟩, hk⟩

variable [CompactSpace X] [T2Space Y]

/-- Homeomorphisms on paired clopen cells give one homeomorphism. -/
private theorem glue_maps {A : I → Set X} {B : I → Set Y}
    (ha : ∀ i, IsClopen (A i)) (da : Pairwise fun i j => Disjoint (A i) (A j))
    (ua : (⋃ i, A i) = Set.univ)
    (db : Pairwise fun i j => Disjoint (B i) (B j)) (ub : (⋃ i, B i) = Set.univ)
    (e : ∀ i, A i ≃ₜ B i) :
    ∃ f : X ≃ₜ Y, ∀ i (x : A i), f x = (e i x).val := by
  choose r hr using Set.iUnion_eq_univ_iff.mp ua
  let f : X → Y := fun x => (e (r x) ⟨x, hr x⟩).val
  have he (i : I) (x : A i) : f x = (e i x).val := by
    have hir : r x = i := by
      by_contra ne
      exact Set.disjoint_left.mp (da ne) (hr x) x.property
    have aux (j : I) (h : j = i) (hx : (x : X) ∈ A j) :
        (e j ⟨x, hx⟩).val = (e i x).val := by
      subst j
      rfl
    exact aux _ hir (hr x)
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ht : ContinuousOn f (A (r x)) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have eq : (A (r x)).domRestrict f = fun y : A (r x) => (e (r x) y).val :=
        funext (he (r x))
      rw [eq]
      exact continuous_subtypeVal.comp (e _).continuous
    exact ht.continuousAt ((ha _).2.mem_nhds (hr x))
  have hb : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hix : f x ∈ B (r x) := (e _ _).property
      have hiy : f y ∈ B (r y) := (e _ _).property
      have hir : r x = r y := by
        by_contra ne
        exact Set.disjoint_left.mp (db ne) (hxy ▸ hix) hiy
      let a : A (r x) := ⟨x, hr x⟩
      let b : A (r x) := ⟨y, hir.symm ▸ hr y⟩
      have eq : e (r x) a = e (r x) b := Subtype.ext
        ((he _ a).symm.trans (hxy.trans (he _ b)))
      exact congrArg Subtype.val ((e _).injective eq)
    · intro y
      obtain ⟨i, hy⟩ := Set.iUnion_eq_univ_iff.mp ub y
      obtain ⟨x, hx⟩ := (e i).surjective ⟨y, hy⟩
      exact ⟨x, (he i x).trans (congrArg Subtype.val hx)⟩
  exact ⟨(Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hc hc.isClosedMap, he⟩

variable [T2Space X] [ZeroDimensionalSpace X] [SecondCountableTopology X]
  [CompactSpace Y] [ZeroDimensionalSpace Y] [SecondCountableTopology Y]

/-- Apply Rule 2 on each matched pair, then add the charges of the intersections
with the finitely many source cells. -/
private theorem match_cells [Fintype I] (h : ∀ j, ClopenCharge (μ j)) (hf : Fills μ)
    (g : ∀ j, ClopenCharge (ν j)) (gf : Fills ν)
    {A : I → Set X} {B : I → Set Y}
    (ha : ∀ i, IsClopen (A i) ∧ (A i).Nonempty)
    (da : Pairwise fun i j => Disjoint (A i) (A j)) (ua : (⋃ i, A i) = Set.univ)
    (hb : ∀ i, IsClopen (B i) ∧ (B i).Nonempty)
    (db : Pairwise fun i j => Disjoint (B i) (B j)) (ub : (⋃ i, B i) = Set.univ)
    (he : ∀ i, vector μ (A i) = vector ν (B i)) :
    ∃ f : X ≃ₜ Y, (∀ U, IsClopen U → vector μ U = vector ν (f '' U)) ∧
      ∀ i, Set.MapsTo f (A i) (B i) := by
  have pair (i : I) : ∃ e : A i ≃ₜ B i, ∀ S, IsClopen S →
      value (vector μ) (A i) S = value (vector ν) (B i) (e '' S) := by
    have : Nonempty (A i) := (ha i).2.to_subtype
    have : Nonempty (B i) := (hb i).2.to_subtype
    have : CompactSpace (A i) := isCompact_iff_compactSpace.mp (ha i).1.1.isCompact
    have : CompactSpace (B i) := isCompact_iff_compactSpace.mp (hb i).1.1.isCompact
    obtain ⟨e, hy⟩ := filling_homeomorph (fun j => charge_value (h j) (ha i).1)
      (fun j => charge_value (g j) (hb i).1)
      (fills_value hf (ha i).1) (fills_value gf (hb i).1)
      (fun j => by rw [value_univ, value_univ]; exact congrFun (he i) j)
    exact ⟨e, fun S hs => funext (hy S hs)⟩
  choose e hv using pair
  obtain ⟨f, hmap⟩ := glue_maps (fun i => (ha i).1) da ua db ub e
  refine ⟨f, ?_, ?_⟩
  · intro U hu
    let D (i : I) := A i ∩ U
    have hd (i : I) : IsClopen (D i) := (ha i).1.inter hu
    have sep : Pairwise fun i j => Disjoint (D i) (D j) :=
      fun _ _ hij => (da hij).mono Set.inter_subset_left Set.inter_subset_left
    have cov : (⋃ i, D i) = U := by
      unfold D
      rw [← Set.iUnion_inter, ua, Set.univ_inter]
    have cell (i : I) : vector μ (D i) = vector ν (f '' D i) := by
      let S : Set (A i) := Subtype.val ⁻¹' U
      have hs : IsClopen S := hu.preimage continuous_subtypeVal
      have hS : Subtype.val '' S = D i := Subtype.image_preimage_coe (A i) U
      have ht : Subtype.val '' (e i '' S) = f '' D i := by
        rw [← hS, Set.image_image, Set.image_image]
        exact congrArg (fun m : A i → Y => m '' S) (funext (fun x => (hmap i x).symm))
      have eq := hv i S hs
      rwa [value, value, hS, ht] at eq
    rw [← cov, Set.image_iUnion, (vector_value h).sum _ hd sep,
      (vector_value g).sum _ (fun i => ⟨f.isClosedMap _ (hd i).1, f.isOpenMap _ (hd i).2⟩)
        (fun _ _ hij => Set.disjoint_image_of_injective f.injective (sep hij))]
    exact Fintype.sum_congr _ _ cell
  · intro i x hx
    exact (hmap i ⟨x, hx⟩).symm ▸ (e i ⟨x, hx⟩).property

/-- §4, Rule 3. The fibers of p and q are the nonempty clopen partition cells.
If the graph of permitted pairs is connected, equal total filling charges admit
a preserving homeomorphism using only those pairs. Connectivity is expressed by
paths from all source cells to i₀ and an incident edge at every target cell. -/
theorem permitted_homeomorph [Fintype I] [Fintype K] [Nonempty Y]
    (h : ∀ j, ClopenCharge (μ j)) (hf : Fills μ)
    (g : ∀ j, ClopenCharge (ν j)) (gf : Fills ν)
    (he : ∀ j, μ j Set.univ = ν j Set.univ)
    {p : X → I} {q : Y → K} (hp : IsLocallyConstant p) (sp : Function.Surjective p)
    (hq : IsLocallyConstant q) (sq : Function.Surjective q)
    {E : I → K → Prop} (i₀ : I) (hc : ∀ i, Transport.Joined E i i₀)
    (hy : ∀ k, ∃ i, E i k) :
    ∃ f : X ≃ₜ Y, (∀ U, IsClopen U → ∀ j, μ j U = ν j (f '' U)) ∧
      ∀ x, E (p x) (q (f x)) := by
  have hx (i : I) : ∃ k, E i k := by
    rcases (hc i).cases_head with rfl | ⟨_, ⟨k, hik, _⟩, _⟩
    · obtain ⟨y⟩ := ‹Nonempty Y›
      obtain ⟨j, hj⟩ := hy (q y)
      rcases (hc j).cases_tail with rfl | ⟨_, _, ⟨k, _, hk⟩⟩
      · exact ⟨_, hj⟩
      · exact ⟨_, hk⟩
    · exact ⟨k, hik⟩
  let a (i : I) := vector μ {x | p x = i}
  let b (k : K) := vector ν {y | q y = k}
  have ha : vector μ Set.univ = ∑ i, a i := by
    simpa only [Set.univ_inter] using (vector_value h).split hp isClopen_univ
  have hb : vector ν Set.univ = ∑ k, b k := by
    simpa only [Set.univ_inter] using (vector_value g).split hq isClopen_univ
  obtain ⟨w, hz, hr, ht⟩ := Transport.route i₀ hc hy a b (ha.symm.trans ((funext he).trans hb))
  obtain ⟨A, hA, dA, uA, vA, pA⟩ := split_incident h hf hp sp hx w hz hr
  obtain ⟨B, hB, dB, uB, vB, qB⟩ := split_incident g gf hq sq
    (E := fun k i => E i k) hy (fun k i => w i k) (fun k i => hz i k) ht
  let τ : {z : I × K // E z.1 z.2} ≃ {z : K × I // E z.2 z.1} :=
    ⟨fun z => ⟨z.1.swap, z.2⟩, fun z => ⟨z.1.swap, z.2⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨f, hf', hm⟩ := match_cells h hf g gf hA dA uA (B := B ∘ τ)
    (fun z => hB (τ z)) (fun _ _ hij => dB (τ.injective.ne hij))
    ((τ.surjective.iUnion_comp B).trans uB) (fun z => (vA z).trans (vB (τ z)).symm)
  refine ⟨f, fun U hu j => congrFun (hf' U hu) j, ?_⟩
  intro x
  obtain ⟨z, hx⟩ := Set.iUnion_eq_univ_iff.mp uA x
  rw [pA z x hx, qB (τ z) (f x) (hm z hx)]
  exact z.property

/-! §4. Nonempty cells of charge zero and a connected graph with a forbidden pair. -/

example : ∃ μ : Unit → Set (ℕ → Bool) → ℚ, Fills μ ∧
    ∃ P : Fin 3 → Set (ℕ → Bool), (∀ i, IsClopen (P i) ∧ (P i).Nonempty) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = Set.univ ∧
      ∀ i, vector μ (P i) = (fun _ => (![-1, 0, 1] : Fin 3 → ℚ) i) := by
  have : PerfectSpace (ℕ → Bool) := perfect_binary_streams
  obtain ⟨μ, h, tot, hf⟩ := exists_filling (ℕ → Bool) (fun _ : Unit => 0)
  refine ⟨μ, hf, split_family h hf isClopen_univ Set.univ_nonempty _ ?_⟩
  ext j
  simp [Fin.sum_univ_succ, vector, tot]

example : ∃ μ : Unit → Set (ℕ → Bool) → ℚ, Fills μ ∧
    ∃ f : (ℕ → Bool) ≃ₜ (ℕ → Bool), (∀ U, IsClopen U → ∀ j, μ j U = μ j (f '' U)) ∧
      ∀ x, x 0 = false ∨ f x 0 = false := by
  have : PerfectSpace (ℕ → Bool) := perfect_binary_streams
  obtain ⟨μ, h, _, hf⟩ := exists_filling (ℕ → Bool) (fun _ : Unit => 0)
  let p : (ℕ → Bool) → Bool := fun x => x 0
  have hp : IsLocallyConstant p := fun S => (isOpen_discrete S).preimage (continuous_apply 0)
  have sp : Function.Surjective p := fun i => ⟨fun _ => i, rfl⟩
  refine ⟨μ, hf, permitted_homeomorph h hf h hf (fun _ => rfl) hp sp hp sp
    (E := fun i k => i = false ∨ k = false) false ?_ ?_⟩
  · exact fun _ => Relation.ReflTransGen.single ⟨false, Or.inr rfl, Or.inl rfl⟩
  · exact fun _ => ⟨false, Or.inl rfl⟩

end Paper2.Filling

