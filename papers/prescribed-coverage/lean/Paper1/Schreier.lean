import Paper1.Tarski
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Paper 1: matching along prescribed generators (Section 8.5)

`corollary85` is Corollary 8.5. The Tutte margin comes from two lower bounds for the number of edges with
exactly one end in a finite set, `exists_isoperimetric` and `card_le_cut`, and from counting the edges of a test
(`generator_tutteMargin`). It is a case of [KL23, Lemma 3.6].

The number of these edges is computed as `cut S E`, the number of pairs of a generator and a point of `E` that is
moved out of `E`. `ncard_boundary` shows that both numbers agree, and `ncard_neighbors_generatorGraph` that every
vertex has `|S|` neighbors.
-/

namespace Paper1

open Topology
open scoped Pointwise

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

/-! ### The graph of the generators, and the edges that leave a finite set -/

variable (X) in
/-- The graph of the generators: `x` is joined to `s • x` for `s ∈ S`. -/
def generatorGraph (S : Finset Γ) : SimpleGraph X :=
  SimpleGraph.fromRel fun x y => ∃ s ∈ S, s • x = y

/-- For a free action and a symmetric set `S` without the identity, the neighbors of `x` are the points `s • x`. -/
theorem generatorGraph_adj (hfree : IsFreeAction Γ X) {S : Finset Γ} (h1 : (1 : Γ) ∉ S)
    (hinv : ∀ s ∈ S, s⁻¹ ∈ S) {x y : X} : (generatorGraph X S).Adj x y ↔ ∃ s ∈ S, s • x = y := by
  unfold generatorGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | ⟨s, hs, rfl⟩⟩
    · exact h
    · exact ⟨s⁻¹, hinv s hs, inv_smul_smul s y⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨fun h => h1 (hfree s x h.symm ▸ hs), Or.inl ⟨s, hs, rfl⟩⟩

/-- Different group elements move a point to different points, if the action is free. -/
theorem IsFreeAction.smul_injective (hfree : IsFreeAction Γ X) (x : X) :
    Function.Injective fun g : Γ => g • x := by
  intro g k h
  have h2 : (k⁻¹ * g) • x = x := by
    rw [mul_smul]
    exact inv_smul_eq_iff.2 h
  exact (inv_mul_eq_one.1 (hfree _ _ h2)).symm

/-- **The degree** (proof of Corollary 8.5). By freeness each `x` has exactly `|S|` neighbors. -/
theorem ncard_neighbors_generatorGraph (hfree : IsFreeAction Γ X) {S : Finset Γ} (h1 : (1 : Γ) ∉ S)
    (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (x : X) : {y | (generatorGraph X S).Adj x y}.ncard = S.card := by
  have h : {y | (generatorGraph X S).Adj x y} = (fun s : Γ => s • x) '' (S : Set Γ) := by
    ext y
    exact generatorGraph_adj hfree h1 hinv
  rw [h, Set.ncard_image_of_injective _ (hfree.smul_injective x), Set.ncard_coe_finset]

/-- The number of pairs `(s, x)` with `s ∈ S`, `x ∈ E` and `s • x ∉ E`. By `ncard_boundary` this is the number
`|∂E|` of the text, if the action is free, `S` is symmetric and `1 ∉ S`. -/
def cut [DecidableEq X] (S : Finset Γ) (E : Finset X) : ℕ :=
  ∑ s ∈ S, (E.filter fun x => s • x ∉ E).card

/-- **The boundary** `∂E`: the edges with exactly one end in `E` (proof of Corollary 8.5). -/
def boundary (S : Finset Γ) (E : Finset X) : Set (Sym2 X) :=
  {e | ∃ x ∈ E, ∃ y ∉ E, (generatorGraph X S).Adj x y ∧ e = s(x, y)}

/-- **The boundary has `cut S E` edges.** An edge with exactly one end `x` in `E` belongs to exactly one pair
`(s, x)`: the generator `s` leads from `x` to the other end, and it is unique because the action is free. -/
theorem ncard_boundary [DecidableEq X] (hfree : IsFreeAction Γ X) {S : Finset Γ} (h1 : (1 : Γ) ∉ S)
    (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (E : Finset X) : (boundary S E).ncard = cut S E := by
  classical
  let φ : (Σ _ : Γ, X) → Sym2 X := fun p => s(p.2, p.1 • p.2)
  let D : Finset (Σ _ : Γ, X) := S.sigma fun s => E.filter fun x => s • x ∉ E
  have hD : ∀ p : (Σ _ : Γ, X), p ∈ (D : Set _) ↔ p.1 ∈ S ∧ p.2 ∈ E ∧ p.1 • p.2 ∉ E := fun p => by
    simp only [D, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter]
  have hφ : Set.InjOn φ (D : Set (Σ _ : Γ, X)) := by
    rintro ⟨s, x⟩ hx ⟨t, y⟩ hy e
    obtain ⟨_, hxE, hsx⟩ := (hD _).1 hx
    obtain ⟨_, hyE, hty⟩ := (hD _).1 hy
    rcases Sym2.eq_iff.1 (show s(x, s • x) = s(y, t • y) from e) with ⟨rfl, h⟩ | ⟨h, _⟩
    · rw [hfree.smul_injective x h]
    · exact absurd (h ▸ hxE) hty
  have hS : boundary S E = φ '' (D : Set (Σ _ : Γ, X)) := by
    ext e
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      obtain ⟨s, hs, rfl⟩ := (generatorGraph_adj hfree h1 hinv).1 hxy
      exact ⟨⟨s, x⟩, (hD _).2 ⟨hs, hx, hy⟩, rfl⟩
    · rintro ⟨⟨s, x⟩, hx, rfl⟩
      obtain ⟨hs, hxE, hsx⟩ := (hD _).1 hx
      exact ⟨x, hxE, s • x, hsx, (generatorGraph_adj hfree h1 hinv).2 ⟨s, hs, rfl⟩, rfl⟩
  rw [hS, hφ.ncard_image, Set.ncard_coe_finset, Finset.card_sigma]
  rfl

/-- A product moves no more points out of `E` than its two factors together. -/
theorem card_leave_mul [DecidableEq X] (g k : Γ) (E : Finset X) :
    (E.filter fun x => (g * k) • x ∉ E).card ≤
      (E.filter fun x => g • x ∉ E).card + (E.filter fun x => k • x ∉ E).card := by
  have h1 : (E.filter fun x => (g * k) • x ∉ E) ⊆
      ((E.filter fun x => g • x ∉ E).image fun x => k⁻¹ • x) ∪ E.filter fun x => k • x ∉ E := by
    intro x hx
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hx
    by_cases h4 : k • x ∈ E
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨k • x, ?_, inv_smul_smul k x⟩)
      exact Finset.mem_filter.2 ⟨h4, by rwa [smul_smul]⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h2, h4⟩)
  exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le _))

/-- **Words.** A product of `n` generators moves at most `n |∂E|` points of `E` out of `E`. -/
theorem card_leave_prod [DecidableEq X] {S : Finset Γ} (E : Finset X) : ∀ l : List Γ, (∀ s ∈ l, s ∈ S) →
    (E.filter fun x => l.prod • x ∉ E).card ≤ l.length * cut S E
  | [], _ => by
    rw [List.length_nil, Nat.zero_mul, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx h
    rw [List.prod_nil, one_smul] at h
    exact h hx
  | s :: l, h => by
    rw [List.prod_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine (card_leave_mul s l.prod E).trans (Nat.add_le_add ?_
      (card_leave_prod E l fun t ht => h t (List.mem_cons_of_mem _ ht)))
    exact Finset.single_le_sum (f := fun s : Γ => (E.filter fun x => s • x ∉ E).card)
      (fun _ _ => Nat.zero_le _) (h s List.mem_cons_self)

/-- Every group element is a product of generators, if the generating set is symmetric. -/
theorem exists_prod_generators {S : Finset Γ} (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set Γ) = ⊤) (g : Γ) : ∃ l : List Γ, (∀ s ∈ l, s ∈ S) ∧ l.prod = g := by
  have hg : g ∈ Submonoid.closure ((S : Set Γ) ∪ (S : Set Γ)⁻¹) := by
    rw [← Subgroup.closure_toSubmonoid, Subgroup.mem_toSubmonoid, hgen]
    exact Subgroup.mem_top g
  obtain ⟨l, hl, h⟩ := Submonoid.exists_list_of_mem_closure hg
  refine ⟨l, fun s hs => ?_, h⟩
  rcases hl s hs with h1 | h1
  · exact h1
  · rw [← inv_inv s]
    exact hinv _ h1

/-- **The bound in terms of `|E|`** (proof of Corollary 8.5). Let some finite set `K` of moves expand every finite
set by a factor of two, and write each `g ∈ K` as a product of `n g` generators. Then `|E| ≤ R |∂E|` with
`R = ∑ g ∈ K, n g`. If there is a point, then `R` is positive. -/
theorem exists_isoperimetric [DecidableEq X] {S K : Finset Γ} (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set Γ) = ⊤) (hK : ∀ F : Finset X, 2 * F.card ≤ (K • F).card) :
    ∃ n : Γ → ℕ, (∀ g, ∃ l : List Γ, (∀ s ∈ l, s ∈ S) ∧ l.prod = g ∧ l.length = n g) ∧
      (∀ E : Finset X, E.card ≤ (∑ g ∈ K, n g) * cut S E) ∧ (Nonempty X → 0 < ∑ g ∈ K, n g) := by
  choose l hl hprod using exists_prod_generators hinv hgen
  have hbound : ∀ E : Finset X, E.card ≤ (∑ g ∈ K, (l g).length) * cut S E := by
    intro E
    have h1 : K • E ⊆ E ∪ K.biUnion fun k => (E.filter fun x => k • x ∉ E).image fun x => k • x := by
      intro y hy
      obtain ⟨k, hk, x, hx, rfl⟩ := Finset.mem_smul.1 hy
      by_cases h2 : k • x ∈ E
      · exact Finset.mem_union_left _ h2
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k, hk,
          Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, h2⟩)⟩)
    have h3 : (K.biUnion fun k => (E.filter fun x => k • x ∉ E).image fun x => k • x).card ≤
        (∑ g ∈ K, (l g).length) * cut S E := by
      refine Finset.card_biUnion_le.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => Finset.card_image_le.trans ?_
      have h4 := card_leave_prod E (l k) (hl k)
      rwa [hprod] at h4
    have h4 := (hK E).trans ((Finset.card_le_card h1).trans (Finset.card_union_le _ _))
    omega
  refine ⟨fun g => (l g).length, fun g => ⟨l g, hl g, hprod g, rfl⟩, hbound, fun ⟨x⟩ => ?_⟩
  -- a single point
  have h1 := hbound {x}
  rw [Finset.card_singleton] at h1
  exact Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)

/-! ### Every finite set of vertices has at least `|S|` edges to the outside -/

/-- The cut is submodular. -/
theorem cut_inter_add_cut_union [DecidableEq X] (S : Finset Γ) (A B : Finset X) :
    cut S (A ∩ B) + cut S (A ∪ B) ≤ cut S A + cut S B := by
  unfold cut
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.card_union_add_card_inter, ← Finset.card_union_add_card_inter
    (A.filter fun x => s • x ∉ A)]
  refine Nat.add_le_add (Finset.card_le_card fun x hx => ?_) (Finset.card_le_card fun x hx => ?_)
  · simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter] at hx ⊢
    tauto
  · simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter] at hx ⊢
    tauto

/-- Right translations of the group preserve the cut. -/
theorem cut_mul_right [DecidableEq Γ] (S E : Finset Γ) (g : Γ) :
    cut S (E.image fun x => x * g) = cut S E := by
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ∀ x, x * g ∈ E.image (fun x => x * g) ↔ x ∈ E := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hx
      rwa [← mul_right_cancel e]
    · exact fun hx => Finset.mem_image_of_mem _ hx
  have h2 : ((E.image fun x => x * g).filter fun x => s • x ∉ E.image fun x => x * g) =
      (E.filter fun x => s • x ∉ E).image fun x => x * g := by
    ext y
    constructor
    · intro hy
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h3
      refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, fun h => h4 ?_⟩)
      rw [smul_eq_mul, ← mul_assoc]
      exact (h1 _).2 h
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ h3, fun h => h4 ?_⟩
      rw [smul_eq_mul, ← mul_assoc] at h
      exact (h1 _).1 h
  rw [h2]
  exact Finset.card_image_of_injective _ (mul_left_injective g)

/-- **Every nonempty finite set of elements of an infinite group has a cut of at least `|S|`**, for a
finite generating set `S` without the identity. A set with the least cut, and of the least size among
these, is a subgroup after a right translation. For a finite subgroup `K` the cut is `|K|` times the
number of generators outside `K`, and at most `|K| - 1` generators lie inside. -/
theorem card_le_cut [DecidableEq Γ] [Infinite Γ] {S : Finset Γ} (h1 : (1 : Γ) ∉ S)
    (hgen : Subgroup.closure (S : Set Γ) = ⊤) {E : Finset Γ} (hE : E.Nonempty) :
    S.card ≤ cut S E := by
  obtain ⟨K₀, hK₀, hmin₀⟩ := (measure fun K : Finset Γ => cut S K).wf.has_min
    {K | (1 : Γ) ∈ K} ⟨{1}, Finset.mem_singleton_self _⟩
  obtain ⟨K, ⟨hK1, hKc⟩, hmin⟩ := (measure fun K : Finset Γ => K.card).wf.has_min
    {K | (1 : Γ) ∈ K ∧ cut S K = cut S K₀} ⟨K₀, hK₀, rfl⟩
  have hle : ∀ A : Finset Γ, (1 : Γ) ∈ A → cut S K ≤ cut S A := fun A hA => by
    rw [hKc]
    exact not_lt.1 (hmin₀ A hA)
  -- `K` is a subgroup
  have hKK : ∀ k ∈ K, ∀ x ∈ K, x * k⁻¹ ∈ K := by
    intro k hk x hx
    have hA1 : (1 : Γ) ∈ K.image fun x => x * k⁻¹ :=
      Finset.mem_image.2 ⟨k, hk, mul_inv_cancel k⟩
    have hAc : cut S (K.image fun x => x * k⁻¹) = cut S K := cut_mul_right S K k⁻¹
    have h2 := cut_inter_add_cut_union S K (K.image fun x => x * k⁻¹)
    have h3 := hle _ (Finset.mem_inter.2 ⟨hK1, hA1⟩)
    have h4 := hle _ (Finset.mem_union_left (K.image fun x => x * k⁻¹) hK1)
    have h5 : cut S (K ∩ K.image fun x => x * k⁻¹) = cut S K₀ := by omega
    have h6 : K.card ≤ (K ∩ K.image fun x => x * k⁻¹).card :=
      not_lt.1 (hmin _ ⟨Finset.mem_inter.2 ⟨hK1, hA1⟩, h5⟩)
    have h7 : (K ∩ K.image fun x => x * k⁻¹) = K :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left h6
    have h8 : K ⊆ K.image fun x => x * k⁻¹ := Finset.inter_eq_left.1 h7
    have h9 : K = K.image fun x => x * k⁻¹ :=
      Finset.eq_of_subset_of_card_le h8 Finset.card_image_le
    rw [h9]
    exact Finset.mem_image_of_mem _ hx
  have hKi : ∀ k ∈ K, k⁻¹ ∈ K := fun k hk => by
    have h2 := hKK k hk 1 hK1
    rwa [one_mul] at h2
  have hKm : ∀ x ∈ K, ∀ k ∈ K, x * k ∈ K := fun x hx k hk => by
    have h2 := hKK k⁻¹ (hKi k hk) x hx
    rwa [inv_inv] at h2
  let H : Subgroup Γ :=
    { carrier := {x | x ∈ K}
      mul_mem' := fun {x y} hx hy => hKm x hx y hy
      one_mem' := hK1
      inv_mem' := fun {x} hx => hKi x hx }
  -- some generator lies outside `K`
  have hb : 0 < (S.filter fun s => s ∉ K).card := by
    rw [Finset.card_pos]
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have h2 : Subgroup.closure (S : Set Γ) ≤ H :=
      (Subgroup.closure_le H).2 fun s hs => not_not.1 (h (Finset.mem_coe.1 hs))
    rw [hgen] at h2
    exact Set.infinite_univ (K.finite_toSet.subset fun g _ => h2 (Subgroup.mem_top g))
  -- at most `|K| - 1` generators lie inside
  have ha : (S.filter fun s => s ∈ K).card + 1 ≤ K.card := by
    have h2 : (1 : Γ) ∉ S.filter fun s => s ∈ K := fun h => h1 (Finset.mem_filter.1 h).1
    rw [← Finset.card_insert_of_notMem h2]
    refine Finset.card_le_card fun x hx => ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hK1
    · exact (Finset.mem_filter.1 hx).2
  have hcut : (S.filter fun s => s ∉ K).card * K.card ≤ cut S K :=
    calc (S.filter fun s => s ∉ K).card * K.card
        = ∑ _s ∈ S.filter fun s => s ∉ K, K.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ s ∈ S.filter fun s => s ∉ K, (K.filter fun x => s • x ∉ K).card := by
        refine Finset.sum_le_sum fun s hs => Finset.card_le_card fun x hx => ?_
        refine Finset.mem_filter.2 ⟨hx, fun h => (Finset.mem_filter.1 hs).2 ?_⟩
        have h2 := hKK x hx _ h
        rwa [smul_eq_mul, mul_inv_cancel_right] at h2
      _ ≤ cut S K := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum : (S.filter fun s => s ∈ K).card + (S.filter fun s => s ∉ K).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  obtain ⟨g, hg⟩ := hE
  have h2 : cut S K ≤ cut S E := by
    rw [← cut_mul_right S E g⁻¹]
    exact hle _ (Finset.mem_image.2 ⟨g, hg, mul_inv_cancel g⟩)
  nlinarith

/-- The same for a free action: look at the part of the set in one orbit. -/
theorem card_le_cut_of_free [DecidableEq X] [Infinite Γ] (hfree : IsFreeAction Γ X) {S : Finset Γ}
    (h1 : (1 : Γ) ∉ S) (hgen : Subgroup.closure (S : Set Γ) = ⊤) {E : Finset X}
    (hE : E.Nonempty) : S.card ≤ cut S E := by
  classical
  obtain ⟨x₀, hx₀⟩ := hE
  have hinj := hfree.smul_injective x₀
  let E₀ : Finset Γ := E.preimage (fun g : Γ => g • x₀) hinj.injOn
  have hE₀ : ∀ g, g ∈ E₀ ↔ g • x₀ ∈ E := fun g => Finset.mem_preimage
  refine (card_le_cut h1 hgen ⟨1, (hE₀ 1).2 (by rwa [one_smul])⟩ : S.card ≤ cut S E₀).trans ?_
  refine Finset.sum_le_sum fun s _ => ?_
  refine Finset.card_le_card_of_injOn (fun g => g • x₀) (fun g hg => ?_) hinj.injOn
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hg)
  refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(hE₀ g).1 h2, fun h => h3 ((hE₀ _).2 ?_)⟩)
  rwa [smul_eq_mul, mul_smul]

/-! ### The Tutte margin -/

/-- **A positive Tutte margin for the generators** (a case of [KL23, Lemma 3.6]). Let `A` be a
finite set of vertices, let `C` be odd components outside `A`, and let `F` be the union of `A` and of
these components. The edges at `A` number at most `|S| |A|`. At least `|S|` of them go to each
component, and all edges that leave `F` are among the others. -/
theorem generator_tutteMargin [DecidableEq X] [Infinite Γ] (hfree : IsFreeAction Γ X)
    {S : Finset Γ} (h1 : (1 : Γ) ∉ S) (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set Γ) = ⊤) {R : ℕ} (hS0 : 0 < S.card) (hR0 : 0 < R)
    (hR : ∀ E : Finset X, E.card ≤ R * cut S E) :
    TutteMargin (generatorGraph X S) Set.univ (1 / (S.card * R)) := by
  intro A C _ hC
  -- a move out of a component leads into `A`
  have hexit : ∀ c ∈ C, ∀ s ∈ S, ∀ x ∈ c, s • x ∉ c → s • x ∈ A := by
    intro c hc s hs x hx h
    have hadj : (generatorGraph X S).Adj x (s • x) := by
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => h ?_, Or.inl ⟨s, hs, rfl⟩⟩
      rwa [← e]
    exact ((hC c hc).closed x hx _ (Set.mem_univ _) hadj).resolve_left h
  let F : Finset X := A ∪ C.biUnion id
  have hcF : ∀ c ∈ C, ∀ x ∈ c, x ∈ F := fun c hc x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, hx⟩)
  have hF : A.card + ∑ c ∈ C, c.card ≤ F.card := by
    have h2 : Disjoint A (C.biUnion id) := by
      refine Finset.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 hx'
      exact (hC c hc).disj x hxc hx
    have h3 : (C.biUnion id).card = ∑ c ∈ C, c.card := Finset.card_biUnion fun c hc d hd hcd =>
      Finset.disjoint_left.2 fun x hx hx' => hcd ((hC c hc).eq_of_mem (hC d hd) hx hx')
    rw [Finset.card_union_of_disjoint h2, h3]
  -- the edges that leave `F` start in `A`
  have hcutF : cut S F ≤ ∑ s ∈ S, (A.filter fun x => s • x ∉ F).card := by
    refine Finset.sum_le_sum fun s hs => Finset.card_le_card fun x hx => ?_
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hx
    rcases Finset.mem_union.1 h2 with h4 | h4
    · exact Finset.mem_filter.2 ⟨h4, h3⟩
    · obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 h4
      exact absurd (Finset.mem_union_left _
        (hexit c hc s hs x hxc fun h => h3 (hcF c hc _ h))) h3
  -- the edges that leave a component end in `A`
  have hcutc : ∀ c ∈ C, S.card ≤ ∑ s ∈ S, (A.filter fun x => s • x ∈ c).card := by
    intro c hc
    refine (card_le_cut_of_free hfree h1 hgen (hC c hc).nonempty).trans ?_
    have h2 : ∑ s ∈ S, (A.filter fun x => s • x ∈ c).card =
        ∑ s ∈ S, (A.filter fun x => s⁻¹ • x ∈ c).card :=
      Finset.sum_nbij' (fun s => s⁻¹) (fun s => s⁻¹) hinv hinv (fun s _ => inv_inv s)
        (fun s _ => inv_inv s) fun s _ => by rw [inv_inv]
    rw [h2]
    refine Finset.sum_le_sum fun s hs => ?_
    refine Finset.card_le_card_of_injOn (fun x => s • x) (fun x hx => ?_)
      (MulAction.injective s).injOn
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hexit c hc s hs x h3 h4, by rwa [inv_smul_smul]⟩)
  -- each move sends a point of `A` to at most one of these places
  have hsplit : ∀ s ∈ S, ∑ c ∈ C, (A.filter fun x => s • x ∈ c).card +
      (A.filter fun x => s • x ∉ F).card ≤ A.card := by
    intro s _
    have h2 : (C.biUnion fun c => A.filter fun x => s • x ∈ c).card =
        ∑ c ∈ C, (A.filter fun x => s • x ∈ c).card := Finset.card_biUnion fun c hc d hd hcd =>
      Finset.disjoint_left.2 fun x hx hx' => hcd ((hC c hc).eq_of_mem (hC d hd)
        (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2)
    rw [← h2, ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (Finset.union_subset ?_ (Finset.filter_subset _ _))
      exact Finset.biUnion_subset.2 fun c _ => Finset.filter_subset _ _
    · refine Finset.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨c, hc, h3⟩ := Finset.mem_biUnion.1 hx
      exact (Finset.mem_filter.1 hx').2 (hcF c hc _ (Finset.mem_filter.1 h3).2)
  have hmain : S.card * C.card + cut S F ≤ S.card * A.card :=
    calc S.card * C.card + cut S F
        = ∑ _c ∈ C, S.card + cut S F := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ c ∈ C, ∑ s ∈ S, (A.filter fun x => s • x ∈ c).card +
          ∑ s ∈ S, (A.filter fun x => s • x ∉ F).card :=
        Nat.add_le_add (Finset.sum_le_sum hcutc) hcutF
      _ = ∑ s ∈ S, (∑ c ∈ C, (A.filter fun x => s • x ∈ c).card +
          (A.filter fun x => s • x ∉ F).card) := by
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      _ ≤ ∑ _s ∈ S, A.card := Finset.sum_le_sum hsplit
      _ = S.card * A.card := by rw [Finset.sum_const, smul_eq_mul]
  have h2 : A.card + ∑ c ∈ C, c.card ≤ R * cut S F := hF.trans (hR F)
  have h3 : ((A.card : ℝ) + ∑ c ∈ C, (c.card : ℝ)) ≤ R * cut S F := by exact_mod_cast h2
  have h4 : (S.card : ℝ) * C.card + cut S F ≤ S.card * A.card := by exact_mod_cast hmain
  have h5 : (0 : ℝ) < S.card := by exact_mod_cast hS0
  have h6 : (0 : ℝ) < R := by exact_mod_cast hR0
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (mul_pos h5 h6)]
  nlinarith

/-! ### Corollary 8.5 -/

/-- A nonamenable group is infinite. -/
theorem infinite_of_not_amenable (hΓ : ¬IsAmenable Γ) : Infinite Γ := by
  classical
  by_contra h
  haveI : Finite Γ := not_infinite_iff_finite.1 h
  haveI : Fintype Γ := Fintype.ofFinite Γ
  obtain ⟨K, _, _, hK⟩ := exists_symmetric_expansion hΓ 2
  have h1 := (hK Finset.univ).trans (Finset.card_le_univ _)
  have h2 : 0 < Fintype.card Γ := Fintype.card_pos
  rw [Finset.card_univ] at h1
  omega

/-- The sets `P s` and `s • P s`. -/
def movePiece (P : Γ → Set X) : Γ × Bool → Set X
  | (s, true) => P s
  | (s, false) => (fun x => s • x) '' P s

section Topological

variable [TopologicalSpace X] [ContinuousConstSMul Γ X]

variable (X) in
/-- The label of a generator: the homeomorphism `x ↦ s • x` of the whole space. -/
def generatorLabel (S : Finset Γ) (s : S) : PartialHomeomorph X X where
  toFun x := (s : Γ) • x
  invFun x := (s : Γ)⁻¹ • x
  source := Set.univ
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := trivial
  left_inv' x _ := inv_smul_smul (s : Γ) x
  right_inv' x _ := smul_inv_smul (s : Γ) x
  continuousOn_toFun := (continuous_const_smul _).continuousOn
  continuousOn_invFun := (continuous_const_smul _).continuousOn

theorem labelGraph_generatorLabel (S : Finset Γ) :
    labelGraph (generatorLabel X S) = generatorGraph X S := by
  have key : ∀ x y : X, (∃ s, x ∈ (generatorLabel X S s).source ∧ generatorLabel X S s x = y) ↔
      ∃ s ∈ S, s • x = y := fun x y =>
    ⟨fun ⟨s, _, h⟩ => ⟨s, s.2, h⟩, fun ⟨s, hs, h⟩ => ⟨⟨s, hs⟩, trivial, h⟩⟩
  ext x y
  unfold labelGraph generatorGraph
  rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, key, key]

/-- **Corollary 8.5 (Schreier graphs).** A nonamenable group acts freely by homeomorphisms on a
countable regular Hausdorff space `X`. Let `S` be a finite symmetric generating set without the
identity. There are clopen sets `P s` such that every point of `X` lies in exactly one of the sets
`P s` and `s • P s`, `s ∈ S`. -/
theorem corollary85 [T2Space X] [RegularSpace X] [Countable X] (hΓ : ¬IsAmenable Γ)
    (hfree : IsFreeAction Γ X) {S : Finset Γ} (h1 : (1 : Γ) ∉ S) (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set Γ) = ⊤) :
    ∃ P : Γ → Set X, (∀ s, IsClopen (P s)) ∧ ∀ x, ∃! p : Γ × Bool, p.1 ∈ S ∧ x ∈ movePiece P p := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ => ∅, fun _ => isClopen_empty, fun x => (hX.false x).elim⟩
  haveI := infinite_of_not_amenable hΓ
  have hS0 : 0 < S.card := by
    rw [Finset.card_pos]
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.coe_empty, Subgroup.closure_empty] at hgen
    refine Set.infinite_univ ((Set.finite_singleton (1 : Γ)).subset fun g _ => ?_)
    have h2 : g ∈ (⊥ : Subgroup Γ) := by
      rw [hgen]
      exact Subgroup.mem_top g
    exact Subgroup.mem_bot.1 h2
  obtain ⟨K, _, _, hK⟩ := exists_symmetric_expansion hΓ 2
  obtain ⟨n, _, hR, hR0⟩ := exists_isoperimetric (X := X) hinv hgen (card_smul_of_free hfree hK)
  obtain ⟨R, hRn⟩ : ∃ R, R = ∑ g ∈ K, n g := ⟨_, rfl⟩
  rw [← hRn] at hR hR0
  have hT := generator_tutteMargin hfree h1 hinv hgen hS0 (hR0 hX) hR
  have hne : ∀ s, ∀ x ∈ (generatorLabel X S s).source, generatorLabel X S s x ≠ x := by
    intro s x _ h
    refine h1 ?_
    rw [← hfree _ _ h]
    exact s.2
  have hLS : LS (generatorLabel X S) := by
    have h2 : ∀ v, {s | v ∈ signedDom (generatorLabel X S) s} = Set.univ := by
      intro v
      ext ⟨s, _ | _⟩
      · exact iff_of_true trivial trivial
      · exact iff_of_true trivial trivial
    exact fun v => ⟨Set.toFinite _, Filter.Eventually.of_forall fun u => (h2 u).trans (h2 v).symm⟩
  have he : (0 : ℝ) < 1 / (S.card * R) := by
    have h5 : (0 : ℝ) < S.card := by exact_mod_cast hS0
    have h6 : (0 : ℝ) < R := by exact_mod_cast hR0 hX
    positivity
  obtain ⟨Q, hQ, huniq⟩ := theoremO (generatorLabel X S) hne hLS he
    (by rw [labelGraph_generatorLabel]; exact hT)
  let P : Γ → Set X := fun s => {x | ∃ hs : s ∈ S, x ∈ Q ⟨s, hs⟩}
  have hP : ∀ s (hs : s ∈ S), P s = Q ⟨s, hs⟩ := fun s hs =>
    Set.ext fun x => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hs, h⟩⟩
  have hpiece : ∀ s (hs : s ∈ S) b x, x ∈ movePiece P (s, b) ↔
      x ∈ piece (generatorLabel X S) Q (⟨s, hs⟩, b) := by
    rintro s hs (_ | _) x
    · change x ∈ (fun x => s • x) '' P s ↔ _
      rw [hP s hs]
      exact Iff.rfl
    · change x ∈ P s ↔ _
      rw [hP s hs]
      exact Iff.rfl
  refine ⟨P, fun s => ?_, fun x => ?_⟩
  · by_cases hs : s ∈ S
    · rw [hP s hs]
      exact (hQ _).2.1
    · have e : P s = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨h, _⟩ => hs h
      rw [e]
      exact isClopen_empty
  · obtain ⟨⟨s, b⟩, h2, h3⟩ := huniq x
    refine ⟨((s : Γ), b), ⟨s.2, (hpiece _ s.2 _ _).2 h2⟩, ?_⟩
    rintro ⟨t, d⟩ ⟨ht, hx⟩
    have h4 := h3 (⟨t, ht⟩, d) ((hpiece t ht d x).1 hx)
    exact Prod.ext (congrArg (fun y : S × Bool => (y.1 : Γ)) h4)
      (congrArg (fun y : S × Bool => y.2) h4)

/-- **Corollary 8.5, the involution.** There is a homeomorphism `τ` of `X` that is an involution
without fixed points, and `τ x = c x • x` for a locally constant choice `c x` of generators. -/
theorem corollary85_involution [T2Space X] [RegularSpace X] [Countable X] (hΓ : ¬IsAmenable Γ)
    (hfree : IsFreeAction Γ X) {S : Finset Γ} (h1 : (1 : Γ) ∉ S) (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set Γ) = ⊤) :
    ∃ (τ : X ≃ₜ X) (c : X → Γ), IsLocallyConstant c ∧ (∀ x, c x ∈ S ∧ τ x = c x • x) ∧
      (∀ x, τ (τ x) = x) ∧ ∀ x, τ x ≠ x := by
  obtain ⟨P, hP, huniq⟩ := corollary85 hΓ hfree h1 hinv hgen
  choose p hp hu using huniq
  -- use `s` on `P s` and `s⁻¹` on `s • P s`
  let c : X → Γ := fun x => cond (p x).2 (p x).1 (p x).1⁻¹
  have hcl : ∀ q, IsClopen (movePiece P q) := by
    rintro ⟨s, _ | _⟩
    · exact ⟨(Homeomorph.smul s).isClosedMap _ (hP s).1, (Homeomorph.smul s).isOpenMap _ (hP s).2⟩
    · exact hP s
  have hpl : ∀ x, ∀ᶠ y in 𝓝 x, p y = p x := fun x => by
    filter_upwards [(hcl (p x)).2.mem_nhds (hp x).2] with y hy
    exact (hu y (p x) ⟨(hp x).1, hy⟩).symm
  have hc : IsLocallyConstant c := (IsLocallyConstant.iff_eventually_eq c).2 fun x => by
    filter_upwards [hpl x] with y hy
    simp only [c, hy]
  have hcS : ∀ x, c x ∈ S := by
    intro x
    have h2 := (hp x).1
    simp only [c]
    cases (p x).2
    · exact hinv _ h2
    · exact h2
  have hinvol : ∀ x, c (c x • x) • (c x • x) = x := by
    intro x
    obtain ⟨h2, h3⟩ := hp x
    rcases hpx : p x with ⟨s, _ | _⟩
    · rw [hpx] at h2 h3
      obtain ⟨y, hy, rfl⟩ := h3
      have h4 : p y = (s, true) := (hu y (s, true) ⟨h2, hy⟩).symm
      have h5 : c (s • y) = s⁻¹ := by simp only [c, hpx, cond]
      have h6 : c y = s := by simp only [c, h4, cond]
      change c (c (s • y) • s • y) • c (s • y) • s • y = s • y
      rw [h5, inv_smul_smul, h6]
    · rw [hpx] at h2 h3
      have h4 : p (s • x) = (s, false) := (hu _ (s, false) ⟨h2, x, h3, rfl⟩).symm
      have h5 : c x = s := by simp only [c, hpx, cond]
      have h6 : c (s • x) = s⁻¹ := by simp only [c, h4, cond]
      rw [h5, h6, inv_smul_smul]
  have hcont : Continuous fun x => c x • x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h2 : (fun y => c x • y) =ᶠ[𝓝 x] fun y => c y • y := by
      filter_upwards [hc.eventually_eq x] with y hy
      rw [hy]
    exact (continuous_const_smul (c x)).continuousAt.congr h2
  refine ⟨{ toFun := fun x => c x • x
            invFun := fun x => c x • x
            left_inv := hinvol
            right_inv := hinvol
            continuous_toFun := hcont
            continuous_invFun := hcont }, c, hc, fun x => ⟨hcS x, rfl⟩, hinvol, fun x hx => ?_⟩
  refine h1 ?_
  rw [← hfree _ _ hx]
  exact hcS x

end Topological

end Paper1
