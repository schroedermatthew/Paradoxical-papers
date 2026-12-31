import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Separation.DisjointCover

/-!
# The permutation argument of Lemma 8

We work on equal copies of the reference cell. The row and column bounds
give a permutation at each point, and compactness gives clopen choices.
-/

namespace Paper2.Avoidance

open TopologicalSpace

variable {n s : ℕ}

/-- Section 10.3, the finite Hall argument. -/
theorem exists_permutation (hn : 2 * s < n) (ok : Fin n → Fin n → Prop) [DecidableRel ok]
    (row : ∀ i, (Finset.univ.filter fun j => ¬ok i j).card ≤ s)
    (col : ∀ j, (Finset.univ.filter fun i => ¬ok i j).card ≤ s) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, ok i (σ i) := by
  classical
  suffices ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ i, ok i (f i) by
    obtain ⟨f, hf, h⟩ := this
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), h⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective ok).mp
  intro A
  rcases A.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  by_cases h : A.card ≤ n - s
  · have hb := Finset.card_filter_add_card_filter_not (s := Finset.univ) (ok i)
    rw [Finset.card_univ, Fintype.card_fin] at hb
    have hr := row i
    refine le_trans (b := (Finset.univ.filter (ok i)).card) (by omega) (Finset.card_le_card ?_)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨i, hi, hj⟩
  have hall : ∀ j, ∃ a ∈ A, ok a j := by
    intro j
    by_contra! hbad
    have hsub : A ⊆ Finset.univ.filter fun a => ¬ok a j :=
      fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad a ha⟩
    have := (Finset.card_le_card hsub).trans (col j)
    omega
  simpa [hall] using A.card_le_univ

variable {X : Type*} [TopologicalSpace X]

/-- A choice that is available on a neighbourhood of every point can be made
locally constant. The values need not have any topology. -/
theorem choose_locally [CompactSpace X] [ZeroDimensionalSpace X] {I : Type*}
    (U : I → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ f : X → I, IsLocallyConstant f ∧ ∀ x, x ∈ U (f x) := by
  have h := IsOpenCover.of_sets ho (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (hc x))
  obtain ⟨m, W, hw, hcov, hd⟩ := h.exists_finite_nonempty_disjoint_clopen_cover
  choose label hl using fun i => (hw i).2
  choose cell hcell using fun x => Set.mem_iUnion.mp (hcov (Set.mem_univ x))
  refine ⟨fun x => label (cell x), (IsLocallyConstant.iff_exists_open _).mpr ?_,
    fun x => hl _ (hcell x)⟩
  intro x
  refine ⟨W (cell x), (W (cell x)).isClopen.isOpen, hcell x, fun y hy => congrArg label ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hd hne)) (hcell y) hy

/-- A single locally constant permutation field avoiding all forbidden incidences. -/
theorem clopen_permutations [CompactSpace X] [ZeroDimensionalSpace X] (hn : 2 * s < n)
    (ok : X → Fin n → Fin n → Prop) [∀ x, DecidableRel (ok x)]
    (ho : ∀ i j, IsOpen {x | ok x i j})
    (row : ∀ x i, (Finset.univ.filter fun j => ¬ok x i j).card ≤ s)
    (col : ∀ x j, (Finset.univ.filter fun i => ¬ok x i j).card ≤ s) :
    ∃ f : X → Equiv.Perm (Fin n), IsLocallyConstant f ∧ ∀ x i, ok x i (f x i) := by
  let U (σ : Equiv.Perm (Fin n)) : Set X := ⋂ i, {x | ok x i (σ i)}
  have hcov : ∀ x, ∃ σ, x ∈ U σ := by
    intro x
    obtain ⟨σ, hσ⟩ := exists_permutation hn (ok x) (row x) (col x)
    exact ⟨σ, Set.mem_iInter.mpr hσ⟩
  obtain ⟨f, hf, h⟩ := choose_locally U (fun σ => isOpen_iInter_of_finite (fun i => ho i (σ i))) hcov
  exact ⟨f, hf, fun x => Set.mem_iInter.mp (h x)⟩

/-- Moving the tags by a locally constant permutation is continuous in both directions. -/
def reindex {f : X → Equiv.Perm (Fin n)} (hf : IsLocallyConstant f) :
    (X × Fin n) ≃ₜ (X × Fin n) where
  toFun p := (p.1, f p.1 p.2)
  invFun p := (p.1, (f p.1).symm p.2)
  left_inv p := Prod.ext rfl ((f p.1).symm_apply_apply p.2)
  right_inv p := Prod.ext rfl ((f p.1).apply_symm_apply p.2)
  continuous_toFun := continuous_fst.prodMk
    ((hf.comp_continuous continuous_fst).comp₂
      ((IsLocallyConstant.iff_continuous _).2 continuous_snd) fun σ i => σ i).continuous
  continuous_invFun := continuous_fst.prodMk
    ((hf.comp_continuous continuous_fst).comp₂
      ((IsLocallyConstant.iff_continuous _).2 continuous_snd) fun σ i => σ.symm i).continuous

/-- Finite additivity for a value on clopens. The value away from clopens
is irrelevant, and no cancellation property of Q is needed. -/
structure ClopenValue {Q : Type*} [AddCommMonoid Q] (μ : Set X → Q) : Prop where
  empty : μ ∅ = 0
  union : ∀ A B, IsClopen A → IsClopen B → Disjoint A B → μ (A ∪ B) = μ A + μ B

variable {Q : Type*} [AddCommMonoid Q] {μ : Set X → Q}

theorem ClopenValue.sum {I : Type*} [Fintype I] (hμ : ClopenValue μ)
    (P : I → Set X) (hp : ∀ i, IsClopen (P i)) (hd : Pairwise fun i j => Disjoint (P i) (P j)) :
    μ (⋃ i, P i) = ∑ i, μ (P i) := by
  classical
  suffices ∀ S : Finset I, μ (⋃ i ∈ S, P i) = ∑ i ∈ S, μ (P i) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [hμ.empty]
  | @insert i S h ih =>
    rw [Finset.sum_insert h, Finset.set_biUnion_insert, hμ.union _ _ (hp i)
      (isClopen_biUnion_finset fun j _ => hp j) ?_, ih]
    exact Set.disjoint_iUnion₂_right.mpr fun j hj => hd (by rintro rfl; contradiction)

theorem ClopenValue.split {I : Type*} [Fintype I] (hμ : ClopenValue μ)
    {f : X → I} (hf : IsLocallyConstant f) {U : Set X} (hU : IsClopen U) :
    μ U = ∑ i, μ (U ∩ {x | f x = i}) := by
  have he : U = ⋃ i, U ∩ {x | f x = i} := by ext; simp
  calc
    μ U = μ (⋃ i, U ∩ {x | f x = i}) := congrArg μ he
    _ = _ := hμ.sum _ (fun i => hU.inter (hf.isClopen_fiber i))
      fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (hi.2.symm.trans hj.2)

/-- The value of a clopen in a tagged union of identical copies of X. -/
def taggedValue (μ : Set X → Q) (S : Set (X × Fin n)) :=
  ∑ i, μ {x | (x, i) ∈ S}

/-- A tag permutation chosen separately on each clopen cell preserves every
clopen value, including the values of sets cutting across the cells. -/
theorem reindex_preserves (hμ : ClopenValue μ) {f : X → Equiv.Perm (Fin n)}
    (hf : IsLocallyConstant f) {S : Set (X × Fin n)} (hs : IsClopen S) :
    taggedValue μ (reindex hf '' S) = taggedValue μ S := by
  classical
  have splitAt : ∀ U : Set (X × Fin n), IsClopen U →
      taggedValue μ U = ∑ σ, ∑ i, μ ({x | (x, i) ∈ U} ∩ {x | f x = σ}) := by
    intro U hu
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      hμ.split hf (hu.preimage (continuous_id.prodMk (continuous_const (y := i))))
  rw [splitAt _ ⟨(reindex hf).isClosedMap _ hs.1, (reindex hf).isOpenMap _ hs.2⟩,
    splitAt _ hs]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp σ (fun i => μ ({x | (x, i) ∈ reindex hf '' S} ∩ {x | f x = σ}))]
  refine Finset.sum_congr rfl fun i _ => congrArg μ ?_
  ext x
  rw [Homeomorph.image_eq_preimage_symm]
  change (((x, (f x).symm (σ i)) ∈ S) ∧ f x = σ) ↔ ((x, i) ∈ S ∧ f x = σ)
  by_cases he : f x = σ <;> simp [he]

/-- At most one forbidden entry per relation in a fixed row or column. -/
private theorem card_forbidden (bad : Fin s → Fin n → Prop) [DecidablePred fun i => ∃ l, bad l i]
    (h : ∀ l i j, bad l i → bad l j → i = j) :
    (Finset.univ.filter fun i => ∃ l, bad l i).card ≤ s := by
  let S := Finset.univ.filter fun i => ∃ l, bad l i
  have hex : ∀ i : S, ∃ l, bad l i.val := fun i => (Finset.mem_filter.mp i.property).2
  choose label hl using hex
  have hi : Function.Injective label := by
    intro i j he
    exact Subtype.ext (h (label j) _ _ (he ▸ hl i) (hl j))
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective label hi

/-- The local operation in Lemma 8. After identifying both pieces with n copies
of a reference clopen X, record the forbidden graphs at each reference point.
Each graph has at most one entry in each row and column. -/
theorem avoid_graphs [CompactSpace X] [ZeroDimensionalSpace X] (hn : 2 * s < n)
    (hμ : ClopenValue μ) (bad : Fin s → X → Fin n → Fin n → Prop)
    (closed : ∀ l i j, IsClosed {x | bad l x i j})
    (row : ∀ l x i j k, bad l x i j → bad l x i k → j = k)
    (col : ∀ l x j i k, bad l x i j → bad l x k j → i = k) :
    ∃ e : (X × Fin n) ≃ₜ (X × Fin n), (∀ x i, (e (x, i)).1 = x) ∧
      (∀ l x i, ¬bad l x i (e (x, i)).2) ∧
      ∀ S, IsClopen S → taggedValue μ (e '' S) = taggedValue μ S := by
  classical
  let ok := fun x i j => ¬∃ l, bad l x i j
  have ho : ∀ i j, IsOpen {x | ok x i j} := by
    intro i j
    have he : {x | ok x i j} = (⋃ l, {x | bad l x i j})ᶜ := by ext; simp [ok]
    rw [he]
    exact (isClosed_iUnion_of_finite fun l => closed l i j).isOpen_compl
  have hr : ∀ x i, (Finset.univ.filter fun j => ¬ok x i j).card ≤ s := by
    intro x i
    simpa [ok] using card_forbidden (fun l j => bad l x i j) (fun l => row l x i)
  have hc : ∀ x j, (Finset.univ.filter fun i => ¬ok x i j).card ≤ s := by
    intro x j
    simpa [ok] using card_forbidden (fun l i => bad l x i j) (fun l => col l x j)
  obtain ⟨f, hf, hp⟩ := clopen_permutations hn ok ho hr hc
  exact ⟨reindex hf, fun _ _ => rfl, fun l x i h => hp x i ⟨l,h⟩,
    fun _ hs => reindex_preserves hμ hf hs⟩

end Paper2.Avoidance
