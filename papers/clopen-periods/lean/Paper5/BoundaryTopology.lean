import Paper4.Words
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Perfect

/-!
# Paper 5, §3.2. The word compactification and its boundary

We use the padded words and the left action from Paper 4. A locally constant
function on either compact space factors through a single finite prefix.
-/

namespace Paper5.Boundary

open Paper4 Topology

variable {κ : Type*}

local instance letterTopology : TopologicalSpace (Option (κ × Bool)) := ⊥
local instance letterDiscrete : DiscreteTopology (Option (κ × Bool)) := ⟨rfl⟩

private abbrev Stream (κ : Type*) := ℕ → Option (κ × Bool)

private def words (κ : Type*) : Set (Stream κ) :=
  {w | ∀ n, (w n = none → w (n + 1) = none) ∧
    ∀ l, w n = some l → w (n + 1) ≠ some (bar l)}

private theorem closed_words : IsClosed (words κ) := by
  unfold words
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun n => ?_
  let D : Set (Option (κ × Bool) × Option (κ × Bool)) :=
    {p | (p.1 = none → p.2 = none) ∧ ∀ l, p.1 = some l → p.2 ≠ some (bar l)}
  exact (isClosed_discrete D).preimage
    ((continuous_apply (A := fun _ : ℕ => Option (κ × Bool)) n).prodMk (continuous_apply (n + 1)))

instance compactWords [Finite κ] : CompactSpace (Word κ) :=
  isCompact_iff_compactSpace.mp (closed_words (κ := κ)).isCompact

instance metrizableWords [Finite κ] : TopologicalSpace.MetrizableSpace (Word κ) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (words κ))

instance disconnectedWords : TotallyDisconnectedSpace (Word κ) :=
  inferInstanceAs (TotallyDisconnectedSpace (words κ))

theorem closed_ends : IsClosed (ends κ : Set (Word κ)) := by
  change IsClosed {w : Word κ | ∀ n, w n ≠ none}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun n => (Word.isOpen_letter n none).isClosed_compl

instance compactEnds [Finite κ] : CompactSpace (ends κ) :=
  isCompact_iff_compactSpace.mp (closed_ends (κ := κ)).isCompact

private def trunc (n : ℕ) (w : Word κ) : Fin n → Option (κ × Bool) := fun i => w i

private theorem continuous_trunc (n : ℕ) : Continuous (trunc (κ := κ) n) :=
  continuous_pi fun i =>
    (continuous_apply (A := fun _ : ℕ => Option (κ × Bool)) i.val).comp continuous_subtypeVal

/-- Every word that stops is isolated. -/
theorem isOpen_singleton {w : Word κ} {n : ℕ} (h : w n = none) :
    IsOpen ({w} : Set (Word κ)) := by
  have hs : ({w} : Set (Word κ)) = trunc (n + 1) ⁻¹' {trunc (n + 1) w} := by
    ext v
    change v = w ↔ trunc (n + 1) v = trunc (n + 1) w
    refine ⟨fun e => congrArg _ e, fun e => Word.ext fun i => ?_⟩
    by_cases hi : i < n + 1
    · exact congrFun e ⟨i, hi⟩
    have hi' : n ≤ i := by omega
    clear hi
    have he : v i = none ∧ w i = none := by
      induction i, hi' using Nat.le_induction with
      | base => exact ⟨(congrFun e ⟨n, by omega⟩).trans h, h⟩
      | succ i _ ih => exact ⟨v.ended ih.1, w.ended ih.2⟩
    exact he.1.trans he.2.symm
  rw [hs]
  exact (isOpen_discrete _).preimage (continuous_trunc _)

/-- Compactness makes the depth uniform, including on the closed subspace of ends. -/
private theorem finite_prefix {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (p : X → Word κ) (hc : Continuous p) (hi : Function.Injective p) (f : C(X, ℤ)) :
    ∃ n, Function.FactorsThrough f (trunc n ∘ p) := by
  let U : ℕ → Set (X × X) := fun n =>
    {x | f x.1 = f x.2} ∪ {x | trunc n (p x.1) ≠ trunc n (p x.2)}
  have ho : ∀ n, IsOpen (U n) := by
    intro n
    have ht := (continuous_trunc n).comp hc
    exact ((isOpen_discrete {a : ℤ × ℤ | a.1 = a.2}).preimage
      ((f.continuous.comp continuous_fst).prodMk (f.continuous.comp continuous_snd))).union
        (isOpen_ne_fun (ht.comp continuous_fst) (ht.comp continuous_snd))
  have hcov : Set.univ ⊆ ⋃ n, U n := by
    rintro ⟨x, y⟩ -
    by_cases h : x = y
    · exact Set.mem_iUnion.mpr ⟨0, Or.inl (congrArg f h)⟩
    obtain ⟨i, he⟩ : ∃ i, p x i ≠ p y i := by
      by_contra! he
      exact h (hi (Word.ext he))
    exact Set.mem_iUnion.mpr ⟨i + 1, Or.inr fun e => he (congrFun e ⟨i, by omega⟩)⟩
  have hmono : Monotone U := by
    rintro i j hij ⟨x, y⟩ (h | h)
    · exact Or.inl h
    · exact Or.inr fun e => h (funext fun k => congrFun e ⟨k, k.2.trans_le hij⟩)
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover U ho hcov hmono.directed_le
  exact ⟨n, fun {x y} h => (hn (Set.mem_univ (x, y))).resolve_right (not_not.mpr h)⟩

/-- At depth `n`, the first `n` symbols determine the value. -/
def Depth (n : ℕ) (f : C(Word κ, ℤ)) : Prop :=
  ∀ x y : Word κ, (∀ i < n, x i = y i) → f x = f y

theorem has_depth [Finite κ] (f : C(Word κ, ℤ)) : ∃ n, Depth (n + 1) f := by
  obtain ⟨n, hn⟩ := finite_prefix id continuous_id Function.injective_id f
  exact ⟨n, fun x y h => hn (show trunc n x = trunc n y from
    funext fun i => h i (by omega))⟩

/-- Arbitrary values can be given to prefixes not met by the boundary. -/
theorem exists_extension [Finite κ] (f : C(ends κ, ℤ)) :
    ∃ g : C(Word κ, ℤ), ∀ x : ends κ, g x = f x := by
  obtain ⟨n, hn⟩ := finite_prefix Subtype.val continuous_subtypeVal Subtype.val_injective f
  obtain ⟨e, he⟩ := (Function.factorsThrough_iff _).mp hn
  exact ⟨⟨e ∘ trunc n, continuous_of_discreteTopology.comp (continuous_trunc n)⟩,
    fun x => (congrFun he x).symm⟩

/-- A different end can be chosen arbitrarily far along a given ray. -/
theorem other_end [Nontrivial κ] (x : ends κ) (n : ℕ) :
    ∃ y : ends κ, y ≠ x ∧ ∀ i < n, y.val i = x.val i := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (x.property n)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (x.property (n + 1))
  obtain ⟨j, hj⟩ := exists_ne b.1
  let l := (j, a.2)
  let w : Stream κ := fun i => if i ≤ n then x.val i else some l
  have hi : ∀ i, w i ≠ none := by
    intro i
    unfold w
    split
    · exact x.property i
    · simp
  have hw : w ∈ words κ := by
    refine fun i => ⟨fun e => (hi i e).elim, fun t ht => ?_⟩
    unfold w at ht ⊢
    by_cases hil : i < n
    · rw [ite_eq_left hil.le] at ht
      rw [ite_eq_left (show i + 1 ≤ n from hil)]
      exact x.val.reduced ht
    rw [ite_eq_right (by omega)]
    by_cases he : i = n
    · subst i
      rw [ite_eq_left le_rfl, ha] at ht
      obtain rfl := Option.some.inj ht
      cases a with
      | mk k s => cases s <;> simp [l, bar]
    · rw [ite_eq_right (by omega)] at ht
      obtain rfl := Option.some.inj ht
      exact fun he => bar_ne l (Option.some.inj he).symm
  refine ⟨⟨⟨w, hw⟩, hi⟩, ?_, fun i h => ite_eq_left h.le⟩
  intro e
  have he : w (n + 1) = x.val (n + 1) := congrArg (fun v : ends κ => v.val (n + 1)) e
  rw [show w (n + 1) = some l from ite_eq_right (by omega), hb] at he
  exact hj (congrArg Prod.fst (Option.some.inj he))

instance perfectEnds [Nontrivial κ] : PerfectSpace (ends κ) := by
  rw [perfectSpace_iff_forall_not_isolated]
  intro x
  refine ⟨fun h => ?_⟩
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp ((isOpen_singleton_iff_punctured_nhds x).mpr h)
  have hx : x.val ∈ U := show x ∈ Subtype.val ⁻¹' U by rw [he]; exact Set.mem_singleton _
  obtain ⟨n, hn⟩ := Word.exists_prefix_subset hU hx
  obtain ⟨y, hy, hp⟩ := other_end x n
  have hm : y ∈ Subtype.val ⁻¹' U := hn _ hp
  rw [he] at hm
  exact hy hm

end Paper5.Boundary
