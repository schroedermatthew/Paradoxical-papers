import Paper10.Cayley
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Paper 10: free actions of free groups give forests (example)

`letters α` is the set of the generators of the free group on the finite set `α` and their inverses. The graph of a free action for this set is
acyclic (`acyclic_letters`), and its degree is twice the number of generators. The reason is that only one letter shortens a given reduced word.
-/

namespace Paper10

open Set Function

variable {α : Type*} [Fintype α] [DecidableEq α]

instance : Countable (FreeGroup α) := FreeGroup.toWord_injective.countable

variable (α) in
/-- The generators and their inverses. -/
def letters : Finset (FreeGroup α) := Finset.univ.image fun a : α × Bool => FreeGroup.mk [a]

theorem mk_injective : Injective fun a : α × Bool => FreeGroup.mk [a] := by
  intro a b h
  have h1 := congrArg FreeGroup.toWord h
  simp only [FreeGroup.toWord_mk, FreeGroup.reduce_singleton] at h1
  exact List.singleton_injective h1

theorem card_letters : (letters α).card = 2 * Fintype.card α := by
  rw [letters, Finset.card_image_of_injective _ mk_injective, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]

theorem isGenerating_letters : IsGenerating (letters α) where
  one_notMem h := by
    obtain ⟨a, -, h1⟩ := Finset.mem_image.1 h
    have h2 := congrArg FreeGroup.toWord h1
    simp at h2
  inv_mem s hs := by
    obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.1 hs
    exact Finset.mem_image.2 ⟨(a, !b), Finset.mem_univ _, by rw [FreeGroup.inv_mk]; rfl⟩
  closure := by
    refine top_unique (le_trans (FreeGroup.closure_range_of α).ge (Subgroup.closure_mono ?_))
    rintro _ ⟨a, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(a, true), Finset.mem_univ _, rfl⟩)

/-- At most one letter does not lengthen a given word. -/
theorem letter_unique {g s s' : FreeGroup α} (hs : s ∈ letters α) (hs' : s' ∈ letters α) (h : (s * g).norm ≤ g.norm)
    (h' : (s' * g).norm ≤ g.norm) : s = s' := by
  have key : ∀ a : α × Bool, (FreeGroup.mk [a] * g).norm ≤ g.norm → g.toWord.head? = some (a.1, !a.2) := by
    rintro ⟨a, b⟩ h
    rw [FreeGroup.norm, FreeGroup.toWord_mk_mul_eq] at h
    by_contra h1
    rw [ite_eq_right h1, List.length_cons, FreeGroup.norm] at h
    omega
  obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.1 hs
  obtain ⟨⟨a', b'⟩, -, rfl⟩ := Finset.mem_image.1 hs'
  have h1 := (key _ h).symm.trans (key _ h')
  simp only [Option.some.injEq, Prod.mk.injEq, Bool.not_inj_iff] at h1
  rw [h1.1, h1.2]

variable {X : Type*} [MulAction (FreeGroup α) X]

/-- **Forests.** The graph of a free action of a free group is acyclic. In a cycle we look at a vertex with the longest word. Both neighbors in the
cycle have shorter words, but only one letter shortens a word. -/
theorem acyclic_letters (h : FreeAction (FreeGroup α) X) : (actionGraph (letters α) X).IsAcyclic := by
  classical
  set G := actionGraph (letters α) X with hG
  intro v c hc
  have hadj : ∀ {x y : X}, G.Adj x y → ∃ s ∈ letters α, s • x = y := (actionGraph_adj isGenerating_letters h).1
  -- the words of the vertices in the component
  have hreach : ∀ w ∈ c.support, ∃ g : FreeGroup α, g • v = w := fun w hw =>
    (actionGraph_reachable isGenerating_letters h).1 ⟨c.takeUntil w hw⟩
  choose! g hg using hreach
  have huniq : ∀ {a : FreeGroup α} {w : X}, w ∈ c.support → a • v = w → a = g w := fun hw ha => h.inj (ha.trans (hg _ hw).symm)
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image c.support.toFinset (fun w => (g w).norm) ⟨v, List.mem_toFinset.2 c.start_mem_support⟩
  rw [List.mem_toFinset] at hw
  -- the cycle from this vertex
  have hc' := hc.rotate hw
  have hsup : ∀ u ∈ (c.rotate w hw).support, u ∈ c.support := fun u hu => (SimpleGraph.Walk.mem_support_rotate_iff _ _ hw).1 hu
  have hnn := hc'.not_nil
  have key : ∀ u, G.Adj w u → u ∈ c.support → ∃ s ∈ letters α, s • w = u ∧ (s * g w).norm ≤ (g w).norm := by
    intro u e hu
    obtain ⟨s, hs, h1⟩ := hadj e
    refine ⟨s, hs, h1, ?_⟩
    rw [huniq hu (a := s * g w) (by rw [mul_smul, hg w hw, h1])]
    exact hmax u (List.mem_toFinset.2 hu)
  obtain ⟨s, hs, h1, h2⟩ := key _ ((c.rotate w hw).adj_snd hnn) (hsup _ (SimpleGraph.Walk.getVert_mem_support _ _))
  obtain ⟨s', hs', h3, h4⟩ := key _ ((c.rotate w hw).adj_penultimate hnn).symm (hsup _ (SimpleGraph.Walk.getVert_mem_support _ _))
  exact hc'.snd_ne_penultimate (by rw [← h1, ← h3, letter_unique hs hs' h2 h4])

end Paper10
