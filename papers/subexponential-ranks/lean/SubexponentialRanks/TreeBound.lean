import SubexponentialRanks.Fusion
import Mathlib.SetTheory.Ordinal.Rank

/-! # §5.2. Tree boundedness as a consequence of the simultaneous choice lemma

A rooted tree is represented by the relation “child of” on its countable
set of possible node names. Names absent from the tree are isolated. -/

open Set Filter Ordinal
open scoped Classical Topology
noncomputable section
namespace SubexponentialRanks
namespace Removal

variable {X J : Type} [Countable J] {R : J → J → Prop} {a : J}

def High (R : J → J → Prop) (a : J) (i : O) := ∀ h : Acc R a, i ≤ h.rank

omit [Countable J] in
theorem high_step {i} (h : High R a (i+1)) : ∃ b, R b a ∧ High R b i := by
  by_cases z : Acc R a
  · have e : i < z.rank := (show i < i+1 by simp).trans_le (h z)
    rw [z.rank_eq,Ordinal.lt_iSup_iff] at e
    obtain ⟨b,hb⟩ := e
    exact ⟨b,b.prop,fun _ => Order.lt_succ_iff.mp hb⟩
  by_contra no
  exact z (Acc.intro a fun b r => by
    by_contra t
    exact no ⟨b,r,fun g => (t g).elim⟩)

/-- Original tree form of the boundedness assertion. A single countable
ordinal strictly bounds the root ranks of an entire Borel family. -/
theorem tree_bound [MeasurableSpace X] [StandardBorelSpace X]
    (r : X → J → J → Prop) (b : ∀ a c, Measurable fun x => r x a c)
    (root : J) (wf : ∀ x, Acc (r x) root) :
    ∃ i : O, i < ω₁ ∧ ∀ x, (wf x).rank < i := by
  by_contra! no
  let q (a : J) (_ : ℕ) (U : Finset J) (x) := ∃ c ∈ U, r x c a
  have m a n U : Measurable (q a n U) := Measurable.exists fun c =>
    measurable_const.and (b c a)
  have progress : Progress q root (fun i x a => High (r x) a i) := by
    refine ⟨?_,fun i k l x a t h => l.trans (t h),?_⟩
    · intro i l
      obtain ⟨x,h⟩ := no i l
      exact ⟨x,fun _ => h⟩
    intro i _ x a h n
    obtain ⟨c,e,k⟩ := high_step h
    exact ⟨{c},⟨c,Finset.mem_singleton_self _,e⟩,
      fun y hy => by rw [Finset.mem_singleton.mp hy]; exact k⟩
  obtain ⟨x,S,p,t⟩ := bounded m progress
  suffices ∀ a, Acc (r x) a → a ∉ S from this _ (wf x) p
  intro a z
  induction z with
  | intro a _ ih =>
    intro h
    obtain ⟨U,⟨u,l,e⟩,k⟩ := t a h 0
    exact ih u e (k u l)

#print axioms tree_bound
end Removal
end SubexponentialRanks
