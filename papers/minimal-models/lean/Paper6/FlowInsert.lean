import Paper6.FlowBalance
import Paper6.FlowCrossing

/-! # §9.3. The flow after inserting one pattern

The old and new protected sets differ on a finite set. Values prescribed
by the newly installed outer holes give a tentative assignment. Opposite
changes at the two ends of each edge balance its defects in every coset.
-/

noncomputable section
namespace Paper6.Flow.Network
open Classical Finset Relation Paper5.Reduction

variable {V E : Type} (G : Network V E) (C k : ℤ) (P Q : Set V) (f g : E → ℤ)
  {m p : ℕ} {T : Finset V}

/-- The tentative flow has balanced defects. Only the source vertices of
the changed traversals need be included in T. -/
theorem balanced_after_change (hf : G.valid C f) (hg : G.valid C g)
    (hdiv : ∀ x, G.divergence f x = k) (hfix : ∀ x ∈ Q, G.divergence g x = k)
    (same : ∀ e, G.src e ∉ T → g e = f e) : G.balanced k Q g T := by
  constructor
  · intro x hn
    refine ⟨?_,fun hx => hn (sub_eq_zero.mpr (hfix x hx).symm)⟩
    by_contra ht
    have he : G.divergence g x = G.divergence f x := by
      exact sum_congr rfl fun e h => same e (by rwa [(G.mem x e).mp h])
    exact hn (sub_eq_zero.mpr (he.trans (hdiv x)).symm)
  intro v
  let S := T.filter fun x => G.component x = G.component v
  have edge (e) (he : e ∈ G.boundary S) : g e = f e := by
    obtain ⟨hs,hd⟩ := (G.mem_boundary _ _).mp he
    have hn : G.src (G.rev e) ∉ T :=
      fun h => hd (mem_filter.mpr ⟨h,(G.stays e).symm.trans (mem_filter.mp hs).2⟩)
    have h := same (G.rev e) hn
    rwa [(hf e).2,(hg e).2,neg_inj] at h
  have e : ∑ x ∈ S, G.divergence g x = ∑ x ∈ S, G.divergence f x := by
    rw [G.sum_divergence C g hg,G.sum_divergence C f hf]
    exact sum_congr rfl edge
  change ∑ x ∈ S, G.defect k g x = 0
  simp only [defect,sum_sub_distrib,e,hdiv,sub_self]

/-- A single insertion leaves a repair problem satisfying (20) and (22). -/
theorem after_insert (hs : G.small P m) (he : G.escapes) (ho : G.oneEnd)
    (short : G.short C P f m p) (hf : G.valid C f) (hg : G.valid C g)
    (hdiv : ∀ x, G.divergence f x = k) (hfix : ∀ x ∈ Q, G.divergence g x = k)
    (same : ∀ e, G.src e ∉ T → g e = f e)
    (hp : ∀ x ∉ T, x ∈ P ↔ x ∈ Q) (hex : G.expands C k Q) :
    (∃ u, G.valid C u ∧ G.changes Q g u ∧ ∀ x, G.divergence u x = k) ∧
    ∀ u, G.valid C u → G.changes Q g u → (∀ x, G.divergence u x = k) →
      ∀ v ∉ Q, ∀ w ∈ G.exterior Q v, ReflTransGen (G.free C Q u) v w := by
  have changed : {e | f e ≠ g e}.Finite := by
    refine (T.biUnion G.out).finite_toSet.subset fun e h => ?_
    exact mem_biUnion.mpr ⟨G.src e,Classical.byContradiction fun hn => h (same e hn).symm,
      (G.mem _ _).mpr rfl⟩
  have cross := (G.equation21 C P f m p hs he ho short).1
  exact G.equation22 C k Q g hg hex (G.crosses_change C P f cross T hp changed)
    (G.balanced_after_change C k Q f g hf hg hdiv hfix same)

end Paper6.Flow.Network
