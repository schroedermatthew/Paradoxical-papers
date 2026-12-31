import Paper2.BlockSpectra
import Paper2.Minimal

/-!
# Minimality and invariant probabilities in the completion

Section 7.4 follows from a central return, paths to the central clopen and the
maps of Section 7.1. All the routes and paths below are on the given graph.
-/

namespace Paper2.Graph

open Avoidance

variable {V I : Type*} [TopologicalSpace V] {G : Graph V I} {P D : Set V}

/-- A component closure is closed under a step wherever its color is present. -/
theorem closure_step {x y z : V}
    (hy : y ∈ closure {v | G.graph.Reachable x v}) (h : G.graph.Adj y z) :
    z ∈ closure {v | G.graph.Reachable x v} := by
  obtain ⟨i, hi, rfl⟩ := h
  let S := {v | G.graph.Reachable x v}
  have hsub : S ⊆ (G.active i)ᶜ ∪ G.turn i ⁻¹' closure S := by
    intro a ha
    by_cases h : a ∈ G.active i
    · have hadj : G.graph.Adj a (G.turn i a) := ⟨i,h,rfl⟩
      exact Or.inr (subset_closure (show G.turn i a ∈ S from
        (show G.graph.Reachable x a from ha).trans hadj.reachable))
    exact Or.inl h
  exact (closure_minimal hsub ((G.clopen i).2.isClosed_compl.union
    (isClosed_closure.preimage (G.turn i).continuous)) hy).resolve_left (fun hn => hn hi)

theorem closure_reachable {x y z : V}
    (hy : y ∈ closure {v | G.graph.Reachable x v}) (h : G.graph.Reachable y z) :
    z ∈ closure {v | G.graph.Reachable x v} := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hy
  | cons h _ ih => exact ih (closure_step hy h)

/-- The central copy meets each component and the visits to it are dense there.
Invariance of the component closure then gives density on the whole space. -/
theorem minimal_of_central
    (meet : ∀ x, ∃ y ∈ P, G.graph.Reachable x y)
    (returns : ∀ y ∈ P, P ⊆ closure {v | G.graph.Reachable y v}) :
    G.Minimal := by
  intro x z
  obtain ⟨y,hy,hxy⟩ := meet x
  obtain ⟨w,hw,hzw⟩ := meet z
  have sub : {v | G.graph.Reachable y v} ⊆ {v | G.graph.Reachable x v} :=
    fun _ hv => hxy.trans hv
  exact closure_reachable (closure_mono sub (returns y hy hw)) hzw.symm

theorem prob_value {ν : Set V → ℝ} (hv : IsClopenProb ν) : ClopenValue ν := by
  have he := hv.add ∅ isClopen_empty ∅ isClopen_empty (by simp)
  simp only [Set.empty_union] at he
  exact ⟨by linarith, fun A B ha hb => hv.add A ha B hb⟩

variable [Fintype I]

/-- Invariant finitely additive probabilities have full support for a minimal
graph. The embedding of the whole space into finitely many copies of D is the
finite clopen cover argument of Section 7.4. -/
theorem Minimal.full_support [CompactSpace V] (hm : G.Minimal) {ν : Set V → ℝ}
    (hv : IsClopenProb ν) (hs : ∀ r ∈ G.pairs, ν r.1 = ν r.2)
    (hd : IsClopen D) (hn : D.Nonempty) : 0 < ν D := by
  have hν := prob_value hv
  obtain ⟨n, hp, E, hE⟩ := hm.copies hd hn
  have hl : IsLocallyConstant E := by
    have heq : E = (stack Set.univ 1 + E) - stack Set.univ 1 := by simp
    rw [heq]
    exact hE.lc.1.comp₂ hp (· - ·)
  have hpos : 0 ≤ stackValue ν E :=
    finsum_nonneg fun i => nsmul_nonneg (hv.nonneg _ (hl.isClopen_fiber i)) _
  have hmass := hE.preserves hν hs
  rw [hν.add_value hp hl, hν.stack isClopen_univ, hν.stack hd, hv.univ, one_smul] at hmass
  by_contra! h
  have hzero := le_antisymm h (hv.nonneg D hd)
  rw [hzero, smul_zero] at hmass
  linarith

/-- A route absorbing a nonempty clopen contradicts full support. -/
theorem Minimal.no_prob_of_absorption [CompactSpace V] (hm : G.Minimal)
    (hd : IsClopen D) (hn : D.Nonempty)
    (hr : G.Route (stack P 1) (stack P 1 + stack D 1)) : ¬HasInvariantProb G.pairs := by
  rintro ⟨ν,hv,hs⟩
  have hν := prob_value hv
  have he := hr.preserves hν hs
  rw [hν.add_value hr.lc.1 (stack_lc hd 1), hν.stack hd, one_smul] at he
  linarith [hm.full_support hv hs hd hn]

/-- Section 7.4, with the absorption identity from Section 8.3. -/
theorem completion [CompactSpace V] (meet : ∀ x, ∃ y ∈ P, G.graph.Reachable x y)
    (returns : ∀ y ∈ P, P ⊆ closure {v | G.graph.Reachable y v})
    (hd : IsClopen D) (hn : D.Nonempty)
    (hr : G.Route (stack P 1) (stack P 1 + stack D 1)) :
    G.Minimal ∧ ¬HasInvariantProb G.pairs :=
  let h := minimal_of_central meet returns
  ⟨h,h.no_prob_of_absorption hd hn hr⟩

/-- The identity and the three maps in the table of Section 7.1. Unions in the
sources are written as sums of tagged stacks to keep their origins separate. -/
structure CompletionMaps (G : Graph V I) (P₀ P₁ R₀ R₁ J₀ J₁ : Set V) : Prop where
  identity : G.Route (stack P₀ 1) (stack P₁ 1)
  alpha : G.Route (stack R₀ 1 + stack J₀ 1) (stack J₁ 1)
  beta : G.Route (stack R₁ 1 + stack J₁ 1) (stack P₀ 1)
  gamma : G.Route (stack P₁ 1) (stack J₀ 1)

variable {P₀ P₁ R₀ R₁ J₀ J₁ : Set V}

/-- The route P₀ ≃ P₀ + (R₁ ⊔ R₀) from the four indicated maps. -/
theorem CompletionMaps.absorption (h : G.CompletionMaps P₀ P₁ R₀ R₁ J₀ J₁)
    (h₀ : IsClopen R₀) (h₁ : IsClopen R₁) (hdis : Disjoint R₁ R₀) :
    G.Route (stack P₀ 1) (stack P₀ 1 + stack (R₁ ∪ R₀) 1) := by
  have u := Route.refl (G := G) (stack_lc h₁ 1)
  have v := Route.refl (G := G) (stack_lc h₀ 1)
  have step := h.beta.symm.trans (u.add (h.alpha.symm.trans
    (v.add ((h.identity.trans h.gamma).symm))))
  have e : stack (R₁ ∪ R₀) 1 = stack R₁ 1 + stack R₀ 1 := by
    funext x
    by_cases hx : x ∈ R₁
    · have hz := Set.disjoint_left.mp hdis hx
      simp [stack,hx,hz]
    · by_cases hz : x ∈ R₀
      · have hu : x ∈ R₁ ∪ R₀ := Or.inr hz
        simp [stack,hx,hz,hu]
      · have hu : x ∉ R₁ ∪ R₀ := fun h => h.elim hx hz
        simp [stack,hx,hz,hu]
  rw [e, add_comm, add_assoc]
  exact step

/-- The nonzero slots of a stack meet the component of x. -/
def MeetsStack (G : Graph V I) (x : V) (p : V → ℕ) : Prop :=
  ∃ y, G.graph.Reachable x y ∧ p y ≠ 0

omit [Fintype I] in
theorem meets_add (x : V) (p q : V → ℕ) :
    G.MeetsStack x (p + q) ↔ G.MeetsStack x p ∨ G.MeetsStack x q := by
  constructor
  · rintro ⟨y,hy,h⟩
    change p y + q y ≠ 0 at h
    by_cases hp : p y = 0
    · exact Or.inr ⟨y,hy,by omega⟩
    · exact Or.inl ⟨y,hy,hp⟩
  · rintro (⟨y,hy,h⟩ | ⟨y,hy,h⟩) <;> exact ⟨y,hy,by change p y + q y ≠ 0; omega⟩

omit [Fintype I] in
theorem meets_one (x : V) (S : Set V) :
    G.MeetsStack x (stack S 1) ↔ ∃ y ∈ S, G.graph.Reachable x y := by
  simp [MeetsStack,stack,and_comm]

/-- A route preserves the list of components meeting its nonzero tags. -/
theorem Route.meets {p q : V → ℕ} (hr : G.Route p q) (x : V) :
    G.MeetsStack x p ↔ G.MeetsStack x q := by
  induction hr with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h g => exact h.trans g
  | add _ _ h g => rw [meets_add,meets_add,h,g]
  | @edge w hw _ =>
    have step (y : V) (hy : G.graph.Reachable x y) (h : (∑ i, w y i) ≠ 0) :
        ∃ z, G.graph.Reachable x z ∧ (z ∈ G.left ↔ y ∉ G.left) ∧ (∑ i, w z i) ≠ 0 := by
      obtain ⟨i,hi⟩ : ∃ i, w y i ≠ 0 := by
        by_contra! he
        exact h (by simp [he])
      have ha : y ∈ G.active i := by
        by_contra hn
        exact hi (hw.off _ _ hn)
      have he : G.graph.Adj y (G.turn i y) := ⟨i,ha,rfl⟩
      refine ⟨_,hy.trans he.reachable,G.changes _ _ ha,?_⟩
      exact ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero ((hw.symm _ _ ha).trans_ne hi))
        (Finset.single_le_sum (f := w (G.turn i y)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
    constructor
    · rintro ⟨y,hy,h⟩
      by_cases hleft : y ∈ G.left
      · simp only [ite_eq_left hleft] at h
        obtain ⟨z,hz,hl,hn⟩ := step y hy h
        exact ⟨z,hz,by simpa [hl,hleft] using hn⟩
      · simp [hleft] at h
    · rintro ⟨y,hy,h⟩
      by_cases hleft : y ∈ G.left
      · simp [hleft] at h
      · simp only [ite_eq_right hleft] at h
        obtain ⟨z,hz,hl,hn⟩ := step y hy h
        exact ⟨z,hz,by simpa [hl,hleft] using hn⟩

/-- In Section 7.4 each old component reaches an R copy by a terminal edge.
Once any of the six new summands is reached, the four routes suffice. -/
theorem CompletionMaps.meet (h : G.CompletionMaps P₀ P₁ R₀ R₁ J₀ J₁)
    (reach : ∀ x, ∃ y, G.graph.Reachable x y ∧
      (y ∈ P₀ ∨ y ∈ P₁ ∨ y ∈ R₀ ∨ y ∈ R₁ ∨ y ∈ J₀ ∨ y ∈ J₁)) :
    ∀ x, ∃ y ∈ P₀, G.graph.Reachable x y := by
  intro x
  have ha := h.alpha.meets x
  have hb := h.beta.meets x
  have hc := h.gamma.meets x
  have hi := h.identity.meets x
  simp only [meets_add, meets_one] at ha hb hc hi
  obtain ⟨y,hy,h₀ | h₁ | hr₀ | hr₁ | hj₀ | hj₁⟩ := reach x
  · exact ⟨y,h₀,hy⟩
  · exact hi.mpr ⟨y,h₁,hy⟩
  · exact hb.mp (Or.inr (ha.mp (Or.inl ⟨y,hr₀,hy⟩)))
  · exact hb.mp (Or.inl ⟨y,hr₁,hy⟩)
  · exact hi.mpr (hc.mpr ⟨y,hj₀,hy⟩)
  · exact hb.mp (Or.inr ⟨y,hj₁,hy⟩)

omit [Fintype I] in
/-- A dense two-sided return on the central clopen supplies the closure
hypothesis. Each return step need only be connected by a path. -/
theorem central_returns (L : P ≃ₜ P)
    (step : ∀ x : P, G.graph.Reachable x.val (L x).val)
    (dense : ∀ x : P, Dense {y | Relation.EqvGen (fun a b => L a = b) x y}) :
    ∀ y ∈ P, P ⊆ closure {v | G.graph.Reachable y v} := by
  have lifts (a b : P) (h : Relation.EqvGen (fun x y => L x = y) a b) :
      G.graph.Reachable a.val b.val := by
    induction h with
    | rel a b he => exact he ▸ step a
    | refl => exact .rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ig => exact ih.trans ig
  intro y hy z hz
  apply mem_closure_iff.mpr
  intro U ho hu
  obtain ⟨x,hx,hxu⟩ := (dense ⟨y,hy⟩).exists_mem_open (ho.preimage continuous_subtypeVal)
    ⟨⟨z,hz⟩,hu⟩
  exact ⟨x.val,hxu,lifts ⟨y,hy⟩ x hx⟩


/-- With the maps as routes, old vertices need only reach the six new summands.
The central minimal homeomorphism provides the dense returns. -/
theorem CompletionMaps.minimal_no_prob [CompactSpace V]
    (h : G.CompletionMaps P₀ P₁ R₀ R₁ J₀ J₁)
    (reach : ∀ x, ∃ y, G.graph.Reachable x y ∧
      (y ∈ P₀ ∨ y ∈ P₁ ∨ y ∈ R₀ ∨ y ∈ R₁ ∨ y ∈ J₀ ∨ y ∈ J₁))
    (L : P₀ ≃ₜ P₀)
    (step : ∀ x : P₀, G.graph.Reachable x.val (L x).val)
    (dense : ∀ x : P₀, Dense {y | Relation.EqvGen (fun a b => L a = b) x y})
    (h₀ : IsClopen R₀) (h₁ : IsClopen R₁) (hdis : Disjoint R₁ R₀)
    (hne : (R₁ ∪ R₀).Nonempty) : G.Minimal ∧ ¬HasInvariantProb G.pairs :=
  completion (h.meet reach) (central_returns L step dense) (h₁.union h₀) hne
    (h.absorption h₀ h₁ hdis)

end Paper2.Graph
