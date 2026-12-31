import Paper10.Spectrum
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Paper 10: components with five vertices in a cubic graph (proof of Proposition 11, degree three)

A set `K` with five vertices and one outgoing edge in a graph of degree three has the following shape. The boundary vertex `b` has two
neighbors `a₁` and `a₂` in `K`. Each of them is adjacent to `b` and to both remaining vertices `c₁` and `c₂`, and these are adjacent.
-/

namespace Paper10

open Set Function

variable {X : Type*} {G : SimpleGraph X}

/-- A set with three elements that contains three different elements consists of them. -/
theorem eq_triple {S : Set X} (hS : S.ncard = 3) {p q r : X} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) : S = {p, q, r} := by
  have hf : S.Finite := finite_of_ncard_ne_zero (by omega)
  refine (eq_of_subset_of_ncard_le ?_ ?_ hf).symm
  · rintro x (rfl | rfl | rfl) <;> assumption
  · rw [hS, ncard_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩]

/-- The shape of a component with five vertices and one outgoing edge. -/
structure IsFive (G : SimpleGraph X) (K : Set X) (b a₁ a₂ c₁ c₂ y : X) : Prop where
  eq : K = {b, a₁, a₂, c₁, c₂}
  notMem : y ∉ K
  nodup : a₁ ≠ a₂ ∧ b ≠ c₁ ∧ b ≠ c₂ ∧ c₁ ≠ c₂
  nb_b : G.neighborSet b = {a₁, a₂, y}
  nb_a₁ : G.neighborSet a₁ = {b, c₁, c₂}
  nb_a₂ : G.neighborSet a₂ = {b, c₁, c₂}
  nb_c₁ : G.neighborSet c₁ = {a₁, a₂, c₂}
  nb_c₂ : G.neighborSet c₂ = {a₁, a₂, c₁}

theorem exists_five (hreg : ∀ x, (G.neighborSet x).ncard = 3) {K : Set X} (hK : K.ncard = 5)
    (hout : (edgesOut G K).ncard = 1) : ∃ b a₁ a₂ c₁ c₂ y, IsFive G K b a₁ a₂ c₁ c₂ y := by
  have hKf : K.Finite := finite_of_ncard_ne_zero (by omega)
  -- the boundary vertex and the only outgoing edge
  obtain ⟨⟨b, y⟩, hby⟩ := ncard_eq_one.1 hout
  obtain ⟨hb, hy, e⟩ : (b, y) ∈ edgesOut G K := hby ▸ mem_singleton _
  have honly : ∀ x ∈ K, ∀ z ∉ K, G.Adj x z → x = b ∧ z = y := fun x hx z hz e' => by
    have : (x, z) ∈ edgesOut G K := ⟨hx, hz, e'⟩
    rw [hby] at this
    exact Prod.mk.inj this
  -- the two other neighbors of `b`
  have h1 : (G.neighborSet b \ {y}).ncard = 2 := by
    rw [ncard_sdiff_singleton_of_mem (show y ∈ G.neighborSet b from e), hreg]
  obtain ⟨a₁, a₂, ha, hS⟩ := ncard_eq_two.1 h1
  have hba : ∀ a ∈ ({a₁, a₂} : Set X), G.Adj b a ∧ a ∈ K ∧ a ≠ y := fun a h => by
    rw [← hS] at h
    refine ⟨h.1, by_contra fun h' => h.2 (honly b hb a h' h.1).2, h.2⟩
  obtain ⟨e₁, ha₁, hy₁⟩ := hba a₁ (.inl rfl)
  obtain ⟨e₂, ha₂, hy₂⟩ := hba a₂ (.inr rfl)
  have hNb : G.neighborSet b = {a₁, a₂, y} := eq_triple (hreg b) e₁ e₂ e ha hy₁ hy₂
  -- the two remaining vertices
  have h2 : (K \ {b, a₁, a₂}).ncard = 2 := by
    have h3 : ({b, a₁, a₂} : Set X) ⊆ K := by rintro x (rfl | rfl | rfl) <;> assumption
    rw [ncard_sdiff h3 (toFinite _), hK, ncard_eq_three.2 ⟨b, a₁, a₂, e₁.ne, e₂.ne, ha, rfl⟩]
  obtain ⟨c₁, c₂, hc, hC⟩ := ncard_eq_two.1 h2
  have hcm : ∀ c ∈ ({c₁, c₂} : Set X), c ∈ K ∧ c ≠ b ∧ c ≠ a₁ ∧ c ≠ a₂ := fun c h => by
    rw [← hC] at h
    exact ⟨h.1, fun h' => h.2 (.inl h'), fun h' => h.2 (.inr (.inl h')), fun h' => h.2 (.inr (.inr h'))⟩
  obtain ⟨hc₁, hc₁b, hc₁a₁, hc₁a₂⟩ := hcm c₁ (.inl rfl)
  obtain ⟨hc₂, hc₂b, hc₂a₁, hc₂a₂⟩ := hcm c₂ (.inr rfl)
  have hKeq : K = {b, a₁, a₂, c₁, c₂} := by
    ext x
    constructor
    · intro hx
      by_cases h3 : x ∈ ({b, a₁, a₂} : Set X)
      · rcases h3 with rfl | rfl | rfl <;> simp
      · have : x ∈ ({c₁, c₂} : Set X) := hC ▸ ⟨hx, h3⟩
        rcases this with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption
  -- the neighbors of `c₁` and `c₂`: they are not adjacent to `b`
  have hNc : ∀ c c', c ∈ K → c ≠ b → c ≠ a₁ → c ≠ a₂ → c' ≠ a₁ → c' ≠ a₂ → K ⊆ {b, a₁, a₂, c, c'} → G.neighborSet c = {a₁, a₂, c'} := by
    intro c c' hcK hcb hca₁ hca₂ hc'a₁ hc'a₂ hsub
    refine eq_of_subset_of_ncard_le (fun z hz => ?_) ?_ (toFinite _)
    · have hzK : z ∈ K := by_contra fun h => hcb (honly c hcK z h hz).1
      rcases hsub hzK with rfl | rfl | rfl | rfl | rfl
      · have h3 : c ∈ G.neighborSet z := (show G.Adj c z from hz).symm
        rw [hNb] at h3
        rcases h3 with h3 | h3 | h3
        · exact absurd h3 hca₁
        · exact absurd h3 hca₂
        · exact absurd (show c = y from h3) fun h => hy (h ▸ hcK)
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact absurd (show G.Adj z z from hz) (G.loopless.irrefl z)
      · exact .inr (.inr rfl)
    · rw [hreg, ncard_eq_three.2 ⟨a₁, a₂, c', ha, hc'a₁.symm, hc'a₂.symm, rfl⟩]
  have hNc₁ := hNc c₁ c₂ hc₁ hc₁b hc₁a₁ hc₁a₂ hc₂a₁ hc₂a₂ hKeq.subset
  have hNc₂ := hNc c₂ c₁ hc₂ hc₂b hc₂a₁ hc₂a₂ hc₁a₁ hc₁a₂ (by
    rw [hKeq]; rintro x (rfl | rfl | rfl | rfl | rfl) <;> simp)
  have f₁ : G.Adj c₁ a₁ := by have : a₁ ∈ G.neighborSet c₁ := by rw [hNc₁]; exact .inl rfl
                              exact this
  have f₂ : G.Adj c₁ a₂ := by have : a₂ ∈ G.neighborSet c₁ := by rw [hNc₁]; exact .inr (.inl rfl)
                              exact this
  have f₃ : G.Adj c₂ a₁ := by have : a₁ ∈ G.neighborSet c₂ := by rw [hNc₂]; exact .inl rfl
                              exact this
  have f₄ : G.Adj c₂ a₂ := by have : a₂ ∈ G.neighborSet c₂ := by rw [hNc₂]; exact .inr (.inl rfl)
                              exact this
  exact ⟨b, a₁, a₂, c₁, c₂, y, hKeq, hy, ⟨ha, hc₁b.symm, hc₂b.symm, hc⟩, hNb,
    eq_triple (hreg a₁) e₁.symm f₁.symm f₃.symm hc₁b.symm hc₂b.symm hc,
    eq_triple (hreg a₂) e₂.symm f₂.symm f₄.symm hc₁b.symm hc₂b.symm hc, hNc₁, hNc₂⟩

end Paper10
