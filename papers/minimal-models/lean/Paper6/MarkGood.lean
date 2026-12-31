import Paper5.ReductionMetric

/-!
# Multigraph cuts and Lemma 1(a), §5.1

Fix the base point. Each pair of distinct vertices gets its number of
edges, including parallel arrows in both directions.
-/

noncomputable section
namespace Paper6
open Classical Finset Paper5.Reduction

variable {Γ : Type} [Group Γ] {S : Finset Γ} {D : Proper S}

/-- Multiplicities in the undirected graph after discarding loops. -/
structure EdgeCounts (D : Proper S) where
  mult : Γ → Γ → ℕ
  symm : ∀ x y, mult x y = mult y x
  loop : ∀ x, mult x x = 0
  short : ∀ {x y}, mult x y ≠ 0 → D.d x y ≤ 1

namespace EdgeCounts
variable (G : EdgeCounts D)

def into (x : Γ) (P : Set Γ) : ℕ :=
  ∑ y ∈ (D.finite x 1).toFinset, if y ∈ P then G.mult x y else 0

def edges (U : Finset Γ) (P : Set Γ) : ℕ := ∑ x ∈ U, G.into x P
def boundary (U : Finset Γ) : ℕ := G.edges U (↑U : Set Γ)ᶜ

/-- (12), allowing also the infinite sets used in (14). -/
def Good (l : ℝ) (P : Set Γ) : Prop :=
  ∀ U : Finset Γ, (∀ x ∈ U, x ∉ P) →
    l * U.card ≤ (G.boundary U : ℝ) - 2 * G.edges U P

def Expands (η : ℝ) : Prop := ∀ U : Finset Γ, η * U.card ≤ (G.boundary U : ℝ)
def Bounded (Δ : ℕ) : Prop := ∀ x, G.into x Set.univ ≤ Δ

theorem into_le (x : Γ) (P : Set Γ) : G.into x P ≤ G.into x Set.univ := by
  unfold into
  apply sum_le_sum
  intro y _
  simp only [Set.mem_univ, ite_true]
  split <;> simp

theorem into_congr (x : Γ) {P Q : Set Γ}
    (h : ∀ y, G.mult x y ≠ 0 → (y ∈ P ↔ y ∈ Q)) : G.into x P = G.into x Q := by
  apply sum_congr rfl
  intro y _
  by_cases e : G.mult x y = 0
  · simp [e]
  · rw [h y e]

theorem into_finset (x : Γ) (V : Finset Γ) :
    G.into x V = ∑ y ∈ V, G.mult x y := by
  unfold into
  let B := (D.finite x 1).toFinset
  trans ∑ y ∈ B.filter (· ∈ V), G.mult x y
  · rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : y ∈ V <;> simp [h]
  refine sum_subset (fun y hy => (mem_filter.mp hy).2) ?_
  intro y hy hn
  by_contra ne
  exact hn (mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (G.short ne),hy⟩)

theorem edges_comm (U V : Finset Γ) : G.edges U V = G.edges V U := by
  simp only [edges, into_finset]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => G.symm x y

theorem edges_add (U : Finset Γ) (P Q : Set Γ) (hd : Disjoint P Q) :
    G.edges U (P ∪ Q) = G.edges U P + G.edges U Q := by
  unfold edges into
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : y ∈ P
  · simp [h, Set.disjoint_left.mp hd h]
  · simp [h]

/-- The two crossings between disjoint sets disappear in the union. -/
theorem boundary_union {U V : Finset Γ} (hd : Disjoint U V) :
    (G.boundary (U ∪ V) : ℝ) =
      G.boundary U + (G.boundary V : ℝ) - 2 * G.edges U V := by
  have split (A B : Finset Γ) (d : Disjoint A B) :
      G.boundary A = G.edges A (↑(A ∪ B) : Set Γ)ᶜ + G.edges A B := by
    have e : (A : Set Γ)ᶜ = (↑(A ∪ B) : Set Γ)ᶜ ∪ (B : Set Γ) := by
      ext x
      simp only [coe_union, Set.mem_compl_iff, Set.mem_union, mem_coe]
      have := fun hx : x ∈ A => Finset.disjoint_left.mp d hx
      tauto
    unfold boundary
    rw [e, G.edges_add]
    exact Set.disjoint_left.mpr fun _ h h' => h (mem_union_right _ h')
  have h := split V U hd.symm
  rw [union_comm V U,G.edges_comm V U] at h
  rw [split U V hd,h,boundary,edges,sum_union hd]
  unfold edges
  push_cast
  ring

variable {G} {Δ : ℕ} {l η : ℝ}

theorem Bounded.boundary_le (h : G.Bounded Δ) (U : Finset Γ) :
    G.boundary U ≤ Δ * U.card := by
  have hh := sum_le_sum (s := U) fun x _ => (G.into_le x (↑U : Set Γ)ᶜ).trans (h x)
  simpa [mul_comm,boundary,edges] using hh

def energy (G : EdgeCounts D) (l : ℝ) (A : Finset Γ) :=
  (G.boundary A : ℝ) - l * A.card

theorem energy_union {A U : Finset Γ} (hd : Disjoint U A) :
    G.energy l (U ∪ A) = G.energy l A +
      ((G.boundary U : ℝ) - 2 * G.edges U A) - l * U.card := by
  unfold energy
  rw [G.boundary_union hd,card_union_of_disjoint hd,Nat.cast_add]
  ring

/-- Among supersets of the seed, the energy has only finitely many
values below that of the seed. -/
theorem minimize (hd : G.Bounded Δ) (he : G.Expands η) (hl : l < η)
    (A : Finset Γ) :
    ∃ R : Finset Γ, A ⊆ R ∧ G.Good l R ∧
      ∀ U : Finset Γ, A ⊆ U → G.energy l R ≤ G.energy l U := by
  let F := {U : Finset Γ | A ⊆ U ∧ G.energy l U ≤ G.energy l A}
  have ha : A ∈ F := ⟨le_rfl,le_rfl⟩
  obtain ⟨N,hN⟩ := exists_nat_ge (G.energy l A / (η - l))
  have small (U : Finset Γ) (hu : U ∈ F) : U.card ≤ N := by
    have e : (η - l) * U.card ≤ G.energy l A := by
      apply le_trans _ hu.2
      unfold energy
      linarith [he U]
    exact_mod_cast ((le_div_iff₀' (sub_pos.mpr hl)).mpr e).trans hN
  have hf : (G.energy l '' F).Finite := by
    have h := (Set.finite_Iic N).prod (Set.finite_Iic (Δ * N))
    apply (h.image (fun p : ℕ × ℕ => (p.2 : ℝ) - l * p.1)).subset
    rintro _ ⟨U,hU,rfl⟩
    exact ⟨(U.card,G.boundary U),⟨small U hU,(hd.boundary_le U).trans
      (Nat.mul_le_mul_left Δ (small U hU))⟩,rfl⟩
  obtain ⟨_,⟨R,hR,rfl⟩,hm⟩ := Set.exists_min_image _ id hf
    ⟨_,Set.mem_image_of_mem _ ha⟩
  have hmin (U : Finset Γ) (hU : A ⊆ U) : G.energy l R ≤ G.energy l U := by
    rcases le_total (G.energy l U) (G.energy l A) with h|h
    · exact hm _ (Set.mem_image_of_mem _ (show U ∈ F from ⟨hU,h⟩))
    exact hR.2.trans h
  refine ⟨R,hR.1,?_,hmin⟩
  intro U hU
  have h := hmin (U ∪ R) (hR.1.trans subset_union_right)
  rw [energy_union (Finset.disjoint_left.mpr fun x hx => hU x hx)] at h
  linarith

theorem Good.weaken {l' : ℝ} {P : Set Γ} (h : G.Good l P) (hl : l' ≤ l) : G.Good l' P :=
  fun U hU => le_trans (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (h U hU)

end EdgeCounts

/-- Lemma 1(a). Every finite seed has a finite good enlargement. -/
theorem lemma1a {G : EdgeCounts D} {Δ : ℕ} {l η : ℝ} (hd : G.Bounded Δ)
    (he : G.Expands η) (_hp : 0 < l) (hl : l < η) (A : Finset Γ) :
    ∃ R : Finset Γ, A ⊆ R ∧ G.Good l R := by
  obtain ⟨R,h,g,_⟩ := EdgeCounts.minimize hd he hl A
  exact ⟨R,h,g⟩

end Paper6
