import Paper7.ForestCount

/-! # Paper 7, §13.3. Expansion on both sides of two copies versus one -/

noncomputable section
open SimpleGraph Finset Classical

namespace Paper7.Comeager
variable {V : Type} (G : SimpleGraph V) [G.LocallyFinite] {q : ℕ}

def neighbors (A : Finset V) := A.biUnion fun x => G.neighborFinset x

@[simp] theorem mem_neighbors {A : Finset V} {y : V} :
    y ∈ neighbors G A ↔ ∃ x ∈ A, G.Adj x y := by
  simp [neighbors,mem_neighborFinset]

theorem links_card (reg : G.IsRegularOfDegree q) (A : Finset V) :
    (links G A (neighbors G A)).card = q*A.card := by
  have maps : Set.MapsTo Prod.fst (links G A (neighbors G A) : Set (V × V)) A :=
    fun ⟨_,_⟩ e => ((mem_links G).mp e).1.1
  rw [card_eq_sum_card_fiberwise maps,mul_comm]
  apply sum_const_nat
  intro x hx
  rw [← reg x,← G.card_neighborFinset_eq_degree]
  refine card_bij (fun p _ => p.2) ?_ ?_ ?_
  · rintro ⟨y,z⟩ he
    obtain ⟨h,rfl⟩ := mem_filter.mp he
    exact (G.mem_neighborFinset _ _).mpr ((mem_links G).mp h).2
  · exact fun a ha b hb eq =>
      Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
  · intro y hy
    have e := (G.mem_neighborFinset _ _).mp hy
    exact ⟨(x,y),mem_filter.mpr ⟨(mem_links G).mpr
      ⟨⟨hx,(mem_neighbors G).mpr ⟨x,hx,e⟩⟩,e⟩,rfl⟩,rfl⟩

/-- A finite vertex set in a q-regular forest has at least (q−1)|A|
neighbors, including the case of adjacent vertices in A itself. -/
theorem forest_expansion (h : G.IsAcyclic) (reg : G.IsRegularOfDegree q) (A : Finset V) :
    (q-1)*A.card ≤ (neighbors G A).card := by
  have b := forest_links G h A (neighbors G A)
  rw [links_card G reg] at b
  rw [Nat.sub_mul,one_mul]
  omega

def fromLeft (A : Finset (Bool × V)) := neighbors G (A.image Prod.snd)
def fromRight (B : Finset V) := (univ : Finset Bool) ×ˢ neighbors G B

theorem left_iff {A : Finset (Bool × V)} {y : V} :
    y ∈ fromLeft G A ↔ ∃ p ∈ A, G.Adj p.2 y := by
  rw [fromLeft,mem_neighbors]
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact ⟨p,hp,e⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨p.2,mem_image_of_mem _ hp,e⟩

theorem right_iff {B : Finset V} {p : Bool × V} :
    p ∈ fromRight G B ↔ ∃ y ∈ B, G.Adj p.2 y := by
  simp [fromRight,adj_comm]

/-- Factor two on *each* side of the bipartite matching problem. -/
theorem tagged_expansion (h : G.IsAcyclic) (reg : G.IsRegularOfDegree q) (hq : 5 ≤ q) :
    (∀ A : Finset (Bool × V), 2*A.card ≤ (fromLeft G A).card) ∧
    (∀ B : Finset V, 2*B.card ≤ (fromRight G B).card) := by
  have many (A : Finset V) : 4*A.card ≤ (neighbors G A).card :=
    le_trans (Nat.mul_le_mul_right _ (show 4 ≤ q-1 by omega)) (forest_expansion G h reg A)
  constructor
  · intro A
    have sub : A ⊆ (univ : Finset Bool) ×ˢ A.image Prod.snd :=
      fun p hp => mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hp⟩
    have a := card_le_card sub
    rw [card_product,card_univ,Fintype.card_bool] at a
    unfold fromLeft
    have := many (A.image Prod.snd)
    omega
  · intro B
    rw [fromRight,card_product,card_univ,Fintype.card_bool]
    have := many B
    omega

end Paper7.Comeager
