import Paper6.FlowCuts

/-! # §9.1. Contracting protected components

Map every component of the protected set to a single exterior neighbor.
The image of an edge then has distance at most m + 1. An entire run through
a protected component maps to one point, including on walks with repetitions.
-/

noncomputable section
namespace Paper6.Flow.Network
open Classical Finset Relation Paper5.Reduction

variable {V E : Type} (G : Network V E) (P : Set V) (m : ℕ)

theorem adj_symm (x y : V) (h : G.adj x y) : G.adj y x := by
  obtain ⟨e,rfl,rfl⟩ := h
  exact ⟨G.rev e,rfl,G.reverse _⟩

theorem adj_component {x y : V} (h : G.adj x y) : G.component x = G.component y := by
  obtain ⟨e,rfl,rfl⟩ := h
  exact G.stays _

def inside (x y : V) := G.adj x y ∧ x ∈ P ∧ y ∈ P

/-- The protected component of x. -/
def block (x : V) := {y | ReflTransGen (G.inside P) x y}

def small : Prop :=
  ∀ x ∈ P, ∃ s : Finset V, s.card ≤ m ∧ G.block P x ⊆ (s : Set V)

/-- Every nonempty finite set has a neighbor outside it, as follows
in particular from the expansion of §4.2. -/
def escapes : Prop :=
  ∀ U : Finset V, U.Nonempty → ∃ u ∈ U, ∃ v ∉ U, G.adj u v

theorem in_block {x y : V} (hx : x ∈ P) (h : y ∈ G.block P x) : y ∈ P := by
  change ReflTransGen _ _ _ at h
  cases h with
  | refl => exact hx
  | tail _ he => exact he.2.2

theorem same_block {x y : V} (hx : x ∈ P) (hy : y ∈ P) (h : G.adj x y) :
    G.block P x = G.block P y :=
  Set.Subset.antisymm (fun _ p => ReflTransGen.head ⟨G.adj_symm _ _ h,hy,hx⟩ p)
    (fun _ p => ReflTransGen.head ⟨h,hx,hy⟩ p)

/-- Bounding a walk by the number of distinct available vertices.
Each first visit raises the bound by one and a repeat costs nothing. -/
theorem block_distance (hs : G.small P m) {x y : V} (hx : x ∈ P) (hy : y ∈ G.block P x) :
    ∃ l, l < m ∧ Reach G.adj l x y := by
  obtain ⟨T,hT,sub⟩ := hs x hx
  have aux : ∃ S : Finset V, y ∈ S ∧ S ⊆ T ∧ ∀ z ∈ S, ∃ l, l < S.card ∧ Reach G.adj l x z := by
    change ReflTransGen _ _ _ at hy
    induction hy with
    | refl =>
      refine ⟨{x},mem_singleton_self _,singleton_subset_iff.mpr (sub .refl),?_⟩
      exact fun z h => ⟨0,by simp,(mem_singleton.mp h).symm⟩
    | @tail u y path e ih =>
      obtain ⟨S,hu,hst,dist⟩ := ih
      by_cases old : y ∈ S
      · exact ⟨S,old,hst,dist⟩
      refine ⟨insert y S,mem_insert_self _ _,insert_subset (sub (path.tail e)) hst,?_⟩
      intro z hz
      rw [card_insert_of_notMem old]
      rcases mem_insert.mp hz with rfl | h
      · obtain ⟨l,hl,h⟩ := dist u hu
        exact ⟨l+1,by omega,h.next e.1⟩
      obtain ⟨l,hl,h⟩ := dist z h
      exact ⟨l,by omega,h⟩
  obtain ⟨S,hy',hsub,d⟩ := aux
  obtain ⟨l,hl,h⟩ := d _ hy'
  exact ⟨l,hl.trans_le ((card_le_card hsub).trans hT),h⟩

/-- The neighbor chosen for a block is the same for all its vertices. -/
theorem retract (hs : G.small P m) (he : G.escapes) :
    ∃ τ : V → V, (∀ x, τ x ∉ P) ∧ (∀ x ∉ P, τ x = x) ∧
      (∀ x, Reach G.adj m x (τ x)) ∧ ∀ x y, G.adj x y → Reach G.adj (m+1) (τ x) (τ y) := by
  let exits (s : Set V) := {v | v ∉ P ∧ ∃ u ∈ s, G.adj u v}
  have ne (x) (hx : x ∈ P) : (exits (G.block P x)).Nonempty := by
    obtain ⟨T,_,hT⟩ := hs x hx
    have fin := T.finite_toSet.subset hT
    obtain ⟨u,hu,v,hv,e⟩ := he fin.toFinset ⟨x,fin.mem_toFinset.mpr .refl⟩
    have hu' := fin.mem_toFinset.mp hu
    exact ⟨v,fun hv' => hv (fin.mem_toFinset.mpr (ReflTransGen.tail hu'
      ⟨e,G.in_block P hx hu',hv'⟩)),u,hu',e⟩
  let pick (s : Set V) (h : (exits s).Nonempty) := h.some
  let τ (x) := if h : x ∈ P then pick (G.block P x) (ne x h) else x
  have info (x) (hx : x ∈ P) : τ x ∈ exits (G.block P x) := by
    simp only [τ,dite_eq_left hx]
    exact (ne x hx).some_mem
  have fix (x) (hx : x ∉ P) : τ x = x := by simp [τ,hx]
  have out (x) : τ x ∉ P := by
    by_cases h : x ∈ P
    · exact (info x h).1
    rwa [fix x h]
  have near (x) : Reach G.adj m x (τ x) := by
    by_cases h : x ∈ P
    · obtain ⟨u,hu,e⟩ := (info _ h).2
      obtain ⟨l,hl,p⟩ := G.block_distance P m hs h hu
      exact (p.next e).mono hl
    rw [fix _ h]
    exact Reach.refl _ _
  refine ⟨τ,out,fix,near,?_⟩
  intro x y h
  by_cases hx : x ∈ P
  · by_cases hy : y ∈ P
    · have eq : τ x = τ y := by
        simp only [τ,dite_eq_left hx,dite_eq_left hy]
        congr 1
        exact G.same_block P hx hy h
      rw [eq]
      exact Reach.refl _ _
    rw [fix _ hy]
    exact ((near x).rev G.adj_symm).next h
  rw [fix _ hx]
  exact (((near y).rev G.adj_symm).next (G.adj_symm _ _ h)).rev G.adj_symm

end Paper6.Flow.Network
