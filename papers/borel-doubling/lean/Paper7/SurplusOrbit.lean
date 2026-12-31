import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Metric
import Paper7.Matching

/-!
# Paper 7, §§8.1–8.2. The orbit graph and its square

The matching is a spanning subgraph in Mathlib's sense. We also record
reachability, since the natural-number graph distance alone would assign
distance zero to vertices in distinct components.
-/

noncomputable section
open Classical Filter

namespace Paper7.Pairing

variable {G X : Type} [Group G] [MulAction G X]

/-- Every element is a product of the chosen letters if the set is symmetric
and generates the group. -/
theorem generator_words (S : Finset G) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) :
    ∀ u : G, ∃ l : List S, (l.map Subtype.val).prod = u := by
  let W := fun u : G => ∃ l : List S, (l.map Subtype.val).prod = u
  have single : ∀ g ∈ S, W g := fun g h => ⟨[⟨g,h⟩], by simp⟩
  have mul : ∀ g h, W g → W h → W (g*h) := by
    rintro g h ⟨l,hl⟩ ⟨k,hk⟩
    exact ⟨l ++ k, by rw [List.map_append, List.prod_append, hl, hk]⟩
  intro u
  have hu : u ∈ Subgroup.closure (S : Set G) := hg ▸ Subgroup.mem_top u
  suffices h : W u ∧ W u⁻¹ from h.1
  induction hu using Subgroup.closure_induction with
  | mem x hx => exact ⟨single x hx,single _ (hs x hx)⟩
  | one => exact ⟨⟨[], rfl⟩,⟨[], by simp⟩⟩
  | mul x y _ _ hx hy =>
    exact ⟨mul _ _ hx.1 hy.1, by rw [mul_inv_rev]; exact mul _ _ hy.2 hx.2⟩
  | inv x _ hx => exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

/-- Adjacency in the graph square supplies a short actual walk. -/
theorem square_walk {Γ : SimpleGraph X} {x y : X} (h : (square Γ).Adj x y) :
    ∃ p : Γ.Walk x y, p.length ≤ 2 := by
  rcases h.2 with h | ⟨z,h₁,h₂⟩
  · exact ⟨.cons h .nil, by simp⟩
  · exact ⟨.cons h₁ (.cons h₂ .nil), by simp⟩

/-- A partner involution gives a spanning perfect matching. -/
theorem matching_subgraph {Γ : SimpleGraph X} (f : X → X) (hi : Function.Involutive f)
    (ha : ∀ x, Γ.Adj x (f x)) :
    ∃ M : Γ.Subgraph, M.IsPerfectMatching ∧ ∀ x y, M.Adj x y ↔ f x = y := by
  let M : Γ.Subgraph :=
    { verts := Set.univ
      Adj := fun x y => f x = y
      adj_sub := by rintro x _ rfl; exact ha x
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨by rintro x _ rfl; exact hi x⟩ }
  refine ⟨M,SimpleGraph.Subgraph.isPerfectMatching_iff.mpr ?_,fun _ _ => Iff.rfl⟩
  intro x
  exact ⟨f x, rfl, fun _ h => Eq.symm h⟩

variable [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]

/-- A single witness describes the word choices, the matching subgraph,
the Borel partner map and its Baire-one word representation in dimension zero. -/
def SquareMatching (S : Finset G) (w : X → Word S) : Prop :=
  let Γ : SimpleGraph X := orbitGraph (fun i : S => i.val)
  let f := fun x => eval (moves Subtype.val) (w x) x
  BorelChoice w ∧ Measurable f ∧ Function.Involutive f ∧
    (∀ x, x ≠ f x ∧ Γ.Reachable x (f x) ∧ Γ.dist x (f x) ≤ 2) ∧
    (∃ M : (square Γ).Subgraph, M.IsPerfectMatching ∧ ∀ x y, M.Adj x y ↔ f x = y) ∧
    (ZeroDimensionalSpace X → ∃ v : ℕ → X → Word S, (∀ n, IsLocallyConstant (v n)) ∧
      ∀ x, ∀ᶠ n in atTop, v n x = w x)

omit [BorelSpace X] in
theorem squareMatching_of_words (S : Finset G) (w : X → Word S) (hb : BorelChoice w)
    (hm : Measurable (fun x => eval (moves Subtype.val) (w x) x))
    (hi : Function.Involutive (fun x => eval (moves Subtype.val) (w x) x))
    (ha : ∀ x, (square (orbitGraph (fun i : S => i.val))).Adj x
      (eval (moves Subtype.val) (w x) x))
    (hz : ZeroDimensionalSpace X → ∃ v : ℕ → X → Word S, (∀ n, IsLocallyConstant (v n)) ∧
      ∀ x, ∀ᶠ n in atTop, v n x = w x) : SquareMatching S w := by
  refine ⟨hb,hm,hi,fun x => ?_,matching_subgraph _ hi ha,hz⟩
  obtain ⟨p,hp⟩ := square_walk (ha x)
  exact ⟨(ha x).1,⟨p⟩,(SimpleGraph.dist_le p).trans hp⟩

variable [ContinuousConstSMul G X] [CompactSpace X] [T2Space X] [Nonempty X]

/-- Theorem B(a), with the finite symmetric generating set as in the paper.
The conclusion includes Mathlib's perfect matching and the same Borel word
choices throughout. Compact Hausdorff spaces suffice. -/
theorem theoremB_a_finset (no : ¬ Flow.HasProbability G X) (S : Finset G)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤) :
    ∃ w : X → Word S, SquareMatching S w := by
  obtain ⟨w,hb,hm,hi,ha,hz⟩ := theoremB_a Subtype.val (generator_words S hs hg) no
  exact ⟨w, squareMatching_of_words S w hb hm hi ha hz⟩

end Paper7.Pairing

