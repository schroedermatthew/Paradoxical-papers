import Paper6.FlowGraph
import Paper6.FlowCuts

/-! # §§4.2–4.3. Traversals of the graph in Case I

A fixed edge is indexed by its initial vertex and step. For an extra
arrow retain its starting vertex and label, with a bit distinguishing
the two traversals. Reversal is independent of the base point.
-/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {n ℓ : ℕ} (A : Graph Γ X n ℓ) (S : Finset Γ)

/-- Slots include the two traversals of every formal loop. -/
abbrev Traversal (Γ : Type) (S : Finset Γ) (n : ℕ) :=
  (Γ × S) ⊕ (Γ × Fin n × Bool)

def tail (x : X) : Traversal Γ S n → Γ
  | .inl (v,_) => v
  | .inr (v,_,true) => v
  | .inr (v,i,false) => A.endAt x v i

def flip (hs : ∀ s ∈ S, s⁻¹ ∈ S) : Traversal Γ S n → Traversal Γ S n
  | .inl (v,s) => .inl (v*s.val,⟨s.val⁻¹,hs _ s.property⟩)
  | .inr (v,i,b) => .inr (v,i,!b)

/-- Possible sources of incoming arrows come from the finite set of motions. -/
def candidates (v : Γ) : Finset (Traversal Γ S n) :=
  (univ.image fun s => Sum.inl (v,s)) ∪
    ((univ.image fun i => Sum.inr (v,i,true)) ∪
      (univ.image fun e : A.Candidate => Sum.inr (v*e.2.val,e.1,false)))

theorem candidate (x : X) (v : Γ) (e : Traversal Γ S n) (he : A.tail S x e = v) :
    e ∈ A.candidates S v := by
  subst v
  rcases e with ⟨v,s⟩ | ⟨v,i,_|_⟩
  · exact mem_union_left _ (mem_image_of_mem _ (mem_univ s))
  · refine mem_union_right _ (mem_union_right _ ?_)
    let s : A.T := ⟨_,A.mem i (v⁻¹ • x)⟩
    exact mem_image.mpr ⟨(i,s),mem_univ _,by simp [tail,endAt,s]⟩
  · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))

/-- The multigraph used for the repairs. Components are indexed by
representatives of left cosets of H. -/
def network (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
    (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H) (x : X) : Network Γ (Traversal Γ S n) where
  src := A.tail S x
  rev := flip S hs
  invol := by
    rintro (⟨v,s⟩ | ⟨v,i,b⟩) <;> simp [flip]
  out v := (A.candidates S v).filter (fun e => A.tail S x e = v)
  mem v e := mem_filter.trans (and_iff_right_of_imp (A.candidate S x v e))
  component v := Quotient.out (v : Γ ⧸ H)
  stays := by
    rintro (⟨v,s⟩ | ⟨v,i,_|_⟩)
    · apply congrArg Quotient.out
      exact QuotientGroup.eq.mpr (by simpa [tail,flip] using inc s.val s.property)
    · exact congrArg Quotient.out (QuotientGroup.eq.mpr (stay x v i)).symm
    · exact congrArg Quotient.out (QuotientGroup.eq.mpr (stay x v i))

variable (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
    (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H)

theorem tail_local [ContinuousConstSMul Γ X] (e : Traversal Γ S n) :
    IsLocallyConstant fun x => A.tail S x e := by
  rcases e with ⟨v,s⟩ | ⟨v,i,_|_⟩
  · exact IsLocallyConstant.const _
  · exact ((A.lc i).comp_continuous (continuous_const_smul v⁻¹)).comp fun t => v*t⁻¹
  · exact IsLocallyConstant.const _

theorem out_local [ContinuousConstSMul Γ X] (v : Γ) :
    IsLocallyConstant fun x => (A.network S hs H inc stay x).out v := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ev : ∀ᶠ y in nhds x, ∀ e ∈ A.candidates S v, A.tail S y e = A.tail S x e :=
    (Filter.eventually_all_finset _).mpr (fun e _ => (A.tail_local S e).eventually_eq x)
  exact ev.mono fun y h => filter_congr fun e he => by rw [h _ he]

/-- Extend the initial fixed-edge flow by zero on all extra arrows. -/
def padded (f : Γ → Γ → ℤ) : Traversal Γ S n → ℤ
  | .inl (v,s) => f v s.val
  | .inr _ => 0

theorem padded_div (x : X) (f : Γ → Γ → ℤ) (v : Γ) :
    (A.network S hs H inc stay x).divergence (padded S f) v = ∑ s ∈ S, f v s := by
  let G := A.network S hs H inc stay x
  let j := fun s : S => (Sum.inl (v,s) : Traversal Γ S n)
  have sub : univ.image j ⊆ G.out v := by
    intro e he
    obtain ⟨s,_,rfl⟩ := mem_image.mp he
    exact (G.mem _ _).mpr rfl
  have eq : ∑ e ∈ univ.image j, padded S f e = ∑ e ∈ G.out v, padded S f e := by
    refine sum_subset sub ?_
    rintro (⟨w,s⟩ | e) h hn
    · have he : w = v := (G.mem _ _).mp h
      subst w
      exact (hn (mem_image_of_mem j (mem_univ s))).elim
    · rfl
  change ∑ e ∈ G.out v, padded S f e = _
  rw [← eq,sum_image (by intro s _ t _ h; simpa [j] using h)]
  exact Finset.sum_attach S (fun s => f v s)

end Paper6.Flow.Graph
