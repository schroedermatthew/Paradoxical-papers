import Paper6.FlowNetwork
import Paper6.FlowSimultaneous

/-! # §§4.2, 9.1. Geometry of the multigraph used in Case I

All fixed edges remain present. For the one-end condition it is enough
to count the infinitely many crossings they already provide.
-/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Paper5 Paper5.Reduction Paper5.Cayley

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {n ℓ : ℕ} (A : Graph Γ X n ℓ) (S : Finset Γ)
  (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
  (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H) (x : X)

/-- The outgoing arrows alone give the lower boundary bound. -/
theorem boundary_lower (U : Finset Γ) :
    U.card * (n-ℓ) ≤ ((A.network S hs H inc stay x).boundary U).card := by
  refine (A.expansion x U).trans ?_
  let j (e : Γ × Fin n) : Traversal Γ S n := Sum.inr (e.1,e.2,true)
  refine card_le_card_of_injOn j ?_ ?_
  · intro e h
    apply ((A.network S hs H inc stay x).mem_boundary U (j e)).mpr
    exact ⟨(mem_product.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  rintro ⟨v,i⟩ _ ⟨w,k⟩ _ h
  simpa [j] using h

theorem escapes (big : ℓ < n) : (A.network S hs H inc stay x).escapes := by
  intro U hn
  have h := A.expansion x U
  obtain ⟨⟨v,i⟩,he⟩ := card_pos.mp ((Nat.mul_pos (card_pos.mpr hn) (Nat.sub_pos_of_lt big)).trans_le h)
  exact ⟨v,(mem_product.mp (mem_filter.mp he).1).1,A.endAt x v i,(mem_filter.mp he).2,
    Sum.inr (v,i,true),rfl,rfl⟩

/-- One proper metric, fixed before choosing the base point, controls
all traversal distances. -/
def distance (D : Proper (S ∪ A.T.image Inv.inv)) :
    (A.network S hs H inc stay x).Dist where
  d := D.d
  refl := D.self
  symm := D.symm
  tri := D.triangle
  edge := by
    rintro _ _ ⟨e,rfl,rfl⟩
    have arrow (v i) : D.d v (A.endAt x v i) ≤ 1 :=
      D.step v _ (mem_union_right _ (mem_image_of_mem _ (A.mem i _)))
    rcases e with ⟨v,s⟩ | ⟨v,i,_|_⟩
    · exact D.step v s.val (mem_union_left _ s.property)
    · exact (D.symm _ _).trans_le (arrow v i)
    · exact arrow v i

/-- Connectivity in the fixed graph coincides with membership in a coset. -/
theorem connected_iff (v w : Γ) :
    Connected S v w ↔ v⁻¹*w ∈ Subgroup.closure (S : Set Γ) := by
  refine ⟨connected_mem,fun h => ?_⟩
  have word (a : Γ) (ha : a ∈ Subgroup.closure (S : Set Γ)) :
      ∀ y, Connected S y (y*a) := by
    induction ha using Subgroup.closure_induction with
    | mem a ha => exact fun y => .rel _ _ ⟨a,ha,rfl⟩
    | one => exact fun y => by rw [mul_one]; exact .refl _
    | mul a b _ _ ih jh =>
      intro y
      rw [← mul_assoc]
      exact .trans _ _ _ (ih _) (jh _)
    | inv a _ ih =>
      intro y
      have hr := ih (y*a⁻¹)
      rw [inv_mul_cancel_right] at hr
      exact .symm _ _ hr
  simpa using word _ h v

/-- In Case I the fixed graph from Paper 5 supplies one-endedness. -/
theorem oneEnd (a : Ambient S) (gen : H = Subgroup.closure (S : Set Γ)) :
    (A.network S hs H inc stay x).oneEnd := by
  let G := A.network S hs H inc stay x
  have eq (v) : G.exterior ∅ v = outside S ∅ v := by
    ext w
    have e : G.component w = G.component v ↔ (v : Γ ⧸ H) = (w : Γ ⧸ H) := by
      constructor
      · intro h
        change Quotient.out (w : Γ ⧸ H) = Quotient.out (v : Γ ⧸ H) at h
        rw [← Quotient.out_eq' (v : Γ ⧸ H),← h,Quotient.out_eq']
      intro h
      exact congrArg Quotient.out h.symm
    simp only [Network.exterior,outside,Set.mem_ofPred_eq,e,QuotientGroup.eq,gen,connected_iff]
  intro v U sub hi hj T
  change U ⊆ G.exterior ∅ v at sub
  change (G.exterior ∅ v \ U).Infinite at hj
  rw [eq] at sub hj
  have cross := a.crosses (f := fun _ _ => 0) (C := 1) (fun _ _ _ => zero_lt_one) v U sub hi hj
  by_contra no
  apply cross
  refine (T.finite_toSet.prod S.finite_toSet).subset ?_
  rintro ⟨u,s⟩ ⟨hu,h,hd,_⟩
  refine ⟨Classical.byContradiction fun hn => no ?_,h⟩
  exact ⟨u,hu,hn,u*s,hd.2,Sum.inl (u,⟨s,h⟩),rfl,rfl⟩

end Paper6.Flow.Graph

namespace Paper6.Flow

/-- The same D works for both rows of the table in §4.2, as soon as h
is large enough for the appropriate excess degree. -/
theorem parameters (ℓ h : ℕ) (hl : 1 ≤ ℓ) :
    let q := 2*h + 4
    ∃ m D : ℕ, q+2*h+4 ≤ m ∧ 1 ≤ D ∧ 6 < (D-1)*ℓ ∧
      q+1+h+ℓ+2 ≤ D*ℓ-ℓ-h ∧ q+1+ℓ+2 ≤ (D-1)*ℓ-2*h := by
  let q := 2*h + 4
  let D := q+2*h+2*ℓ+5
  have hd : D ≤ D*ℓ := Nat.le_mul_of_pos_right _ hl
  have hd' : (D-1)*ℓ = D*ℓ-ℓ := by rw [Nat.sub_mul,one_mul]
  refine ⟨q+2*h+4,D,le_rfl,?_⟩
  unfold D q at *
  omega

/-- Computing h requires neither D nor m: (d+4)/2 rounded down is the
ceiling of (d+3)/2. -/
theorem excess_degree (D ℓ s m : ℕ) (hd : 1 ≤ D) (hm : 1 ≤ m) :
    (D+1)*ℓ+s - (D-1)*ℓ = 2*ℓ+s ∧
    (D+1)*ℓ+2*m - ((D-1)*ℓ+2*m-2) = 2*ℓ+2 := by
  have h : ℓ ≤ D*ℓ := Nat.le_mul_of_pos_left _ hd
  rw [Nat.sub_mul,Nat.add_mul,one_mul]
  omega

end Paper6.Flow
