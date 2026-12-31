import Paper5.UniformPacking

/-! # §§4.1–4.2. Extra arrows from a clopen compression

We index outgoing arrows by their labels, keeping parallel edges distinct.
The displacement field records the motion s, so the endpoint at v is v s⁻¹.
-/

noncomputable section
namespace Paper6.Flow
open Classical Finset Paper5

/-- The finite list includes any identity motions. They cancel in the
divergence, and are never variable in the completion problem. -/
structure Graph (Γ X : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X] (n ℓ : ℕ) where
  T : Finset Γ
  step : Fin n → X → Γ
  tag : Fin n → X → Fin ℓ
  mem : ∀ i x, step i x ∈ T
  lc : ∀ i, IsLocallyConstant (step i)
  inj : ∀ (x : X) (v w : Γ) (i j : Fin n),
    tag i (v⁻¹ • x) = tag j (w⁻¹ • x) →
    v * (step i (v⁻¹ • x))⁻¹ = w * (step j (w⁻¹ • x))⁻¹ → v = w ∧ i = j

namespace Graph
variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X] {n ℓ : ℕ}
  (A : Graph Γ X n ℓ)

/-- The endpoint of an arrow at any site. -/
def endAt (x : X) (v : Γ) (i : Fin n) : Γ := v * (A.step i (v⁻¹ • x))⁻¹

theorem equivariant (g : Γ) (x : X) (v : Γ) (i : Fin n) :
    A.endAt (g • x) (g*v) i = g * A.endAt x v i := by
  simp [endAt,mul_smul,mul_assoc]

/-- A map to the base gives the same graph over the source. -/
def pullback {Y : Type} [TopologicalSpace Y] [MulAction Γ Y] (p : C(Y,X))
    (hp : ∀ (g : Γ) y, p (g • y) = g • p y) : Graph Γ Y n ℓ where
  T := A.T
  step i y := A.step i (p y)
  tag i y := A.tag i (p y)
  mem i y := A.mem _ _
  lc i := (A.lc i).comp_continuous p.continuous
  inj y v w i j ht he := by
    simp only [hp] at ht he
    exact A.inj _ _ _ _ _ ht he

/-- Incoming arrow slots at the identity. The first coordinate of the pair
is the label and the second is the starting site. -/
abbrev Candidate := Fin n × A.T

def source (e : A.Candidate) (x : X) : X := e.2.val⁻¹ • x

def incoming (x : X) : Finset A.Candidate :=
  univ.filter fun e => A.step e.1 (A.source e x) = e.2.val

theorem mem_incoming (x : X) (e : A.Candidate) :
    e ∈ A.incoming x ↔ A.endAt x e.2.val e.1 = 1 := by
  unfold incoming
  rw [Finset.mem_filter, and_iff_right (mem_univ _), endAt, source, mul_inv_eq_one]
  exact eq_comm

/-- (9). Distinct incoming arrows have distinct target tags. -/
theorem incoming_le (x : X) : (A.incoming x).card ≤ ℓ := by
  let f (e : A.Candidate) := A.tag e.1 (A.source e x)
  have hi : Set.InjOn f (A.incoming x : Set A.Candidate) := by
    intro e he d hd hf
    obtain ⟨hv,hi⟩ := A.inj x e.2.val d.2.val e.1 d.1 hf
      (((A.mem_incoming _ _).mp he).trans ((A.mem_incoming _ _).mp hd).symm)
    exact Prod.ext hi (Subtype.ext hv)
  simpa using card_le_card_of_injOn f (fun _ _ => mem_univ _) hi

/-- (9). Loops at each vertex form a subfamily of its incoming arrows. -/
theorem loops_le (x : X) (v : Γ) :
    (univ.filter fun i => A.endAt x v i = v).card ≤ ℓ := by
  let f (i : Fin n) := A.tag i (v⁻¹ • x)
  let s := univ.filter fun i => A.endAt x v i = v
  have hi : Set.InjOn f (s : Set (Fin n)) := by
    intro i h j h' he
    exact (A.inj x v v i j he ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)).2
  simpa [s] using card_le_card_of_injOn f (fun _ _ => mem_univ _) hi

/-- §4.2. At least (n − ℓ)|U| arrows leave U, including U empty.
The counted slots have endpoints outside U, so none is a loop. -/
theorem expansion (x : X) (U : Finset Γ) :
    U.card * (n-ℓ) ≤ ((U ×ˢ (univ : Finset (Fin n))).filter
      fun e => A.endAt x e.1 e.2 ∉ U).card := by
  let s := U ×ˢ (univ : Finset (Fin n))
  let p := fun e : Γ × Fin n => A.endAt x e.1 e.2 ∈ U
  let f (e : Γ × Fin n) := (A.endAt x e.1 e.2,A.tag e.2 (e.1⁻¹ • x))
  have h : (s.filter p).card ≤ (U ×ˢ (univ : Finset (Fin ℓ))).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · exact fun _ he => mem_product.mpr ⟨(mem_filter.mp he).2,mem_univ _⟩
    · intro e _ d _ he
      obtain ⟨hv,hi⟩ := A.inj x e.1 d.1 e.2 d.2 (congrArg Prod.snd he) (congrArg Prod.fst he)
      exact Prod.ext hv hi
  rw [card_product,card_univ,Fintype.card_fin] at h
  have e := card_filter_add_card_filter_not (s := s) p
  have hs : s.card = U.card * n := by simp [s]
  change U.card * (n-ℓ) ≤ (s.filter fun e => ¬p e).card
  rw [Nat.mul_sub]
  omega

/-- §4.1. Turn a clopen injection into a graph. The same tag and target
force equality of the selected steps as well as equality of the labels. -/
def ofPacking [CompactSpace X] (P : Arrows.Packing Γ X (Fin n) (Fin ℓ)) :
    Graph Γ X n ℓ where
  T := univ.biUnion fun i => ((P.lc i).comp Prod.fst).range_finite.toFinset
  step i x := (P.step i x).1
  tag i x := (P.step i x).2
  mem i x := mem_biUnion.mpr ⟨i,mem_univ _,by simp only [Set.Finite.mem_toFinset]; exact Set.mem_range_self x⟩
  lc i := (P.lc i).comp Prod.fst
  inj x v w i j ht he := by
    have ha := congrArg (fun a : Γ => a⁻¹ • x) he
    simp only [mul_inv_rev,inv_inv,mul_smul] at ha
    obtain ⟨hi,hx⟩ := P.inj _ _ _ _ ht ha
    rw [hi,hx] at he
    exact ⟨mul_right_cancel he,hi⟩

/-- For one fixed stack height obtain every requested number of arrows,
using only motions in H. The compression is Paper 5's stack construction. -/
theorem graphs (H : Subgroup Γ) [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    [ContinuousConstSMul H X] (h : ¬HasInvariantProbability H X) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∀ D : ℕ, ∃ A : Graph Γ X (D*ℓ) ℓ,
      ∀ x v i, v⁻¹ * A.endAt x v i ∈ H := by
  obtain ⟨l,hl,hfit⟩ := Arrows.large h
  refine ⟨l,hl,fun D => ?_⟩
  obtain ⟨P⟩ := Arrows.packing_of_fits (I := Fin (D*l)) (hfit l le_rfl _)
  refine ⟨ofPacking P.ambient,fun x v i => ?_⟩
  rw [endAt,inv_mul_cancel_left]
  exact H.inv_mem (P.step i (v⁻¹ • x)).1.property

end Graph
end Paper6.Flow
