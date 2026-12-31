import Paper6.LiftActualStrict
import Paper6.MarkArrows
import Paper6.MarkProtected

/-! # Fixed and extra incidences in Case II (§§4.2, 5.4, 10.2)

The fixed graph has one edge for each letter at the root. Count both
directions of all labeled arrows separately. When the root lies outside
the protected set the sum counts exactly the edges into that set. -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5.Reduction Paper5.Exterior Paper6.Flow

variable {Γ X : Type} [Group Γ] {S : Finset Γ} {m n ℓ h : ℕ}
  (d : Basis Γ m) (D : Proper S) (hs : d.S ⊆ S)

def fixedCounts : EdgeCounts D where
  mult x y := if x⁻¹ * y ∈ d.S then 1 else 0
  symm x y := by
    apply if_congr _ rfl rfl
    exact ⟨fun h => by simpa using d.symm _ h,fun h => by simpa using d.symm _ h⟩
  loop x := by simp [d.no_one]
  short := by
    intro x y ne
    split at ne
    · rename_i he
      simpa using D.step x _ (hs he)
    contradiction

theorem fixed_into (x : Γ) (P : Set Γ) :
    (fixedCounts d D hs).into x P = (d.S.filter fun s => x*s ∈ P).card := by
  unfold EdgeCounts.into
  rw [card_filter]
  let L := (D.finite x 1).toFinset
  trans ∑ y ∈ L.filter (fun y => x⁻¹*y ∈ d.S), if y ∈ P then 1 else 0
  · rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ P <;> simp [fixedCounts,hy]
  refine sum_nbij' (x⁻¹ * ·) (x * ·) (fun _ hy => (mem_filter.mp hy).2) ?_
    (fun _ _ => mul_inv_cancel_left _ _) (fun _ _ => inv_mul_cancel_left _ _) ?_
  · intro s he
    exact mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (D.step x _ (hs he)),
      by simpa using he⟩
  · intro y _
    rw [mul_inv_cancel_left]

/-- §4.2. Degree and expansion of the lifted construction's fixed graph
before adding the extra arrows. The count is strict on nonempty sets. -/
theorem fixed_bounds :
    (fixedCounts d D hs).Bounded (2*(m+3)) ∧
    (fixedCounts d D hs).Expands (2*((m:ℝ)+3)-2) := by
  constructor
  · intro x
    rw [fixed_into]
    simp [d.card]
  intro U
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp [EdgeCounts.boundary,EdgeCounts.edges]
  refine (fixed_strict d U ne).le.trans_eq ?_
  unfold Paper5.Cayley.boundary Paper5.Cayley.edges Paper5.Cayley.arcs
    EdgeCounts.boundary EdgeCounts.edges
  simp only [fixed_into,card_filter,Finset.sum_product]

variable [TopologicalSpace X] [MulAction Γ X] (A : Graph Γ X n ℓ)
  (ha : ∀ s ∈ A.T, s⁻¹ ∈ S)

/-- A root predicate and its translated sites. -/
def sitesOf (P : Set X) (x : X) : Set Γ := {v | v⁻¹ • x ∈ P}

omit [TopologicalSpace X] in
theorem fixed_at_root (x : X) (P : Set X) :
    (fixedCounts d D hs).into 1 (sitesOf (Γ := Γ) P x) =
      (univ.filter fun j => (d.pos j)⁻¹ • x ∈ P).card +
      (univ.filter fun j => d.pos j • x ∈ P).card := by
  rw [fixed_into,card_filter,Basis.S,sum_image d.injective.injOn,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,sitesOf,Set.mem_ofPred_eq,one_mul,Basis.step_true,
    Basis.step_false,inv_inv,card_filter,sum_add_distrib]
  rfl

include ha in
theorem incoming_at_root (x : X) (U : Set Γ) :
    ∑ y ∈ (D.finite 1 1).toFinset.filter (· ∈ U), A.multiplicity x y 1 =
      ((A.incoming x).filter fun e => e.2.val ∈ U).card := by
  let L := (D.finite 1 1).toFinset.filter (· ∈ U)
  let src (e : A.Candidate) := e.2.val
  have eq (y : Γ) :
      A.multiplicity x y 1 = ((A.incoming x).filter fun e => src e = y).card := by
    let label (i : Fin n) : A.Candidate :=
      (i,⟨A.step i (y⁻¹ • x),A.mem _ _⟩)
    refine card_nbij' label Prod.fst ?_ ?_ (fun _ _ => rfl) ?_
    · intro i hi
      have e := (mem_filter.mp hi).2
      have t : A.step i (y⁻¹ • x) = y := (mul_inv_eq_one.mp e).symm
      refine mem_filter.mpr ⟨(A.mem_incoming _ _).mpr ?_,t⟩
      change A.endAt x (A.step i (y⁻¹ • x)) i = 1
      rwa [t]
    · intro e he
      obtain ⟨h,e'⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_univ _,e' ▸ (A.mem_incoming _ _).mp h⟩
    · intro e he
      obtain ⟨h,e'⟩ := mem_filter.mp he
      exact Prod.ext rfl (Subtype.ext (show A.step e.1 (y⁻¹ • x) = e.2.val by
        rw [← e']; exact (mem_filter.mp h).2))
  simp_rw [eq]
  refine (sum_card_fiberwise_eq_card_filter (A.incoming x) L src).trans ?_
  congr 1
  refine filter_congr fun e he => ?_
  have le := A.end_short x D e.2.val e.1 ha
  rw [(A.mem_incoming _ _).mp he,D.symm] at le
  exact mem_filter.trans (and_iff_right ((Set.Finite.mem_toFinset _).mpr le))

theorem arrows_at_root (x : X) (P : Set X) (hx : x ∉ P) :
    (A.arrowCounts x D ha).into 1 (sitesOf (Γ := Γ) P x) =
      (univ.filter fun i => A.step i x • x ∈ P).card +
      ((A.incoming x).filter fun e => A.source e x ∈ P).card := by
  let U := sitesOf (Γ := Γ) P x
  have h : (1 : Γ) ∉ U := by simpa [U,sitesOf] using hx
  have eq : (univ.filter fun i => A.endAt x 1 i ∈ U) =
      (univ.filter fun i => A.step i x • x ∈ P) := by
    ext i
    simp [Graph.endAt,U,sitesOf]
  rw [← eq,← A.outgoing_count x D 1 U ha]
  change _ = _ + ((A.incoming x).filter fun e => e.2.val ∈ U).card
  rw [← incoming_at_root D A ha x U,← sum_add_distrib,sum_filter]
  unfold EdgeCounts.into
  refine sum_congr rfl fun y _ => ?_
  by_cases e : (1 : Γ) = y
  · subst y
    simp [U] at h
    simp [h,U]
  simp [Graph.arrowCounts,e,U]

/-- (14) at the root, with all four kinds of incident slots separated.
Each layer has one lift of each of these slots. -/
theorem incident_at_root (x : X) (P : Set X) (hx : x ∉ P)
    (count : Incident ((fixedCounts d D hs).combine (A.arrowCounts x D ha))
      (sitesOf (Γ := Γ) P x) h) :
    (univ.filter fun j => (d.pos j)⁻¹ • x ∈ P).card +
      (univ.filter fun j => d.pos j • x ∈ P).card +
      ((univ.filter fun i => A.step i x • x ∈ P).card +
       ((A.incoming x).filter fun e => A.source e x ∈ P).card) ≤ h := by
  have e := count 1 (by simpa [sitesOf] using hx)
  rw [EdgeCounts.combine_into,fixed_at_root,arrows_at_root _ _ _ _ _ hx] at e
  exact e

end Paper6.Lift
